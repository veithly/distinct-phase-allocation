import Std

namespace DistinctPhaseAllocation

variable {α β : Type} [DecidableEq α]

def total (cost : β → α → Int) (xs : List (β × α)) : Int :=
  (xs.map (fun p => cost p.1 p.2)).sum

theorem unused
    {keep occupied : List α}
    (hn : keep.Nodup) (hl : occupied.length < keep.length) :
    ∃ a ∈ keep, a ∉ occupied := by
  by_cases existsUnused : ∃ a ∈ keep, a ∉ occupied
  · exact existsUnused
  · have subset : keep ⊆ occupied := by
      intro a ha
      by_cases occ : a ∈ occupied
      · exact occ
      · exact (existsUnused ⟨a, ha, occ⟩).elim
    have le := hn.length_le_of_subset subset
    exact False.elim (by omega)

/-- Every feasible placement admits a placement using only retained phases,
    preserving its blocks and not increasing the objective. For a discarded
    original phase we require enough distinct retained alternatives, all
    no dearer. The prefix `used` is held fixed. -/
theorem improve_with_prefix (keep : β → List α) (cost : β → α → Int)
    (t : Nat) (xs : List (β × α)) (used : List α)
    (cap : used.length + xs.length ≤ t)
    (distinct : (xs.map Prod.snd).Nodup)
    (separate : ∀ p ∈ xs, p.2 ∉ used)
    (rank : ∀ p ∈ xs, p.2 ∉ keep p.1 →
        (keep p.1).Nodup ∧ t ≤ (keep p.1).length ∧
        ∀ a ∈ keep p.1, cost p.1 a ≤ cost p.1 p.2) :
    ∃ ys : List (β × α),
      ys.map Prod.fst = xs.map Prod.fst ∧
      (ys.map Prod.snd).Nodup ∧
      (∀ p ∈ ys, p.2 ∉ used) ∧
      (∀ p ∈ ys, p.2 ∈ keep p.1) ∧
      total cost ys ≤ total cost xs := by
  induction xs generalizing used with
  | nil =>
      exact ⟨[], by simp, by simp, by simp, by simp, by simp⟩
  | cons p xs ih =>
      simp only [List.map_cons, List.nodup_cons] at distinct
      have choose :
          ∃ a ∈ keep p.1,
            a ∉ used ∧ a ∉ xs.map Prod.snd ∧ cost p.1 a ≤ cost p.1 p.2 := by
        by_cases hk : p.2 ∈ keep p.1
        · exact ⟨p.2, hk, separate p (by simp), distinct.1, Int.le_refl _⟩
        · obtain ⟨hn, hcap, he⟩ := rank p (by simp) hk
          have hl : (used ++ xs.map Prod.snd).length < (keep p.1).length := by
            simp only [List.length_append, List.length_map, List.length_cons] at *
            omega
          obtain ⟨a, ha, hu⟩ := unused hn hl
          exact ⟨a, ha, (fun hu1 => hu (List.mem_append_left _ hu1)),
            (fun hu2 => hu (List.mem_append_right _ hu2)), he a ha⟩
      obtain ⟨a, ha, hau, hat, hc⟩ := choose
      have cap' : (a :: used).length + xs.length ≤ t := by
        simp only [List.length_cons] at *
        omega
      have sep' : ∀ r ∈ xs, r.2 ∉ a :: used := by
        intro r hr hmem
        rcases List.mem_cons.mp hmem with heq | hold
        · exact hat (List.mem_map.mpr ⟨r, hr, heq⟩)
        · exact separate r (by simp [hr]) hold
      have rank' : ∀ r ∈ xs, r.2 ∉ keep r.1 →
          (keep r.1).Nodup ∧ t ≤ (keep r.1).length ∧
          ∀ b ∈ keep r.1, cost r.1 b ≤ cost r.1 r.2 :=
        fun r hr => rank r (by simp [hr])
      obtain ⟨ys, hblocks, hd, hs, hk, ht⟩ := ih (a :: used) cap' distinct.2 sep' rank'
      refine ⟨(p.1, a) :: ys, by simp [hblocks], ?_, ?_, ?_, ?_⟩
      · simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, hd⟩
        intro h
        obtain ⟨r, hr, heq⟩ := List.mem_map.mp h
        exact hs r hr (List.mem_cons.mpr (Or.inl heq))
      · intro r hr
        rcases List.mem_cons.mp hr with heq | htail
        · rw [heq]
          exact hau
        · exact fun h => hs r htail (List.mem_cons.mpr (Or.inr h))
      · intro r hr
        rcases List.mem_cons.mp hr with heq | htail
        · rw [heq]
          exact ha
        · exact hk r htail
      · simp only [total, List.map_cons, List.sum_cons] at *
        omega

/-- A prefix-free version for an arbitrary minimizing placement. -/
theorem improve_minimum (keep : β → List α) (cost : β → α → Int)
    (t : Nat) (xs : List (β × α))
    (cap : xs.length ≤ t) (distinct : (xs.map Prod.snd).Nodup)
    (rank : ∀ p ∈ xs, p.2 ∉ keep p.1 →
        (keep p.1).Nodup ∧ t ≤ (keep p.1).length ∧
        ∀ a ∈ keep p.1, cost p.1 a ≤ cost p.1 p.2) :
    ∃ ys : List (β × α),
      ys.map Prod.fst = xs.map Prod.fst ∧
      (ys.map Prod.snd).Nodup ∧
      (∀ p ∈ ys, p.2 ∈ keep p.1) ∧
      total cost ys ≤ total cost xs := by
  obtain ⟨ys, hb, hd, _, hk, ht⟩ :=
    improve_with_prefix keep cost t xs [] (by simpa using cap) distinct (by simp) rank
  exact ⟨ys, hb, hd, hk, ht⟩

omit [DecidableEq α] in
theorem total_neg (cost : β → α → Int) (xs : List (β × α)) :
    total (fun b a => -cost b a) xs = -total cost xs := by
  induction xs with
  | nil => simp [total]
  | cons p xs ih =>
      simp only [total, List.map_cons, List.sum_cons] at *
      omega

/-- Maximization reuses the same discrete replacement, with costs negated. -/
theorem improve_maximum (keep : β → List α) (cost : β → α → Int)
    (t : Nat) (xs : List (β × α))
    (cap : xs.length ≤ t) (distinct : (xs.map Prod.snd).Nodup)
    (rank : ∀ p ∈ xs, p.2 ∉ keep p.1 →
        (keep p.1).Nodup ∧ t ≤ (keep p.1).length ∧
        ∀ a ∈ keep p.1, cost p.1 p.2 ≤ cost p.1 a) :
    ∃ ys : List (β × α),
      ys.map Prod.fst = xs.map Prod.fst ∧
      (ys.map Prod.snd).Nodup ∧
      (∀ p ∈ ys, p.2 ∈ keep p.1) ∧
      total cost xs ≤ total cost ys := by
  have negRank : ∀ p ∈ xs, p.2 ∉ keep p.1 →
      (keep p.1).Nodup ∧ t ≤ (keep p.1).length ∧
      ∀ a ∈ keep p.1, -cost p.1 a ≤ -cost p.1 p.2 := by
    intro p hp h
    obtain ⟨hn, hl, hc⟩ := rank p hp h
    exact ⟨hn, hl, fun a ha => by have := hc a ha; omega⟩
  obtain ⟨ys, hb, hd, _, hk, ht⟩ :=
    improve_with_prefix keep (fun b a => -cost b a) t xs [] (by simpa using cap)
      distinct (by simp) negRank
  rw [total_neg, total_neg] at ht
  exact ⟨ys, hb, hd, hk, by omega⟩

end DistinctPhaseAllocation

#print axioms DistinctPhaseAllocation.unused
#print axioms DistinctPhaseAllocation.improve_with_prefix

#print axioms DistinctPhaseAllocation.improve_maximum

#print axioms DistinctPhaseAllocation.improve_minimum
