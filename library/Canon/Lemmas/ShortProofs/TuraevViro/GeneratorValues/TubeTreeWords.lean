/-
The steps along a word in which a tube replaces one side.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TreeGraft

/-!
# The steps along a word with a tube

A cycle in which one side `a` of a cycle of darts is replaced by a word between the two sides of
a new edge is, on the darts, the cycle with that word grafted at `a`.

## Main results

* `TreeShape.offEdges_of_mem_leaves`: a leaf is no side of an edge.
* `TreeShape.exists_graftedSteps`: the steps.
-/

universe t

namespace ShortProofs.TuraevViroExtended

namespace TreeShape

variable {ι : Type t} (s : ι → ι) {a : ι}

/-- The word that begins with an edge, as its parts. -/
theorem iterate_spike_len (b r : TreeShape) (i : ι) :
    List.iterate s i ((spike b r).len 0) = i :: (List.iterate s (s i) (b.len 0) ++
      b.last s (s i) :: List.iterate s (s (b.last s (s i))) (r.len 0)) := by
  show i :: List.iterate s (s i) (b.len (r.len 0 + 1)) = _
  rw [b.len_eq_add (r.len 0 + 1), List.iterate_add, b.iterate_len s 0]
  rfl

/-- A leaf of a word without repetitions, or a dart outside it, is no side of an edge. -/
theorem offEdges_of_mem_leaves : ∀ (T : TreeShape) (i : ι),
    (List.iterate s i (T.len 0)).Nodup →
    (a ∈ T.leaves s i ∨ a ∉ List.iterate s i (T.len 0)) → T.OffEdges s a i
  | nil, _, _, _ => trivial
  | leaf r, i, hn, ha => by
    have hn' := List.nodup_cons.1 (show (i :: List.iterate s (s i) (r.len 0)).Nodup from hn)
    refine offEdges_of_mem_leaves r (s i) hn'.2 ?_
    rcases ha with ha | ha
    · rcases List.mem_cons.1 ha with rfl | ha
      · exact Or.inr hn'.1
      · exact Or.inl ha
    · exact Or.inr fun h => ha (List.mem_cons_of_mem _ h)
  | spike b r, i, hn, ha => by
    rw [iterate_spike_len] at hn
    obtain ⟨hi, hn'⟩ := List.nodup_cons.1 hn
    obtain ⟨hb, hr', hd⟩ := List.nodup_append'.1 hn'
    obtain ⟨hq, hr⟩ := List.nodup_cons.1 hr'
    have hab : a ∈ b.leaves s (s i) → a ∈ List.iterate s (s i) (b.len 0) :=
      b.mem_word_of_mem_leaves s (s i)
    have har : a ∈ r.leaves s (s (b.last s (s i))) →
        a ∈ List.iterate s (s (b.last s (s i))) (r.len 0) :=
      r.mem_word_of_mem_leaves s _
    rw [iterate_spike_len] at ha
    rcases ha with ha | ha
    · rcases List.mem_append.1 ha with ha | ha
      · have := hab ha
        exact ⟨fun e => hi (List.mem_append_left _ (e.symm ▸ this : i ∈ _)),
          fun e => hd this (e ▸ List.mem_cons_self),
          offEdges_of_mem_leaves b _ hb (Or.inl ha),
          offEdges_of_mem_leaves r _ hr (Or.inr fun h => hd this (List.mem_cons_of_mem _ h))⟩
      · have := har ha
        exact ⟨fun e => hi (List.mem_append_right _ (List.mem_cons_of_mem _ (e.symm ▸ this : i ∈ _))),
          fun e => hq (e ▸ this),
          offEdges_of_mem_leaves b _ hb (Or.inr fun h => hd h (List.mem_cons_of_mem _ this)),
          offEdges_of_mem_leaves r _ hr (Or.inl ha)⟩
    · simp only [List.mem_cons, List.mem_append, not_or] at ha
      exact ⟨Ne.symm ha.1, Ne.symm ha.2.2.1, offEdges_of_mem_leaves b _ hb (Or.inr ha.2.1),
        offEdges_of_mem_leaves r _ hr (Or.inr ha.2.2.2)⟩

variable {D : Type t} [DecidableEq D] (σ : D → D) (j : ι → D)

/-- **The steps with a word grafted at `a`.**  The cycle of `σ` is the cycle of `s` with the side
`a` replaced by `K'`, the word and `K`. -/
theorem exists_graftedSteps (hj : Function.Injective j) {m : ℕ}
    (hn : (List.iterate s a (m + 1)).Nodup) (hper : s^[m + 1] a = a) {K' K : D} {WP : List D}
    (hK' : ∀ x, j x ≠ K') (hσa : ∀ y, σ y ≠ j a)
    (hl : List.iterate σ K' ((WP.length + (1 + m)) + 1) =
      K' :: (WP ++ K :: (List.iterate s (s a) m).map j))
    (hσper : σ^[(WP.length + (1 + m)) + 1] K' = K') :
    ∃ σ₂ : D → D, (∀ x ∈ List.iterate s a (m + 1), σ₂ (j x) = j (s x)) ∧
      (∀ y, y ≠ j a → σ y = if σ₂ y = j a then K' else σ₂ y) ∧
      σ K = (if σ₂ (j a) = j a then K' else σ₂ (j a)) ∧
      List.iterate σ (σ K') WP.length = WP ∧ σ^[WP.length] (σ K') = K := by
  have ht : List.iterate σ (σ K') (WP.length + (1 + m)) =
      WP ++ K :: (List.iterate s (s a) m).map j := (List.cons.inj hl).2
  rw [List.iterate_add] at ht
  obtain ⟨hWP, hrest⟩ := List.append_inj ht (by simp)
  rw [Nat.add_comm 1 m] at hrest
  obtain ⟨hK, hW⟩ := List.cons.inj (show σ^[WP.length] (σ K') ::
    List.iterate σ (σ (σ^[WP.length] (σ K'))) m = K :: _ from hrest)
  rw [hK] at hW
  have hstep : ∀ i < m, σ^[i] (σ K) = j (s^[i] (s a)) := fun i hi => by
    have := congrArg (fun l => l[i]?) hW
    simpa [List.getElem?_eq_getElem, hi] using this
  have hend : σ^[m] (σ K) = K' := by
    have := hσper
    rw [Function.iterate_succ_apply, Nat.add_comm WP.length, Function.iterate_add_apply, hK,
      Nat.add_comm 1 m, Function.iterate_succ_apply] at this
    exact this
  have hne : ∀ i < m, s^[i] (s a) ≠ a := fun i hi e =>
    (List.nodup_cons.1 (show (a :: List.iterate s (s a) m).Nodup from hn)).1
      (List.mem_iterate.2 ⟨i, hi, e.symm⟩)
  have hsa : s^[m] (s a) = a := hper
  refine ⟨fun y => if y = j a then j (s a) else if σ y = K' then j a else σ y, fun x hx => ?_,
    fun y hy => ?_, ?_, hWP, hK⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iterate.1 hx
    rcases i with _ | i
    · simp
    · rw [Function.iterate_succ_apply]
      have hne' : j (s^[i] (s a)) ≠ j a := fun e => hne i (by omega) (hj e)
      simp only [if_neg hne']
      rw [← hstep i (by omega), ← Function.iterate_succ_apply' σ,
        ← Function.iterate_succ_apply' s]
      rcases Nat.lt_or_ge (i + 1) m with h' | h'
      · rw [hstep _ h', if_neg (hK' _)]
      · obtain rfl : i + 1 = m := by omega
        rw [hend, if_pos rfl, hsa]
  · simp only [if_neg hy]
    by_cases h : σ y = K'
    · simp [h]
    · simp [h, hσa y]
  · simp only [if_pos]
    rcases m with _ | m
    · rw [if_pos (congrArg j (show s a = a from hsa))]
      exact hend
    · rw [if_neg (show j (s a) ≠ j a from fun e => hne 0 (Nat.succ_pos m) (hj e))]
      exact hstep 0 (Nat.succ_pos m)

end TreeShape

end ShortProofs.TuraevViroExtended
