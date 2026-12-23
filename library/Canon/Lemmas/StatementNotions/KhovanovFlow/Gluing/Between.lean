/-
Points of the boundary of a cell that are glued to a cell in between.
-/
import Canon.Lemmas.StatementNotions.FlowRealization.Glues

/-!
# Gluing through a cell in between

Let a point of a cell of the realisation of a framed flow category be glued to a point of a lower
cell.  If its coordinate `rᵢ` is zero for a level `i` in between, then it is glued to that point
through a point of a cell of the level `i`.

## Main results

* `StatementNotions.KhovanovFlow.exists_glues_glues`: the point of the cell in between.
-/

universe v u

open CategoryTheory

namespace StatementNotions.KhovanovFlow

variable {N : ℕ} {d : Fin N → ℕ} {C : Type u} [Category.{v} C] [∀ x y : C, TopologicalSpace (x ⟶ y)]
  {g : C → ℕ} {J : FlowFraming C g d}

/-- The coefficients of a tube for the levels that are not between those of the two objects can be
taken to be zero. -/
theorem exists_abs_le_tube_eq {x y : C} (f : x ⟶ y) {ε : ℝ} (hε : 0 ≤ ε)
    {b : (Σ i : Fin N, Fin (d i)) → ℝ}
    (hb : ∀ k : Σ i : Fin N, Fin (d i), g y ≤ k.1 → k.1 < g x → |b k| ≤ ε) :
    ∃ b' : (Σ i : Fin N, Fin (d i)) → ℝ, (∀ k, |b' k| ≤ ε) ∧ J.tube f b' = J.tube f b := by
  refine ⟨fun k => if g y ≤ k.1 ∧ k.1 < g x then b k else 0, fun k => ?_, ?_⟩
  · beta_reduce
    split_ifs with hk
    · exact hb k hk.1 hk.2
    · rwa [abs_zero]
  · exact J.tube_congr f fun k hk hk' => if_pos ⟨hk, hk'⟩

/-- **Gluing through a cell in between.**  If a point `a` that is glued to a point `b` has a
coordinate `rᵢ` equal to zero for a level `i` between the two cells, then `a` is glued to a point of
a cell of the level `i` that is glued to `b`. -/
theorem exists_glues_glues {T : J.Thickening} {x y : C} {a : T.cell (g x)} {b : T.cell (g y)}
    (h : T.Glues a b) {i : Fin N} (hi : g y < i) (hi' : i < g x) (h0 : a.1 (.inl i) = 0) :
    ∃ (z : C) (c : T.cell (g z)), g z = i ∧ T.Glues a c ∧ T.Glues c b := by
  obtain ⟨hyx, f, hf⟩ := h
  have hb : ∀ k : Σ i : Fin N, Fin (d i), g y ≤ k.1 → k.1 < g x → |b.1 (.inr k)| ≤ T.radius := by
    intro k hk _
    have h1 := (b.2 k.1).2 k.2
    rwa [if_neg (not_lt.2 hk)] at h1
  obtain ⟨b', hb', e⟩ := exists_abs_le_tube_eq (J := J) f T.radius_pos.le hb
  have h1 := hf (.inl i)
  rw [if_pos ⟨hi.le, hi'⟩, h0, ← e] at h1
  obtain ⟨z, p, q, hz, rfl⟩ := (J.immersion_eq_zero_iff f i hi hi').1
    ((T.tube_nonneg f b' hyx hb' i).2 h1.symm)
  let c : FlowSpace d := WithLp.toLp 2 fun κ => if κ.level < i then a.1 κ else b.1 κ
  have hlow : ∀ κ : FlowCoordinate d, (κ.level : ℕ) < g z → c κ = a.1 κ := fun κ hκ =>
    if_pos (hκ.trans_eq hz : (κ.level : ℕ) < i)
  have hupp : ∀ κ : FlowCoordinate d, g z ≤ κ.level → c κ = b.1 κ := fun κ hκ =>
    if_neg (not_lt.2 (hz.symm.trans_le hκ : (i : ℕ) ≤ κ.level))
  have hyz : g y < g z := hz ▸ hi
  have hzx : g z < g x := hz ▸ hi'
  have hc : c ∈ T.cell (g z) := by
    intro j
    by_cases hj : (j : ℕ) < g z
    · have h2 := a.2 j
      rw [if_pos (hj.trans hzx)] at h2
      rw [if_pos hj, hlow (.inl j) hj]
      refine ⟨h2.1, fun k => ?_⟩
      rw [if_pos hj, hlow (.inr ⟨j, k⟩) hj]
      exact (h2.2 k).trans_eq (if_pos (hj.trans hzx))
    · have h2 := b.2 j
      have hj' : ¬ (j : ℕ) < g y := fun h => hj (h.trans hyz)
      rw [if_neg hj'] at h2
      rw [if_neg hj, hupp (.inl j) (not_lt.1 hj)]
      refine ⟨h2.1, fun k => ?_⟩
      rw [if_neg hj, hupp (.inr ⟨j, k⟩) (not_lt.1 hj)]
      exact (h2.2 k).trans_eq (if_neg hj')
  refine ⟨z, ⟨c, hc⟩, hz, ⟨hzx, p, fun κ => ?_⟩, ⟨hyz, q, fun κ => ?_⟩⟩
  · change a.1 κ = if g z ≤ κ.level ∧ κ.level < g x then
      J.tube p (fun k => c (.inr k)) κ else c κ
    have h2 := hf κ
    split_ifs with hκ
    · rw [if_pos ⟨hyz.le.trans hκ.1, hκ.2⟩, J.tube_comp, PiLp.add_apply,
        (J.isBetween_tube q _).apply_eq_zero fun h => absurd h.2 (not_lt.2 hκ.1), add_zero] at h2
      rw [h2, J.tube_congr p fun k hk _ => (hupp (.inr k) hk).symm]
    · by_cases h3 : (κ.level : ℕ) < g z
      · exact (hlow κ h3).symm
      · have h4 : ¬ (g y ≤ κ.level ∧ κ.level < g x) := fun h => hκ ⟨not_lt.1 h3, h.2⟩
        rw [if_neg h4] at h2
        exact h2.trans (hupp κ (not_lt.1 h3)).symm
  · change c κ = if g y ≤ κ.level ∧ κ.level < g z then
      J.tube q (fun k => b.1 (.inr k)) κ else b.1 κ
    have h2 := hf κ
    by_cases h3 : (κ.level : ℕ) < g z
    · rw [hlow κ h3, h2]
      by_cases h4 : g y ≤ κ.level
      · rw [if_pos ⟨h4, h3.trans hzx⟩, if_pos ⟨h4, h3⟩, J.tube_comp, PiLp.add_apply,
          (J.isBetween_tube p _).apply_eq_zero fun h => absurd h3 (not_lt.2 h.1), zero_add]
      · rw [if_neg fun h => h4 h.1, if_neg fun h => h4 h.1]
    · rw [if_neg fun h => h3 h.2]
      exact hupp κ (not_lt.1 h3)

/-- The coordinates of a point of a cell that is glued to an interior point of another cell are
less than the sizes of the cell, and the coordinates `rᵢ` for the levels below both cells are
positive. -/
theorem lt_of_glues {T : J.Thickening} {x y : C} {a : T.cell (g x)} {b : T.cell (g y)}
    (h : T.Glues a b) (hb : b.1 ∈ T.interior (g y)) :
    (∀ i : Fin N, (i : ℕ) < g y → 0 < a.1 (.inl i)) ∧ (∀ i : Fin N, a.1 (.inl i) < T.bound) ∧
      ∀ k : Σ i : Fin N, Fin (d i),
        |a.1 (.inr k)| < if (k.1 : ℕ) < g x then T.bound else T.radius := by
  obtain ⟨hyx, f, hf⟩ := h
  obtain ⟨b', hb', e⟩ := exists_abs_le_tube_eq (J := J) f T.radius_pos.le
    (b := fun k => b.1 (.inr k)) fun k hk _ => by
      have h1 := (b.2 k.1).2 k.2
      rwa [if_neg (not_lt.2 hk)] at h1
  have hlt := T.tube_lt f b' hyx hb'
  rw [e] at hlt
  refine ⟨fun i hi => ?_, fun i => ?_, fun k => ?_⟩
  · have h1 := (hb i).1
    rw [if_pos hi] at h1
    rw [hf, if_neg fun h => absurd hi (not_lt.2 h.1)]
    exact h1.1
  · rw [hf]
    split_ifs with hi
    · exact (abs_lt.1 (hlt _)).2
    · have h1 := (hb i).1
      split_ifs at h1
      · exact h1.2
      · exact h1.trans_lt T.bound_pos
  · rw [hf]
    have h1 := (hb k.1).2 k.2
    by_cases hk : g y ≤ k.1 ∧ k.1 < g x
    · rw [if_pos ⟨hk.1, hk.2⟩, if_pos hk.2]
      exact hlt _
    · rw [if_neg fun h => hk ⟨h.1, h.2⟩]
      refine h1.trans_eq ?_
      by_cases h2 : (k.1 : ℕ) < g x
      · rw [if_pos h2, if_pos (not_le.1 fun h => hk ⟨h, h2⟩)]
      · rw [if_neg h2, if_neg fun h => h2 (h.trans hyx)]

end StatementNotions.KhovanovFlow
