import Canon.Lemmas.Manifold3.OpenSolidTorus

/-!
# A partition of the open solid torus into circles with two patterns

The open solid torus `ℂ × S¹` is partitioned into the circles `{(θ z, θ w) | θ ∈ S¹}` for
`|z| ≤ 1` and the circles `{z} × S¹` for `|z| > 1`: the classes are the level sets of
`Manifold3.twoPatternMap`. Every class is a circle and lies in a compact union of classes that
is a fibred solid torus: the solid torus `|z| ≤ 1` with the fibres of type `(1, 1)`, or a solid
torus `B × S¹` over a closed disc `B` in `|z| > 1` with the fibres of type `(0, 1)`. The two
patterns do not fit along the torus `|z| = 1`: the pairs of points in one class do not form a
closed set. The space itself is an orientable 3-manifold
(`Manifold3.exists_isOrientable_complex_prod_circle`).

The fibred solid torus is written out, two points `a`, `b` of `D² × S¹` lying on one fibre of
type `(p, q)` when `b = (θ ^ p * a.1, θ ^ q * a.2)` for some `θ` of the unit circle, so that the
file does not depend on the definition of a Seifert fibration.
-/

open scoped Manifold Topology

namespace Manifold3

/-- The exponent of the pattern through a point `(z, w)` of `ℂ × S¹`: `1` for `|z| ≤ 1` and `0`
for `|z| > 1`. -/
noncomputable def twoPatternExp (x : ℂ × Circle) : ℕ :=
  if ‖x.1‖ ≤ 1 then 1 else 0

/-- The map `(z, w) ↦ z / w` for `|z| ≤ 1` and `(z, w) ↦ z` for `|z| > 1` on `ℂ × S¹`, whose
level sets are the circles `{(θ z, θ w)}` and `{z} × S¹` respectively. -/
noncomputable def twoPatternMap (x : ℂ × Circle) : ℂ :=
  x.1 * ((x.2⁻¹ ^ twoPatternExp x : Circle) : ℂ)

/-- The map `twoPatternMap` keeps the norm of the first coordinate. -/
theorem norm_twoPatternMap (x : ℂ × Circle) : ‖twoPatternMap x‖ = ‖x.1‖ := by
  rw [twoPatternMap, norm_mul, Circle.norm_coe, mul_one]

/-- The exponent depends on the norm of the first coordinate only. -/
theorem twoPatternExp_eq_of_norm_eq {x y : ℂ × Circle} (h : ‖x.1‖ = ‖y.1‖) :
    twoPatternExp x = twoPatternExp y := by
  unfold twoPatternExp
  rw [h]

/-- On `|z| ≤ 1` the map `twoPatternMap` is `(z, w) ↦ z / w`. -/
theorem twoPatternMap_of_le {x : ℂ × Circle} (h : ‖x.1‖ ≤ 1) :
    twoPatternMap x = x.1 * ((x.2⁻¹ : Circle) : ℂ) := by
  unfold twoPatternMap twoPatternExp
  rw [if_pos h, pow_one]

/-- On `|z| > 1` the map `twoPatternMap` is `(z, w) ↦ z`. -/
theorem twoPatternMap_of_lt {x : ℂ × Circle} (h : 1 < ‖x.1‖) : twoPatternMap x = x.1 := by
  unfold twoPatternMap twoPatternExp
  rw [if_neg (not_le.mpr h), pow_zero, Circle.coe_one, mul_one]

/-- Two points lie in one level set of `twoPatternMap` exactly when the second is
`(θ ^ k * z, θ * w)` for some `θ` of the unit circle, `(z, w)` being the first and `k` its
exponent. -/
theorem twoPatternMap_eq_iff {x y : ℂ × Circle} :
    twoPatternMap x = twoPatternMap y ↔
      ∃ θ : Circle, y.1 = ((θ ^ twoPatternExp x : Circle) : ℂ) * x.1 ∧ y.2 = θ * x.2 := by
  constructor
  · intro h
    have hn : ‖x.1‖ = ‖y.1‖ := by rw [← norm_twoPatternMap x, h, norm_twoPatternMap]
    have hk := twoPatternExp_eq_of_norm_eq hn
    unfold twoPatternMap at h
    rw [← hk] at h
    refine ⟨y.2 * x.2⁻¹, ?_, by rw [inv_mul_cancel_right]⟩
    have h1 : ((y.2⁻¹ ^ twoPatternExp x : Circle) : ℂ) * ((y.2 ^ twoPatternExp x : Circle) : ℂ) =
        1 := by
      rw [← Circle.coe_mul, ← mul_pow, inv_mul_cancel, one_pow, Circle.coe_one]
    calc y.1 = y.1 * (((y.2⁻¹ ^ twoPatternExp x : Circle) : ℂ) *
          ((y.2 ^ twoPatternExp x : Circle) : ℂ)) := by rw [h1, mul_one]
      _ = x.1 * ((x.2⁻¹ ^ twoPatternExp x : Circle) : ℂ) *
          ((y.2 ^ twoPatternExp x : Circle) : ℂ) := by rw [← mul_assoc, ← h]
      _ = (((y.2 * x.2⁻¹) ^ twoPatternExp x : Circle) : ℂ) * x.1 := by
        rw [mul_pow, Circle.coe_mul]
        ring
  · rintro ⟨θ, h1, h2⟩
    have hn : ‖y.1‖ = ‖x.1‖ := by rw [h1, norm_mul, Circle.norm_coe, one_mul]
    have hk := twoPatternExp_eq_of_norm_eq hn
    unfold twoPatternMap
    rw [hk, h1, h2]
    have h3 : ((θ ^ twoPatternExp x : Circle) : ℂ) * ((θ⁻¹ ^ twoPatternExp x : Circle) : ℂ) =
        1 := by
      rw [← Circle.coe_mul, ← mul_pow, mul_inv_cancel, one_pow, Circle.coe_one]
    rw [mul_inv, mul_pow, Circle.coe_mul]
    calc x.1 * ((x.2⁻¹ ^ twoPatternExp x : Circle) : ℂ)
        = (((θ ^ twoPatternExp x : Circle) : ℂ) * ((θ⁻¹ ^ twoPatternExp x : Circle) : ℂ)) *
          (x.1 * ((x.2⁻¹ ^ twoPatternExp x : Circle) : ℂ)) := by rw [h3, one_mul]
      _ = ((θ ^ twoPatternExp x : Circle) : ℂ) * x.1 *
          (((θ⁻¹ ^ twoPatternExp x : Circle) : ℂ) * ((x.2⁻¹ ^ twoPatternExp x : Circle) : ℂ)) := by
        ring

/-- Two points `(z, w)`, `(z', w')` lie in one level set of `twoPatternMap` exactly when either
`|z| ≤ 1` and `(z', w') = (θ z, θ w)` for some `θ` of the unit circle, or `|z| > 1` and
`z' = z`. -/
theorem twoPatternMap_eq_iff_or {x y : ℂ × Circle} :
    twoPatternMap x = twoPatternMap y ↔
      (‖x.1‖ ≤ 1 ∧ ∃ θ : Circle, y.1 = θ * x.1 ∧ y.2 = θ * x.2) ∨ (1 < ‖x.1‖ ∧ y.1 = x.1) := by
  rw [twoPatternMap_eq_iff]
  by_cases hx : ‖x.1‖ ≤ 1
  · have hk : twoPatternExp x = 1 := if_pos hx
    rw [hk]
    simp only [pow_one]
    constructor
    · exact fun h => Or.inl ⟨hx, h⟩
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact h
      · exact absurd hx (not_le.mpr h)
  · have hk : twoPatternExp x = 0 := if_neg hx
    rw [hk]
    simp only [pow_zero, Circle.coe_one, one_mul]
    constructor
    · rintro ⟨θ, h1, -⟩
      exact Or.inr ⟨not_le.mp hx, h1⟩
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exact absurd h hx
      · exact ⟨y.2 * x.2⁻¹, h, by rw [inv_mul_cancel_right]⟩

/-- Every level set of `twoPatternMap` is homeomorphic to the circle, by the second
coordinate. -/
theorem nonempty_homeomorph_circle_twoPattern (x : ℂ × Circle) :
    Nonempty ({y : ℂ × Circle | twoPatternMap y = twoPatternMap x} ≃ₜ Circle) := by
  refine ⟨{ toFun := fun y => y.1.2
            invFun := fun w => ⟨((((w * x.2⁻¹) ^ twoPatternExp x : Circle) : ℂ) * x.1, w),
              (twoPatternMap_eq_iff.mpr ⟨w * x.2⁻¹, rfl, (inv_mul_cancel_right w x.2).symm⟩).symm⟩
            left_inv := ?_
            right_inv := fun w => rfl
            continuous_toFun := continuous_snd.comp continuous_subtype_val
            continuous_invFun := Continuous.subtype_mk (Continuous.prodMk
              ((continuous_subtype_val.comp ((continuous_id.mul continuous_const).pow _)).mul
                continuous_const) continuous_id) _ }⟩
  rintro ⟨y, hy⟩
  obtain ⟨θ, h1, h2⟩ := twoPatternMap_eq_iff.mp (Eq.symm hy)
  apply Subtype.ext
  refine Prod.ext ?_ rfl
  change (((y.2 * x.2⁻¹) ^ twoPatternExp x : Circle) : ℂ) * x.1 = y.1
  rw [h1, h2, mul_inv_cancel_right]

/-- The solid torus over the closed disc of centre `c` and radius `r > 0` in `ℂ × S¹` is
homeomorphic to `D² × S¹`, by `(z, w) ↦ ((z - c) / r, w)`. -/
noncomputable def discProdCircleHomeomorph (c : ℂ) {r : ℝ} (hr : 0 < r) :
    {y : ℂ × Circle | ‖y.1 - c‖ ≤ r} ≃ₜ Metric.closedBall (0 : ℂ) 1 × Circle where
  toFun y := (⟨(r : ℂ)⁻¹ * (y.1.1 - c), by
    rw [mem_closedBall_zero_iff, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ hr, mul_one]
    exact y.2⟩, y.1.2)
  invFun u := ⟨(c + (r : ℂ) * (u.1 : ℂ), u.2), by
    change ‖c + (r : ℂ) * (u.1 : ℂ) - c‖ ≤ r
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.mp u.1.2)⟩
  left_inv y := by
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    change c + (r : ℂ) * ((r : ℂ)⁻¹ * (y.1.1 - c)) = y.1.1
    rw [mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hr.ne')]
    ring
  right_inv u := by
    refine Prod.ext (Subtype.ext ?_) rfl
    change (r : ℂ)⁻¹ * (c + (r : ℂ) * (u.1 : ℂ) - c) = (u.1 : ℂ)
    rw [add_sub_cancel_left, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hr.ne')]
  continuous_toFun := (Continuous.subtype_mk (continuous_const.mul
    ((continuous_fst.comp continuous_subtype_val).sub continuous_const)) _).prodMk
      (continuous_snd.comp continuous_subtype_val)
  continuous_invFun := Continuous.subtype_mk ((continuous_const.add
    (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).prodMk
      continuous_snd) _

/-- The disc coordinate of `discProdCircleHomeomorph`. -/
theorem discProdCircleHomeomorph_fst (c : ℂ) {r : ℝ} (hr : 0 < r)
    (y : {y : ℂ × Circle | ‖y.1 - c‖ ≤ r}) :
    ((discProdCircleHomeomorph c hr y).1 : ℂ) = (r : ℂ)⁻¹ * (y.1.1 - c) := rfl

/-- The circle coordinate of `discProdCircleHomeomorph`. -/
theorem discProdCircleHomeomorph_snd (c : ℂ) {r : ℝ} (hr : 0 < r)
    (y : {y : ℂ × Circle | ‖y.1 - c‖ ≤ r}) : (discProdCircleHomeomorph c hr y).2 = y.1.2 := rfl

/-- Every point of `ℂ × S¹` lies in a union of level sets of `twoPatternMap` that is a fibred
solid torus: it is homeomorphic to `D² × S¹` in such a way that the level sets correspond to the
fibres of type `(p, q)`, for coprime `p`, `q` with `q ≠ 0`. For `|z| ≤ 1` this is the solid torus
`|z| ≤ 1`, with type `(1, 1)`; for `|z| > 1` it is a solid torus over a closed disc centred at
`z`, with type `(0, 1)`. -/
theorem exists_solidTorus_twoPattern (x : ℂ × Circle) :
    ∃ (N : Set (ℂ × Circle)) (p q : ℤ) (e : N ≃ₜ Metric.closedBall (0 : ℂ) 1 × Circle),
      x ∈ N ∧ (∀ a ∈ N, ∀ b, twoPatternMap a = twoPatternMap b → b ∈ N) ∧ IsCoprime p q ∧
        q ≠ 0 ∧ ∀ a b : N, twoPatternMap a.1 = twoPatternMap b.1 ↔ ∃ θ : Circle,
          ((e b).1 : ℂ) = (θ ^ p : Circle) * ((e a).1 : ℂ) ∧ (e b).2 = θ ^ q * (e a).2 := by
  by_cases hx : ‖x.1‖ ≤ 1
  · -- the solid torus `|z| ≤ 1`
    have hin : ∀ a : ℂ × Circle, ‖a.1 - 0‖ ≤ 1 → twoPatternExp a = 1 := by
      intro a ha
      rw [sub_zero] at ha
      exact if_pos ha
    refine ⟨{y | ‖y.1 - 0‖ ≤ 1}, 1, 1, discProdCircleHomeomorph 0 one_pos, ?_, ?_,
      isCoprime_one_left, one_ne_zero, ?_⟩
    · change ‖x.1 - 0‖ ≤ 1
      rw [sub_zero]
      exact hx
    · intro a ha b hab
      have ha' : ‖a.1 - 0‖ ≤ 1 := ha
      change ‖b.1 - 0‖ ≤ 1
      rw [sub_zero] at ha' ⊢
      rw [← norm_twoPatternMap b, ← hab, norm_twoPatternMap]
      exact ha'
    · intro a b
      rw [twoPatternMap_eq_iff, hin a.1 a.2]
      simp only [pow_one, zpow_one, discProdCircleHomeomorph_fst, discProdCircleHomeomorph_snd,
        Complex.ofReal_one, inv_one, one_mul, sub_zero]
  · -- a solid torus over a closed disc centred at `x.1` that stays in `|z| > 1`
    have hx' : 1 < ‖x.1‖ := not_le.mp hx
    have hr : 0 < (‖x.1‖ - 1) / 2 := by linarith
    have hrc : (((‖x.1‖ - 1) / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hout : ∀ a : ℂ × Circle, ‖a.1 - x.1‖ ≤ (‖x.1‖ - 1) / 2 → twoPatternExp a = 0 := by
      intro a ha
      have h1 : ‖x.1‖ - ‖a.1‖ ≤ ‖a.1 - x.1‖ := by
        rw [norm_sub_rev]
        exact norm_sub_norm_le _ _
      exact if_neg (not_le.mpr (by linarith))
    refine ⟨{y | ‖y.1 - x.1‖ ≤ (‖x.1‖ - 1) / 2}, 0, 1, discProdCircleHomeomorph x.1 hr, ?_, ?_,
      isCoprime_one_right, one_ne_zero, ?_⟩
    · change ‖x.1 - x.1‖ ≤ (‖x.1‖ - 1) / 2
      rw [sub_self, norm_zero]
      exact hr.le
    · intro a ha b hab
      obtain ⟨θ, h1, -⟩ := twoPatternMap_eq_iff.mp hab
      rw [hout a ha, pow_zero, Circle.coe_one, one_mul] at h1
      change ‖b.1 - x.1‖ ≤ (‖x.1‖ - 1) / 2
      rw [h1]
      exact ha
    · intro a b
      rw [twoPatternMap_eq_iff, hout a.1 a.2]
      simp only [pow_zero, zpow_zero, zpow_one, Circle.coe_one, one_mul,
        discProdCircleHomeomorph_fst, discProdCircleHomeomorph_snd]
      constructor
      · rintro ⟨θ, h1, h2⟩
        exact ⟨θ, by rw [h1], h2⟩
      · rintro ⟨θ, h1, h2⟩
        exact ⟨θ, sub_left_injective (mul_left_cancel₀ (inv_ne_zero hrc) h1), h2⟩

/-- The pairs of points of `ℂ × S¹` in one level set of `twoPatternMap` do not form a closed
set: the points `(t, 1)` and `(t, -1)` lie in one level set for real `t > 1` and not for
`t = 1`. -/
theorem not_isClosed_setOf_twoPatternMap_eq :
    ¬ IsClosed {a : (ℂ × Circle) × (ℂ × Circle) | twoPatternMap a.1 = twoPatternMap a.2} := by
  intro h
  have hγ : Continuous fun t : ℝ =>
      ((((t : ℂ), (1 : Circle)), ((t : ℂ), (-1 : Circle))) : (ℂ × Circle) × (ℂ × Circle)) :=
    (Complex.continuous_ofReal.prodMk continuous_const).prodMk
      (Complex.continuous_ofReal.prodMk continuous_const)
  have h1 : IsClosed {t : ℝ | twoPatternMap ((t : ℂ), (1 : Circle)) =
      twoPatternMap ((t : ℂ), (-1 : Circle))} := h.preimage hγ
  have h2 : Set.Ioi (1 : ℝ) ⊆ {t : ℝ | twoPatternMap ((t : ℂ), (1 : Circle)) =
      twoPatternMap ((t : ℂ), (-1 : Circle))} := by
    intro t ht
    have hn : 1 < ‖(t : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [Set.mem_Ioi.mp ht])]
      exact ht
    change twoPatternMap ((t : ℂ), (1 : Circle)) = twoPatternMap ((t : ℂ), (-1 : Circle))
    rw [twoPatternMap_of_lt (x := ((t : ℂ), (1 : Circle))) hn,
      twoPatternMap_of_lt (x := ((t : ℂ), (-1 : Circle))) hn]
  have h3 : (1 : ℝ) ∈ {t : ℝ | twoPatternMap ((t : ℂ), (1 : Circle)) =
      twoPatternMap ((t : ℂ), (-1 : Circle))} :=
    h1.closure_subset_iff.mpr h2 (by rw [closure_Ioi]; exact Set.self_mem_Ici)
  have hn : ‖((1 : ℝ) : ℂ)‖ ≤ 1 := by simp
  change twoPatternMap (((1 : ℝ) : ℂ), (1 : Circle)) =
    twoPatternMap (((1 : ℝ) : ℂ), (-1 : Circle)) at h3
  rw [twoPatternMap_of_le (x := (((1 : ℝ) : ℂ), (1 : Circle))) hn,
    twoPatternMap_of_le (x := (((1 : ℝ) : ℂ), (-1 : Circle))) hn] at h3
  simp only [inv_one, Circle.coe_one, mul_one, inv_neg, Circle.coe_neg,
    Complex.ofReal_one] at h3
  norm_num at h3

end Manifold3
