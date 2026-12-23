/-
The fold of a half solid cylinder onto a half-space.
-/
import Canon.Lemmas.TopManifold.Corner

/-!
# Folding `D² × [0, ∞)` onto `[0, ∞) × ℂ`

The half cylinder `D² × [0, ∞)` has a corner along the circle `∂D² × 0`.  With
`a = √((1 + b²)(1 - ‖w‖²))` the map `(w, b) ↦ (2ab, √(1 + b²) w)` straightens it, as in
`TopManifold.cornerHomeomorph`: the disc `D² × 0` goes to the disc `0 × D²` and the side
`∂D² × [0, ∞)` to the rest of the plane `0 × ℂ`.  So a collar of a part of a boundary that
contains a disc, parametrised by `[0, ∞) × ℂ`, gives a collar `[0, ∞) × D²` of the disc itself.

## Main results

* `TopManifold.discFold`: the homeomorphism.
* `TopManifold.discFold_zero`, `TopManifold.discFold_fst_eq_zero_iff`,
  `TopManifold.discFold_bottom_iff`: its values on the bottom and on the boundary.
-/

open Set Metric
open scoped NNReal

namespace TopManifold

/-- With `a = √((1 + b²)(1 - r²))` one has `a² - b² = 1 - (√(1 + b²) r)²`. -/
theorem sq_sqrt_discFold {r b : ℝ} (hr : r ^ 2 ≤ 1) :
    √((1 + b ^ 2) * (1 - r ^ 2)) ^ 2 - b ^ 2 = 1 - (√(1 + b ^ 2) * r) ^ 2 := by
  rw [Real.sq_sqrt (mul_nonneg (by positivity) (by linarith)), mul_pow,
    Real.sq_sqrt (by positivity)]
  ring

/-- The norm of a point of the closed unit disc has square at most `1`. -/
theorem norm_sq_le_one_of_mem_disc (w : closedBall (0 : ℂ) 1) : ‖(w : ℂ)‖ ^ 2 ≤ 1 :=
  pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 w.2)

/-- The point `(√(1 + b²))⁻¹ • z` lies in the closed unit disc for the second unfolded
coordinate `b` of `(t, 1 - ‖z‖²)`. -/
theorem norm_inv_sqrt_smul_le (t : ℝ) (z : ℂ) :
    ‖(√(1 + cornerSnd t (1 - ‖z‖ ^ 2) ^ 2))⁻¹ • z‖ ≤ 1 := by
  rw [norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    inv_mul_le_one₀ (Real.sqrt_pos.2 (by positivity))]
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [cornerFst_sq_sub_cornerSnd_sq t (1 - ‖z‖ ^ 2),
    sq_nonneg (cornerFst t (1 - ‖z‖ ^ 2))]

/-- The homeomorphism `D² × [0, ∞) ≃ₜ [0, ∞) × ℂ` that straightens the corner. -/
noncomputable def discFold : closedBall (0 : ℂ) 1 × ℝ≥0 ≃ₜ ℝ≥0 × ℂ where
  toFun p := (⟨2 * √((1 + (p.2 : ℝ) ^ 2) * (1 - ‖(p.1 : ℂ)‖ ^ 2)) * p.2, by positivity⟩,
    √(1 + (p.2 : ℝ) ^ 2) • (p.1 : ℂ))
  invFun q := (⟨(√(1 + cornerSnd q.1 (1 - ‖q.2‖ ^ 2) ^ 2))⁻¹ • q.2,
      mem_closedBall_zero_iff.2 (norm_inv_sqrt_smul_le _ _)⟩,
    ⟨cornerSnd q.1 (1 - ‖q.2‖ ^ 2), cornerSnd_nonneg _ _⟩)
  left_inv p := by
    have hb : cornerSnd (2 * √((1 + (p.2 : ℝ) ^ 2) * (1 - ‖(p.1 : ℂ)‖ ^ 2)) * p.2)
        (1 - ‖√(1 + (p.2 : ℝ) ^ 2) • (p.1 : ℂ)‖ ^ 2) = p.2 := by
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        ← sq_sqrt_discFold (norm_sq_le_one_of_mem_disc p.1)]
      exact cornerSnd_fold p.2.2
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change (√(1 + cornerSnd (2 * √((1 + (p.2 : ℝ) ^ 2) * (1 - ‖(p.1 : ℂ)‖ ^ 2)) * p.2)
        (1 - ‖√(1 + (p.2 : ℝ) ^ 2) • (p.1 : ℂ)‖ ^ 2) ^ 2))⁻¹ •
          √(1 + (p.2 : ℝ) ^ 2) • (p.1 : ℂ) = p.1
      rw [hb, smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.2 (by positivity)).ne', one_smul]
    · exact hb
  right_inv q := by
    set b := cornerSnd q.1 (1 - ‖q.2‖ ^ 2) with hb
    have hs : 0 < √(1 + b ^ 2) := Real.sqrt_pos.2 (by positivity)
    refine Prod.ext (Subtype.ext ?_) ?_
    · change 2 * √((1 + b ^ 2) * (1 - ‖(√(1 + b ^ 2))⁻¹ • q.2‖ ^ 2)) * b = q.1
      have h : (1 + b ^ 2) * (1 - ‖(√(1 + b ^ 2))⁻¹ • q.2‖ ^ 2)
          = cornerFst q.1 (1 - ‖q.2‖ ^ 2) ^ 2 := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hs.le, mul_pow, inv_pow,
          Real.sq_sqrt (by positivity)]
        have := cornerFst_sq_sub_cornerSnd_sq (q.1 : ℝ) (1 - ‖q.2‖ ^ 2)
        rw [← hb] at this
        field_simp
        linarith
      rw [h, Real.sqrt_sq (cornerFst_nonneg _ _), hb]
      exact two_mul_cornerFst_mul_cornerSnd q.1.2 _
    · change √(1 + b ^ 2) • (√(1 + b ^ 2))⁻¹ • q.2 = q.2
      rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  continuous_toFun := by fun_prop
  continuous_invFun := by
    have hb : Continuous fun q : ℝ≥0 × ℂ => cornerSnd q.1 (1 - ‖q.2‖ ^ 2) :=
      continuous_cornerSnd.comp (by fun_prop : Continuous fun
        q : ℝ≥0 × ℂ => ((q.1 : ℝ), 1 - ‖q.2‖ ^ 2))
    have hs : Continuous fun q : ℝ≥0 × ℂ => √(1 + cornerSnd q.1 (1 - ‖q.2‖ ^ 2) ^ 2) :=
      (continuous_const.add (hb.pow 2)).sqrt
    have h : Continuous fun q : ℝ≥0 × ℂ =>
        (√(1 + cornerSnd q.1 (1 - ‖q.2‖ ^ 2) ^ 2))⁻¹ • q.2 :=
      (hs.inv₀ fun q => (Real.sqrt_pos.2 (by positivity)).ne').smul continuous_snd
    exact (h.subtype_mk _).prodMk (hb.subtype_mk _)

/-- The fold is the identity on the disc at height `0`. -/
theorem discFold_zero (w : closedBall (0 : ℂ) 1) : discFold (w, 0) = (0, (w : ℂ)) := by
  refine Prod.ext (Subtype.ext ?_) ?_ <;> simp [discFold]

/-- The boundary of the half-space corresponds to the bottom and the side of the half
cylinder. -/
theorem discFold_fst_eq_zero_iff (p : closedBall (0 : ℂ) 1 × ℝ≥0) :
    (discFold p).1 = 0 ↔ p.2 = 0 ∨ ‖(p.1 : ℂ)‖ = 1 := by
  rw [← NNReal.coe_inj]
  change 2 * √((1 + (p.2 : ℝ) ^ 2) * (1 - ‖(p.1 : ℂ)‖ ^ 2)) * p.2 = 0 ↔ _
  have h := norm_sq_le_one_of_mem_disc p.1
  rw [mul_eq_zero, mul_eq_zero, Real.sqrt_eq_zero (mul_nonneg (by positivity) (by linarith)),
    mul_eq_zero, NNReal.coe_eq_zero, sub_eq_zero]
  constructor
  · rintro ((h2 | h1 | hw) | hp)
    · norm_num at h2
    · nlinarith [sq_nonneg (p.2 : ℝ)]
    · exact Or.inr ((pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 hw.symm)
    · exact Or.inl hp
  · rintro (hp | hw)
    · exact Or.inr hp
    · exact Or.inl (Or.inr (Or.inr (by rw [hw, one_pow])))

/-- The disc in the plane corresponds exactly to the bottom of the half cylinder. -/
theorem discFold_bottom_iff (p : closedBall (0 : ℂ) 1 × ℝ≥0) :
    (discFold p).1 = 0 ∧ ‖(discFold p).2‖ ≤ 1 ↔ p.2 = 0 := by
  refine ⟨fun ⟨h, hn⟩ => ?_, fun h => ?_⟩
  · rcases (discFold_fst_eq_zero_iff p).1 h with h | h
    · exact h
    · change ‖√(1 + (p.2 : ℝ) ^ 2) • (p.1 : ℂ)‖ ≤ 1 at hn
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), h, mul_one, Real.sqrt_le_one] at hn
      exact NNReal.coe_eq_zero.1
        ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm (by linarith) (sq_nonneg _)))
  · obtain ⟨w, b⟩ := p
    obtain rfl : b = 0 := h
    rw [discFold_zero]
    exact ⟨rfl, mem_closedBall_zero_iff.1 w.2⟩

end TopManifold
