/-
Moving the centre of the square `|re z| + |im z| < 1` to another point of the open square by a
homeomorphism of the plane which is the identity off the open square.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Complex.Basic

/-!
# Pushing the centre of the square

## Main results

* `MarkedSurface.exists_homeomorph_apply_zero_of_norm_lt_one`: in a Banach space, every point `c`
  of the open unit ball is the image of the origin under a homeomorphism of the space which is
  the identity off the open unit ball, namely `p ↦ p + max 0 (1 - ‖p‖) • c`, a perturbation of
  the identity by a contraction.
* `MarkedSurface.diamondHomeomorph`: the linear homeomorphism `z ↦ (re z + im z, re z - im z)`
  of the plane onto `ℝ × ℝ`, under which `|re z| + |im z|` becomes the norm.
* `MarkedSurface.exists_homeomorph_diamond_apply_zero`: the centre of the square
  `|re z| + |im z| < 1` can be moved to any point of the open square by a homeomorphism of the
  plane which is the identity off the open square.
-/

noncomputable section

namespace MarkedSurface

/-- In a Banach space every point `c` of the open unit ball is the image of the origin under a
homeomorphism of the space which is the identity off the open unit ball. -/
theorem exists_homeomorph_apply_zero_of_norm_lt_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {c : E} (hc : ‖c‖ < 1) :
    ∃ G : E ≃ₜ E, (∀ p : E, 1 ≤ ‖p‖ → G p = p) ∧ G 0 = c := by
  obtain ⟨f, hf⟩ : ∃ f : E → E, f = fun p => p + max (1 - ‖p‖) 0 • c := ⟨_, rfl⟩
  have happ : ApproximatesLinearOn f ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E)
      Set.univ ⟨‖c‖, norm_nonneg c⟩ := by
    intro x _ y _
    have h1 : f x - f y - ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) (x - y) =
        (max (1 - ‖x‖) 0 - max (1 - ‖y‖) 0) • c := by
      rw [hf, sub_smul]
      simp only [ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.coe_id', id_eq]
      abel
    have h2 : |max (1 - ‖x‖) 0 - max (1 - ‖y‖) 0| ≤ ‖x - y‖ := by
      refine (abs_max_sub_max_le_abs _ _ _).trans ?_
      have h3 : 1 - ‖x‖ - (1 - ‖y‖) = ‖y‖ - ‖x‖ := by ring
      rw [h3, norm_sub_rev]
      exact abs_norm_sub_norm_le y x
    rw [h1, norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_left h2 (norm_nonneg c)
  have hN : Subsingleton E ∨ (⟨‖c‖, norm_nonneg c⟩ : NNReal) <
      ‖(((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E).symm : E ≃L[ℝ] E) : E →L[ℝ] E)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial E with hE | hE
    · exact Or.inl hE
    · right
      have h1 : ‖(((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E).symm : E ≃L[ℝ] E) :
          E →L[ℝ] E)‖₊ = 1 := by
        rw [ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.coe_refl]
        exact ContinuousLinearMap.nnnorm_id
      rw [h1, inv_one]
      exact_mod_cast hc
  refine ⟨happ.toHomeomorph f hN, fun p hp => ?_, ?_⟩
  · show f p = p
    rw [hf]
    simp only [max_eq_right (sub_nonpos.2 hp), zero_smul, add_zero]
  · show f 0 = c
    rw [hf]
    simp

/-- The linear homeomorphism `z ↦ (re z + im z, re z - im z)` of the plane onto `ℝ × ℝ`; the
norm of the image of `z` is `|re z| + |im z|`. -/
def diamondHomeomorph : ℂ ≃ₜ ℝ × ℝ where
  toFun z := (z.re + z.im, z.re - z.im)
  invFun p := ((p.1 + p.2) / 2 : ℝ) + ((p.1 - p.2) / 2 : ℝ) * Complex.I
  left_inv z := by
    apply Complex.ext <;> simp
  right_inv p := by
    apply Prod.ext <;> simp <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The components of the image of a point under `diamondHomeomorph`. -/
theorem diamondHomeomorph_apply (z : ℂ) : diamondHomeomorph z = (z.re + z.im, z.re - z.im) :=
  rfl

/-- The norm of the image of `z` under `diamondHomeomorph` is `|re z| + |im z|`. -/
theorem norm_diamondHomeomorph (z : ℂ) : ‖diamondHomeomorph z‖ = |z.re| + |z.im| := by
  rw [diamondHomeomorph_apply, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  apply le_antisymm
  · exact max_le (abs_add_le _ _) (abs_sub _ _)
  · rcases le_total 0 z.re with hx | hx <;> rcases le_total 0 z.im with hy | hy
    · refine le_max_of_le_left ?_
      rw [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg (add_nonneg hx hy)]
    · refine le_max_of_le_right ?_
      rw [abs_of_nonneg hx, abs_of_nonpos hy, abs_of_nonneg (by linarith)]
      linarith
    · refine le_max_of_le_right ?_
      rw [abs_of_nonpos hx, abs_of_nonneg hy, abs_of_nonpos (by linarith)]
      linarith
    · refine le_max_of_le_left ?_
      rw [abs_of_nonpos hx, abs_of_nonpos hy, abs_of_nonpos (by linarith)]
      linarith

/-- **Pushing the centre of the square.**  The centre of the square `|re z| + |im z| < 1` can be
moved to any point `c` of the open square by a homeomorphism of the plane which is the identity
off the open square. -/
theorem exists_homeomorph_diamond_apply_zero {c : ℂ} (hc : |c.re| + |c.im| < 1) :
    ∃ g : ℂ ≃ₜ ℂ, (∀ z : ℂ, 1 ≤ |z.re| + |z.im| → g z = z) ∧ g 0 = c := by
  obtain ⟨G, hG, hG0⟩ := exists_homeomorph_apply_zero_of_norm_lt_one (E := ℝ × ℝ)
    (c := diamondHomeomorph c) (by rw [norm_diamondHomeomorph]; exact hc)
  refine ⟨(diamondHomeomorph.trans G).trans diamondHomeomorph.symm, fun z hz => ?_, ?_⟩
  · simp only [Homeomorph.trans_apply]
    rw [hG _ (by rw [norm_diamondHomeomorph]; exact hz), Homeomorph.symm_apply_apply]
  · have h0 : diamondHomeomorph 0 = 0 := by
      rw [diamondHomeomorph_apply]
      simp
    simp only [Homeomorph.trans_apply]
    rw [h0, hG0, Homeomorph.symm_apply_apply]

end MarkedSurface
