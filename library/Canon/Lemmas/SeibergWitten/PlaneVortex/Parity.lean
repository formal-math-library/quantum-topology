/-
The linearised vortex equation for pairs of functions with a parity.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.LowerBound

/-!
# Odd and even solutions of the linearised vortex equation

If the connection and the section are odd the linearised equation takes odd pairs of functions to
even ones and even ones to odd ones. If moreover its formal adjoint is bounded below on the pairs of
test functions with one parity, every right hand side with this parity has a solution with the other
one.

## Main definition

* `SeibergWitten.PlaneVortex.parityPart`: the odd or even part of a pair of functions.

## Main result

* `SeibergWitten.PlaneVortex.exists_linearised_eq_of_parity`: solutions with a parity.
-/

open Complex MeasureTheory StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.PlaneVortex

variable {κ s C : ℝ} {q α : ℂ → ℂ} {x f : ℂ → EuclideanSpace ℂ (Fin 2)}

/-- The Wirtinger derivatives of a reflected function. -/
theorem wirtinger_comp_neg (f : ℂ → ℂ) (z : ℂ) :
    wirtinger (fun w => f (-w)) z = -wirtinger f (-z) ∧
      wirtingerBar (fun w => f (-w)) z = -wirtingerBar f (-z) := by
  have h : fderiv ℝ (fun w => f (-w)) z = -fderiv ℝ f (-z) := by
    simpa using fderiv_comp_smul (𝕜 := ℝ) (f := f) (x := z) (-1)
  constructor
  · simp only [wirtinger, h, neg_apply]
    ring
  · simp only [wirtingerBar, h, neg_apply]
    ring

/-- For odd functions `q` and `α` the linearised equation changes the parity. -/
theorem linearised_comp_neg (hq : ∀ z, q (-z) = -q z) (hα : ∀ z, α (-z) = -α z)
    (x : ℂ → EuclideanSpace ℂ (Fin 2)) (z : ℂ) :
    linearised κ q α (fun w => x (-w)) z = -linearised κ q α x (-z) := by
  ext i
  fin_cases i
  · simp [linearised, (wirtinger_comp_neg (fun w => x w 0) z).1, hα]
    ring
  · simp [linearised, dbar, (wirtinger_comp_neg (fun w => x w 1) z).2, hα, hq]
    ring

/-- For odd functions `q` and `α` the formal adjoint changes the parity. -/
theorem adjointLinearised_comp_neg (hq : ∀ z, q (-z) = -q z) (hα : ∀ z, α (-z) = -α z)
    (y : ℂ → EuclideanSpace ℂ (Fin 2)) (z : ℂ) :
    adjointLinearised κ q α (fun w => y (-w)) z = -adjointLinearised κ q α y (-z) := by
  ext i
  fin_cases i
  · simp [adjointLinearised, (wirtinger_comp_neg (fun w => y w 0) z).2, hα]
    ring
  · simp [adjointLinearised, del, (wirtinger_comp_neg (fun w => y w 1) z).1, hα, hq]
    ring

/-- The even part of a pair of functions for `s = 1`, and its odd part for `s = -1`. -/
def parityPart (s : ℝ) (x : ℂ → EuclideanSpace ℂ (Fin 2)) (z : ℂ) : EuclideanSpace ℂ (Fin 2) :=
  (2 : ℝ)⁻¹ • (x z + s • x (-z))

/-- The part with a parity has this parity. -/
theorem parityPart_neg (hs : s * s = 1) (x : ℂ → EuclideanSpace ℂ (Fin 2)) (z : ℂ) :
    parityPart s x (-z) = s • parityPart s x z := by
  rw [parityPart, parityPart, neg_neg, smul_comm s, smul_add s, smul_smul, hs, one_smul, add_comm]

/-- Functions with a parity are their part with this parity. -/
theorem parityPart_eq (hs : s * s = 1) (hx : ∀ z, x (-z) = s • x z) (z : ℂ) :
    parityPart s x z = x z := by
  rw [parityPart, hx, smul_smul, hs, one_smul, ← two_smul ℝ, inv_smul_smul₀ two_ne_zero]

theorem contDiff_parityPart (hx : ContDiff ℝ ∞ x) : ContDiff ℝ ∞ (parityPart s x) :=
  (hx.add ((hx.comp contDiff_neg).const_smul s)).const_smul (2 : ℝ)⁻¹

theorem hasCompactSupport_parityPart (hx : HasCompactSupport x) :
    HasCompactSupport (parityPart s x) :=
  (hx.add ((hx.comp_homeomorph (.neg ℂ)).smul_left (f := fun _ => s))).smul_left
    (f := fun _ => (2 : ℝ)⁻¹)

theorem memLp_parityPart (hx : MemLp x 2) : MemLp (parityPart s x) 2 :=
  (hx.add ((hx.comp_measurePreserving (Measure.measurePreserving_neg volume)).const_smul
    s)).const_smul (2 : ℝ)⁻¹

/-- The part with a parity is not larger in square mean. -/
theorem integral_norm_parityPart_le (hs : s * s = 1) (hx : MemLp x 2) :
    ∫ z, ‖parityPart s x z‖ ^ 2 ≤ ∫ z, ‖x z‖ ^ 2 := by
  have h1 : Integrable fun z => ‖x z‖ ^ 2 := (memLp_two_iff_integrable_sq_norm hx.1).1 hx
  have h2 : Integrable fun z => ‖x (-z)‖ ^ 2 := h1.comp_neg
  have h3 : ∫ z, (‖x z‖ ^ 2 + ‖x (-z)‖ ^ 2) / 2 = ∫ z, ‖x z‖ ^ 2 := by
    rw [integral_div, integral_add h1 h2, integral_neg_eq_self fun z => ‖x z‖ ^ 2]
    ring
  rw [← h3]
  refine integral_mono_of_nonneg (ae_of_all _ fun z => by positivity) ((h1.add h2).div_const 2)
    (ae_of_all _ fun z => ?_)
  have h4 : ‖s‖ = 1 := by
    rw [Real.norm_eq_abs, ← abs_one, ← sq_eq_sq_iff_abs_eq_abs, one_pow, sq, hs]
  have h5 := norm_add_le (x z) (s • x (-z))
  rw [norm_smul, h4, one_mul] at h5
  dsimp only
  rw [parityPart, norm_smul, Real.norm_of_nonneg (by norm_num)]
  nlinarith [norm_nonneg (x z + s • x (-z)), sq_nonneg (‖x z‖ - ‖x (-z)‖)]

/-- The scalar product with a function with a parity. -/
theorem integral_inner_parityPart (hf : MemLp f 2) (hfs : ∀ z, f (-z) = s • f z)
    (hx : MemLp x 2) : ∫ z, inner ℂ (f z) (parityPart s x z) = ∫ z, inner ℂ (f z) (x z) := by
  have h1 := integrable_inner hf hx
  have h2 : ∀ z, inner ℂ (f z) (parityPart s x z) =
      (inner ℂ (f z) (x z) + inner ℂ (f (-z)) (x (-z))) / 2 := fun z => by
    rw [parityPart, hfs, inner_smul_right_eq_smul, inner_add_right, inner_smul_right_eq_smul,
      inner_smul_left_eq_smul, real_smul]
    push_cast
    ring
  simp only [h2]
  rw [integral_div, integral_add h1 h1.comp_neg, integral_neg_eq_self fun z => inner ℂ (f z) (x z)]
  ring

/-- Linear operators that change the parity. -/
private theorem map_parityPart {P : (ℂ → EuclideanSpace ℂ (Fin 2)) → ℂ → EuclideanSpace ℂ (Fin 2)}
    (hP : ∀ {x y : ℂ → EuclideanSpace ℂ (Fin 2)}, ContDiff ℝ ∞ x → ContDiff ℝ ∞ y →
      ∀ (c : ℂ) (z : ℂ), P (x + c • y) z = P x z + c • P y z)
    (hn : ∀ x z, P (fun w => x (-w)) z = -P x (-z)) (hx : ContDiff ℝ ∞ x) (z : ℂ) :
    P (parityPart s x) z = parityPart (-s) (P x) z := by
  have h1 : ContDiff ℝ ∞ fun w => x (-w) := hx.comp contDiff_neg
  have h2 : parityPart s x = x + (-2⁻¹ : ℂ) • (x + (-s : ℂ) • fun w => x (-w)) := by
    funext w
    simp only [parityPart, Pi.add_apply, Pi.smul_apply, ← Complex.coe_smul]
    push_cast
    module
  have h3 : ContDiff ℝ ∞ (x + (-s : ℂ) • fun w => x (-w)) := hx.add (h1.const_smul (-s : ℂ))
  rw [h2, hP hx h3, hP hx h1, hn]
  simp only [parityPart, ← Complex.coe_smul]
  push_cast
  module

/-- **The linearised equation has solutions with a parity** if its formal adjoint is bounded below
on the test functions with the parity of the right hand side. -/
theorem exists_linearised_eq_of_parity (hq : ContDiff ℝ ∞ q) (hα : ContDiff ℝ ∞ α)
    (hqo : ∀ z, q (-z) = -q z) (hαo : ∀ z, α (-z) = -α z) (hs : s * s = 1) (hC : 0 ≤ C)
    (hle : ∀ y : ℂ → EuclideanSpace ℂ (Fin 2), ContDiff ℝ ∞ y → HasCompactSupport y →
      (∀ z, y (-z) = s • y z) → ∫ z, ‖y z‖ ^ 2 ≤ C * ∫ z, ‖adjointLinearised κ q α y z‖ ^ 2)
    (hf : ContDiff ℝ ∞ f) (hf2 : MemLp f 2) (hfs : ∀ z, f (-z) = s • f z) :
    ∃ x : ℂ → EuclideanSpace ℂ (Fin 2), ContDiff ℝ ∞ x ∧ MemLp x 2 ∧ (∀ z, x (-z) = -s • x z) ∧
      ∀ z, linearised κ q α x z = f z := by
  have hs' : -s * -s = 1 := by rw [neg_mul_neg, hs]
  let J : TestPair →ₗ[ℂ] TestPair :=
    { toFun y := ⟨parityPart s y, contDiff_parityPart y.contDiff,
        hasCompactSupport_parityPart y.hasCompactSupport, Set.subset_univ _⟩
      map_add' y y' := by
        ext1 z
        simp [parityPart]
        module
      map_smul' c y := by
        ext1 z
        simp [parityPart, ← Complex.coe_smul]
        module }
  have h1 : ∀ y, ‖(testMap ∘ₗ J) y‖ ≤ √C * ‖adjointMap κ hq hα y‖ := fun y => by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    rw [mul_pow, Real.sq_sqrt hC]
    refine (norm_toLp_sq (memLp_test (J y))).trans_le ((hle _ (J y).contDiff
      (J y).hasCompactSupport (parityPart_neg hs y)).trans (mul_le_mul_of_nonneg_left ?_ hC))
    refine Eq.trans_le ?_ ((integral_norm_parityPart_le hs' (memLp_adjointLinearised hq hα y)).trans
      (norm_toLp_sq (memLp_adjointLinearised hq hα y)).ge)
    exact integral_congr_ae (ae_of_all _ fun z => congrArg (‖·‖ ^ 2) (map_parityPart
      adjointLinearised_add_smul (adjointLinearised_comp_neg hqo hαo) y.contDiff z))
  obtain ⟨w, hw⟩ := LinearMap.exists_inner_eq_of_norm_le h1 (hf2.toLp f)
  obtain ⟨x, hx, hwx, hxf⟩ := exists_contDiff_of_weak (κ := κ) hq hα (Lp.memLp w) hf
    fun y hy hys => by
      have h1 := inner_toLp (Lp.memLp w) (memLp_adjointLinearised (κ := κ) hq hα
        ⟨y, hy, hys, Set.subset_univ _⟩)
      rw [Lp.toLp_coeFn] at h1
      exact h1.symm.trans ((hw _).trans ((inner_toLp hf2 (memLp_test _)).trans
        (integral_inner_parityPart hf2 hfs (hy.continuous.memLp_of_hasCompactSupport hys))))
  refine ⟨parityPart (-s) x, contDiff_parityPart hx,
    memLp_parityPart ((memLp_congr_ae hwx).1 (Lp.memLp w)), parityPart_neg hs' x, fun z => ?_⟩
  rw [map_parityPart linearised_add_smul (linearised_comp_neg hqo hαo) hx, neg_neg, funext hxf,
    parityPart_eq hs hfs]

end SeibergWitten.PlaneVortex
