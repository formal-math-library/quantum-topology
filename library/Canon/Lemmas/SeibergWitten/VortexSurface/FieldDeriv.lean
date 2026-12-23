/-
Covariant derivatives of unit fields, and the linearised Seiberg-Witten equations.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CrossTerm

/-!
# Covariant derivatives of a field

The linearised Seiberg-Witten equations on the product are complex linear for the unit field `v` up
to terms of order zero. The one that comes from the geometry is given by the covariant derivatives
of `v`, and by its derivative in the time.

## Main definition

* `SeibergWitten.VortexSurface.fieldDeriv`: the covariant derivatives of a field along the frame.

## Main result

* `SeibergWitten.VortexSurface.norm_geometryTerm_le`
-/

open Manifold SeibergWitten.LargeField
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)

/-- The covariant derivative of the field with the components `v`, along the vector `i` of the
frame. -/
def fieldDeriv (v : Y → Fin 3 → ℝ) (y : Y) (i : Fin 3) : Fin 3 → ℝ :=
  frameDeriv e i v y + fun k => ∑ j, frameLeviCivitaCoeff he i j k y * v y j

variable {he}

/-- The covariant derivatives of a smooth field are continuous. -/
theorem continuous_fieldDeriv {v : Y → Fin 3 → ℝ} (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)
    (i : Fin 3) : Continuous fun y => fieldDeriv he v y i := by
  have h1 (i j k : Fin 3) : Continuous (frameLeviCivitaCoeff he i j k) := by
    have h2 (i j k : Fin 3) := (contMDiff_structureFunction he i j k).continuous
    exact (((h2 i j k).sub (h2 j k i)).add (h2 k i j)).div_const 2
  exact (contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn i)) hv).continuous.add
    (continuous_pi fun k => continuous_finsetSum _ fun j _ =>
      (h1 i j k).mul ((continuous_apply j).comp hv.continuous))

/-- The terms of order zero on one-forms, for right multiples by a constant vector. -/
private theorem formTerm_mul_sub (a : Fin 3 → ℝ) (y : Y) (p : ℍ[ℝ]) :
    formTerm he y (p * imQ a) - formTerm he y p * imQ a =
      ∑ i, imQ (Pi.single i 1) * p * imQ fun k => ∑ j, frameLeviCivitaCoeff he i j k y * a j := by
  have h (i j k : Fin 3) := structureFunction_swap he i j k y
  have h0 (i k : Fin 3) : structureFunction he i i k y = 0 := by linarith [h i i k]
  ext <;>
  simp [formTerm, frameLeviCivitaCoeff, imQ_re, imQ_imI, imQ_imJ, imQ_imK, Fin.sum_univ_three,
    frameDivergence, h0, h 1 0, h 2 0, h 2 1] <;> ring

/-- The linearised equations for right multiples by a moving field, in terms of its derivatives. -/
theorem formDefect_apply {v : ℝ → Y → Fin 3 → ℝ}
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (s t : ℝ) (y : Y) (p : ℍ[ℝ]) : formDefect he s (fun t y => imQ (v t y)) t y p =
      ∑ i, imQ (Pi.single i 1) * p * imQ (fieldDeriv he (v t) y i) +
        s • (p * imQ (deriv (fun t => v t y) t)) := by
  have h1 (h : ℍ[ℝ]) : pathDeriv e (fun t y => imQ (v t y)) t y h = imQ (pathDeriv e v t y h) := by
    refine (pathDeriv_comp (f := v) (hv.mdifferentiableAt (by simp)) imQCLM.differentiableAt
      h).trans ?_
    rw [imQCLM.fderiv]
    rfl
  have h2 (k : Fin 3) : (unit k.succ).re = 0 ∧ (unit k.succ).im = imQ (Pi.single k 1) := by
    fin_cases k <;> exact ⟨rfl, rfl⟩
  have h3 : (unit 0).im = 0 ∧ (unit 0).re = 1 := ⟨rfl, rfl⟩
  have h4 (a b : Fin 3 → ℝ) : imQ (a + b) = imQ a + imQ b := imQCLM.map_add a b
  simp only [formDefect, rightMul, add_apply, sub_apply, sum_apply, ContinuousLinearMap.mul_apply',
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, formTerm_mul_sub, h1,
    Fin.sum_univ_succ (n := 3), h2, h3, pathDeriv_unit_zero, pathDeriv_unit_succ, fieldDeriv, h4,
    mul_add, Finset.sum_add_distrib]
  simp only [Quaternion.coe_zero, add_zero, zero_add, mul_zero, mul_one, mul_assoc,
    Quaternion.coe_mul_eq_smul]
  abel

/-- **The term of the geometry** is bounded by the derivatives of the unit field. -/
theorem norm_geometryTerm_le {v : ℝ → Y → Fin 3 → ℝ}
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (s : ℝ) {t : ℝ} {y : Y} (hv1 : v t y ⬝ᵥ v t y = 1) : ‖geometryTerm he s v t y‖ ≤
      1 / 2 * (∑ i, ‖imQ (fieldDeriv he (v t) y i)‖ + |s| * ‖imQ (deriv (fun t => v t y) t)‖) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun V => ?_
  change ‖WithLp.toLp 2 ((1 / 2 : ℝ) • (formDefect he s (fun t y => imQ (v t y)) t y V.fst *
    imQ (v t y)), (0 : ℍ[ℝ]))‖ ≤ _
  rw [WithLp.norm_toLp_fst, norm_smul, norm_mul, norm_imQ hv1, mul_one, formDefect_apply hv,
    Real.norm_of_nonneg one_half_pos.le, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ one_half_pos.le
  have h1 (i : Fin 3) (q : ℍ[ℝ]) :
      ‖imQ (Pi.single i 1) * V.fst * q‖ = ‖q‖ * ‖V.fst‖ := by
    rw [norm_mul, norm_mul, norm_imQ (by simp), one_mul, mul_comm]
  have h2 := WithLp.norm_fst_le _ V
  calc _ ≤ ∑ i, ‖imQ (fieldDeriv he (v t) y i)‖ * ‖V.fst‖ +
        |s| * (‖V.fst‖ * ‖imQ (deriv (fun t => v t y) t)‖) := by
        refine norm_add_le_of_le (norm_sum_le_of_le _ fun i _ => (h1 i _).le) ?_
        rw [norm_smul, norm_mul, Real.norm_eq_abs]
    _ = (∑ i, ‖imQ (fieldDeriv he (v t) y i)‖ + |s| * ‖imQ (deriv (fun t => v t y) t)‖) *
        ‖V.fst‖ := by
        rw [add_mul, Finset.sum_mul]
        ring
    _ ≤ _ := by gcongr

end SeibergWitten.VortexSurface
