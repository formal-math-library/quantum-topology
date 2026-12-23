/-
A primitive of the difference of the areas of two points of the sphere.
-/
import Canon.Lemmas.Geometry.Conifold.Transition

/-!
# Pairs of points of the sphere

On the pairs `(e, n)` of unit vectors of `ℝ³` that are not opposite, the area swept by `n` minus the
area swept by `e` is an exact two-form.

## Main results

* `Supplements.pairForm`: a primitive.
* `Supplements.extDeriv_pairForm`: its exterior derivative.
-/

open ConifoldTransition Matrix
open scoped ContDiff

noncomputable section

namespace Supplements

/-- The covector `(e × n) · (de + dn) / (1 + e · n)` at the pair `(e, n)`. -/
def pairCovector (y : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ℝ :=
  (1 + y.1 ⬝ᵥ y.2)⁻¹ • ∑ i, (y.1 ⨯₃ y.2) i •
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp
      (ContinuousLinearMap.fst ℝ _ _ + ContinuousLinearMap.snd ℝ _ _))

/-- The one-form `(e × n) · (de + dn) / (1 + e · n)` on pairs of vectors. -/
def pairForm (y : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ 0 (pairCovector y)

/-- The values of the one-form. -/
theorem pairForm_apply (y w : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    pairForm y ![w] = (1 + y.1 ⬝ᵥ y.2)⁻¹ * ((y.1 ⨯₃ y.2) ⬝ᵥ (w.1 + w.2)) := by
  simp [pairForm, pairCovector, dotProduct, mul_add]

/-- The covector depends smoothly on the pairs that are not opposite. -/
theorem contDiffAt_pairCovector {y : (Fin 3 → ℝ) × (Fin 3 → ℝ)} (hy : 1 + y.1 ⬝ᵥ y.2 ≠ 0) :
    ContDiffAt ℝ ∞ pairCovector y := by
  have h1 : ContDiff ℝ ∞ fun y : (Fin 3 → ℝ) × (Fin 3 → ℝ) => 1 + y.1 ⬝ᵥ y.2 := by
    simp only [dotProduct, Fin.sum_univ_three]
    fun_prop
  have h2 (i : Fin 3) : ContDiff ℝ ∞ fun y : (Fin 3 → ℝ) × (Fin 3 → ℝ) => (y.1 ⨯₃ y.2) i := by
    simp only [cross_apply]
    fin_cases i <;> simp <;> fun_prop
  exact (h1.contDiffAt.inv hy).smul (ContDiffAt.sum fun i _ =>
    (h2 i).contDiffAt.smul contDiffAt_const)

/-- The one-form is smooth at the pairs that are not opposite. -/
theorem contDiffAt_pairForm {y : (Fin 3 → ℝ) × (Fin 3 → ℝ)} (hy : 1 + y.1 ⬝ᵥ y.2 ≠ 0) :
    ContDiffAt ℝ ∞ pairForm y :=
  ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ)
    (E := (Fin 3 → ℝ) × (Fin 3 → ℝ)) (F := ℝ)
      (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap).contDiff.contDiffAt.comp y
        (contDiffAt_pairCovector hy)

/-- **The area between two points of the sphere**: on tangent vectors of the pairs of unit vectors
the derivative of the one-form is the area form of the second vector minus that of the first. -/
theorem extDeriv_pairForm {y u v : (Fin 3 → ℝ) × (Fin 3 → ℝ)} (hy : 1 + y.1 ⬝ᵥ y.2 ≠ 0)
    (h1 : y.1 ⬝ᵥ y.1 = 1) (h2 : y.2 ⬝ᵥ y.2 = 1) (hu1 : y.1 ⬝ᵥ u.1 = 0) (hu2 : y.2 ⬝ᵥ u.2 = 0)
    (hv1 : y.1 ⬝ᵥ v.1 = 0) (hv2 : y.2 ⬝ᵥ v.2 = 0) :
    extDeriv pairForm y ![u, v] = y.2 ⬝ᵥ (u.2 ⨯₃ v.2) - y.1 ⬝ᵥ (u.1 ⨯₃ v.1) := by
  have h3 (w z : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : fderiv ℝ (fun y => pairForm y ![w]) y z =
      (1 + y.1 ⬝ᵥ y.2)⁻¹ * ((z.1 ⨯₃ y.2 + y.1 ⨯₃ z.2) ⬝ᵥ (w.1 + w.2)) -
        (1 + y.1 ⬝ᵥ y.2)⁻¹ ^ 2 * (z.1 ⬝ᵥ y.2 + y.1 ⬝ᵥ z.2) *
          ((y.1 ⨯₃ y.2) ⬝ᵥ (w.1 + w.2)) := by
    have he (i : Fin 3) := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp
      (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → ℝ))).hasFDerivAt (x := y)
    have hn (i : Fin 3) := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp
      (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → ℝ))).hasFDerivAt (x := y)
    have ha := ((((he 0).mul (hn 0)).add ((he 1).mul (hn 1))).add ((he 2).mul (hn 2))).const_add 1
    have hb := (((((he 1).mul (hn 2)).sub ((he 2).mul (hn 1))).mul_const (w.1 0 + w.2 0)).add
      ((((he 2).mul (hn 0)).sub ((he 0).mul (hn 2))).mul_const (w.1 1 + w.2 1))).add
        ((((he 0).mul (hn 1)).sub ((he 1).mul (hn 0))).mul_const (w.1 2 + w.2 2))
    have hi := (hasDerivAt_inv (x := 1 + y.1 ⬝ᵥ y.2) hy).comp_hasFDerivAt_of_eq y ha (by
      simp [dotProduct, Fin.sum_univ_three])
    refine (DFunLike.congr_fun ((hi.mul hb).congr_of_eventuallyEq (.of_forall fun y => ?_)).fderiv
      z).trans ?_
    · simp [pairForm_apply, dotProduct, Fin.sum_univ_three, cross_apply]
    · simp [dotProduct, Fin.sum_univ_three, cross_apply]
      ring
  rw [extDeriv_one_apply ((contDiffAt_pairForm hy).differentiableAt (by simp)), h3, h3]
  obtain ⟨e, n⟩ := y
  obtain ⟨ε, ν⟩ := u
  obtain ⟨ε', ν'⟩ := v
  let d : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ := fun a b c =>
    (a 1 * b 2 - a 2 * b 1) * c 0 + (a 2 * b 0 - a 0 * b 2) * c 1 + (a 0 * b 1 - a 1 * b 0) * c 2
  have key : (1 + e ⬝ᵥ n) * ((ε ⨯₃ n + e ⨯₃ ν) ⬝ᵥ (ε' + ν')) -
      (ε ⬝ᵥ n + e ⬝ᵥ ν) * ((e ⨯₃ n) ⬝ᵥ (ε' + ν')) -
        ((1 + e ⬝ᵥ n) * ((ε' ⨯₃ n + e ⨯₃ ν') ⬝ᵥ (ε + ν)) -
          (ε' ⬝ᵥ n + e ⬝ᵥ ν') * ((e ⨯₃ n) ⬝ᵥ (ε + ν))) =
      (1 + e ⬝ᵥ n) ^ 2 * (n ⬝ᵥ (ν ⨯₃ ν') - e ⬝ᵥ (ε ⨯₃ ε')) := by
    simp only [dotProduct, Fin.sum_univ_three, cross_apply, Pi.add_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h1 h2 hu1 hu2 hv1 hv2 ⊢
    linear_combination
      (d n ν ν' - d ε n ν' + d ε' n ν + (2 + (e 0 * n 0 + e 1 * n 1 + e 2 * n 2)) * d n ε ε') * h1 +
      (-(2 + (e 0 * n 0 + e 1 * n 1 + e 2 * n 2)) * d e ν ν' - d e ε ε' + d ε e ν' - d ε' e ν) *
        h2 +
      (-(2 + (e 0 * n 0 + e 1 * n 1 + e 2 * n 2)) * d n e ν' + d e n ε') * hu2 +
      (-(2 + (e 0 * n 0 + e 1 * n 1 + e 2 * n 2)) * d n ν e - d e n ε) * hv2 +
      ((2 + (e 0 * n 0 + e 1 * n 1 + e 2 * n 2)) * d e n ε' + d e n ν') * hu1 +
      ((2 + (e 0 * n 0 + e 1 * n 1 + e 2 * n 2)) * d e ε n - d e n ν) * hv1
  field_simp at hy ⊢
  linear_combination key

end Supplements
