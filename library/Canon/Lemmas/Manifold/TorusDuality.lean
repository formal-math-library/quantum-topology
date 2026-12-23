/-
Pairing closed one-forms with integral periods against coordinate forms on the flat torus.
-/
import Canon.Lemmas.Manifold.TorusPeriod
import Canon.Lemmas.Gauge.ChernSimons.Euclidean

/-!
# Pairings of closed forms on the flat torus

The angular form of a circle-valued function `F` on the flat torus is read on `ℝᵈ`, and its
wedge products with the coordinate forms are integrated: the result is, up to sign, the winding
number of `F` along a coordinate circle.

## Main results

* `Manifold.wedgeOneAt_mul_apply_two`, `Manifold.wedgeOneAt_mul_apply_three`: the wedge product
  of a one-form with a one-form on two vectors, and with a two-form on three vectors.
* `Manifold.FlatTorus.continuous_pullback_angularForm`: the angular form of a continuously
  differentiable function on the torus is continuous.
* `Manifold.FlatTorus.angularForm_torusPhase_apply_single`: the angular form of the character of
  frequency `n` is the form `∑ nᵢ dqᵢ`.
* `Manifold.FlatTorus.integral_wedgeOne_angularForm_torusPhase_two`: on the two-torus the
  integral of `F^* dθ / 2π ∧ dq₀` is minus the winding number of `F` along the second coordinate
  circle.
* `Manifold.FlatTorus.integral_wedgeOne_angularForm_torusPhase_three`: on the three-torus the
  integral of `F^* dθ / 2π ∧ (dq₀ ∧ dq₁)` is the winding number of `F` along the third coordinate
  circle.
-/

open scoped Manifold ContDiff Real
open Set MeasureTheory AlgebraicTopology CategoryTheory

noncomputable section

namespace Manifold

/-- The wedge product of a real one-form `a` and a real two-form `b` on three vectors: the sum
over the cyclic permutations of `a (v i) * b (v (i + 1), v (i + 2))`. -/
theorem wedgeOneAt_mul_apply_three {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E [⋀^Fin 1]→L[ℝ] ℝ) (b : E [⋀^Fin 2]→L[ℝ] ℝ) (v : Fin 3 → E) :
    wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ) a b v =
      ∑ i : Fin 3, a ![v i] * b ![v (i + 1), v (i + 2)] := by
  have h0 : Fin.removeNth (0 : Fin 3) v = ![v 1, v 2] := by
    funext j
    fin_cases j <;> rfl
  have h1 : Fin.removeNth (1 : Fin 3) v = ![v 0, v 2] := by
    funext j
    fin_cases j <;> rfl
  have h2 : Fin.removeNth (2 : Fin 3) v = ![v 0, v 1] := by
    funext j
    fin_cases j <;> rfl
  have hs : b ![v 0, v 2] = -b ![v 2, v 0] := by
    have h := b.toAlternatingMap.map_swap ![v 2, v 0] (i := 0) (j := 1) (by decide)
    have h' : (![v 2, v 0] ∘ Equiv.swap (0 : Fin 2) 1) = ![v 0, v 2] := by
      funext j
      fin_cases j <;> simp
    rw [h'] at h
    exact h
  rw [wedgeOneAt_apply, Fin.sum_univ_three, Fin.sum_univ_three, h0, h1, h2, hs]
  have e1 : (1 : Fin 3) + 1 = 2 := rfl
  have e2 : (1 : Fin 3) + 2 = 0 := rfl
  have e3 : (2 : Fin 3) + 1 = 0 := rfl
  have e4 : (2 : Fin 3) + 2 = 1 := rfl
  have e5 : (0 : Fin 3) + 1 = 1 := rfl
  have e6 : (0 : Fin 3) + 2 = 2 := rfl
  rw [e1, e2, e3, e4, e5, e6]
  simp

/-- The wedge product of two real one-forms `a` and `b` on two vectors:
`a (v 0) * b (v 1) - a (v 1) * b (v 0)`. -/
theorem wedgeOneAt_mul_apply_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E [⋀^Fin 1]→L[ℝ] ℝ) (v : Fin 2 → E) :
    wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ) a b v =
      a ![v 0] * b ![v 1] - a ![v 1] * b ![v 0] := by
  have h0 : Fin.removeNth (0 : Fin 2) v = ![v 1] := by
    funext j
    fin_cases j
    rfl
  have h1 : Fin.removeNth (1 : Fin 2) v = ![v 0] := by
    funext j
    fin_cases j
    rfl
  rw [wedgeOneAt_apply, Fin.sum_univ_two, h0, h1]
  simp [sub_eq_add_neg]

namespace FlatTorus

variable {d : ℕ}

/-- The angular form of a function on the torus, read on `ℝᵈ`. -/
theorem pullback_angularForm (F : FlatTorus d → ℂ) :
    pullback (angularForm (𝓡 d) F) = fun z =>
      ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin d)) ℝ (0 : Fin 1)
        ((2 * π)⁻¹ • (Complex.imCLM ∘L
          (ContinuousLinearMap.mul ℝ ℂ (starRingEnd ℂ (F (proj z))) ∘L
            fderiv ℝ (F ∘ proj) z))) := by
  funext z
  rw [← mfderiv_proj_eq_fderiv]
  rfl

/-- The value of the angular form of a function on the torus on a vector. -/
theorem angularForm_proj_apply (F : FlatTorus d → ℂ) (z v : EuclideanSpace ℝ (Fin d)) :
    pullback (angularForm (𝓡 d) F) z ![v] =
      (2 * π)⁻¹ * (starRingEnd ℂ (F (proj z)) * fderiv ℝ (F ∘ proj) z v).im := by
  rw [pullback_angularForm]
  simp

/-- The angular form of a continuously differentiable function on the torus is continuous. -/
theorem continuous_pullback_angularForm {F : FlatTorus d → ℂ} (hF : ContDiff ℝ 1 (F ∘ proj)) :
    Continuous (pullback (angularForm (𝓡 d) F)) := by
  rw [pullback_angularForm]
  have h1 : Continuous fun z : EuclideanSpace ℝ (Fin d) =>
      ContinuousLinearMap.mul ℝ ℂ (starRingEnd ℂ (F (proj z))) :=
    (ContinuousLinearMap.mul ℝ ℂ).continuous.comp (Complex.continuous_conj.comp hF.continuous)
  have h2 : Continuous fun z : EuclideanSpace ℝ (Fin d) => fderiv ℝ (F ∘ proj) z :=
    hF.continuous_fderiv one_ne_zero
  have h3 : Continuous fun z : EuclideanSpace ℝ (Fin d) => Complex.imCLM ∘L
      (ContinuousLinearMap.mul ℝ ℂ (starRingEnd ℂ (F (proj z))) ∘L fderiv ℝ (F ∘ proj) z) :=
    continuous_const.clm_comp (h1.clm_comp h2)
  exact (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d))
    (F := ℝ) (0 : Fin 1)).continuous.comp (h3.const_smul ((2 * π)⁻¹))

/-- The angular form of the character of frequency `n` of the torus is `∑ nᵢ dqᵢ`: on the
`i`-th coordinate vector it takes the value `n i`. -/
theorem angularForm_torusPhase_apply_single (n : Fin d → ℤ) (z : EuclideanSpace ℝ (Fin d))
    (i : Fin d) :
    pullback (angularForm (𝓡 d) (torusPhase n)) z ![EuclideanSpace.single i (1 : ℝ)] = n i := by
  rw [angularForm_proj_apply, ← frameDeriv_torusFrame_proj, frameDeriv_torusPhase]
  have h1 : starRingEnd ℂ (torusPhase n (proj z)) * torusPhase n (proj z) = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_torusPhase]
    simp
  have h2 : starRingEnd ℂ (torusPhase n (proj z)) *
      (2 * π * (n i) * Complex.I * torusPhase n (proj z)) =
      ((2 * π * (n i) : ℝ) : ℂ) * Complex.I := by
    push_cast
    linear_combination (2 * (π : ℂ) * (n i) * Complex.I) * h1
  rw [h2, Complex.im_ofReal_mul, Complex.I_im, mul_one]
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  field_simp

/-- **The two-torus.**  Let `F` be a continuously differentiable function of modulus one on the
flat two-torus, of class `α`.  The integral of the wedge product of the angular form of `F` with
the coordinate form `dq₀`, the angular form of the character `exp (2 π i q₀)`, is minus the
winding number of `F` along the second coordinate circle: `dq₁ ∧ dq₀` is minus the standard
area form. -/
theorem integral_wedgeOne_angularForm_torusPhase_two {F : FlatTorus 2 → ℂ}
    (hF : ContDiff ℝ 1 (F ∘ proj))
    {α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 2))) →+ ℤ}
    (hα : IsWindingHom F α) :
    Manifold.integral (𝓡 2) (FlatTorus.orientation 2)
        (wedgeOne (𝓡 2) (ContinuousLinearMap.mul ℝ ℝ) (angularForm (𝓡 2) F)
          (angularForm (𝓡 2) (torusPhase (Pi.single 0 1 : Fin 2 → ℤ)))) =
      -(α (cycleClass ℤ (singularChainComplexB ℤ (FlatTorus 2)) 1
        (singularChainComplexB.ofSimplex ℤ 1 (coordSimplex 1 0))) : ℝ) := by
  have hG : ContDiff ℝ 1 (torusPhase (Pi.single 0 1 : Fin 2 → ℤ) ∘ proj) :=
    (contDiff_torusPhase _).of_le (by simp)
  have hc : Continuous (pullback (wedgeOne (𝓡 2) (ContinuousLinearMap.mul ℝ ℝ)
      (angularForm (𝓡 2) F) (angularForm (𝓡 2) (torusPhase (Pi.single 0 1 : Fin 2 → ℤ))))) :=
    Gauge.continuous_wedgeOneAt _ (continuous_pullback_angularForm hF)
      (continuous_pullback_angularForm hG)
  have hcoef : ∀ z : EuclideanSpace ℝ (Fin 2),
      pullback (wedgeOne (𝓡 2) (ContinuousLinearMap.mul ℝ ℝ) (angularForm (𝓡 2) F)
        (angularForm (𝓡 2) (torusPhase (Pi.single 0 1 : Fin 2 → ℤ)))) z
          (fun i => EuclideanSpace.single i (1 : ℝ)) =
      (2 * π)⁻¹ * (starRingEnd ℂ (F (proj z)) *
        fderiv ℝ (F ∘ proj) z (EuclideanSpace.single 1 (1 : ℝ))).im * (-1) := by
    intro z
    have h := wedgeOneAt_mul_apply_two (pullback (angularForm (𝓡 2) F) z)
      (pullback (angularForm (𝓡 2) (torusPhase (Pi.single 0 1 : Fin 2 → ℤ))) z)
      (fun i => EuclideanSpace.single i (1 : ℝ))
    refine h.trans ?_
    rw [angularForm_torusPhase_apply_single, angularForm_torusPhase_apply_single]
    simp only [angularForm_proj_apply]
    simp
  rw [integral_flatTorus_of_continuous 2 hc]
  simp only [hcoef]
  have h := integral_logDeriv_coord_mul hF hα 1 (g := fun _ => (-1 : ℝ)) continuous_const
    (fun _ _ => rfl)
  refine h.trans ?_
  simp

/-- **The three-torus.**  Let `F` be a continuously differentiable function of modulus one on
the flat three-torus, of class `α`.  The integral of the wedge product of the angular form of
`F` with the two-form `dq₀ ∧ dq₁`, the wedge product of the angular forms of the first two
coordinate characters, is the winding number of `F` along the third coordinate circle. -/
theorem integral_wedgeOne_angularForm_torusPhase_three {F : FlatTorus 3 → ℂ}
    (hF : ContDiff ℝ 1 (F ∘ proj))
    {α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 3))) →+ ℤ}
    (hα : IsWindingHom F α) :
    Manifold.integral (𝓡 3) (FlatTorus.orientation 3)
        (wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) (angularForm (𝓡 3) F)
          (wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ)
            (angularForm (𝓡 3) (torusPhase (Pi.single 0 1 : Fin 3 → ℤ)))
            (angularForm (𝓡 3) (torusPhase (Pi.single 1 1 : Fin 3 → ℤ))))) =
      (α (cycleClass ℤ (singularChainComplexB ℤ (FlatTorus 3)) 1
        (singularChainComplexB.ofSimplex ℤ 1 (coordSimplex 2 0))) : ℝ) := by
  have hG : ∀ n : Fin 3 → ℤ, ContDiff ℝ 1 (torusPhase n ∘ proj) := fun n =>
    (contDiff_torusPhase n).of_le (by simp)
  have hc : Continuous (pullback (wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ)
      (angularForm (𝓡 3) F) (wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ)
        (angularForm (𝓡 3) (torusPhase (Pi.single 0 1 : Fin 3 → ℤ)))
        (angularForm (𝓡 3) (torusPhase (Pi.single 1 1 : Fin 3 → ℤ)))))) :=
    Gauge.continuous_wedgeOneAt _ (continuous_pullback_angularForm hF)
      (Gauge.continuous_wedgeOneAt _ (continuous_pullback_angularForm (hG _))
        (continuous_pullback_angularForm (hG _)))
  have hb : ∀ (z : EuclideanSpace ℝ (Fin 3)) (i : Fin 3),
      pullback (wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ)
        (angularForm (𝓡 3) (torusPhase (Pi.single 0 1 : Fin 3 → ℤ)))
        (angularForm (𝓡 3) (torusPhase (Pi.single 1 1 : Fin 3 → ℤ)))) z
          ![EuclideanSpace.single (i + 1) (1 : ℝ), EuclideanSpace.single (i + 2) (1 : ℝ)] =
        if i = 2 then 1 else 0 := by
    intro z i
    have h := wedgeOneAt_mul_apply_two
      (pullback (angularForm (𝓡 3) (torusPhase (Pi.single 0 1 : Fin 3 → ℤ))) z)
      (pullback (angularForm (𝓡 3) (torusPhase (Pi.single 1 1 : Fin 3 → ℤ))) z)
      ![EuclideanSpace.single (i + 1) (1 : ℝ), EuclideanSpace.single (i + 2) (1 : ℝ)]
    refine h.trans ?_
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, angularForm_torusPhase_apply_single]
    fin_cases i <;> simp
  have hcoef : ∀ z : EuclideanSpace ℝ (Fin 3),
      pullback (wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) (angularForm (𝓡 3) F)
        (wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ)
          (angularForm (𝓡 3) (torusPhase (Pi.single 0 1 : Fin 3 → ℤ)))
          (angularForm (𝓡 3) (torusPhase (Pi.single 1 1 : Fin 3 → ℤ))))) z
          (fun i => EuclideanSpace.single i (1 : ℝ)) =
      (2 * π)⁻¹ * (starRingEnd ℂ (F (proj z)) *
        fderiv ℝ (F ∘ proj) z (EuclideanSpace.single 2 (1 : ℝ))).im * 1 := by
    intro z
    have h := wedgeOneAt_mul_apply_three (pullback (angularForm (𝓡 3) F) z)
      (pullback (wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ)
        (angularForm (𝓡 3) (torusPhase (Pi.single 0 1 : Fin 3 → ℤ)))
        (angularForm (𝓡 3) (torusPhase (Pi.single 1 1 : Fin 3 → ℤ)))) z)
      (fun i => EuclideanSpace.single i (1 : ℝ))
    refine h.trans ?_
    simp only [hb, angularForm_proj_apply]
    simp
  rw [integral_flatTorus_of_continuous 3 hc]
  simp only [hcoef]
  have h := integral_logDeriv_coord_mul hF hα 2 (g := fun _ => (1 : ℝ)) continuous_const
    (fun _ _ => rfl)
  refine h.trans ?_
  simp

end FlatTorus

end Manifold
