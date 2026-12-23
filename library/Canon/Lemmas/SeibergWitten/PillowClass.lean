/-
The class of the form of `c₁(det S) / 2` of the pillowcase field on the flat three-torus.
-/
import Canon.Lemmas.Manifold.TorusDuality
import Canon.Lemmas.SeibergWitten.ChernFormCurvature
import Canon.Lemmas.SeibergWitten.PillowDegree
import Canon.Lemmas.Manifold.PeriodDual

/-!
# The class of `c₁(det S) / 2` of the pillowcase field

On the flat three-torus the form `n^* (area form) / 4π` of the pillowcase field has the single
component `J / 4π` on the first two coordinate fields, `J` being the Jacobian of the direction
of the field, which does not depend on the third coordinate.  This file pairs the form with the
closed one-forms with integral periods and identifies its Poincaré dual class in first homology:
twice the third coordinate circle, which is not zero.

## Main results

* `SeibergWitten.integral_wedgeOne_angularForm_halfChernForm_pillowField`: the integral of the
  wedge product of the angular form of a circle-valued function `F` with the form of the
  pillowcase field is `(1 / 4π) ∫ J` times the winding number of `F` along the third coordinate
  circle.
* `SeibergWitten.isPeriodDual_halfChernForm_pillowField_iff`: the homology classes dual to the
  form.
* `SeibergWitten.not_isPeriodDual_halfChernForm_pillowField_zero`: the zero class is not dual
  to it.
* `SeibergWitten.isPeriodDual_halfChernForm_pillowField_iff_two_zsmul`: as `∫ J = 8π`, the
  dual classes are the classes which agree with twice the third coordinate circle on `H¹`;
  `SeibergWitten.isPeriodDual_halfChernForm_pillowField`: twice the third coordinate circle is
  one of them.
-/

open scoped Manifold ContDiff Real
open Set MeasureTheory AlgebraicTopology CategoryTheory Manifold Manifold.FlatTorus

noncomputable section

namespace SeibergWitten

open IsHalfChernClass (halfChernForm)

/-- On the flat three-torus, the form of `c₁(det S) / 2` of a vector field whose direction is
continuously differentiable is continuous. -/
theorem continuous_pullback_halfChernForm
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    (u : (x : FlatTorus 3) → TangentSpace (𝓡 3) x)
    (hu : ∀ i, ContDiff ℝ 1 ((fun y => direction he u y i) ∘ proj)) :
    Continuous (pullback (halfChernForm he u)) := by
  have h : pullback (halfChernForm he u) = fun z => (2 : ℝ)⁻¹ • (2 * π)⁻¹ • ∑ i : Fin 3,
      ((fun y => direction he u y i) ∘ proj) z •
        wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ)
          (ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) ℝ (0 : Fin 1)
            (fderiv ℝ ((fun y => direction he u y (i + 1)) ∘ proj) z))
          (ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) ℝ (0 : Fin 1)
            (fderiv ℝ ((fun y => direction he u y (i + 2)) ∘ proj) z)) := by
    funext z
    simp only [← mfderiv_proj_eq_fderiv]
    rfl
  rw [h]
  have hm : ∀ i : Fin 3, Continuous fun z : EuclideanSpace ℝ (Fin 3) =>
      ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) ℝ (0 : Fin 1)
        (fderiv ℝ ((fun y => direction he u y i) ∘ proj) z) := fun i =>
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 3))
      (F := ℝ) (0 : Fin 1)).continuous.comp ((hu i).continuous_fderiv one_ne_zero)
  exact ((continuous_finsetSum _ fun i _ => (hu i).continuous.smul
    (Gauge.continuous_wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ) (hm (i + 1))
      (hm (i + 2)))).const_smul ((2 * π)⁻¹)).const_smul ((2 : ℝ)⁻¹)

/-- The components of the direction of the pillowcase field are smooth. -/
theorem contDiff_direction_pillowField
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    (i : Fin 3) : ContDiff ℝ ∞ ((fun y => direction he pillowField y i) ∘ proj) := by
  have hpos : ∀ p : ℂ × ℂ, 0 < 1 + p.1.re ^ 2 * p.2.re ^ 2 := fun p => by positivity
  have h1 : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.1.re := Complex.reCLM.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have h3 : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.1.im := Complex.imCLM.contDiff.comp contDiff_fst
  have h4 : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  have hs : ContDiff ℝ ∞ pillowScale :=
    ((contDiff_const.add ((h1.pow 2).mul (h2.pow 2))).sqrt fun p => (hpos p).ne').inv
      fun p => Real.sqrt_ne_zero'.2 (hpos p)
  have hv : ContDiff ℝ ∞ fun p : ℂ × ℂ => pillowScale p * pillowVec p i := by
    refine hs.mul ?_
    fin_cases i
    · exact h1
    · exact h2
    · exact h3.mul h4
  have hfun : (fun y => direction he pillowField y i) ∘ proj =
      (fun p : ℂ × ℂ => pillowScale p * pillowVec p i) ∘ (pillowPhase ∘ proj) := by
    funext z
    exact congrFun (direction_pillowField (proj z)) i
  rw [hfun]
  exact hv.comp contDiff_pillowPhase

/-- The Jacobian of the direction of the pillowcase field does not depend on the third
coordinate. -/
theorem pillowJacobian_proj_add_smul (z : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    pillowJacobian (proj (z + t • EuclideanSpace.single 2 (1 : ℝ))) =
      pillowJacobian (proj z) := by
  have h : pillowPhase (proj (z + t • EuclideanSpace.single 2 (1 : ℝ))) =
      pillowPhase (proj z) := by
    unfold pillowPhase
    rw [torusPhase_proj, torusPhase_proj, torusPhase_proj, torusPhase_proj]
    simp [Fin.sum_univ_three]
  unfold pillowJacobian
  rw [h]

/-- **The class of `c₁(det S) / 2` of the pillowcase field.**  On the flat three-torus, let `F`
be a continuously differentiable function of modulus one, of class `α`.  The integral of the
wedge product of the angular form of `F` with the form `n^* (area form) / 4π` of the pillowcase
field is the winding number of `F` along the third coordinate circle, times the integral of the
Jacobian of the direction of the field divided by `4π`. -/
theorem integral_wedgeOne_angularForm_halfChernForm_pillowField
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    {F : FlatTorus 3 → ℂ} (hF : ContDiff ℝ 1 (F ∘ proj))
    {α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 3))) →+ ℤ}
    (hα : IsWindingHom F α) :
    Manifold.integral (𝓡 3) (FlatTorus.orientation 3)
        (wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) (angularForm (𝓡 3) F)
          (halfChernForm he pillowField)) =
      (4 * π)⁻¹ * (∫ q, pillowJacobian q ∂haar 3) *
        α (cycleClass ℤ (singularChainComplexB ℤ (FlatTorus 3)) 1
          (singularChainComplexB.ofSimplex ℤ 1 (coordSimplex 2 0))) := by
  have hc : Continuous (pullback (wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ)
      (angularForm (𝓡 3) F) (halfChernForm he pillowField))) :=
    Gauge.continuous_wedgeOneAt _ (continuous_pullback_angularForm hF)
      (continuous_pullback_halfChernForm he pillowField fun i =>
        (contDiff_direction_pillowField he i).of_le (by simp))
  have hcoef : ∀ z : EuclideanSpace ℝ (Fin 3),
      pullback (wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) (angularForm (𝓡 3) F)
        (halfChernForm he pillowField)) z (fun i => EuclideanSpace.single i (1 : ℝ)) =
      (2 * π)⁻¹ * (starRingEnd ℂ (F (proj z)) *
        fderiv ℝ (F ∘ proj) z (EuclideanSpace.single 2 (1 : ℝ))).im *
          ((4 * π)⁻¹ * pillowJacobian (proj z)) := by
    intro z
    have h := wedgeOneAt_mul_apply_three (pullback (angularForm (𝓡 3) F) z)
      (pullback (halfChernForm he pillowField) z) (fun i => EuclideanSpace.single i (1 : ℝ))
    have hb : ∀ i : Fin 3, pullback (halfChernForm he pillowField) z
        ![EuclideanSpace.single (i + 1) (1 : ℝ), EuclideanSpace.single (i + 2) (1 : ℝ)] =
        if i = 2 then (4 * π)⁻¹ * pillowJacobian (proj z) else 0 :=
      fun i => halfChernForm_pillowField_apply he (proj z) i
    refine h.trans ?_
    simp only [hb, angularForm_proj_apply]
    simp
  rw [integral_flatTorus_of_continuous 3 hc]
  simp only [hcoef]
  have h := integral_logDeriv_coord_mul hF hα 2
    (g := fun q => (4 * π)⁻¹ * pillowJacobian q) (continuous_const.mul continuous_pillowJacobian)
    (fun z t => by
      show (4 * π)⁻¹ * pillowJacobian _ = (4 * π)⁻¹ * pillowJacobian _
      rw [pillowJacobian_proj_add_smul])
  rw [integral_const_mul] at h
  refine h.trans ?_
  ring

/-- **The form of `c₁(det S) / 2` of the pillowcase field and first homology.**  On the flat
three-torus a homology class `c` is Poincaré dual to the class of the form
`n^* (area form) / 4π` of the pillowcase field if and only if every integral class `α` of
`H¹` takes on `c` the value `(1 / 4π) ∫ J` times its value on the third coordinate circle,
`J` being the Jacobian of the direction of the field. -/
theorem isPeriodDual_halfChernForm_pillowField_iff
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    (c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 3))) :
    Manifold.IsPeriodDual (𝓡 3) (FlatTorus.orientation 3) (halfChernForm he pillowField) 1 c ↔
      ∀ (η : (x : FlatTorus 3) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
        (α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 3))) →+ ℤ),
        Manifold.HasPeriods (𝓡 3) η α →
          (α c : ℝ) = (4 * π)⁻¹ * (∫ q, pillowJacobian q ∂haar 3) *
            α (cycleClass ℤ (singularChainComplexB ℤ (FlatTorus 3)) 1
              (singularChainComplexB.ofSimplex ℤ 1 (coordSimplex 2 0))) := by
  have key : ∀ (η : (x : FlatTorus 3) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
      (α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 3))) →+ ℤ),
      Manifold.HasPeriods (𝓡 3) η α →
      Manifold.integral (𝓡 3) (FlatTorus.orientation 3)
        (wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) η (halfChernForm he pillowField)) =
      (4 * π)⁻¹ * (∫ q, pillowJacobian q ∂haar 3) *
        α (cycleClass ℤ (singularChainComplexB ℤ (FlatTorus 3)) 1
          (singularChainComplexB.ofSimplex ℤ 1 (coordSimplex 2 0))) := by
    rintro η α ⟨F, hF, hα, rfl⟩
    exact integral_wedgeOne_angularForm_halfChernForm_pillowField he
      (((contMDiff_iff_contDiff_comp_proj F).1 hF).of_le (by simp)) hα
  constructor
  · intro h η α hηα
    have h2 := h.integral_eq hηα
    rw [key η α hηα, one_mul] at h2
    exact h2.symm
  · intro h
    refine isPeriodDual_of_forall_hasPeriods finrank_euclideanSpace_fin.symm fun η α hηα => ?_
    rw [key η α hηα, one_mul, h η α hηα]

/-- **The class of `c₁(det S) / 2` of the pillowcase field is not zero.**  On the flat
three-torus the zero homology class is not Poincaré dual to the class of the form
`n^* (area form) / 4π` of the pillowcase field: the character `exp (2 π i q₂)` has winding
number one along the third coordinate circle, and the integral of the Jacobian of the direction
is positive. -/
theorem not_isPeriodDual_halfChernForm_pillowField_zero
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ) :
    ¬ Manifold.IsPeriodDual (𝓡 3) (FlatTorus.orientation 3) (halfChernForm he pillowField) 1
      0 := by
  intro h
  rw [isPeriodDual_halfChernForm_pillowField_iff] at h
  obtain ⟨α, hα, h1⟩ := exists_windingHom_torusPhase_single (2 : Fin 3)
  have h2 := h _ α ⟨torusPhase (Pi.single 2 1 : Fin 3 → ℤ),
    (contMDiff_iff_contDiff_comp_proj _).2 (contDiff_torusPhase _), hα, rfl⟩
  rw [map_zero, h1, Int.cast_zero, Int.cast_one, mul_one] at h2
  have h3 : 0 < (4 * π)⁻¹ * ∫ q, pillowJacobian q ∂haar 3 :=
    mul_pos (by positivity) integral_pillowJacobian_pos
  exact h3.ne h2

/-- **The class of `c₁(det S) / 2` of the pillowcase field.**  The direction of the pillowcase
field has degree two on the two-torus of the first two coordinates: the integral of its Jacobian
is `8π`, twice the area of the unit sphere.  So a homology class `c` of the flat three-torus is
Poincaré dual to the class of the form `n^* (area form) / 4π` if and only if every integral
class of `H¹` takes the same value on `c` and on twice the third coordinate circle. -/
theorem isPeriodDual_halfChernForm_pillowField_iff_two_zsmul
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    (c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 3))) :
    Manifold.IsPeriodDual (𝓡 3) (FlatTorus.orientation 3) (halfChernForm he pillowField) 1 c ↔
      ∀ (η : (x : FlatTorus 3) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
        (α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 3))) →+ ℤ),
        Manifold.HasPeriods (𝓡 3) η α →
          α c = α ((2 : ℤ) • cycleClass ℤ (singularChainComplexB ℤ (FlatTorus 3)) 1
            (singularChainComplexB.ofSimplex ℤ 1 (coordSimplex 2 0))) := by
  rw [isPeriodDual_halfChernForm_pillowField_iff, integral_pillowJacobian]
  have h2 : (4 * π)⁻¹ * (8 * π) = 2 := by
    have hpi : π ≠ 0 := Real.pi_ne_zero
    field_simp
    norm_num
  refine forall_congr' fun η => forall_congr' fun α => imp_congr_right fun _ => ?_
  have h3 : α ((2 : ℤ) • cycleClass ℤ (singularChainComplexB ℤ (FlatTorus 3)) 1
      (singularChainComplexB.ofSimplex ℤ 1 (coordSimplex 2 0))) =
      2 * α (cycleClass ℤ (singularChainComplexB ℤ (FlatTorus 3)) 1
        (singularChainComplexB.ofSimplex ℤ 1 (coordSimplex 2 0))) :=
    (map_zsmul α (2 : ℤ) _).trans (smul_eq_mul _ _)
  rw [h2, h3]
  exact_mod_cast Iff.rfl

/-- **The class of `c₁(det S) / 2` of the pillowcase field is twice the third coordinate
circle.**  On the flat three-torus with its standard orientation, twice the class of the third
coordinate circle is Poincaré dual to the class of the form `n^* (area form) / 4π` of the
pillowcase field. -/
theorem isPeriodDual_halfChernForm_pillowField
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ) :
    Manifold.IsPeriodDual (𝓡 3) (FlatTorus.orientation 3) (halfChernForm he pillowField) 1
      ((2 : ℤ) • cycleClass ℤ (singularChainComplexB ℤ (FlatTorus 3)) 1
        (singularChainComplexB.ofSimplex ℤ 1 (coordSimplex 2 0))) :=
  (isPeriodDual_halfChernForm_pillowField_iff_two_zsmul he _).2 fun _ _ _ => rfl

end SeibergWitten
