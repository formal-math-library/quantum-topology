/-
The vector space of test fields on the product of the line with a three-manifold.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Decouple
import Canon.Lemmas.SeibergWitten.VortexSurface.HessianRules

/-!
# The space of test fields

The linearised Seiberg-Witten equations are a linear operator on the vector space of test fields,
and norms of pointwise linear images of test fields are seminorms.

## Main definitions

* `SeibergWitten.VortexSurface.testFields`: the space of test fields.
* `SeibergWitten.VortexSurface.hessianMap`: the linearised equations on test fields.
* `SeibergWitten.VortexSurface.meanSeminorm`, `SeibergWitten.VortexSurface.fourSeminorm`: norms of
  pointwise linear images.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.VortexLine
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

variable (Y) in
/-- The vector space of test fields. -/
def testFields : Submodule ℝ (ℝ → Y → SpinorPair) where
  carrier := {V | IsTestField Set.univ V}
  add_mem' hV hW := ⟨hV.1.add hW.1, hV.2.1.add hW.2.1, Set.subset_univ _⟩
  zero_mem' := ⟨contMDiff_const, HasCompactSupport.zero, Set.subset_univ _⟩
  smul_mem' c V hV := ⟨(c • ContinuousLinearMap.id ℝ SpinorPair).contMDiff.comp hV.1,
    hV.2.1.mono fun p hp h => hp (by
      have h1 : V p.1 p.2 = 0 := h
      simp [h1]), Set.subset_univ _⟩

theorem isTestField_coe (V : testFields Y) : IsTestField Set.univ V.1 := V.2

variable [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {A φ : ℝ → Y → ℍ[ℝ]}

variable [T2Space Y] (he) (A φ) in
/-- The linearised equations on test fields. -/
def hessianMap (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2) :
    testFields Y →ₗ[ℝ] testFields Y where
  toFun V := ⟨pathHessian he u 1 A φ V, (isTestField_coe V).pathHessian hu hu0 hA hφ 1⟩
  map_add' V W := Subtype.ext (funext fun t => funext fun y => pathHessian_add
    ((isTestField_coe V).1.mdifferentiableAt (by simp))
      ((isTestField_coe W).1.mdifferentiableAt (by simp)))
  map_smul' c V := Subtype.ext (funext fun t => funext fun y => by
    have h := pathHessian_smul (he := he) (u := u) (A := A) (φ := φ) (s := 1) (t := t) (y := y)
      (f := fun _ _ => c) mdifferentiableAt_const
      ((isTestField_coe V).1.mdifferentiableAt (by simp))
    have h1 : pathGradient e (fun _ _ => c) t y = 0 := by
      simp [pathGradient, pathDeriv, frameDeriv_fun_const]
    rwa [h1, ← symbolBilin_apply, map_zero, zero_apply, add_zero] at h)

variable [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
  (S : ℝ → Y → SpinorPair →ₗ[ℝ] SpinorPair)
  (hS : ∀ V : ℝ → Y → SpinorPair, Continuous (fun p : ℝ × Y => V p.1 p.2) →
    Continuous fun p : ℝ × Y => S p.1 p.2 (V p.1 p.2))

include hS in
omit [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- Pointwise linear images of test fields. -/
theorem isCompactPath_apply (V : testFields Y) : IsCompactPath fun t y => S t y (V.1 t y) :=
  (isTestField_coe V).isCompactPath.of_eq_zero (hS _ (isTestField_coe V).1.continuous)
    fun t y h => by rw [h, map_zero]

/-- The norm in mean square of a pointwise linear image. -/
def meanSeminorm : Seminorm ℝ (testFields Y) :=
  .ofSMulLE (fun V => pathMean e fun t y => S t y (V.1 t y)) (by simp [pathMean])
    (fun V W => by
      have h := (isCompactPath_apply S hS V).pathMean_add_le he (isCompactPath_apply S hS W)
      simp only [← map_add] at h
      exact h)
    fun c V => (isCompactPath_apply S hS V).pathMean_le_mul he (norm_nonneg c) fun t y => by
      rw [← norm_smul, ← map_smul]
      rfl

/-- The norm with exponent four of a pointwise linear image. -/
def fourSeminorm : Seminorm ℝ (testFields Y) :=
  .ofSMulLE (fun V => pathFour e fun t y => S t y (V.1 t y)) (by simp [pathFour, windowFour])
    (fun V W => by
      have h := (isCompactPath_apply S hS V).pathFour_add_le he (isCompactPath_apply S hS W)
      simp only [← map_add] at h
      exact h)
    fun c V => (isCompactPath_apply S hS V).pathFour_le_mul he (norm_nonneg c) fun t y => by
      rw [← norm_smul, ← map_smul]
      rfl

end SeibergWitten.VortexSurface
