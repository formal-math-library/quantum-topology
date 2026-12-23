/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Geometry.Manifold.ContMDiffMap
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.MFDeriv.Tangent

/-!
# The time derivative on a cylinder `M × [0, 1]`

On the cylinder `M × [0, 1]` over a manifold `M` the time direction at a point `z` is the tangent
vector `(0, 1)`, where `1` is the unit tangent vector of the interval at `z.2`.  This file
computes the derivative in the time direction of the simplest functions on the cylinder.

## Main statements

* `Manifold.mfderiv_clm_comp_apply`: the derivative of `τ ∘ F` for a continuous linear
  functional `τ`.
* `Manifold.mfderiv_comp_val_snd_apply_one`: the time derivative of `(x, t) ↦ φ t` is `deriv φ t`.
* `Manifold.mfderiv_comp_fst_apply_zero`: the time derivative of `(x, t) ↦ g x` is zero.
* `Manifold.unitInterval_tangent_eq_zero_iff`: a tangent vector of the interval vanishes when
  its image in the line does.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The derivative of a continuous linear functional `τ` after a map `F` into a normed space is
`τ` after the derivative of `F`. -/
theorem mfderiv_clm_comp_apply {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (τ : E' →L[ℝ] ℝ) {F : M → E'} {x : M} (hF : MDifferentiableAt I 𝓘(ℝ, E') F x)
    (v : TangentSpace I x) :
    mfderiv I 𝓘(ℝ) (τ ∘ F) x v = τ (mfderiv I 𝓘(ℝ, E') F x v) :=
  (mfderiv_comp_apply x τ.mdifferentiableAt hF v).trans (DFunLike.congr_fun τ.mfderiv_eq _)

/-- The inclusion of the unit interval into the line is differentiable. -/
theorem mdifferentiableAt_subtypeVal_unitInterval (t : unitInterval) :
    MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) t :=
  (contMDiff_subtypeVal_Icc (n := 1) t).mdifferentiableAt one_ne_zero

/-- **The time derivative of a function of the time.**  On the cylinder `M × [0, 1]`, the
derivative of `(x, t) ↦ φ t` in the time direction `(0, 1)` is the derivative of `φ`. -/
theorem mfderiv_comp_val_snd_apply_one {φ : ℝ → ℝ} (z : M × unitInterval)
    (hφ : DifferentiableAt ℝ φ (z.2 : ℝ)) :
    mfderiv (I.prod (𝓡∂ 1)) 𝓘(ℝ) (fun y : M × unitInterval => φ (y.2 : ℝ)) z
      ((0 : E), (1 : TangentSpace (𝓡∂ 1) z.2)) = deriv φ (z.2 : ℝ) := by
  have hsnd : MDifferentiableAt (I.prod (𝓡∂ 1)) (𝓡∂ 1)
      (Prod.snd : M × unitInterval → unitInterval) z := mdifferentiableAt_snd
  have hval := mdifferentiableAt_subtypeVal_unitInterval z.2
  have hφ' : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) φ (z.2 : ℝ) := hφ.mdifferentiableAt
  have h1 : mfderiv (I.prod (𝓡∂ 1)) 𝓘(ℝ)
      (φ ∘ ((Subtype.val : unitInterval → ℝ) ∘ (Prod.snd : M × unitInterval → unitInterval))) z
        ((0 : E), (1 : TangentSpace (𝓡∂ 1) z.2)) =
      mfderiv 𝓘(ℝ) 𝓘(ℝ) φ (z.2 : ℝ)
        (mfderiv (I.prod (𝓡∂ 1)) 𝓘(ℝ)
          ((Subtype.val : unitInterval → ℝ) ∘ (Prod.snd : M × unitInterval → unitInterval)) z
            ((0 : E), (1 : TangentSpace (𝓡∂ 1) z.2))) :=
    mfderiv_comp_apply z hφ' (hval.comp z hsnd) _
  have h2 : mfderiv (I.prod (𝓡∂ 1)) 𝓘(ℝ)
      ((Subtype.val : unitInterval → ℝ) ∘ (Prod.snd : M × unitInterval → unitInterval)) z
        ((0 : E), (1 : TangentSpace (𝓡∂ 1) z.2)) =
      mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) z.2
        (mfderiv (I.prod (𝓡∂ 1)) (𝓡∂ 1) (Prod.snd : M × unitInterval → unitInterval) z
          ((0 : E), (1 : TangentSpace (𝓡∂ 1) z.2))) :=
    mfderiv_comp_apply z hval hsnd _
  have h3 : mfderiv (I.prod (𝓡∂ 1)) (𝓡∂ 1) (Prod.snd : M × unitInterval → unitInterval) z =
      ContinuousLinearMap.snd ℝ E (EuclideanSpace ℝ (Fin 1)) := mfderiv_snd
  have h4 : mfderiv (I.prod (𝓡∂ 1)) (𝓡∂ 1) (Prod.snd : M × unitInterval → unitInterval) z
      ((0 : E), (1 : TangentSpace (𝓡∂ 1) z.2)) = (1 : TangentSpace (𝓡∂ 1) z.2) := by
    rw [h3]
    rfl
  change mfderiv (I.prod (𝓡∂ 1)) 𝓘(ℝ)
    (φ ∘ ((Subtype.val : unitInterval → ℝ) ∘ (Prod.snd : M × unitInterval → unitInterval))) z
      ((0 : E), (1 : TangentSpace (𝓡∂ 1) z.2)) = _
  rw [h1, h2, h4, mfderiv_subtypeVal_Icc_one, mfderiv_eq_fderiv]
  rfl

/-- **The time derivative of a function of the point.**  On the cylinder `M × [0, 1]`, the
derivative of `(x, t) ↦ g x` in the time direction `(0, 1)` is zero. -/
theorem mfderiv_comp_fst_apply_zero {g : M → ℝ} (z : M × unitInterval)
    (hg : MDifferentiableAt I 𝓘(ℝ) g z.1) (w : TangentSpace (𝓡∂ 1) z.2) :
    mfderiv (I.prod (𝓡∂ 1)) 𝓘(ℝ) (fun y : M × unitInterval => g y.1) z ((0 : E), w) = 0 := by
  have hfst : MDifferentiableAt (I.prod (𝓡∂ 1)) I (Prod.fst : M × unitInterval → M) z :=
    mdifferentiableAt_fst
  have h1 : mfderiv (I.prod (𝓡∂ 1)) 𝓘(ℝ) (g ∘ (Prod.fst : M × unitInterval → M)) z ((0 : E), w) =
      mfderiv I 𝓘(ℝ) g z.1
        (mfderiv (I.prod (𝓡∂ 1)) I (Prod.fst : M × unitInterval → M) z ((0 : E), w)) :=
    mfderiv_comp_apply z hg hfst _
  have h3 : mfderiv (I.prod (𝓡∂ 1)) I (Prod.fst : M × unitInterval → M) z =
      ContinuousLinearMap.fst ℝ E (EuclideanSpace ℝ (Fin 1)) := mfderiv_fst
  have h4 : mfderiv (I.prod (𝓡∂ 1)) I (Prod.fst : M × unitInterval → M) z ((0 : E), w) =
      (0 : TangentSpace I z.1) := by
    rw [h3]
    rfl
  change mfderiv (I.prod (𝓡∂ 1)) 𝓘(ℝ) (g ∘ (Prod.fst : M × unitInterval → M)) z ((0 : E), w) = 0
  rw [h1, h4, map_zero]

/-- **Tangent vectors of the interval.**  A tangent vector of `[0, 1]` is zero exactly when the
inclusion into the line sends it to zero. -/
theorem unitInterval_tangent_eq_zero_iff (t : unitInterval) (w : TangentSpace (𝓡∂ 1) t) :
    mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) t w = 0 ↔ w = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, map_zero]⟩
  have h1 : (1 : TangentSpace (𝓡∂ 1) t) ≠ 0 := by
    intro h0
    have h2 := mfderiv_subtypeVal_Icc_one t
    rw [h0, map_zero] at h2
    exact zero_ne_one (α := ℝ) h2
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' (1 : TangentSpace (𝓡∂ 1) t) h1).1
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)) w
  rw [map_smul, mfderiv_subtypeVal_Icc_one t] at h
  rcases smul_eq_zero.1 h with hc | h2
  · subst hc
    exact zero_smul ℝ _
  · exact absurd h2 (one_ne_zero (α := ℝ))

/-- **The coordinate of a tangent vector.**  Below the upper end of the interval the inclusion
into the line reads a tangent vector as its coordinate in the preferred chart. -/
theorem mfderiv_subtypeVal_apply_of_lt (t : unitInterval) (ht : (t : ℝ) < 1)
    (w : TangentSpace (𝓡∂ 1) t) :
    mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) t w =
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) w := by
  set π : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have heq : (Subtype.val : unitInterval → ℝ) =ᶠ[nhds t]
      (fun z => π (extChartAt (𝓡∂ 1) t z)) := .of_forall fun z => by
    simp [π, Icc_chartedSpaceChartAt_of_le_top ht, IccLeftChart_apply,
      modelWithCornersEuclideanHalfSpace]
  have hc : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
      (extChartAt (𝓡∂ 1) t) t := mdifferentiableAt_extChartAt (mem_chart_source _ t)
  rw [heq.mfderiv_eq]
  refine (mfderiv_comp_apply t π.mdifferentiableAt hc w).trans ?_
  rw [π.mfderiv_eq]
  change π (mfderiv (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (extChartAt (𝓡∂ 1) t) t w) = π w
  have h1 : (mfderiv (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (extChartAt (𝓡∂ 1) t) t w :
      EuclideanSpace ℝ (Fin 1)) = w := (DFunLike.congr_fun
    ((hasMFDerivAt_extChartAt (I := 𝓡∂ 1) (mem_chart_source _ t)).mfderiv.trans
      (mfderiv_chartAt_eq_tangentCoordChange (mem_chart_source _ t))) w).trans
    (tangentCoordChange_self (E := EuclideanSpace ℝ (Fin 1)) (I := 𝓡∂ 1)
      (mem_extChartAt_source t))
  exact congrArg (fun v : EuclideanSpace ℝ (Fin 1) => π v) h1

end Manifold
