/-
Pull-backs to configurations of forms on the space of the compactified configurations.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogFormAlgebra
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.Embedding
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.KernelDifferential

/-!
# Forms of the blow-up space on configurations

A form on the blow-up space is pulled back to the configurations of distinct points of a manifold
embedded in a Euclidean space, and is smooth on the compactified configurations.  In charts this is
the pull-back along the blow-up of the points with given coordinates, so the differential commutes
with it, and so does forgetting points.

## Main definitions

* `QuantisationTheory.BVBFV.blowupPull`: the pull-back.

## Main results

* `QuantisationTheory.BVBFV.pointsPullback_blowupPull`
* `QuantisationTheory.BVBFV.kernelDifferential_blowupPull`
* `QuantisationTheory.BVBFV.isSmoothOnCompactification_blowupPull`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology
open FieldTheoryResults.BVBFV _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

/-- The exterior derivative of a smooth form is smooth. -/
theorem contDiff_extDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℕ}
    {η : E → E [⋀^Fin q]→L[ℝ] ℝ} (hη : ContDiff ℝ ∞ η) : ContDiff ℝ ∞ (extDeriv η) :=
  (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ).contDiff.comp
    (hη.fderiv_right (by simp))

variable {n m l q D : ℕ} {N : Type} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] {ε : N → EuclideanSpace ℝ (Fin D)}

/-- The pull-back to configurations of a form on the space of the compactified configurations. -/
def blowupPull (ε : N → EuclideanSpace ℝ (Fin D))
    (η : BlowupSpace D m → BlowupSpace D m [⋀^Fin q]→L[ℝ] ℝ) (y : Fin m → N) :
    PowerVector n m [⋀^Fin q]→L[ℝ] ℝ :=
  (η (blowupMap (ε ∘ y))).compContinuousLinearMap (blowupTangent ε y)

/-- Forgetting points commutes with the derivative of the blow-up. -/
theorem forgetPoints_comp_blowupTangent {φ : Fin m → Fin l} (hφ : Injective φ) {y : Fin l → N}
    (hy : Injective (ε ∘ y)) :
    (forgetPoints φ).comp (blowupTangent (n := n) ε y) = (blowupTangent ε (y ∘ φ)).comp
      (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (φ i)) := by
  let P : (Fin l → EuclideanSpace ℝ (Fin D)) →L[ℝ] Fin m → EuclideanSpace ℝ (Fin D) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (φ i)
  have hd : (forgetPoints φ).comp (fderiv ℝ blowupMap (ε ∘ y)) =
      (fderiv ℝ blowupMap ((ε ∘ y) ∘ φ)).comp P := by
    have h1 := (forgetPoints (D := D) φ).hasFDerivAt.comp (ε ∘ y)
      ((contDiffAt_blowupMap hy).differentiableAt (by simp)).hasFDerivAt
    have h2 := ((contDiffAt_blowupMap (hy.comp hφ)).differentiableAt (by simp)).hasFDerivAt.comp
      (ε ∘ y) (P.hasFDerivAt (x := ε ∘ y))
    rw [show (⇑(forgetPoints φ) ∘ blowupMap : (Fin l → EuclideanSpace ℝ (Fin D)) → _) =
      blowupMap ∘ ⇑P from funext (forgetPoints_blowupMap hφ)] at h1
    exact h1.unique h2
  refine ContinuousLinearMap.ext fun w => ?_
  exact congrArg (fun T => T (embeddingTangent ε y w)) hd

/-- **Forgetting points** commutes with the pull-back. -/
theorem pointsPullback_blowupPull {φ : Fin m → Fin l} (hφ : Injective φ) (hε : Injective ε)
    (η : BlowupSpace D m → BlowupSpace D m [⋀^Fin q]→L[ℝ] ℝ) {y : Fin l → N} (hy : Injective y) :
    pointsPullback φ (blowupPull (n := n) ε η) y = blowupPull ε (fun z =>
      (η (forgetPoints φ z)).compContinuousLinearMap (forgetPoints φ)) y := by
  have h := forgetPoints_comp_blowupTangent (n := n) hφ (hε.comp hy)
  rw [blowupPull, forgetPoints_blowupMap hφ]
  refine ContinuousAlternatingMap.ext fun v => congrArg (η (blowupMap ((ε ∘ y) ∘ φ)))
    (funext fun a => ?_)
  exact (congrArg (fun T => T (v a)) h).symm

/-- The blow-up of the points with given coordinates. -/
def chartBlowup (ε : N → EuclideanSpace ℝ (Fin D)) (c : Fin m → N) (u : PowerVector n m) :
    BlowupSpace D m :=
  blowupMap (ε ∘ fun v => (extChartAt (𝓡 n) (c v)).symm (u v))

variable [IsManifold (𝓡 n) ∞ N] {c : Fin m → N} {u : PowerVector n m}

/-- **The derivative of the embedding in charts.** -/
theorem hasFDerivAt_chartImmersion_centre
    (h₁ : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε)
    (hu : ∀ v, u v ∈ (extChartAt (𝓡 n) (c v)).target) :
    HasFDerivAt (fun (u : PowerVector n m) v => chartImmersion ε (c v) (u v))
      ((embeddingTangent ε fun v => (extChartAt (𝓡 n) (c v)).symm (u v)).comp
        (powerTangent c u)) u :=
  hasFDerivAt_pi'.2 fun v => (HasFDerivAt.comp (g := chartImmersion ε (c v)) u
    ((((contDiffOn_chartImmersion h₁ (c v)).contDiffAt
      ((isOpen_extChartAt_target (c v)).mem_nhds (hu v))).differentiableAt (by simp)).hasFDerivAt)
      (hasFDerivAt_apply (𝕜 := ℝ) v u)).congr_fderiv
        (ContinuousLinearMap.ext fun w => fderiv_comp_extChartAt_symm h₁ (c v) (hu v) (w v))

/-- **The derivative of the blow-up in charts.** -/
theorem contDiffAt_chartBlowup (h₁ : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε)
    (h₂ : Injective ε) (hu : u ∈ distinctCoordinates c) : ContDiffAt ℝ ∞ (chartBlowup ε c) u ∧
      fderiv ℝ (chartBlowup ε c) u = (blowupTangent ε fun v =>
        (extChartAt (𝓡 n) (c v)).symm (u v)).comp (powerTangent c u) := by
  set g : PowerVector n m → Fin m → EuclideanSpace ℝ (Fin D) := fun u v =>
    chartImmersion ε (c v) (u v)
  have hg : ContDiffAt ℝ ∞ g u := contDiffAt_pi.2 fun v =>
    ContDiffAt.comp (g := chartImmersion ε (c v)) u ((contDiffOn_chartImmersion h₁ (c v)).contDiffAt
      ((isOpen_extChartAt_target (c v)).mem_nhds (hu.1 v))) (contDiff_apply ℝ _ v).contDiffAt
  have hb : ContDiffAt ℝ ∞ blowupMap (g u) := contDiffAt_blowupMap (h₂.comp hu.2)
  exact ⟨hb.comp u hg, ((hb.differentiableAt (by simp)).hasFDerivAt.comp u
    (hasFDerivAt_chartImmersion_centre h₁ hu.1)).fderiv⟩

/-- The pull-back in charts. -/
theorem kernelReading_blowupPull (h₁ : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε)
    (h₂ : Injective ε) (η : BlowupSpace D m → BlowupSpace D m [⋀^Fin q]→L[ℝ] ℝ)
    (hu : u ∈ distinctCoordinates c) : kernelReading (blowupPull ε η) c u =
      (η (chartBlowup ε c u)).compContinuousLinearMap (fderiv ℝ (chartBlowup ε c) u) := by
  rw [(contDiffAt_chartBlowup h₁ h₂ hu).2]
  rfl

variable [T2Space N]

/-- **The differential commutes with the pull-back.** -/
theorem kernelDifferential_blowupPull (h₁ : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε)
    (h₂ : Injective ε) {η : BlowupSpace D m → BlowupSpace D m [⋀^Fin q]→L[ℝ] ℝ}
    (hη : ContDiff ℝ ∞ η) {y : Fin m → N} (hy : Injective y) :
    kernelDifferential (n := n) (blowupPull ε η) y = blowupPull ε (extDeriv η) y := by
  set u : PowerVector n m := fun v => extChartAt (𝓡 n) (y v) (y v)
  have hu : u ∈ distinctCoordinates y := mem_distinctCoordinates hy
  have hev : kernelReading (blowupPull ε η) y =ᶠ[𝓝 u] fun u =>
      (η (chartBlowup ε y u)).compContinuousLinearMap (fderiv ℝ (chartBlowup ε y) u) := by
    filter_upwards [(isOpen_distinctCoordinates y).mem_nhds hu] with u' hu' using
      kernelReading_blowupPull h₁ h₂ η hu'
  rw [kernelDifferential, hev.extDeriv_eq, extDeriv_pullback (r := 2)
    (hη.differentiable (by simp) _) ((contDiffAt_chartBlowup h₁ h₂ hu).1.of_le
      (WithTop.coe_le_coe.2 le_top)) (by simp), ← kernelReading_blowupPull h₁ h₂ (extDeriv η) hu,
    kernelReading_self]

/-- **The pull-back of a smooth form is smooth on the compactified configurations.** -/
theorem isSmoothOnCompactification_blowupPull [CompactSpace N]
    (h₁ : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε) (h₂ : Injective ε)
    (h₃ : ∀ y, Injective (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε y))
    {η : BlowupSpace D m → BlowupSpace D m [⋀^Fin q]→L[ℝ] ℝ} (hη : ContDiff ℝ ∞ η) :
    IsSmoothOnCompactification (n := n) (blowupPull ε η) := fun _ _ h₁' h₂' h₃' =>
  exists_blowupPullback_eq h₁ h₂ h₃ h₁' h₂'.injective h₃' hη

end QuantisationTheory.BVBFV

end
