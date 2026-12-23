/-
Smooth families of frames and the coefficients of their connections on spinors.
-/
import Canon.Lemmas.SeibergWitten.Compactness.FrameFamily
import Canon.Lemmas.SeibergWitten.LargeField.CovariantPath

/-!
# Smooth families of frames

Let the frames `e w` of a three-manifold `Y` depend smoothly on a parameter `w`.  Then the
derivatives of a smooth family of functions along the frames, and the coefficients of the
connections, are smooth families.  If `Y` is closed they are bounded for `w` in a compact set.

## Main definition

* `SeibergWitten.LargeField.IsFrameFamily e`: the frames `e w` depend smoothly on `w`.

## Main results

* `SeibergWitten.LargeField.IsFrameFamily.unitDeriv`: the derivatives of Clifford elements.
* `SeibergWitten.LargeField.exists_norm_le_of_isCompact`: the bound.
-/

open scoped Manifold ContDiff
open Set Quaternion Manifold FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A finite number of smooth families of functions on a closed manifold is bounded for parameters
in a compact set. -/
theorem exists_norm_le_of_isCompact {ι : Type*} [Fintype ι] [CompactSpace Y] {M : Set W}
    (hM : IsCompact M) {f : ι → W → Y → V} (hf : ∀ i, IsSmoothFunctionFamily (f i)) :
    ∃ K, 0 ≤ K ∧ ∀ i, ∀ w ∈ M, ∀ y, ‖f i w y‖ ≤ K := by
  obtain ⟨K, hK⟩ := (hM.prod isCompact_univ).exists_bound_of_continuousOn
    (continuous_pi fun i => (hf i).continuous).continuousOn
  exact ⟨|K|, abs_nonneg K, fun i w hw y => ((norm_le_pi_norm (fun i => f i w y) i).trans
    (hK (w, y) ⟨hw, mem_univ y⟩)).trans (le_abs_self K)⟩

variable [IsManifold (𝓡 3) ∞ Y] {e : W → Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

/-- The frames `e w` depend smoothly on the parameter `w` and the point together. -/
def IsFrameFamily (e : W → Fin 3 → (x : Y) → TangentSpace (𝓡 3) x) : Prop :=
  ∃ (e₀ : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x)
    (he₀ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e₀ univ), ∀ i j,
      IsSmoothFunctionFamily fun w y => frameMatrix he₀ (e w) y i j

theorem isFrameFamily_const {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) :
    IsFrameFamily fun _ : W => e :=
  ⟨e, he, fun i j => isSmoothFunctionFamily_const (contMDiff_frameMatrix he he i j)⟩

namespace IsFrameFamily

variable (hE : IsFrameFamily e)
  (he : ∀ w, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e w) univ)

include hE in
theorem frameDeriv {f : W → Y → V} (hf : IsSmoothFunctionFamily f) (i : Fin 3) :
    IsSmoothFunctionFamily fun w => Manifold.frameDeriv (e w) i (f w) := by
  obtain ⟨e₀, he₀, h⟩ := hE
  exact contMDiff_frameDeriv_family' he₀ h i hf

include hE in
theorem structureFunction (i j k : Fin 3) :
    IsSmoothFunctionFamily fun w => Manifold.structureFunction (he w) i j k := by
  obtain ⟨e₀, he₀, h⟩ := hE
  exact contMDiff_structureFunction_family he₀ he h i j k

include hE in
theorem spinCoeff (i : Fin 3) :
    IsSmoothFunctionFamily fun w => SeibergWitten.spinCoeff (he w) i := by
  obtain ⟨e₀, he₀, h⟩ := hE
  exact contMDiff_spinCoeff_family he₀ he h i

include hE in
theorem leftForm (i : Option (Fin 3)) :
    IsSmoothFunctionFamily fun w => LargeField.leftForm (he w) i := by
  cases i with
  | none => exact contMDiff_const
  | some i => exact (hE.spinCoeff he i).const_smul (1 / 2)

include hE in
/-- The covariant derivatives of a smooth family of Clifford elements. -/
theorem unitDeriv {q : W → Y → ℍ[ℝ]} (hq : IsSmoothFunctionFamily q) (i : Option (Fin 3)) :
    IsSmoothFunctionFamily fun w => LargeField.unitDeriv (he w) i (q w) := by
  cases i with
  | none => exact contMDiff_const
  | some i =>
    exact (hE.frameDeriv hq i).add
      ((isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (hE.leftForm he _) hq).sub
        (isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hq (hE.leftForm he _)))

end IsFrameFamily

end SeibergWitten.LargeField
