/-
Surfaces that are graphs over holomorphic curves are smooth and proper.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.GraphBounds
import Canon.Lemmas.SeibergWitten.VortexSurface.GraphCutoff
import Canon.Lemmas.SeibergWitten.VortexSurface.GraphFrames

/-!
# Smooth and proper surfaces

The surfaces that are graphs over holomorphic curves in the symplectisation of a compact manifold
are smooth, and the part of such a surface in a compact set is compact.

## Main results

* `EmbeddedContact.NormalGraph.contMDiffOn_map`: the surface is smooth.
* `EmbeddedContact.NormalGraph.isCompact_setOf_map_mem`: the surface is proper.
-/

universe u

open Complex FarFloer.Taubes Manifold MonopoleFloer SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact.NormalGraph

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y} {E : TangentBundle (𝓡 3) Y → Y}

/-- The surface is smooth. -/
theorem contMDiffOn_map {X : Y → ℝ × Space →L[ℝ] ℝ × Space} (C : NormalGraph α J X E) :
    ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ C.map C.curve.interior := by
  have := C.t2Space
  obtain ⟨n, x₀, κ, U, hbox, hcover⟩ := C.exists_isNormalBox
  exact contMDiffOn_moved hbox hcover C.isFramedCurve.isCurve.2.2.2.2.1 C.contMDiffOn
    fun z hz => C.norm_function_lt hz

variable [T2Space Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : Y → Fin 3 → ℝ}

/-- **The surface is proper.** -/
theorem isCompact_setOf_map_mem (C : NormalGraph α J (leftMul he v) E)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) {Q : Set (ℝ × Y)} (hQ : IsCompact Q) :
    IsCompact {z ∈ C.curve.interior | C.map z ∈ Q} := by
  have := C.t2Space
  have := C.isManifold
  obtain ⟨n, x₀, κ, U, hbox, hcover⟩ := C.exists_isNormalBox
  obtain ⟨r, hr, hfr⟩ := C.exists_lt
  obtain ⟨-, K, hK⟩ := exists_norm_graphTerm_le (he := he) hv C.isFramedCurve.isSurfaceField hbox
    hcover C.contMDiffOn ⟨r, hr, hfr⟩
  exact isCompact_setOf_mem rfl he C.isFramedCurve.isCurve C.contMDiffOn_map.continuousOn
    (fun z hz => (norm_fst_le (fieldJet C.field C.function z)).trans (hfr z hz))
    (fun z hz => (hK z hz).2) hQ

end EmbeddedContact.NormalGraph
