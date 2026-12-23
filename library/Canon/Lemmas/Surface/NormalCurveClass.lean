/-
Free homotopy classes of the curves of a smooth multicurve: the two consequences used for normal
position.
-/
import Canon.Lemmas.Surface.NormalCurveNull
import Canon.Lemmas.Surface.NormalCurve.Face

/-!
# Freely homotopic curve systems sweep out isotopic multicurves

The curves of a smooth multicurve of a surface are not null-homotopic
(`Surface.IsCurveSystem.not_nullHomotopic`).  This file draws the two consequences on which the
normal position of multicurves with respect to an ideal triangulation rests.

## Main results

* `Surface.IsCurveSystem.smoothIsotopic_of_homotopic`: a curve system which is freely homotopic,
  curve by curve, to a curve system sweeping out a smooth multicurve sweeps out a smooth
  multicurve, isotopic to the first.
* `Surface.IsCurveSystem.exists_mem_edgeSet`: every curve of a smooth multicurve meets an edge of
  an ideal triangulation.
-/

open scoped Manifold ContDiff
open Set

namespace Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] {F E : Type*}

/-- Two curve systems with the same number of curves which are freely homotopic curve by curve:
if the first sweeps out a smooth multicurve, so does the second, and the two multicurves are
smoothly isotopic. -/
theorem IsCurveSystem.smoothIsotopic_of_homotopic (o : Manifold.Orientation (𝓡∂ 2) S) {n : ℕ}
    {γ γ' : Fin n → ℝ → S} (hγ : IsCurveSystem γ) (hγ' : IsCurveSystem γ')
    (hC : IsSmoothMulticurve (⋃ i, range (γ i))) (hH : ∀ i, LoopHomotopic (γ i) (γ' i)) :
    IsSmoothMulticurve (⋃ i, range (γ' i)) ∧
      SmoothIsotopic (⋃ i, range (γ i)) (⋃ i, range (γ' i)) :=
  hγ.smoothIsotopic_of_forall_not_loopHomotopic o hγ' (hγ.not_nullHomotopic o hC) hH

/-- Every curve of a curve system sweeping out a smooth multicurve meets an edge of an ideal
triangulation: a closed curve which meets no edge lies in one open face, where it is
null-homotopic. -/
theorem IsCurveSystem.exists_mem_edgeSet {lam : IdealTriangulation S F E}
    (o : Manifold.Orientation (𝓡∂ 2) S) {n : ℕ} {γ : Fin n → ℝ → S} (hγ : IsCurveSystem γ)
    (hC : IsSmoothMulticurve (⋃ i, range (γ i))) (i : Fin n) :
    ∃ t e, γ i t ∈ lam.edgeSet e := by
  by_contra hne
  push Not at hne
  obtain ⟨x, hx⟩ := IdealTriangulation.exists_nullHomotopy_of_forall_notMem_edgeSet (lam := lam)
    (hγ.contMDiff i).continuous (hγ.periodic i) hne
  exact hγ.not_nullHomotopic o hC i x hx

end Surface
