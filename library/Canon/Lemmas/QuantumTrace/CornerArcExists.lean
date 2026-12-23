/-
The corner arcs of the Elementary Cases in a smooth ideal triangle.
-/
import Canon.Lemmas.QuantumTrace.ModelTriangle
import Canon.Lemmas.QuantumTrace.TriangleArc
import Canon.Lemmas.Skein.VerticalArcEmbedding
import Canon.Lemmas.Surface.ModelTriangle

/-!
# Corner arcs in a smooth ideal triangle

The vertical arcs around the corners of the ideal triangle with its charts exist
(`Skein.exists_isVerticalArc_corner`).  A smooth ideal triangle is the image of the model
triangle under an embedding of marked surfaces which matches the faces, so it has the same arcs.

## Main results

* `Skein.exists_isVerticalArc_corner_of_isSmooth`: in a smooth ideal triangle there is a vertical
  arc from the middle of the side `k + 1` to the middle of the side `k`, with any two different
  heights and any states.
* `Skein.exists_isVerticalArc_mem_edgeSet`: the same, recording only the sides on which the two
  end points lie.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

open Surface

variable {D : Type*} [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
  [IsManifold (𝓡∂ 2) ∞ D] {o : Manifold.Orientation (𝓡∂ 2) D}
  {τ : IdealTriangulation D Unit (Fin 3)}

/-- **The corner arcs of the Elementary Cases exist in every smooth ideal triangle.**  For every
`k`, any two different heights and any labels there is a stated tangle of the thickened triangle
which is a vertical arc from the middle of the side `k + 1`, at the height `h₀` with label `ε₁`,
to the middle of the side `k`, at the height `h₁` with label `ε₂`. -/
theorem exists_isVerticalArc_corner_of_isSmooth (hτ : τ.IsSmooth (𝓡∂ 2) o) (k : Fin 3)
    {h₀ h₁ : ℝ} (hne : h₀ ≠ h₁) (ε₁ ε₂ : ℤˣ) :
    ∃ K : StatedSurfaceTangle (𝓡∂ 2) D,
      K.IsVerticalArc
        (τ.faceMap () ⟨sideAt (k + 1) (1 / 2), sideAt_mem _ (by norm_num) (by norm_num)⟩, h₀)
        (τ.faceMap () ⟨sideAt k (1 / 2), sideAt_mem _ (by norm_num) (by norm_num)⟩, h₁)
        ε₁ ε₂ := by
  obtain ⟨j, -, -, -, hj, -, hjf, -⟩ := exists_markedEmbedding_pair
    ModelTriangle.isSmooth_triangulation.{0} hτ () (fun _ _ h => h) ()
    (IdealTriangulation.side_unit_injective τ)
  obtain ⟨K, hK⟩ := exists_isVerticalArc_corner (side := modelTriangleSide.{0})
    (fun _ _ _ h => h) PUnit.unit k hne ε₁ ε₂
  refine ⟨K.mapEmbedding hj, ?_⟩
  have h := hK.mapEmbedding hj
  simp only [← ModelTriangle.triangulation_faceMap, hjf] at h
  exact h

/-- In a smooth ideal triangle there is, for every `k` and any two states, a stated tangle which
is a vertical arc from a point of the side `k + 1` to a point of the side `k`. -/
theorem exists_isVerticalArc_mem_edgeSet (hτ : τ.IsSmooth (𝓡∂ 2) o) (k : Fin 3) (ε₁ ε₂ : ℤˣ) :
    ∃ (K : StatedSurfaceTangle (𝓡∂ 2) D) (p₁ p₂ : D × ℝ), K.IsVerticalArc p₁ p₂ ε₁ ε₂ ∧
      p₁.1 ∈ τ.edgeSet (τ.side () (k + 1)) ∧ p₂.1 ∈ τ.edgeSet (τ.side () k) := by
  obtain ⟨K, hK⟩ := exists_isVerticalArc_corner_of_isSmooth hτ k zero_ne_one ε₁ ε₂
  exact ⟨K, _, _, hK, ⟨(), k + 1, _, rfl, sideAt_add_two _ _, rfl⟩,
    ⟨(), k, _, rfl, sideAt_add_two _ _, rfl⟩⟩

end Skein
