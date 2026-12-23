/-
A stage and a witness surface in one summand of a disjoint union.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Lemmas.Manifold3.ClopenPiece
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.JoinList
import Canon.Manifold3.Hierarchy.Proofs.WitnessImage
import Canon.Manifold3.Models.TorusTorusSum
import Canon.Manifold3.TopologicalHaken
import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Sum
import Canon.Other.Proofs.Lemmas.Manifold.Open.EuclideanSubset
import Canon.Other.Proofs.Manifold.TopologicalOrientation

/-!
# Surfaces in a summand

Orientable manifolds are closed under disjoint union, and a witness surface of a summand is one of
the union.  For lists: the flat surface of numbers on the first summand of
a joined list is the image of theirs, so a witness there gives a witness in the joined list.

## Main results

* `NormalSurfaces.Haken.Hierarchy.isOrientableManifold_sum`.
* `NormalSurfaces.Haken.Hierarchy.stage_joinList`.
-/

open Set Function Topology Metric Canon Manifold3

namespace NormalSurfaces.Haken.Hierarchy

section Sum

variable {n : ℕ} [NeZero n] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A disjoint union of manifolds is one. -/
private theorem isTopologicalManifoldWithBoundary_sum (hX : IsTopologicalManifoldWithBoundary n X)
    (hY : IsTopologicalManifoldWithBoundary n Y) :
    IsTopologicalManifoldWithBoundary n (X ⊕ Y) := by
  have := hX.t2Space
  have := hY.t2Space
  have := hX.secondCountable
  have := hY.secondCountable
  refine ⟨inferInstance, inferInstance, ?_⟩
  rintro (x | y)
  · obtain ⟨e, he⟩ := hX.exists_chart x
    exact ⟨e.lift_openEmbedding IsOpenEmbedding.inl, x, he, rfl⟩
  · obtain ⟨e, he⟩ := hY.exists_chart y
    exact ⟨e.lift_openEmbedding IsOpenEmbedding.inr, y, he, rfl⟩

/-- A disjoint union of orientable manifolds is one. -/
theorem isOrientableManifold_sum (hX : IsOrientableManifold n X) (hY : IsOrientableManifold n Y) :
    IsOrientableManifold n (X ⊕ Y) := by
  obtain ⟨hXm, A, hA, hAor⟩ := hX
  obtain ⟨hYm, B, hB, hBor⟩ := hY
  let L : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)) →
      OpenPartialHomeomorph (X ⊕ Y) (EuclideanSpace ℝ (Fin n)) :=
    fun e => e.lift_openEmbedding IsOpenEmbedding.inl
  let R : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin n)) →
      OpenPartialHomeomorph (X ⊕ Y) (EuclideanSpace ℝ (Fin n)) :=
    fun e => e.lift_openEmbedding IsOpenEmbedding.inr
  refine ⟨isTopologicalManifoldWithBoundary_sum hXm hYm, L '' A ∪ R '' B, ?_, ?_⟩
  · rintro (x | y) hz
    · have hx : x ∈ manifoldInterior n X := by
        by_contra h
        exact ((mem_manifoldBoundary_iff_of_isOpenEmbedding (n := n) IsOpenEmbedding.inl x).2 h) hz
      obtain ⟨e, he, hxe⟩ := hA x hx
      exact ⟨L e, Or.inl ⟨e, he, rfl⟩, x, hxe, rfl⟩
    · have hy : y ∈ manifoldInterior n Y := by
        by_contra h
        exact ((mem_manifoldBoundary_iff_of_isOpenEmbedding (n := n) IsOpenEmbedding.inr y).2 h) hz
      obtain ⟨e, he, hye⟩ := hB y hy
      exact ⟨R e, Or.inr ⟨e, he, rfl⟩, y, hye, rfl⟩
  · rintro _ (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩) _ (⟨e', he', rfl⟩ | ⟨e', he', rfl⟩) z
      ⟨⟨x, hx, rfl⟩, ⟨x', hx', hxx'⟩⟩
    · obtain rfl := Sum.inl_injective hxx'
      simpa [L, comp_def, Sum.inl_injective.extend_apply] using
        hAor e he e' he' x' ⟨hx, hx'⟩
    · exact (Sum.inr_ne_inl hxx').elim
    · exact (Sum.inl_ne_inr hxx').elim
    · obtain rfl := Sum.inr_injective hxx'
      simpa [R, comp_def, Sum.inr_injective.extend_apply] using
        hBor e he e' he' x' ⟨hx, hx'⟩

end Sum

open NormalSurfaces.Retriangulate NormalSurface TetrahedralGluing

variable {d d₀ : ℕ × List (List ℕ)}

/-- **A stage with a witness in the first summand of a joined list.**  The joined list carries an
orientable irreducible manifold, the numbers continued by zeros are numbers on it, and their flat
surface is a witness there, connected if the first is. -/
theorem stage_joinList (hd : IsTetrahedronList d) (hd₀ : IsTetrahedronList d₀)
    (hX : Canon.IsOrientableManifold 3 (tetrahedraSpace d))
    (hX₀ : Canon.IsOrientableManifold 3 (tetrahedraSpace d₀))
    (hi : Manifold3.IsIrreducible (tetrahedraSpace d))
    (hi₀ : Manifold3.IsIrreducible (tetrahedraSpace d₀))
    {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
    (hlab : ∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b)
    {y : Fin (tetraList d).length × Fin 10 → ℕ} (hy : IsLabelledNumbers V y)
    {S : Set (tetrahedraSpace d)}
    (hS : Subtype.val '' S = ⋃ t, (fun z : stdSimplex ℝ (Fin 4) => placeMap V t z) ''
      flatBand y t {0})
    (hw : IsTopologicalHaken.IsWitness S) :
    ∃ W : Fin (tetraList (joinList d d₀)).length → Fin 4 → Fin ((joinList d d₀).1 + 1),
      (∀ (t : Fin (tetraList (joinList d d₀)).length) (b : Fin 4),
        cornerLabel (tetraList (joinList d d₀)) t b = W t b) ∧
      IsLabelledNumbers W (joinNumbers d d₀ y) ∧
      Canon.IsOrientableManifold 3 (tetrahedraSpace (joinList d d₀)) ∧
      Manifold3.IsIrreducible (tetrahedraSpace (joinList d d₀)) ∧
      ∃ T : Set (tetrahedraSpace (joinList d d₀)),
        Subtype.val '' T = ⋃ t, (fun z : stdSimplex ℝ (Fin 4) => placeMap W t z) ''
          flatBand (joinNumbers d d₀ y) t {0} ∧
        IsTopologicalHaken.IsWitness T ∧ (IsConnected S → IsConnected T) ∧
        Nonempty (S ≃ₜ T) := by
  obtain ⟨j, hjl, -⟩ := exists_homeomorph_joinList hd hd₀
  obtain ⟨W, hW, hyW, hflat, -⟩ := exists_cutList_joinList hd hd₀ hlab hy
  have hjM := (isOrientableManifold_sum hX hX₀).of_homeomorph j
  refine ⟨W, hW, hyW, hjM, (hi.sum hi₀).of_isOpenEmbedding_of_isClosed_range j.symm.isOpenEmbedding
    j.symm.isClosedEmbedding.isClosed_range, (j ∘ Sum.inl) '' S, ?_, ?_,
    fun h => h.image _ (j.continuous.comp continuous_inl).continuousOn,
    ⟨(j.isEmbedding.comp IsEmbedding.inl).homeomorphImage S⟩⟩
  · rw [hflat, ← hS, image_image, image_image]
    exact image_congr fun p _ => hjl p
  · refine isWitness_image_of_isOpenEmbedding hw (j.isOpenEmbedding.comp IsOpenEmbedding.inl) ?_
      (TopManifold.IsTopologicalManifold.ofOther hjM.1)
    rw [range_comp]
    exact j.isClosedMap _ isClosed_range_inl

end NormalSurfaces.Haken.Hierarchy
