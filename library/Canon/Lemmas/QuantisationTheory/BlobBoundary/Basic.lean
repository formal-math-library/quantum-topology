/-
Parts of the boundary of a compact manifold given by injective maps.
-/
import Canon.BlobComplex.Cylinder
import Canon.Lemmas.BlobComplex.Interior
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.DomainImage

/-!
# Injective maps of manifolds into boundaries

An injective map of a compact manifold into the boundary of a manifold of one dimension more
sends the points off the rim onto an open set, and each point of the rim into the closure of the
points that it misses.

## Main results

* `QuantisationTheory.BlobBoundary.exists_chart_iff_notMem_rim`: off the rim there are charts in
  `ℝᵏ`, on the rim there are none.
* `QuantisationTheory.BlobBoundary.boundarySet_boundary`: the boundary of a boundary is empty.
* `QuantisationTheory.BlobBoundary.isOpen_image_compl_rim`.
* `QuantisationTheory.BlobBoundary.mem_closure_compl_range_of_mem_rim`.
-/

open Set Topology BlobComplex

noncomputable section

namespace QuantisationTheory.BlobBoundary

/-- A point of a compact manifold has a chart in `ℝᵏ` exactly if it is off the rim. -/
theorem exists_chart_iff_notMem_rim : ∀ {k : ℕ} (Y : Manifold k) (y : Y),
    (∃ Ψ : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin k)), y ∈ Ψ.source) ↔ y ∉ Y.rim
  | 0, Y, y => by
    have := Y.isTopologicalManifold.discreteTopology
    exact iff_of_true (TopManifold.exists_chart_zero_of_discreteTopology y) fun h => h
  | k + 1, Y, y => by
    show _ ↔ y ∉ TopManifold.boundary (k + 1) Y
    rw [Y.isTopologicalManifold.mem_boundary_iff, not_not]

/-- The boundary of a boundary is empty. -/
theorem boundarySet_boundary {k : ℕ} (X : Manifold (k + 2)) : X.boundary.boundarySet = ∅ :=
  X.isTopologicalManifold.boundary.2

variable {k : ℕ}

/-- The boundary of a manifold has charts in `ℝᵏ` everywhere. -/
theorem exists_chart_boundary (X : Manifold (k + 1)) (x : X.boundary) :
    ∃ Ψ : OpenPartialHomeomorph X.boundary (EuclideanSpace ℝ (Fin k)), x ∈ Ψ.source :=
  TopManifold.exists_chart_boundary x

variable {X : Manifold (k + 1)} {Y : Manifold k} {f : C(Y, X.boundary)}

/-- An injective map into the boundary sends the points off the rim onto an open set. -/
theorem isOpen_image_compl_rim (hf : Function.Injective f) : IsOpen (f '' Y.rimᶜ) := by
  have ho : IsOpen Y.rimᶜ := Y.isClosed_rim.isOpen_compl
  have hc : ∀ y : ↥(Y.rimᶜ),
      ∃ Ψ : OpenPartialHomeomorph ↥(Y.rimᶜ) (EuclideanSpace ℝ (Fin k)), y ∈ Ψ.source := by
    intro y
    obtain ⟨Ψ, hΨ⟩ := (exists_chart_iff_notMem_rim Y y.1).2 y.2
    have : Nonempty ↥(Y.rimᶜ) := ⟨y⟩
    exact ⟨(ho.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans Ψ, by simpa using hΨ⟩
  have := (TopManifold.isOpenMap_of_injective_of_euclidean_charts hc (exists_chart_boundary X)
    (f.continuous.comp continuous_subtype_val)
    (hf.comp Subtype.val_injective)).isOpen_range
  rwa [range_comp, Subtype.range_coe] at this

/-- An injective map into the boundary sends each point of the rim into the closure of the points
that it misses. -/
theorem mem_closure_compl_range_of_mem_rim (hf : Function.Injective f) {y : Y} (hy : y ∈ Y.rim) :
    f y ∈ closure (range f)ᶜ := by
  by_contra h
  rw [closure_compl, mem_compl_iff, not_not] at h
  refine ((exists_chart_iff_notMem_rim Y y).1 ?_) hy
  obtain ⟨Ψ, hΨ⟩ := exists_chart_boundary X (f y)
  have : Nonempty Y := ⟨y⟩
  have he := f.continuous.isClosedEmbedding hf
  have hg : ContinuousOn (Function.invFun f) (range f) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine he.isEmbedding.toHomeomorph.symm.continuous.congr fun z => ?_
    obtain ⟨x, hx⟩ := he.isEmbedding.toHomeomorph.surjective z
    rw [← hx, Homeomorph.symm_apply_apply]
    exact (Function.leftInverse_invFun hf x).symm
  have hU : IsOpen (Ψ.target ∩ Ψ.symm ⁻¹' interior (range f)) :=
    Ψ.isOpen_inter_preimage_symm isOpen_interior
  have hsub : ∀ v ∈ Ψ.target ∩ Ψ.symm ⁻¹' interior (range f), Ψ.symm v ∈ range f :=
    fun v hv => interior_subset hv.2
  refine (TopManifold.isOpen_image_and_exists_chart_of_injOn Y.isTopologicalManifold hU
    (f := fun v => Function.invFun f (Ψ.symm v))
    (hg.comp (Ψ.continuousOn_symm.mono inter_subset_left) hsub) fun a ha b hb hab => ?_).2 y
      ⟨Ψ (f y), ⟨Ψ.map_source hΨ, ?_⟩, ?_⟩
  · obtain ⟨x, hx⟩ := hsub a ha
    obtain ⟨x', hx'⟩ := hsub b hb
    simp only [← hx, ← hx', Function.leftInverse_invFun hf _] at hab
    exact Ψ.symm.injOn ha.1 hb.1 (by rw [← hx, ← hx', hab])
  · simpa [Ψ.left_inv hΨ] using h
  · simp [Ψ.left_inv hΨ, Function.leftInverse_invFun hf y]

end QuantisationTheory.BlobBoundary

end
