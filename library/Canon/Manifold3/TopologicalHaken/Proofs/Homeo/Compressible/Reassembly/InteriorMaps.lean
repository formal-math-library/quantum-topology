/-
Interiors and boundaries of cores under homeomorphisms.
-/
import Canon.Lemmas.LowDimensionalTopology.Topology.OrientationCongr
import Canon.Lemmas.Surface.PlanarPoint
import Canon.Lemmas.TopManifold.BoundaryCollar
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.Blueprint

/-!
# Interiors and boundaries

The interior of a manifold has charts in three-space and the boundary is a surface.  A homeomorphism
acts on both, and the interior of a core is open in the interior.  A compact part of the interior
meets every component of it in an open set, by a collar.

## Main results

* `LowDimensionalTopology.DiscSystem.isOpenEmbedding_coreInteriorMap`.
* `LowDimensionalTopology.isPlanarAt_manifoldBoundary`.
* `LowDimensionalTopology.exists_isCompact_meeting_components`.
-/

open Set Topology
open Canon (manifoldBoundary manifoldInterior IsTopologicalManifoldWithBoundary)
open scoped unitInterval

noncomputable section

namespace LowDimensionalTopology

variable {K L N : Type} [TopologicalSpace K] [TopologicalSpace L] [TopologicalSpace N]

/-- The interior has charts in three-space. -/
theorem exists_chart_manifoldInterior (x : manifoldInterior 3 K) :
    ∃ φ : OpenPartialHomeomorph (manifoldInterior 3 K) (EuclideanSpace ℝ (Fin 3)),
      x ∈ φ.source := by
  obtain ⟨e, he⟩ := x.2
  have : Nonempty (manifoldInterior 3 K) := ⟨x⟩
  exact ⟨(Canon.isOpen_manifoldInterior.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans
    e, ⟨mem_univ _, he⟩⟩

/-- Interior maps compose. -/
theorem interiorMap_trans (h : K ≃ₜ L) (k : L ≃ₜ N) :
    interiorMap (h.trans k) = (interiorMap k).comp (interiorMap h) :=
  ContinuousMap.ext fun _ => Subtype.ext rfl

/-- An interior map is an open embedding. -/
theorem isOpenEmbedding_interiorMap (h : K ≃ₜ L) : IsOpenEmbedding (interiorMap h) :=
  .of_comp _ Canon.isOpen_manifoldInterior.isOpenEmbedding_subtypeVal
    (h.isOpenEmbedding.comp Canon.isOpen_manifoldInterior.isOpenEmbedding_subtypeVal)

/-- The interior of a core is open in the interior. -/
theorem DiscSystem.isOpenEmbedding_coreInteriorMap (D : DiscSystem K)
    (hK : IsTopologicalManifoldWithBoundary 3 K) : IsOpenEmbedding (D.coreInteriorMap hK) :=
  isOpenEmbedding_of_injective_of_euclidean_charts exists_chart_manifoldInterior
    exists_chart_manifoldInterior (D.coreInteriorMap hK).continuous (D.coreInteriorMap_injective hK)

/-- A homeomorphism on the boundaries. -/
def boundaryMap (h : K ≃ₜ L) : manifoldBoundary 3 K ≃ₜ manifoldBoundary 3 L :=
  h.subtype fun x => by
    rw [← Canon.image_manifoldBoundary h, h.injective.mem_set_image]

/-- The boundary of a three-manifold is a surface. -/
theorem isPlanarAt_manifoldBoundary (hK : IsTopologicalManifoldWithBoundary 3 K)
    (x : manifoldBoundary 3 K) : Surface.IsPlanarAt x := by
  let e : manifoldBoundary 3 K ≃ₜ TopManifold.boundary 3 K :=
    Homeomorph.setCongr (TopManifold.boundary_eq_other_of_other hK).symm
  exact (Surface.isPlanarAt_homeomorph_iff e).1 (TopManifold.exists_chart_boundary (n := 2) (e x))

/-- The boundary is locally connected. -/
theorem locallyConnectedSpace_manifoldBoundary (hK : IsTopologicalManifoldWithBoundary 3 K) :
    LocallyConnectedSpace (manifoldBoundary 3 K) := by
  have := AlgebraicTopology.locallyPathConnectedSpace_of_forall_exists_chart
    (M := manifoldBoundary 3 K) (n := 2) (isPlanarAt_manifoldBoundary hK)
  infer_instance

/-- Each of finitely many colours is open in the boundary. -/
theorem IsBoundaryColouring.isOpen_preimage {ι : Type*} [Finite ι] {col : ι → Set K}
    (hc : IsBoundaryColouring col) (j : ι) :
    IsOpen (Subtype.val ⁻¹' col j : Set (manifoldBoundary 3 K)) := by
  have h : (Subtype.val ⁻¹' col j : Set (manifoldBoundary 3 K))ᶜ =
      Subtype.val ⁻¹' ⋃ i : {i // i ≠ j}, col i := by
    ext x
    simp only [mem_compl_iff, mem_preimage, mem_iUnion, Subtype.exists, exists_prop]
    refine ⟨fun hx => ?_, fun ⟨i, hij, hi⟩ hx => disjoint_left.1 (hc.disjoint hij) hi hx⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hc.iUnion_eq.ge x.2)
    exact ⟨i, fun h => hx (h ▸ hi), hi⟩
  rw [← isClosed_compl_iff, h]
  exact (isClosed_iUnion_of_finite fun i => hc.isClosed _).preimage continuous_subtype_val

/-- **A compact part of the interior with open part in each component of the interior.** -/
theorem exists_isCompact_meeting_components [CompactSpace K]
    (hK : IsTopologicalManifoldWithBoundary 3 K) :
    ∃ C : Set K, IsCompact C ∧ C ⊆ manifoldInterior 3 K ∧
      ∀ x : manifoldInterior 3 K, ∃ y ∈ connectedComponent x, (y : K) ∈ interior C := by
  have := hK.t2Space
  have hb := TopManifold.boundary_eq_other_of_other hK
  obtain ⟨k, hk, hk0, hk1, hop⟩ :=
    TopManifold.exists_boundaryCollar (TopManifold.IsTopologicalManifold.ofOther hK)
  have hint : ∀ y t, (0 : ℝ) < (t : I) → k (y, t) ∈ manifoldInterior 3 K := fun y t ht => by
    refine not_not.1 fun h => ?_
    have := hk1 y t (hb.ge h)
    rw [this] at ht
    exact lt_irrefl _ ht
  set A : Set K := (k '' {p | (p.2 : ℝ) < 1})ᶜ with hA
  have hAint : A ⊆ manifoldInterior 3 K := fun x hx => not_not.1 fun h =>
    hx ⟨(⟨x, hb.ge h⟩, 0), by simp, hk0 _⟩
  obtain ⟨C, hC, hAC, hCi⟩ :=
    exists_compact_between hop.isClosed_compl.isCompact Canon.isOpen_manifoldInterior hAint
  refine ⟨C, hC, hCi, fun x => ?_⟩
  by_cases hx : (x : K) ∈ A
  · exact ⟨x, mem_connectedComponent, hAC hx⟩
  obtain ⟨⟨y, s⟩, -, hys⟩ := not_not.1 hx
  have hs : (0 : ℝ) < s := by
    refine lt_of_le_of_ne s.2.1 fun h => ?_
    have hs0 : s = 0 := Subtype.ext h.symm
    rw [hs0, hk0] at hys
    exact (hb.le y.2) (hys.symm ▸ x.2)
  let seg : C(Icc s 1, manifoldInterior 3 K) :=
    ⟨fun t => ⟨k (y, t.1), hint y t.1 (hs.trans_le t.2.1)⟩, by fun_prop⟩
  have h1A : k (y, 1) ∈ A := fun ⟨p, hp, he⟩ => by
    rw [hk.injective he] at hp
    exact lt_irrefl _ (show ((1 : I) : ℝ) < 1 from hp)
  have : PreconnectedSpace (Icc s 1) := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  have hxs : seg ⟨s, le_refl _, unitInterval.le_one'⟩ = x := Subtype.ext hys
  exact ⟨seg ⟨1, unitInterval.le_one', le_refl _⟩,
    (isPreconnected_range seg.continuous).subset_connectedComponent (hxs ▸ mem_range_self _)
      (mem_range_self _), hAC h1A⟩

end LowDimensionalTopology

end
