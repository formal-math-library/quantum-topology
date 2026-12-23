import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.HalfSpaceLocal

/-!
# The boundary of a manifold is a manifold without boundary

A half-space chart maps the boundary points of its source onto the points of its target on the
wall, so the projection to the wall is a chart of the boundary.
-/

noncomputable section

open Set Topology

namespace Canon

variable {X : Type} [TopologicalSpace X] {m : ℕ}

/-- A half-space chart induces a Euclidean chart of the boundary near its boundary points. -/
theorem IsTopologicalManifoldWithBoundary.manifoldInterior_boundary_eq_univ
    (hX : IsTopologicalManifoldWithBoundary (m + 2) X) :
    manifoldInterior (m + 1) (manifoldBoundary (m + 2) X) = univ := by
  refine eq_univ_of_forall fun y ↦ ?_
  obtain ⟨e, hy⟩ := hX.exists_chart y
  let S : Set (manifoldBoundary (m + 2) X) := Subtype.val ⁻¹' e.source
  let T : Set (EuclideanSpace ℝ (Fin (m + 1))) := wallIncl m ⁻¹' e.target
  have hS : IsOpen S := e.open_source.preimage continuous_subtype_val
  have hT : IsOpen T := e.open_target.preimage (wallIncl m).continuous
  have hback : ∀ z : S, wallIncl m (wallProj m (e z.1.1)) = e z.1.1 := fun z ↦
    wallIncl_wallProj (mem_manifoldBoundary_halfSpace_iff.1
      ((OpenPartialHomeomorph.mem_manifoldBoundary_iff e z.2).1 z.1.2))
  have hbd : ∀ w : T, e.symm (wallIncl m w) ∈ manifoldBoundary (m + 2) X := fun w ↦ by
    rw [OpenPartialHomeomorph.mem_manifoldBoundary_iff e (e.map_target w.2), e.right_inv w.2]
    exact wallIncl_mem_boundary _
  have hleft : ∀ w : EuclideanSpace ℝ (Fin (m + 1)), wallProj m (wallIncl m w) = w := fun w ↦
    PiLp.ext fun i ↦ by simp [wallIncl, wallProj]
  let h : S ≃ₜ T :=
    { toFun := fun z ↦ ⟨wallProj m (e z.1.1), by
        show wallIncl m _ ∈ e.target
        rw [hback]
        exact e.map_source z.2⟩
      invFun := fun w ↦ ⟨⟨e.symm (wallIncl m w), hbd w⟩, e.map_target w.2⟩
      left_inv := fun z ↦ by
        refine Subtype.ext (Subtype.ext ?_)
        show e.symm (wallIncl m (wallProj m (e z.1.1))) = z.1.1
        rw [hback, e.left_inv z.2]
      right_inv := fun w ↦ by
        refine Subtype.ext ?_
        show wallProj m (e (e.symm (wallIncl m w))) = w
        rw [e.right_inv w.2, hleft]
      continuous_toFun := ((wallProj m).continuous.comp (e.continuousOn.comp_continuous
        (continuous_subtype_val.comp continuous_subtype_val) fun z ↦ z.2)).subtype_mk fun z ↦ by
          show wallIncl m _ ∈ e.target
          simp only [Function.comp_apply]
          rw [hback]
          exact e.map_source z.2
      continuous_invFun := ((e.continuousOn_symm.comp_continuous
        ((wallIncl m).continuous.comp continuous_subtype_val) fun w ↦ w.2).subtype_mk
          hbd).subtype_mk fun w ↦ e.map_target w.2 }
  have : Nonempty S := ⟨⟨y, hy⟩⟩
  refine ⟨(hS.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).symm.trans
    ((hT.isOpenEmbedding_subtypeVal.comp h.isOpenEmbedding).toOpenPartialHomeomorph _), ?_⟩
  simpa [S] using hy

/-- The boundary of a compact manifold is a closed manifold. -/
theorem IsTopologicalManifoldWithBoundary.isClosedTopologicalManifold_boundary [CompactSpace X]
    (hX : IsTopologicalManifoldWithBoundary (m + 2) X) :
    IsClosedTopologicalManifold (m + 1) (manifoldBoundary (m + 2) X) :=
  have := hX.t2Space
  have := hX.secondCountable
  ⟨isCompact_iff_compactSpace.1 isClosed_manifoldBoundary.isCompact, inferInstance, inferInstance,
    hX.manifoldInterior_boundary_eq_univ⟩

end Canon
