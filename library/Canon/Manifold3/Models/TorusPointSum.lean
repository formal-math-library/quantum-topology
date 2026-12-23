/-
The disjoint union of the 3-torus and a point: a space which is not a 3-manifold.
-/
import Canon.Lemmas.Manifold3.ClopenPiece
import Canon.Manifold3.Models.StandardSurfaces

/-!
# The disjoint union of the 3-torus and a point

The disjoint union `T³ ⊔ {pt}` is not a 3-manifold, because its isolated point has no chart.
The torus slice of its first piece is a closed subset and a connected surface without boundary
which is neither a sphere, nor a projective plane, nor a disc, and which satisfies the loop
condition of incompressibility, since a disc with boundary on it lies in the 3-torus.  It is
nevertheless not incompressible: of the clauses of `Manifold3.IsIncompressible`, the one on the
ambient space, and only that one, fails.

* `Manifold3.TorusPointSum`: the model, with its torus `Manifold3.TorusPointSum.slice`.
* `Manifold3.TorusPointSum.not_isTopologicalManifold`: the model is not a 3-manifold.
* `Manifold3.TorusPointSum.slice_clauses`: the torus satisfies every other clause of
  incompressibility.
* `Manifold3.TorusPointSum.not_isIncompressible_slice`: the torus is not incompressible.
-/

open Set Topology Metric

noncomputable section

namespace Manifold3

/-- The disjoint union of the 3-torus and a point. -/
abbrev TorusPointSum : Type :=
  ThreeTorus ⊕ Unit

namespace TorusPointSum

/-- The torus slice `S¹ × S¹ × {1}` of the 3-torus, as a subset of the disjoint union. -/
def slice : Set TorusPointSum := Sum.inl '' ThreeTorus.slice

/-- The disjoint union of the 3-torus and a point is not a 3-manifold: the point is open in it,
and a one-point space is not a 3-manifold. -/
theorem not_isTopologicalManifold : ¬ TopManifold.IsTopologicalManifold 3 TorusPointSum :=
  fun h => TopManifold.not_isTopologicalManifold_of_discreteTopology
    (h.of_isOpenEmbedding (IsOpenEmbedding.inr : IsOpenEmbedding (Sum.inr : Unit → TorusPointSum)))

/-- The torus of the disjoint union is a torus: it is homeomorphic to `S¹ × S¹`. -/
theorem nonempty_homeomorph_slice : Nonempty (↥slice ≃ₜ Circle × Circle) := by
  obtain ⟨e⟩ := ThreeTorus.nonempty_homeomorph_slice
  exact ⟨(IsOpenEmbedding.inl.isEmbedding.homeomorphImage ThreeTorus.slice).symm.trans e⟩

/-- The torus of the disjoint union is a surface. -/
theorem isTopologicalManifold_slice : TopManifold.IsTopologicalManifold 2 slice := by
  obtain ⟨e⟩ := nonempty_homeomorph_slice
  exact TopManifold.isTopologicalManifold_torus.of_homeomorph e.symm

/-- The torus of the disjoint union has no boundary points. -/
theorem boundary_slice : TopManifold.boundary 2 slice = ∅ := by
  obtain ⟨e⟩ := nonempty_homeomorph_slice
  rw [← TopManifold.preimage_boundary e, TopManifold.boundary_torus, preimage_empty]

/-- The torus of the disjoint union satisfies the loop condition of incompressibility: a disc
with boundary on it lies in the 3-torus. -/
theorem isLoopIncompressible_slice : IsLoopIncompressible slice :=
  ThreeTorus.isLoopIncompressible_slice.image_of_isOpenEmbedding IsOpenEmbedding.inl
    isClosed_range_inl

/-- The torus of the disjoint union is connected. -/
theorem isConnected_slice : IsConnected slice :=
  ThreeTorus.isConnected_slice.image _ continuous_inl.continuousOn

/-- The torus of the disjoint union is closed in it: it is compact. -/
theorem isClosed_slice : IsClosed slice := by
  obtain ⟨e⟩ := nonempty_homeomorph_slice
  have : CompactSpace slice := e.symm.compactSpace
  exact (isCompact_iff_compactSpace.2 inferInstance).isClosed

/-- The torus of the disjoint union satisfies every clause of incompressibility other than the
one on the ambient space: it is a surface, each of its boundary points (there is none) is a
boundary point of the ambient space, it is closed and connected, it is not a sphere, not a
projective plane and not a disc, and it satisfies the loop condition. -/
theorem slice_clauses :
    TopManifold.IsTopologicalManifold 2 slice ∧
      (∀ x : slice, x ∈ TopManifold.boundary 2 slice →
        (x : TorusPointSum) ∈ TopManifold.boundary 3 TorusPointSum) ∧
      IsClosed slice ∧ IsConnected slice ∧
      ¬ Nonempty (slice ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      (¬ ∃ q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → slice, IsQuotientMap q ∧
        ∀ v w, q v = q w ↔ v = w ∨ v = -w) ∧
      ¬ (Nonempty (slice ≃ₜ closedBall (0 : ℂ) 1) ∧
        (IsBoundaryParallel slice ∨ ∃ x : slice,
          (x : TorusPointSum) ∈ TopManifold.boundary 3 TorusPointSum ∧
            x ∉ TopManifold.boundary 2 slice)) ∧
      IsLoopIncompressible slice := by
  obtain ⟨e⟩ := nonempty_homeomorph_slice
  have hF : Continuous fun x : slice => ((e x).2 : ℂ) :=
    continuous_subtype_val.comp (continuous_snd.comp e.continuous)
  have h0 : ∀ x : slice, ((e x).2 : ℂ) ≠ 0 := fun x => Circle.coe_ne_zero _
  have hno : ¬ ∃ l : slice → ℂ, Continuous l ∧ ∀ x, Complex.exp (l x) = ((e x).2 : ℂ) :=
    not_exists_log_of_circle (c := fun z => e.symm (1, z))
      (e.symm.continuous.comp (continuous_const.prodMk continuous_id))
      fun z => by rw [e.apply_symm_apply]
  refine ⟨isTopologicalManifold_slice, fun x hx => ?_, isClosed_slice, isConnected_slice,
    not_nonempty_homeomorph_sphere_of_not_log hF h0 hno,
    not_exists_antipodal_quotient_of_not_log hF h0 hno,
    fun hd => not_nonempty_homeomorph_closedBall_of_not_log hF h0 hno hd.1,
    isLoopIncompressible_slice⟩
  rw [boundary_slice] at hx
  exact hx.elim

/-- The torus of the disjoint union is not incompressible: the ambient space is not a
3-manifold. -/
theorem not_isIncompressible_slice : ¬ IsIncompressible slice :=
  not_isIncompressible_of_not_isTopologicalManifold not_isTopologicalManifold

end TorusPointSum

end Manifold3
