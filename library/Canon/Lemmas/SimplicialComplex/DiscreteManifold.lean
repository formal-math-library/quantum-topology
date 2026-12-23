/-
Complexes of points as rational homology manifolds of dimension zero.
-/
import Canon.AlgebraicTopology.Manifold.RationalHomology
import Canon.Lemmas.SimplicialComplex.PointsTopology
import Canon.Lemmas.SingularHomology.TotallyDisconnected

/-!
# Complexes of points as rational homology manifolds

A simplicial complex whose polyhedron is totally disconnected has the local rational homology
of a `0`-manifold at each of its points.  The complex of the points of a set `S` is locally
finite exactly when `S` is discrete, so that it is a rational homology `0`-manifold exactly when
`S` is discrete, and an oriented one exactly when `S` is finite.
-/

namespace Geometry.SimplicialComplex

variable {E : Type} [AddCommGroup E] [Module ℝ E]

/-- A finite complex has an orientation in dimension `0`, for every order of its vertices: every
`0`-chain is a cycle. -/
theorem nonempty_cycleOrientation_zero {K : SimplicialComplex ℝ E} [LinearOrder K.vertices]
    (hK : K.faces.Finite) : Nonempty (K.CycleOrientation 0) := by
  refine ⟨⟨hK, fun _ => 1, ?_⟩⟩
  have h : (K.abstractComplex.simplicialChainComplex ℤ).d 0 (0 - 1) = 0 :=
    (K.abstractComplex.simplicialChainComplex ℤ).shape _ _ (by simp)
  rw [h]
  rfl

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]

/-- A complex whose polyhedron is totally disconnected has the local rational homology of a
`0`-manifold at each of its points. -/
theorem isRationalManifoldPoint_zero_of_totallyDisconnectedSpace (K : SimplicialComplex ℝ E)
    [TotallyDisconnectedSpace K.space] {x : E} (hx : x ∈ K.space) :
    K.IsRationalManifoldPoint x 0 :=
  TopCat.nonempty_iso_and_forall_isZero_relativeSingularHomology_of_totallyDisconnectedSpace
    ℚ K.space hx

variable (S : Set E)

/-- The complex of the points of `S` is locally finite exactly when `S` is discrete. -/
theorem isLocallyFinite_ofPoints_iff : (ofPoints S).IsLocallyFinite ↔ DiscreteTopology S :=
  locallyFinite_ofPoints_iff S

/-- The complex of the points of `S` is a rational homology `0`-manifold exactly when `S` is
discrete. -/
theorem isRationalHomologyManifold_ofPoints_zero_iff :
    (ofPoints S).IsRationalHomologyManifold 0 ↔ DiscreteTopology S := by
  constructor
  · exact fun h => (isLocallyFinite_ofPoints_iff S).1 h.locallyFinite
  · intro h
    have := (discreteTopology_space_ofPoints_iff S).2 h
    exact ⟨(isLocallyFinite_ofPoints_iff S).2 h, fun x hx =>
      isRationalManifoldPoint_zero_of_totallyDisconnectedSpace _ hx⟩

/-- The complex of the points of `S` is an oriented rational homology `0`-manifold exactly when
`S` is finite. -/
theorem isOrientedRationalHomologyManifold_ofPoints_zero_iff :
    (ofPoints S).IsOrientedRationalHomologyManifold 0 ↔ S.Finite := by
  constructor
  · rintro ⟨-, inst, ⟨o⟩⟩
    exact (finite_faces_ofPoints_iff S).1 o.finite
  · intro h
    have := h.to_subtype
    obtain ⟨o, -⟩ := exists_wellFoundedLT (ofPoints S).vertices
    exact ⟨(isRationalHomologyManifold_ofPoints_zero_iff S).2 inferInstance, o,
      nonempty_cycleOrientation_zero ((finite_faces_ofPoints_iff S).2 h)⟩

/-- The complex of the points `1 / (k + 1)` and `0` of the real line has the local rational
homology of a `0`-manifold at each of its points. -/
theorem isRationalManifoldPoint_ofPoints_harmonicPoints {x : ℝ} (hx : x ∈ harmonicPoints) :
    (ofPoints harmonicPoints).IsRationalManifoldPoint x 0 := by
  have := (totallyDisconnectedSpace_space_ofPoints_iff harmonicPoints).2 inferInstance
  exact isRationalManifoldPoint_zero_of_totallyDisconnectedSpace _
    ((space_ofPoints harmonicPoints).symm ▸ hx)

end Geometry.SimplicialComplex
