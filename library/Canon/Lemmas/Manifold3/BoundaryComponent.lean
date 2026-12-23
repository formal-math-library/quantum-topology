/-
Components of the boundary of a 3-manifold: tori in the boundary, homeomorphisms, the solid torus.
-/
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Topology.SolidTorusExtension
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Components of the boundary of a 3-manifold

A boundary component of a space `N`, seen as a manifold of dimension `n`, is a set of the form
`connectedComponentIn (TopManifold.boundary n N) x` for a boundary point `x`. Nothing here refers
to Dehn filling.

* `Manifold3.exists_eq_component_image`: homeomorphisms carry boundary components to boundary
  components.
* `Manifold3.exists_eq_component_of_torus`: the image of a continuous injective map of the torus
  into the boundary of a Hausdorff space, seen as a 3-manifold, is a component of the boundary:
  by invariance of domain an embedded closed surface in a surface is open, so that it is a union
  of components.
* `Manifold3.torusToSolidTorus`: the inclusion of the torus `S¹ × S¹` as the boundary torus
  `∂D² × S¹` of the solid torus `D² × S¹`; it is an embedding onto the set `‖z‖ = 1`.
* `Manifold3.exists_eq_component_solidTorus`: the boundary torus `∂D² × S¹` of the solid torus
  `D² × S¹` is a component of its boundary.
-/

open Set Topology Metric

namespace Manifold3

/-- A homeomorphism carries the components of the boundary of a space, seen as a manifold of
dimension `n`, to components of the boundary of its image. -/
theorem exists_eq_component_image {n : ℕ} [NeZero n] {N N' : Type*} [TopologicalSpace N]
    [TopologicalSpace N']
    (e : N ≃ₜ N') {S : Set N}
    (h : ∃ x ∈ TopManifold.boundary n N, S = connectedComponentIn (TopManifold.boundary n N) x) :
    ∃ y ∈ TopManifold.boundary n N',
      e '' S = connectedComponentIn (TopManifold.boundary n N') y := by
  obtain ⟨x, hx, rfl⟩ := h
  refine ⟨e x, ?_, ?_⟩
  · rw [← TopManifold.image_boundary e]
    exact Set.mem_image_of_mem e hx
  · rw [e.image_connectedComponentIn hx, TopManifold.image_boundary e]

/-- The torus `S¹ × S¹` is connected. -/
theorem connectedSpace_torus : ConnectedSpace (Circle × Circle) := by
  have h2 : ConnectedSpace Circle := by
    have : IsConnected (sphere (0 : ℂ) 1) :=
      isConnected_sphere (by simp [Complex.rank_real_complex]) 0 zero_le_one
    exact isConnected_iff_connectedSpace.mp this
  infer_instance

/-- **An embedded torus in the boundary of a 3-manifold is a component of the boundary.** If a
continuous injective map of the torus `S¹ × S¹` into a Hausdorff space `N` takes its values in
the boundary of `N`, seen as a 3-manifold, then its image is the connected component, in the
boundary, of each of its points. -/
theorem exists_eq_component_of_torus {N : Type*} [TopologicalSpace N] [T2Space N]
    {φ : Circle × Circle → N} (hφ : Continuous φ) (hinj : Function.Injective φ)
    (hsub : range φ ⊆ TopManifold.boundary 3 N) :
    ∃ x ∈ TopManifold.boundary 3 N,
      range φ = connectedComponentIn (TopManifold.boundary 3 N) x := by
  have := connectedSpace_torus
  -- the map into the boundary, as a subspace
  let ψ : Circle × Circle → TopManifold.boundary 3 N := fun p => ⟨φ p, hsub (mem_range_self p)⟩
  have hψ : Continuous ψ := hφ.subtype_mk _
  have hψi : Function.Injective ψ := fun p q h => hinj (congrArg Subtype.val h)
  -- by invariance of domain it is an open map
  have hopen : IsOpenMap ψ :=
    Brouwer.isOpenMap_of_continuous_of_injective (E := EuclideanSpace ℝ (Fin 2))
      (F := EuclideanSpace ℝ (Fin 2)) rfl (ι := id) continuous_id Function.injective_id
      TopManifold.exists_chart_circle_prod_circle
      (fun q => TopManifold.exists_chart_boundary (n := 2) q) hψ hψi
  have hclopen : IsClopen (range ψ) := ⟨(isCompact_range hψ).isClosed, hopen.isOpen_range⟩
  have hconn : IsConnected (range ψ) := isConnected_range hψ
  have hx : φ (1, 1) ∈ TopManifold.boundary 3 N := hsub (mem_range_self _)
  refine ⟨φ (1, 1), hx, ?_⟩
  rw [connectedComponentIn_eq_image hx]
  have hcomp : connectedComponent (⟨φ (1, 1), hx⟩ : TopManifold.boundary 3 N) = range ψ :=
    Subset.antisymm (hclopen.connectedComponent_subset (mem_range_self ((1, 1) : Circle × Circle)))
      (hconn.isPreconnected.subset_connectedComponent
        (mem_range_self ((1, 1) : Circle × Circle)))
  rw [hcomp]
  ext y
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨ψ p, mem_range_self p, rfl⟩
  · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
    exact ⟨p, rfl⟩

/-- The inclusion of the torus `S¹ × S¹` as the boundary `∂D² × S¹` of the solid torus
`D² × S¹`. -/
def torusToSolidTorus (p : Circle × Circle) : closedBall (0 : ℂ) 1 × Circle :=
  (SolidTorusExtension.circleToDisc p.1, p.2)

/-- The inclusion of the torus into the solid torus is an embedding. -/
theorem isEmbedding_torusToSolidTorus : IsEmbedding torusToSolidTorus := by
  have h : IsEmbedding SolidTorusExtension.circleToDisc :=
    (IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : Circle → ℂ)).codRestrict _ _
  exact h.prodMap IsEmbedding.id

/-- The image of the torus in the solid torus `D² × S¹` is the boundary torus `∂D² × S¹`. -/
theorem range_torusToSolidTorus :
    range torusToSolidTorus = {x : closedBall (0 : ℂ) 1 × Circle | ‖(x.1 : ℂ)‖ = 1} := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact p.1.norm_coe
  · intro hx
    exact ⟨(SolidTorusExtension.toCircle (x.1 : ℂ) hx, x.2), rfl⟩

/-- The boundary torus `∂D² × S¹` of the solid torus `D² × S¹` is a component of the boundary of
the solid torus: it is the whole boundary, and it is connected. -/
theorem exists_eq_component_solidTorus :
    ∃ x ∈ TopManifold.boundary 3 (closedBall (0 : ℂ) 1 × Circle),
      {x : closedBall (0 : ℂ) 1 × Circle | ‖(x.1 : ℂ)‖ = 1} =
        connectedComponentIn (TopManifold.boundary 3 (closedBall (0 : ℂ) 1 × Circle)) x := by
  rw [← range_torusToSolidTorus]
  exact exists_eq_component_of_torus isEmbedding_torusToSolidTorus.continuous
    isEmbedding_torusToSolidTorus.injective
    (by rw [range_torusToSolidTorus, TopManifold.boundary_solidTorus])

end Manifold3
