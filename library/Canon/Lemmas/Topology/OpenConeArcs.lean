import Canon.Topology.Stratified.OpenCone
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# The arcs at the point of an open cone

The one-dimensional stratum of the open cone on a filtered space has one connected component for
each point of a discrete zero-dimensional stratum of the base.
-/

namespace PointedOpenCone

open Set Topology

/-- The connected components of a product of a discrete space and a connected one. -/
theorem natCard_components_prod (D I : Type*) [TopologicalSpace D] [DiscreteTopology D]
    [TopologicalSpace I] [ConnectedSpace I] :
    Nat.card (ConnectedComponents (D × I)) = Nat.card D := by
  let f : ConnectedComponents (D × I) → D :=
    (continuous_fst : Continuous (Prod.fst : D × I → D)).connectedComponentsLift
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_, fun d => ?_⟩)
  · rintro ⟨d, a⟩ ⟨d', b⟩ (h : d = d')
    subst h
    refine ConnectedComponents.coe_eq_coe'.2 ?_
    exact ((isPreconnected_range (continuous_const.prodMk continuous_id :
      Continuous fun c : I => (d, c))).subset_connectedComponent ⟨b, rfl⟩) ⟨a, rfl⟩
  · exact ⟨ConnectedComponents.mk (d, Classical.arbitrary I), rfl⟩

theorem natCard_components_congr {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₜ B) : Nat.card (ConnectedComponents A) = Nat.card (ConnectedComponents B) :=
  Nat.card_congr
    { toFun := e.continuous.connectedComponentsMap
      invFun := e.symm.continuous.connectedComponentsMap
      left_inv := fun x => by
        obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe x
        exact congrArg ConnectedComponents.mk (e.symm_apply_apply a)
      right_inv := fun x => by
        obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe x
        exact congrArg ConnectedComponents.mk (e.apply_symm_apply b) }

/-- The arcs at the cone point are as many as the vertices of the base. -/
theorem natCard_arcs {X : Type*} [TopologicalSpace X] (s : ℕ → Set X)
    [DiscreteTopology (Set.filtrationStratum s 0)] :
    Nat.card (ConnectedComponents (Set.filtrationStratum (PointedOpenCone.skeleton s) 1)) =
      Nat.card (Set.filtrationStratum s 0) := by
  have : ConnectedSpace (Ioo (0 : ℝ) 1) :=
    Subtype.connectedSpace ((convex_Ioo _ _).isConnected (nonempty_Ioo.2 one_pos))
  rw [natCard_components_congr (stratumHomeomorph s 0), natCard_components_prod]

end PointedOpenCone
