/-
Lemmas only: the signs of the closed components of curves with a band or a hole.
-/
import Canon.Lemmas.BareCurves.Node.Change
import Canon.Lemmas.BareCurves.ValueChange

/-!
# The signs of closed components near a node

A band joins boundary points of a curve, so it changes no closed component.  A hole may open in a
closed component, which then no longer counts.

## Main results

* `SkeinsOnBranes.NodeSigns.finprod_closedSign_band`,
  `SkeinsOnBranes.NodeSigns.finprod_closedSign_hole`: the products of the signs of the closed
  components.
-/

open BareCurves Set SkeinCount
open scoped Manifold

namespace SkeinsOnBranes.NodeSigns

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {M : Type} {i : M → X} {J : ℝ → EndoField E X} {t₀ : ℝ}
  {u : BareMap (range i)} {r : ℝ}

/-- The points of a component have one sign. -/
private theorem closedSign_eq_of_mem {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] {p q : S} (h : q ∈ connectedComponent p) :
    closedSign q = closedSign p := by
  rw [closedSign, closedSign, connectedComponent_eq h]

/-- The signs after a change of the surface. -/
private theorem finprod_eq_of_isChange {S S' : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] [CompactSpace S]
    [TopologicalSpace S'] [ChartedSpace (EuclideanHalfSpace 2) S'] [BorderedRiemannSurface S']
    {D N : Set S} {φ : S → S'} (h : IsChange D N φ) :
    ∏ᶠ K : ConnectedComponents S', closedSign (Quotient.out K) =
      ∏ᶠ K ∈ closedComponents N, closedSign (Quotient.out K) :=
  (h.finprod_eq (fun _ _ => closedSign_eq_of_mem) fun _ hy => if_pos hy).trans
    (finprod_mem_congr rfl fun _ hK => h.closedSign_eq hK)

/-- Only the components without boundary count. -/
private theorem finprod_eq_closedComponents (S : Type) [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] :
    ∏ᶠ K : ConnectedComponents S, closedSign (Quotient.out K) =
      ∏ᶠ K ∈ closedComponents (∅ : Set S), closedSign (Quotient.out K) := by
  rw [← finprod_mem_univ]
  refine finprod_mem_inter_mulSupport_eq _ _ _ (Set.ext fun K => ⟨fun hK => ⟨?_, hK.2⟩,
    fun hK => ⟨trivial, hK.2⟩⟩)
  refine disjoint_left.2 fun q hq hq' => hK.2 (if_pos ⟨q, hq, hq'.resolve_right (notMem_empty q)⟩)

/-- **A band** changes no closed component. -/
theorem finprod_closedSign_band (B : Band J i t₀ u) (hr : r ∈ Ioo 0 (B.radius ^ 2)) :
    ∏ᶠ K : ConnectedComponents (B.curve r).carrier, closedSign (Quotient.out K) =
      ∏ᶠ K : ConnectedComponents u.carrier, closedSign (Quotient.out K) := by
  rw [finprod_eq_of_isChange (B.isChange hr), finprod_eq_closedComponents, closedComponents,
    closedComponents, B.closedPart_ends]

/-- **A hole** takes away the sign of the component in which it opens, if this is closed. -/
theorem finprod_closedSign_hole (B : Hole J i t₀ u) (hr : r ∈ Ioo 0 (B.radius ^ 2)) :
    closedSign (B.disc 0) *
        ∏ᶠ K : ConnectedComponents (B.curve r).carrier, closedSign (Quotient.out K) =
      ∏ᶠ K : ConnectedComponents u.carrier, closedSign (Quotient.out K) := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) u.carrier
  have : Finite (ConnectedComponents u.carrier) := finite_of_compact_of_discrete
  rw [finprod_eq_of_isChange (B.isChange hr), finprod_eq_closedComponents]
  set N := B.disc '' Metric.ball 0 B.radius
  set K₀ := ConnectedComponents.mk (B.disc 0)
  have hmem : Quotient.out K₀ ∈ connectedComponent (B.disc 0) :=
    ConnectedComponents.coe_eq_coe'.1 (Quotient.out_eq K₀)
  have hN (K : ConnectedComponents u.carrier) :
      K ∈ closedComponents N ↔ K ∈ closedComponents ∅ ∧ K ≠ K₀ := by
    refine B.mem_closedPart_iff.trans (and_congr .rfl (not_congr ?_))
    rw [← ConnectedComponents.coe_eq_coe', eq_comm]
    exact (congrArg (· = K₀) (Quotient.out_eq K)).to_iff
  by_cases hp : K₀ ∈ closedComponents ∅
  · have h1 : closedComponents ∅ = insert K₀ (closedComponents N) := by
      ext K
      rw [mem_insert_iff, hN]
      by_cases h : K = K₀
      · simp [h, hp]
      · simp [h]
    rw [h1, finprod_mem_insert _ (fun h => ((hN _).1 h).2 rfl) (toFinite _),
      closedSign_eq_of_mem hmem]
  · have h1 : closedComponents N = closedComponents ∅ := Set.ext fun K => (hN K).trans
      (and_iff_left_of_imp fun hK h => hp (h ▸ hK))
    obtain ⟨q, hq, hq' | hq'⟩ := not_disjoint_iff.1 hp
    · rw [h1, show closedSign (B.disc 0) = 1 from
        if_pos ⟨q, connectedComponent_eq hmem ▸ hq, hq'⟩, one_mul]
    · exact hq'.elim

end SkeinsOnBranes.NodeSigns
