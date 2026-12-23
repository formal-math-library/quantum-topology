/-
Lemmas only: the sign of the closed components of a curve.
-/
import Canon.Lemmas.BareCurves.ClosedSigns
import Canon.Lemmas.FurtherProofs.OoguriVafa.ClosedSign

/-!
# The sign of the closed components of a curve

The weight of a rigid holomorphic curve has the factor `(-1) ^ (χ / 2)`, where `χ` is the Euler
characteristic of the union of its closed components.

## Main results

* `SkeinsOnBranes.NodeSigns.sign_eq_closedSign`: it is the factor in `IsTotalCount`.
* `SkeinsOnBranes.NodeSigns.sign_eq_finprod`: it is the product of `(-1) ^ (g - 1)` over the closed
  components, of genus `g`.
* `SkeinsOnBranes.NodeSigns.sign_of_genus`, `SkeinsOnBranes.NodeSigns.sign_eq_one`: its value for a
  closed surface of genus `g`, and without closed components.
-/

open AlgebraicTopology FurtherProofs.OoguriVafa Set SkeinCount
open scoped ContDiff Manifold

namespace SkeinsOnBranes.NodeSigns

/-- The points whose component has no boundary. -/
private theorem setOf_subset_interior (S : Type) [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] : {p : S | connectedComponent p ⊆ (𝓡∂ 2).interior S} =
      {p | Disjoint (connectedComponent p) ((𝓡∂ 2).boundary S)} := by
  ext p
  rw [mem_ofPred, mem_ofPred, ← ModelWithCorners.compl_boundary, subset_compl_iff_disjoint_right]

/-- **The factor of the closed components** of a bare map is that in `IsTotalCount`. -/
theorem sign_eq_closedSign {X : Type} [TopologicalSpace X] {L : Set X} (u : BareMap L) :
    (-1) ^ (eulerCharacteristic
      {p : u.carrier | connectedComponent p ⊆ (𝓡∂ 2).interior u.carrier} / 2) =
        IsTotalCount.closedSign u := by
  rw [setOf_subset_interior, closedSign_eq_finprod, BareCurves.finprod_closedSign]

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- **The factor is a product**: a closed component of genus `g` has the sign `(-1) ^ (g - 1)`. -/
theorem sign_eq_finprod [CompactSpace S] [BorderedRiemannSurface S] {g : ConnectedComponents S → ℤ}
    (hg : ∀ c, Disjoint (ConnectedComponents.mk ⁻¹' {c}) ((𝓡∂ 2).boundary S) →
      eulerCharacteristic ↥(ConnectedComponents.mk ⁻¹' {c}) = 2 - 2 * g c) :
    ((-1) ^ (eulerCharacteristic {p : S | connectedComponent p ⊆ (𝓡∂ 2).interior S} / 2) : ℤˣ) =
      ∏ᶠ (c) (_ : Disjoint (ConnectedComponents.mk ⁻¹' {c}) ((𝓡∂ 2).boundary S)),
        (-1) ^ (g c - 1) := by
  classical
  rw [setOf_subset_interior, ← BareCurves.finprod_closedSign]
  refine finprod_congr fun c => ?_
  have h : connectedComponent (Quotient.out c) = ConnectedComponents.mk ⁻¹' {c} :=
    connectedComponents_preimage_singleton.symm.trans
      (congrArg (fun c => ConnectedComponents.mk ⁻¹' {c}) (Quotient.out_eq c))
  rw [BareCurves.closedSign, h, finprod_eq_if]
  by_cases hc : Disjoint (ConnectedComponents.mk ⁻¹' {c}) ((𝓡∂ 2).boundary S)
  · rw [if_neg (not_nonempty_iff_eq_empty.2 hc.inter_eq), hg c hc, if_pos hc,
      show (2 - 2 * g c) / 2 = -(g c - 1) by omega, zpow_neg, Int.units_inv_eq_self]
  · rw [if_pos (not_disjoint_iff_nonempty_inter.1 hc), if_neg hc]

/-- **The factor of a closed surface** of genus `g` is `(-1) ^ (g - 1)`. -/
theorem sign_of_genus (hS : (𝓡∂ 2).boundary S = ∅) {g : ℤ}
    (hg : eulerCharacteristic S = 2 - 2 * g) :
    ((-1) ^ (eulerCharacteristic {p : S | connectedComponent p ⊆ (𝓡∂ 2).interior S} / 2) : ℤˣ) =
      (-1) ^ (g - 1) := by
  have h : {p : S | connectedComponent p ⊆ (𝓡∂ 2).interior S} = univ := by
    simp [← ModelWithCorners.compl_boundary, hS]
  rw [h, eulerCharacteristic_eq_of_homeomorph (Homeomorph.Set.univ _), hg,
    show (2 - 2 * g) / 2 = -(g - 1) by omega, zpow_neg, Int.units_inv_eq_self]

/-- **Without closed components** the factor is `1`. -/
theorem sign_eq_one (hS : ∀ p : S, ∃ q ∈ connectedComponent p, q ∈ (𝓡∂ 2).boundary S) :
    ((-1) ^ (eulerCharacteristic {p : S | connectedComponent p ⊆ (𝓡∂ 2).interior S} / 2) : ℤˣ) =
      1 := by
  have h : IsEmpty {p : S | connectedComponent p ⊆ (𝓡∂ 2).interior S} :=
    ⟨fun ⟨p, hp⟩ => (hS p).elim fun q hq => disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary
      (hp hq.1) hq.2⟩
  rw [eulerCharacteristic_of_isEmpty, Int.zero_ediv, zpow_zero]

end SkeinsOnBranes.NodeSigns
