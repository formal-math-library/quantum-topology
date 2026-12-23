import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CompactSideTopology
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.Induction
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.SideManifold
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.SurfaceTree
import Canon.Other.Proofs.Lemmas.Topology.CoveringHomotopy
import Canon.Other.Proofs.Lemmas.Topology.UniversalCover

/-!
# Sides with covers exhausted by balls have no second homotopy

In a space exhausted by balls the image of a cube lies in a ball, so its higher homotopy groups
are trivial, and so are those of a space that it covers.

## Main results

* `Canon.subsingleton_homotopyGroup_of_isBallExhausted`
* `Canon.Chartwise.HasBallCovers.subsingleton_piTwo`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff Topology.Homotopy

namespace Canon

/-- The homotopy groups of a space exhausted by balls are trivial. -/
theorem subsingleton_homotopyGroup_of_isBallExhausted {V : Type*} [TopologicalSpace V] {n : ℕ}
    (hV : IsBallExhausted n (univ : Set V)) {N : Type*} (v : V) :
    Subsingleton (HomotopyGroup N V v) := by
  refine ⟨fun p q => Quotient.inductionOn₂ p q fun p q => Quotient.sound ?_⟩
  obtain ⟨b, hb, -, hC⟩ := hV (range p.1 ∪ range q.1) (subset_univ _)
    ((isCompact_range p.1.continuous).union (isCompact_range q.1.continuous))
  let β := hb.toHomeomorph
  let P : C(_, closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    (β.symm : C(range b, _)).comp
      ⟨fun y => ⟨p.1 y, hC (Or.inl (mem_range_self y))⟩, p.1.continuous.subtype_mk _⟩
  let Q : C(_, closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    (β.symm : C(range b, _)).comp
      ⟨fun y => ⟨q.1 y, hC (Or.inr (mem_range_self y))⟩, q.1.continuous.subtype_mk _⟩
  have hP : ∀ y, b (P y) = p.1 y := fun y => congrArg Subtype.val (β.apply_symm_apply _)
  have hQ : ∀ y, b (Q y) = q.1 y := fun y => congrArg Subtype.val (β.apply_symm_apply _)
  refine ⟨{
    toFun := fun z => b ⟨(1 - (z.1 : ℝ)) • (P z.2).1 + (z.1 : ℝ) • (Q z.2).1,
      convex_closedBall _ _ (P z.2).2 (Q z.2).2 (by linarith [z.1.2.2]) z.1.2.1 (by ring)⟩
    continuous_toFun := hb.continuous.comp (Continuous.subtype_mk (by fun_prop) _)
    map_zero_left := fun y => (congrArg b (Subtype.ext (by simp))).trans (hP y)
    map_one_left := fun y => (congrArg b (Subtype.ext (by simp))).trans (hQ y)
    prop' := fun t y hy => ?_ }⟩
  have h : P y = Q y := hb.injective (by rw [hP, hQ, p.2 y hy, q.2 y hy])
  refine Eq.trans ?_ (hP y)
  exact congrArg b (Subtype.ext (by simp [h, ← add_smul]))

namespace Chartwise

variable {N : Type} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {h : N → ℝ}

/-- A connected compact side whose universal cover is exhausted by balls has no second
homotopy. -/
theorem HasBallCovers.subsingleton_piTwo (hb : HasBallCovers h) (hh : IsCompactSide h)
    (hc : IsConnected {x | 0 ≤ h x}) (x : {x // 0 ≤ h x}) :
    Subsingleton (π_ 2 {x // 0 ≤ h x} x) := by
  obtain ⟨cs, hM, -⟩ := hh.exists_sideManifold
  let := cs
  have := hM
  have : LocallyPathConnectedSpace {x // 0 ≤ h x} := hh.locallyPathConnectedSpace
  have : ConnectedSpace {x // 0 ≤ h x} := isConnected_iff_connectedSpace.1 hc
  have : PathConnectedSpace {x // 0 ≤ h x} :=
    pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨V, _, p, hp, hps, hV, -⟩ :=
    exists_simplyConnected_covering (X := {x // 0 ≤ h x})
      (exists_nhds_loops_nullhomotopic_of_model (𝓡∂ 3))
  obtain ⟨e, rfl⟩ := hps x
  let φ := Homeomorph.setCongr (((connectedComponentIn_subset _ _).antisymm
    (hc.isPreconnected.subset_connectedComponentIn (p e).2 subset_rfl)).symm :
      {y | 0 ≤ h y} = connectedComponentIn {y | 0 ≤ h y} (p e).1)
  have := subsingleton_homotopyGroup_of_isBallExhausted
    (hb (p e).1 (p e).2 V (φ ∘ p) (isUniversalCover_homeomorph_comp ⟨hp, hps, hV⟩ φ))
    (N := Fin 2) e
  exact hp.subsingleton_homotopyGroup le_rfl e

end Chartwise

end Canon

end
