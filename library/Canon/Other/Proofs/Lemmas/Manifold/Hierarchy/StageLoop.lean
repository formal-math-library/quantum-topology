import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.LevelSurface
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.Induction
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.SideComponent
import Canon.Other.Proofs.Lemmas.Manifold.Open.Submanifold
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SphereClassification
import Canon.Other.Proofs.Lemmas.Topology.CircleMapLoop

/-!
# A stage has an essential loop

A component of the edge of a stage is a closed surface that is no sphere, so not simply
connected, and a loop of it that is not null there is not null in the stage, as the edge is
injective.

## Main results

* `Canon.Chartwise.IsStage.exists_not_nullhomotopic`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon.Chartwise

variable {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {O : Set N} {k : N → ℝ}

/-- A stage has a loop that is not null-homotopic in it. -/
theorem IsStage.exists_not_nullhomotopic (hs : IsStage O k) :
    ∃ γ : C(Circle, {x | 0 ≤ k x}), ¬ γ.Nullhomotopic := by
  by_contra! hall
  obtain ⟨x, hx⟩ := hs.nonempty_edge
  have hk := hs.isCompactSide
  have hz : IsCompact {y | k y = 0} := hk.isCompact_zeros
  have := isCompact_iff_compactSpace.1 hz
  have hZ := isTopologicalManifoldWithBoundary_zeros hk.contMDiff hk.regular hz
  set X := ↥{y | k y = 0}
  let x₀ : X := ⟨x, hx⟩
  set Y := connectedComponent x₀
  have := hZ.locallyPathConnectedSpace
  have hYo : IsOpen Y := isOpen_connectedComponent
  have hY := hZ.of_isOpenEmbedding hYo.isOpenEmbedding_subtypeVal
  have hYb : manifoldInterior 2 Y = univ := compl_empty_iff.1 <| by
    ext y
    rw [← manifoldBoundary, mem_manifoldBoundary_iff_of_isOpenEmbedding
        hYo.isOpenEmbedding_subtypeVal y |>.symm,
      show manifoldBoundary 2 X = ∅ from manifoldBoundary_zeros_eq_empty hk.contMDiff hk.regular]
    simp
  have : CompactSpace Y := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have : ConnectedSpace Y := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have := hY.locallyPathConnectedSpace
  have : PathConnectedSpace Y := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : SimplyConnectedSpace Y := simply_connected_iff_loops_nullhomotopic.2
    ⟨inferInstance, fun a p => homotopic_refl_of_nullhomotopic_circleCurve <| by
      set K := connectedComponentIn {y | k y = 0} x
      have hK : ∀ b : Y, ((b : X) : N) ∈ K := fun b =>
        (connectedComponentIn_eq_image (show x ∈ {y | k y = 0} from hx)).ge ⟨b, b.2, rfl⟩
      have hb : ∀ y : K, k y = 0 := fun y => connectedComponentIn_subset {y | k y = 0} x y.2
      let γK : C(Circle, K) :=
        ⟨fun z => ⟨((p.circleCurve z : X) : N), hK _⟩, (continuous_subtype_val.comp
          (continuous_subtype_val.comp p.circleCurve.continuous)).subtype_mk _⟩
      let γS : C(Circle, {y | 0 ≤ k y}) :=
        ⟨fun z => ⟨γK z, (hb (γK z)).ge⟩, (continuous_subtype_val.comp γK.continuous).subtype_mk _⟩
      have hnull := (hs.hasInjectiveEdge.discsRetreat.component ⟨x, rfl⟩).nullhomotopic γK γS
        (fun z => rfl) (hall γS)
      have hKY : ∀ y : K, (⟨y, hb y⟩ : X) ∈ Y := fun y => by
        obtain ⟨b, hb', hby⟩ :=
          (connectedComponentIn_eq_image (show x ∈ {y | k y = 0} from hx)).le y.2
        rwa [← show b = (⟨y, hb y⟩ : X) from Subtype.ext hby]
      let i : C(K, Y) := ⟨fun y => ⟨⟨y, hb y⟩, hKY y⟩,
        (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
      rw [show p.circleCurve = i.comp γK from ContinuousMap.ext fun z => rfl]
      exact hnull.comp_right i⟩
  obtain ⟨φ⟩ := nonempty_homeomorph_sphere_of_simplyConnected hYb
  exact (hs.not_sphere x hx).false (((Homeomorph.setCongr
    (connectedComponentIn_eq_image (show x ∈ {y | k y = 0} from hx))).trans
      (IsEmbedding.subtypeVal.homeomorphImage Y).symm).trans φ)

end Canon.Chartwise

end
