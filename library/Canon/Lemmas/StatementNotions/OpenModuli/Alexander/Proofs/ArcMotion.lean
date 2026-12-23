/-
Diffeomorphisms of a capped surface that keep a filling system of arcs and one of its arcs.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Alexander.Proofs.BoundaryLifts
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.RigidLift

/-!
# Homeomorphisms that keep a filling system and one of its arcs

A homeomorphism of a capped surface that preserves the orientation, fixes the half discs and keeps
the classes of a filling system of arcs and the class of one of its arcs, with its direction, ends a
motion of the boundary that moves all paths to their images.

## Main results

* `StatementNotions.OpenModuli.CappedSurface.hasMotion_of_map_eq`.
-/

open Set Filter Topology Function Manifold Metric FareySet
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace StatementNotions.OpenModuli.CappedSurface

variable {ι : Type} (M : CappedSurface ι) {r : ℝ} (hr : 1 ≤ r)
include hr

/-- A homeomorphism that fixes the half discs of a radius `r ≥ 1` keeps the free boundary. -/
theorem mapsTo_free_of_fixed {φ : M.carrier ≃ₜ M.carrier}
    (hφ : ∀ i y, ‖y.1‖ ≤ r → φ (M.cap i y) = M.cap i y) : MapsTo φ M.free M.free := by
  refine fun x hx => ⟨?_, fun i u hu h => hx.2 i u hu (φ.injective ((hφ i _ ?_).trans h))⟩
  · have h := TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 2) φ.isOpenEmbedding x
    rw [TopManifold.boundary_eq_modelBoundary] at h
    exact h.2 hx.1
  · rw [norm_edgePoint]
    exact (abs_lt.2 hu).le.trans hr

variable [Finite ι] [ConnectedSpace M.carrier] {E G C ι' : Type*} [TopologicalSpace E]
  [SimplyConnectedSpace E] [Group G] [CircularOrder C] [MulAction G C] [MulAction G E]

/-- **Rigidity of filling systems.** A homeomorphism that fixes the half discs of a radius `r ≥ 1`
and keeps a filling system and the class of one of its arcs ends a motion of the boundary. -/
theorem hasMotion_of_map_eq (hdisc : IsEmpty (M.carrier ≃ₜ closedBall (0 : ℂ) 1))
    {p : E → {x : M.carrier // x ∉ M.free}} {cusp : C → Filter E}
    (T : IdealTriangulation G p cusp ι') {φ : M.carrier ≃ₜ M.carrier}
    (hφ : M.orientation.HomeomorphPreserves M.orientation φ)
    (hcap : ∀ i y, ‖y.1‖ ≤ r → φ (M.cap i y) = M.cap i y) {A : Set (ArcClass M.free)}
    (hA : IsFilling G (cuspPairs p cusp A))
    (hφA : ∀ c, ArcClass.map (φ : C(M.carrier, M.carrier)) (M.mapsTo_free_of_fixed hr hcap) c ∈ A ↔
      c ∈ A)
    {γ : Arcs M.free} {u : Ioo (0 : ℝ) 1 → E} {x y : C} (hu : IsLiftedArc p cusp γ.1 u x y)
    (hγ : (.mk γ : ArcClass M.free) ∈ A) (hxy : x ≠ y)
    (hφγ : ArcClass.map (φ : C(M.carrier, M.carrier)) (M.mapsTo_free_of_fixed hr hcap) (.mk γ) =
      .mk γ) : HasMotion (⋃ i, M.cap i '' {y | ‖y.1‖ ≤ r}) φ := by
  have hb : M.free ⊆ (𝓡∂ 2).boundary M.carrier := fun x hx => hx.1
  have := M.finite_connectedComponents_free
  have hcap' : ∀ i y, ‖y.1‖ ≤ r → φ.symm (M.cap i y) = M.cap i y := fun i y hy =>
    φ.symm_apply_eq.2 (hcap i y hy).symm
  obtain ⟨Ψ, hΨ, hΨG, hΨc⟩ := exists_lift_fixing_cusps M.orientation M.isClosed_free hb T hφ _
    (M.mapsTo_free_of_fixed hr hcap') hA hφA hu hγ hxy hφγ
  obtain ⟨X, _, _, _, q, j, h⟩ := exists_isBorderedCover M.isClosed_free hb T.isQuotientCoveringMap
  obtain ⟨Ψ', hΨ'c, hΨ', hΨ'G, hJ⟩ := h.exists_lift_joinedIn M.isClosed_free hb T
    (φ := (φ : C(M.carrier, M.carrier))) (M.mapsTo_free_of_fixed hr hcap) Ψ.continuous hΨ hΨG
    fun c => (hΨc c).le
  exact M.hasMotion_of_joinedIn hdisc h.isQuotientCoveringMap hΨ'c hΨ' hΨ'G hJ hr hcap

end StatementNotions.OpenModuli.CappedSurface
