/-
The universal cover of a capped surface has cusps over its free boundary.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.ArcCapped
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.BoundaryCusp
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.OpenedCover
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.StripLifts

/-!
# Cusps of a capped surface

The free boundary of a capped surface is closed and has finitely many components. If the complement
of the free boundary has an ideal triangulation, its cusps are the components of the part of the
universal cover of the capped surface over the free boundary.

## Main results

* `StatementNotions.OpenModuli.CappedSurface.exists_isCuspedCover`.
-/

open Set Filter Topology Manifold OpenClosedTFT
open scoped ContDiff unitInterval

noncomputable section

universe u

namespace StatementNotions.OpenModuli

namespace CappedSurface

variable {ι : Type} (M : CappedSurface ι)

variable [Finite ι] {S G C ι' : Type*} {E : Type u} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace E]
  [SimplyConnectedSpace E] [Group G] [CircularOrder C] [MulAction G C] [MulAction G E]

/-- **The cusps of the complement of the free boundary** of a capped surface are the components of
the part over the free boundary of the universal cover. -/
theorem exists_isCuspedCover {p : E → {x : M.carrier // x ∉ M.free}} {cusp : C → Filter E}
    (T : FareySet.IdealTriangulation G p cusp ι') {j : S → M.carrier}
    (hj : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ j) (hji : Function.Injective j)
    (hjr : range j = M.opened) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : MulAction G X) (_ : SimplyConnectedSpace X)
      (q : X → M.carrier) (e : E → X) (k : X → C), IsCuspedCover (G := G) p q e j cusp k := by
  have := M.finite_connectedComponents_free
  obtain ⟨X, _, _, _, q, e, h⟩ := exists_isBorderedCover M.isClosed_free
    (fun x hx => hx.1) T.isQuotientCoveringMap
  have hb : M.free ⊆ (𝓡∂ 2).boundary M.carrier := fun x hx => hx.1
  choose k hk using fun x : {x // q x ∈ M.free} => h.existsUnique_cusp T hb x.2
  classical
  obtain ⟨a₀, -⟩ := T.exists_three
  let k' : X → C := fun x => if hx : q x ∈ M.free then k ⟨x, hx⟩ else a₀
  have hk' : ∀ x, q x ∈ M.free → comap e (𝓝 x) ≤ cusp (k' x) := fun x hx => by
    simp only [k', dif_pos hx]
    exact (hk ⟨x, hx⟩).1
  have heq : ∀ x y, q x ∈ M.free → q y ∈ M.free →
      (k' x = k' y ↔ JoinedIn (q ⁻¹' M.free) x y) := fun x y hx hy =>
    h.cusp_eq_iff_joinedIn T M.isClosed_free hb (hk' x hx) (hk' y hy) hx hy
  refine ⟨X, inferInstance, inferInstance, inferInstance, q, e, k', { h with
    isOpenEmbedding_surface := hj.isLocalHomeomorph.isOpenEmbedding_of_injective hji
    mem_iff := fun x => ?_
    isPreconnected := ?_
    comap_le_iff := fun x hx c => ⟨fun hc => ?_, fun hc => hc ▸ hk' x hx⟩
    eq_iff := heq
    exists_eq := fun c => ?_
    bijective_map := M.bijective_map_free hj hji hjr _ }⟩
  · refine ⟨fun hx => ?_, fun hx => M.mapsTo_free hj hjr.le hx⟩
    rw [← hj.preimage_boundary (by simp)]
    exact hx.1
  · rw [hjr]
    exact (M.isPathConnected_cover_opened T.isQuotientCoveringMap.isCoveringMap).isConnected.2
  · exact (h.existsUnique_cusp T hb hx).unique (hk' x hx) hc
  · obtain ⟨x, hx, hxc⟩ := h.exists_comap_nhds_le_cusp T M.isClosed_free hb c
    obtain ⟨F, hF0, hFf, -, hF1⟩ := M.exists_slide_opened
    -- the slide of the point to the surface without half discs, in the universal cover
    obtain ⟨f, hf, hf0⟩ := h.isQuotientCoveringMap.isCoveringMap.exists_path_lifts
      (⟨fun t => F (t, q x), by fun_prop⟩ : C(I, M.carrier)) x (hF0 _)
    have hfq : ∀ t, q (f t) = F (t, q x) := fun t => congrFun hf t
    have hfP : ∀ t, q (f t) ∈ M.free := fun t => hfq t ▸ hFf t _ hx
    obtain ⟨s, hs⟩ : q (f 1) ∈ range j := hjr ▸ hfq 1 ▸ hF1 _
    refine ⟨f 1, s, ?_, hs.symm, ?_⟩
    · rw [← hj.preimage_boundary (by simp), mem_preimage, hs]
      exact (hfP 1).1
    · rw [(h.existsUnique_cusp T hb hx).unique hxc (hk' x hx), heq _ _ (hfP 1) hx]
      exact JoinedIn.symm ⟨⟨f, hf0, rfl⟩, hfP⟩

end CappedSurface

end StatementNotions.OpenModuli
