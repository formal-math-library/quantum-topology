/-
The order of arcs in a connected surface with ends.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.ExceptionalType
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.NextArc
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.Proofs.Connected
import Canon.Lemmas.Topology.HomotopyEquivPathConnected

/-!
# The order of arcs in a surface with ends

Let a connected surface with ends be neither a disc with at most two ends nor an annulus. Disjoint
arcs that cut it into pieces with at least three arcs are not constant, and their order along the
boundary is determined by their classes.

## Main results

* `StatementNotions.OpenModuli.IsEnds.mk_arc_notMem_constantArcs`: the arcs are not constant.
* `StatementNotions.OpenModuli.IsEnds.follows_of_mk_eq`: the order of the arcs.
-/

open Set Function Topology FareySet Manifold OpenClosedTFT
open scoped ContDiff unitInterval

noncomputable section

namespace StatementNotions.OpenModuli.IsEnds

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [ConnectedSpace S] {ι : Type} [Finite ι] {R : ℝ}
  {o : Manifold.Orientation (𝓡∂ 2) S} {e : ι → EuclideanHalfSpace 2 → S} (h : IsEnds R o e)
  (hR : 1 < R) (hb : ((𝓡∂ 2).boundary S).Nonempty)
  (hS : ¬ (SimplyConnectedSpace S ∧ Nat.card ι ≤ 2 ∨ Nonempty (S ≃ₜ Circle × I)))

include h hR hb hS

/-- The surface with its ends closed has a universal cover with cusps. -/
theorem exists_cusps : ∃ (M : CappedSurface ι) (j : S → M.carrier),
    IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ j ∧ o.Preserves M.orientation j ∧
    ∃ (G C E X ι' : Type) (_ : Group G) (_ : CircularOrder C) (_ : MulAction G C)
      (_ : TopologicalSpace E) (_ : MulAction G E) (_ : SimplyConnectedSpace E)
      (_ : TopologicalSpace X) (_ : MulAction G X) (_ : SimplyConnectedSpace X)
      (p : E → {x : M.carrier // x ∉ M.free}) (q : X → M.carrier) (e : E → X)
      (cusp : C → Filter E) (k : X → C) (_ : IdealTriangulation G p cusp ι'),
      IsCuspedCover (G := G) p q e j cusp k := by
  obtain ⟨c, hc, hcR⟩ := exists_between hR
  obtain ⟨M, j, hj, hji, hjo, hjr, -⟩ := h.exists_cappedSurface hc hcR
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) S
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : PathConnectedSpace M.carrier := by
    obtain ⟨e⟩ := M.nonempty_homotopyEquiv_opened (W := univ) fun _ _ _ _ _ _ => mem_univ _
    have h := (hj.isLocalHomeomorph.isOpenEmbedding_of_injective hji).isEmbedding.toHomeomorph
    rw [hjr, ← inter_univ M.opened] at h
    exact ((Homeomorph.Set.univ _).symm.toHomotopyEquiv.trans
      (e.symm.trans h.symm.toHomotopyEquiv)).pathConnectedSpace
  obtain ⟨x, hx⟩ := hb
  exact ⟨M, j, hj, hjo, CappedSurface.exists_cusps ⟨j x, by
    rwa [← mem_preimage, hj.preimage_boundary (by simp)]⟩ (fun hex => hS
      (CappedSurface.simplyConnectedSpace_or_annulus hj hji hjr hex)) hj hji hjr⟩

variable {κ κ' : Type} [Finite κ] [Finite κ'] {l : κ → Strip S} {δ : I} (hl : IsPolygonal l δ)

include hl

/-- **Arcs between pieces with at least three arcs** are not constant. -/
theorem mk_arc_notMem_constantArcs (k : κ) :
    .mk (l k).arc ∉ constantArcs ((𝓡∂ 2).boundary S) := by
  obtain ⟨M, j, hj, -, G, C, E, X, ι, _, _, _, _, _, _, _, _, _, p, q, e, cusp, k, T, h⟩ :=
    h.exists_cusps hR hb hS
  rw [h.mem_constantArcs_iff T]
  rintro ⟨x, hx⟩
  obtain ⟨l', -, h0, h1⟩ := h.exists_stripLift_of_joins T (δ := δ) hx
  exact h.cusp_ne (fun x hx => hx.1) T hl l' (h0.trans h1.symm)

/-- **The order of the arcs along the boundary** is determined by their classes. -/
theorem follows_of_mk_eq
    (ho : ∀ k, (planeOrientation.restrictOpens halfAnnulus).Preserves o (l k).toFun)
    {l' : κ' → Strip S} {δ' : I} (hl' : IsPolygonal l' δ')
    (ho' : ∀ k, (planeOrientation.restrictOpens halfAnnulus).Preserves o (l' k).toFun)
    (hsub : arcClasses l' ⊆ arcClasses l) {k₁ k₂ : κ} {k₁' k₂' : κ'}
    (h₁ : (.mk (l' k₁').arc : ArcClass ((𝓡∂ 2).boundary S)) = .mk (l k₁).arc)
    (h₂ : (.mk (l' k₂').arc : ArcClass ((𝓡∂ 2).boundary S)) = .mk (l k₂).arc)
    (hf : Follows l δ k₁ k₂) : Follows l' δ' k₁' k₂' := by
  obtain ⟨M, j, hj, hjo, G, C, E, X, ι, _, _, _, _, _, _, _, _, _, p, q, e, cusp, k, T, h⟩ :=
    h.exists_cusps hR hb hS
  have key : ∀ {d : Strip S}, (planeOrientation.restrictOpens halfAnnulus).Preserves o d.toFun →
      (planeOrientation.restrictOpens halfAnnulus).Preserves M.orientation (j ∘ d.toFun) :=
    fun {d} hd x => (hjo _).comp (hd x) ((hj _).mdifferentiableAt (by simp))
      ((d.isLocalDiffeomorph x).mdifferentiableAt (by simp))
  exact h.follows_of_mk_eq (fun x hx => hx.1) T hj M.orientation hl (fun i => key (ho i)) hl'
    (fun i => key (ho' i)) hsub h₁ h₂ hf

end StatementNotions.OpenModuli.IsEnds
