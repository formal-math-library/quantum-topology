/-
A bubble beside a marked vertex is absorbed.
-/
import Canon.Lemmas.SpineCalculus.Moves.BubbleFlip

/-!
# Bubbles beside a marked vertex

If the mark can be absorbed at another edge of the link, or is the third vertex of the face of the
bubble, absorption commutes with the bubble. Otherwise a frontier side of the star that is no side
of the face gives a growing move that the bubble commutes with, up to an isotopy inside the patch
of that move.

## Main results

* `SpineCalculus.LinkedTriangulation.Marked.absorbs_of_bubble`: a bubble of a mark is absorbed.
-/

open Finset Equiv Relation TuraevViro SpineCalculus.Flip

noncomputable section

namespace SpineCalculus.LinkedTriangulation

variable {M : Type*} [TopologicalSpace M]

/-- Another link edge ends where a given one does. -/
theorem exists_linkEdge_ne (X : LinkedTriangulation M) {e : X.tri.Edge} (he : e ∈ X.linkEdges) :
    ∃ d ∈ X.linkEdges, d ≠ e := by
  obtain ⟨t, a, b, hab, rfl⟩ := exists_edgeOf_eq e
  have hmem : edgeOf X.tri t a b ∈
      {d ∈ X.linkEdges | cornerPoint X.quasiRegular t a ∈ edgeEnds X.quasiRegular d} :=
    ⟨he, by rw [edgeEnds_edgeOf _ hab]; exact Sym2.mem_mk_left _ _⟩
  have h2 := (X.ncard_ends t a).resolve_right fun h => by
    rw [(Set.ncard_eq_zero (Set.toFinite _)).1 h] at hmem
    exact hmem
  obtain ⟨d, hd, hne⟩ := Set.exists_ne_of_one_lt_ncard (h2.symm ▸ one_lt_two)
    (edgeOf X.tri t a b)
  exact ⟨d, hd.1, hne⟩

namespace Marked

variable [T2Space M] {P P' : Marked M} (s : P.base.BubbleSite)

/-- Absorption at another edge of the link commutes with a bubble. -/
theorem absorbs_of_bubble_touch (hb : P'.base = s.result) (hm : P'.mark = P.mark) (c : P.base.Touch)
    (hc : c.point = P.mark) (h : c.oldEdge ≠ s.linkEdge) : Absorbs (IsAdjusted IsStep) P P' := by
  obtain ⟨X', m', hfree⟩ := P'
  dsimp only at hb hm
  subst hb hm
  obtain ⟨c', hc', he⟩ := s.exists_reroute_result c h
  exact .of_red ⟨c, hc, rfl⟩ ⟨c', hc'.trans hc, rfl⟩
    (.of_rel (Or.inr ⟨s.rerouteSite c h, ⟨he ▸ Carrying.refl _⟩⟩))

/-- Absorption at the face of a bubble commutes with it. -/
theorem absorbs_of_bubble_face (hb : P'.base = s.result) (hm : P'.mark = P.mark)
    (h : cornerPoint P.base.quasiRegular (bubbleBase s.face false) (s.name 0) = P.mark) :
    Absorbs (IsAdjusted IsStep) P P' := by
  obtain ⟨X', m', hfree⟩ := P'
  dsimp only at hb hm
  subst hb hm
  have hv := h.symm ▸ P.isFree
  obtain ⟨c', hc', he⟩ := s.exists_reroute_result_self hv
  exact .of_red ⟨s.faceTouch hv, h, rfl⟩ ⟨c', hc'.trans h, rfl⟩
    (.of_rel (Or.inr ⟨s.faceSite hv, ⟨he ▸ Carrying.refl _⟩⟩))

/-- **A bubble of a mark is absorbed.** -/
theorem absorbs_of_bubble [PreconnectedSpace M] (hb : P'.base = s.result)
    (hm : P'.mark = P.mark) : Absorbs (IsAdjusted IsStep) P P' := by
  classical
  by_cases htouch : ∃ c : P.base.Touch, c.point = P.mark ∧ c.oldEdge ≠ s.linkEdge
  · obtain ⟨c, hc, hne⟩ := htouch
    exact absorbs_of_bubble_touch s hb hm c hc hne
  by_cases hface : cornerPoint P.base.quasiRegular (bubbleBase s.face false) (s.name 0) = P.mark
  · exact absorbs_of_bubble_face s hb hm hface
  obtain ⟨X', m', hfree⟩ := P'
  dsimp only at hb hm
  subst hb hm
  obtain ⟨d, hd, hde⟩ := P.base.exists_linkEdge_ne s.mem
  have hnt : ¬ IsTouchedAt P.base.quasiRegular P.mark d :=
    fun ⟨t, a, b, m, hab, hma, hmb, hedge, hm⟩ =>
    htouch ⟨⟨t, a, m, b, hma.symm, hmb.symm, hab, hm.symm ▸ P.isFree, hedge ▸ hd⟩, hm,
      fun h => hde (hedge ▸ h)⟩
  -- a frontier side that is no side of the face
  obtain ⟨y, hy, hyne⟩ : ∃ y, IsFrontier P.base.quasiRegular P.mark y ∧
      ∀ b, y ≠ P.base.tri.side (s.face, b) := by
    obtain ⟨x, hx⟩ : ∃ x, ∀ b, IsFrontier P.base.quasiRegular P.mark (P.base.tri.side (s.face, b)) →
        P.base.tri.side (s.face, b) = x := by
      by_cases h : IsFrontier P.base.quasiRegular P.mark (P.base.tri.side (s.face, false))
      · refine ⟨P.base.tri.side (s.face, false), fun b hb => ?_⟩
        cases b
        · rfl
        · refine absurd ?_ hb.2
          rw [P.base.tri.neighbourSide_side_true]
          exact h.1
      · refine ⟨P.base.tri.side (s.face, true), fun b hb => ?_⟩
        cases b
        exacts [absurd hb h, rfl]
    obtain ⟨y, hy, hne⟩ := exists_isFrontier_side_ne P.vertexStar_nonempty
      (P.notMem_edgeEnds hd) hnt x
    exact ⟨y, hy, fun b e => hne (e.trans (hx b (e ▸ hy)))⟩
  -- the mark is no vertex of the face, so the near tetrahedron is not at the face
  have hoff : ∀ i, i ≠ 3 →
      cornerPoint P.base.quasiRegular (bubbleBase s.face false) (s.name i) ≠ P.mark := by
    intro i hi he
    have h12 := P.notMem_edgeEnds s.mem
    rw [edgeEnds_edgeOf _ (s.name.injective.ne (by decide : (1 : Fin 4) ≠ 2)), Sym2.mem_iff,
      not_or] at h12
    fin_cases i
    exacts [hface he, h12.1 he.symm, h12.2 he.symm, hi rfl]
  have hbase : ∀ b, bubbleBase s.face b ≠ y.1 := by
    intro b hby
    have hap : y.2 = bubbleApex s.face b := by
      refine cornerPoint_injective P.base.quasiRegular (bubbleBase s.face b) (?_ : _ = _)
      by_contra hne
      have hv : cornerPoint P.base.quasiRegular (bubbleBase s.face b) y.2 = P.mark :=
        hby ▸ hy.corner_eq
      have hne' : y.2 ≠ bubbleApex s.face b := fun e => hne (congrArg _ e)
      cases b
      · obtain ⟨i, hi⟩ := s.name.surjective y.2
        exact hoff i (fun e => hne' (by rw [← hi, e, s.name_apex])) (hi ▸ hv)
      · obtain ⟨i, hi⟩ := (s.name.trans (P.base.tri.perm s.face)).surjective y.2
        have hi3 : i ≠ 3 := fun e => hne' (by
          rw [← hi, e, Equiv.trans_apply, s.name_apex]
          exact P.base.tri.perm_apex _)
        refine hoff i hi3 (Eq.trans ?_ hv)
        rw [← hi]
        exact (cornerPoint_perm P.base.quasiRegular s.face (s.name_ne_apex hi3)).symm
    exact hyne b (Prod.ext hby.symm hap)
  have hS := hy.isGrowPatch
  have hnear : ∀ b, bubbleBase s.face b ≠ (growSite hS).tet nearPole := fun b => by
    show bubbleBase s.face b ≠ (patchOfSide y hy.neighbourSide_fst_ne).tet nearPole
    rw [tet_patchOfSide_nearPole]
    exact hbase b
  obtain ⟨hS', s', hiso⟩ := s.exists_flip (growSite hS) (fun _ => 1) hS hnear
  exact Or.inr ⟨P.grown (growSite hS) fun _ => 1,
    Marked.grown (⟨s.result, P.mark, hfree⟩ : Marked M) (growSite hS') fun _ => 1,
    .single (P.grow_grown _ _ hS), .single (grow_grown _ _ _ hS'),
    Or.inr ⟨⟨s'.result, Or.inr ⟨s', ⟨Carrying.refl _⟩⟩, hiso.symm⟩, rfl⟩,
    (P.grow_grown _ _ hS).outside_lt⟩

end Marked

end SpineCalculus.LinkedTriangulation

end
