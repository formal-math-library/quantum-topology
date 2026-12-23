/-
The children of a cut region are surface patterns.
-/
import Canon.Lemmas.Manifold3.Pattern.ChildPattern
import Canon.Lemmas.Manifold3.Pattern.CutRegionCells

/-!
# Surface patterns of the children of a cut region

Opposite faces of a square of a child have no other common neighbour and the cells about a new face
are connected, so with two cells at every edge each child is a surface pattern.

## Main results

* `Manifold3.Pattern.CutRegion.IsCellular.eq_or_eq_of_square`.
* `Manifold3.Pattern.CutRegion.IsCellular.link_connected`.
* `Manifold3.Pattern.CutRegion.IsCellular.isSurfacePattern`: for any tree of pieces on this graph.
-/

noncomputable section

open FinePattern

namespace Manifold3.Pattern

attribute [local instance] Region.decEq Region.decEqColour Region.finite

namespace CutRegion

variable {G F V L : Type} [Group G] [MulAction G F] {D : SimpleGraph F} [MulAction G V]
  [MulAction G L] {σ : Skeleton G D V} {S : CutRegion σ L}

/-- Labels that are near without being adjacent are parent faces. -/
theorem IsCellular.inl_of_relax (hS : S.IsCellular) {s t : F ⊕ L} (h : S.relaxGraph.Adj s t)
    (hn : ¬ S.labelGraph.Adj s t) : ∃ u v, s = .inl u ∧ t = .inl v ∧ ¬ D.Adj u v := by
  have key : ∀ y, S.label y ≠ S.label (S.region.next y) →
      (∃ u, S.label y = .inl u) ∧ ∃ v, S.label (S.region.next y) = .inl v := fun y hne => by
    rcases h₁ : S.label y with u | l
    · rcases h₂ : S.label (S.region.next y) with v | l
      · exact ⟨⟨u, rfl⟩, v, rfl⟩
      · exact absurd ((hS.line_iff y l).2 h₂ |>.trans h₂.symm) hne
    · exact absurd (h₁.trans ((hS.line_iff y l).1 h₁).symm) hne
  rw [relaxGraph, SimpleGraph.fromRel_adj] at h
  obtain ⟨hne, (h | ⟨y, rfl, rfl⟩) | (h | ⟨y, rfl, rfl⟩)⟩ := h
  · exact absurd h hn
  · obtain ⟨⟨u, hu⟩, v, hv⟩ := key y hne
    exact ⟨u, v, hu, hv, fun e => hn (by rw [hu, hv]; exact e)⟩
  · exact absurd h.symm hn
  · obtain ⟨⟨u, hu⟩, v, hv⟩ := key y hne.symm
    exact ⟨v, u, hv, hu, fun e => hn (by rw [hu, hv]; exact e)⟩

variable (S)

/-- A face of a child that is seen as a parent face is kept. -/
theorem exists_kept_of_base {a : σ.Kept ⊕ S.New} {u : F} (h : S.base a = .inl (.inl u)) :
    ∃ k, a = Sum.inl k ∧ k.1.2 = u := by
  rcases a with k | ⟨l | p, s⟩
  · exact ⟨k, rfl, Sum.inl_injective (Sum.inl_injective h)⟩
  · exact absurd (Sum.inl_injective h) Sum.inr_ne_inl
  · exact absurd h Sum.inr_ne_inl

variable {S}

/-- Beside a crossing a new face and a face opposite it have no other common neighbour. -/
theorem eq_or_eq_beside {n : S.New} {c w : σ.Kept ⊕ S.New} {k k' : σ.Kept}
    (hn : S.newFaces.childAdj.Adj (.inl k) (.inr n))
    (hn' : S.newFaces.childAdj.Adj (.inl k') (.inr n))
    (hc : S.newFaces.childAdj.Adj (.inl k) c) (hc' : S.newFaces.childAdj.Adj (.inl k') c)
    (hne : Sum.inr n ≠ c) (hnc : ¬ S.newFaces.childAdj.Adj (.inr n) c) (hkk : k ≠ k')
    (hw : S.newFaces.childAdj.Adj (.inr n) w) (hw' : S.newFaces.childAdj.Adj c w) :
    w = .inl k ∨ w = .inl k' := by
  have hH := S.isConvexBoundary_faceGraph
  have hl := S.isLabelling_label
  obtain ⟨hv, mn⟩ := S.childAdj_iff_model.1 hn
  obtain ⟨hv', mn'⟩ := S.childAdj_iff_model.1 hn'
  obtain ⟨hvc, mc⟩ := S.childAdj_iff_model.1 hc
  obtain ⟨-, mc'⟩ := S.childAdj_iff_model.1 hc'
  obtain ⟨hvw, mw⟩ := S.childAdj_iff_model.1 hw
  obtain ⟨-, mw'⟩ := S.childAdj_iff_model.1 hw'
  have huv : k.1.2 ≠ k'.1.2 := fun e => hkk (Subtype.ext (Prod.ext (hv.trans hv'.symm) e))
  obtain ⟨l | p, s⟩ := n
  · exact absurd (show false = true from mn) Bool.false_ne_true
  change S.TouchAt (.inl k.1.2) p at mn
  change S.TouchAt (.inl k'.1.2) p at mn'
  rcases hb : S.base w with t | r
  · have ht : S.TouchAt t p := by rw [hb] at mw; exact mw
    rcases mn.eq_of_three hH.injective mn' ht with e | e | e
    · exact absurd (Sum.inl_injective e) huv
    · exact .inl (S.base_injective (hvw.symm.trans hv.symm) (hb.trans (congrArg Sum.inl e).symm))
    · exact .inr (S.base_injective (hvw.symm.trans hv'.symm) (hb.trans (congrArg Sum.inl e).symm))
  · rw [hb] at mw mw'
    change S.faceGraph.Adj p r at mw
    exfalso
    suffices S.TouchAt (.inl k.1.2) r ∧ S.TouchAt (.inl k'.1.2) r from
      not_touches_both hH.toIsInducedBoundary hl mw
        (fun e => huv (Sum.inl_injective e)) mn mn' this.1 this.2
    rcases hbc : S.base c with t | q
    · rw [hbc] at mc mc' mw'
      have htp : ¬ S.TouchAt t p := fun h => by
        rcases mn.eq_of_three hH.injective mn' h with e | e | e
        · exact huv (Sum.inl_injective e)
        · exact (show S.labelGraph.Adj (.inl k.1.2) t from mc).ne e
        · exact (show S.labelGraph.Adj (.inl k'.1.2) t from mc').ne e
      exact ⟨(touches_diagonal hH.toIsInducedBoundary hl mw mn mw').resolve_left htp,
        (touches_diagonal hH.toIsInducedBoundary hl mw mn' mw').resolve_left htp⟩
    · rw [hbc] at mc mc' mw'
      have hpq : p ≠ q := fun e => hne (S.base_injective (hv.symm.trans hvc)
        (by rw [hbc, ← e]; rfl))
      have hn₂ : ¬ S.faceGraph.Adj p q := fun e =>
        hnc (S.childAdj_iff_model.2 ⟨hv.symm.trans hvc, by rw [hbc]; exact e⟩)
      exact ⟨touches_middle hH hl hpq hn₂ mw mw' mn mc,
        touches_middle hH hl hpq hn₂ mw mw' mn' mc'⟩

/-- **Opposite faces of a square of a child have no other common neighbour.** -/
theorem IsCellular.eq_or_eq_of_square (hS : S.IsCellular) {a b c d w : σ.Kept ⊕ S.New}
    (h : IsSquare S.newFaces.childAdj a b c d) (ha : S.newFaces.childAdj.Adj a w)
    (hc : S.newFaces.childAdj.Adj c w) : w = b ∨ w = d := by
  obtain ⟨h₁, h₂, h₃, h₄, hac, hbd, nac, nbd⟩ := id h
  by_cases hkept : (∃ k, a = Sum.inl k) ∧ ∃ k', c = Sum.inl k'
  · obtain ⟨⟨k, rfl⟩, k', rfl⟩ := hkept
    have hv : k.1.1 = k'.1.1 :=
      (S.childAdj_iff_model.1 h₁).1.trans (S.childAdj_iff_model.1 h₂).1
    have hkk : k ≠ k' := fun e => hac (congrArg Sum.inl e)
    have nD : ¬ D.Adj k.1.2 k'.1.2 := fun e => nac (S.newFaces.childAdj_inl_inl.2 ⟨hv, e⟩)
    by_cases hnew : ∃ n, b = Sum.inr n ∨ d = Sum.inr n ∨ w = Sum.inr n
    · obtain ⟨n, hn⟩ := hnew
      have hn' : S.newFaces.childAdj.Adj (.inl k) (.inr n) ∧
          S.newFaces.childAdj.Adj (.inl k') (.inr n) := by
        rcases hn with rfl | rfl | rfl
        exacts [⟨h₁, h₂.symm⟩, ⟨h₄.symm, h₃⟩, ⟨ha, hc⟩]
      obtain ⟨p, q, -, hset⟩ := Set.encard_eq_two.1 (hS.crossed n k k' hkk hn'.1 hn'.2 nD)
      have all : ∀ z, S.newFaces.childAdj.Adj (.inl k) z →
          S.newFaces.childAdj.Adj (.inl k') z → z = p ∨ z = q := fun z z₁ z₂ => by
        simpa using hset.subset ⟨z₁, z₂⟩
      have hb' := all b h₁ h₂.symm
      have hd' := all d h₄.symm h₃
      have hw' := all w ha hc
      grind
    · rcases b with kb | n
      swap
      · exact absurd ⟨n, .inl rfl⟩ hnew
      rcases d with kd | n
      swap
      · exact absurd ⟨n, .inr (.inl rfl)⟩ hnew
      rcases w with kw | n
      swap
      · exact absurd ⟨n, .inr (.inr rfl)⟩ hnew
      obtain ⟨v₁, p₁⟩ := S.newFaces.childAdj_inl_inl.1 h₁
      obtain ⟨v₂, p₂⟩ := S.newFaces.childAdj_inl_inl.1 h₂
      obtain ⟨v₃, p₃⟩ := S.newFaces.childAdj_inl_inl.1 h₃
      obtain ⟨v₄, p₄⟩ := S.newFaces.childAdj_inl_inl.1 h₄
      obtain ⟨v₅, p₅⟩ := S.newFaces.childAdj_inl_inl.1 ha
      obtain ⟨-, p₆⟩ := S.newFaces.childAdj_inl_inl.1 hc
      have ext' : ∀ {i j : σ.Kept}, i.1.1 = j.1.1 → i.1.2 = j.1.2 → i = j :=
        fun e e' => Subtype.ext (Prod.ext e e')
      refine (hS.eq_or_eq _ _ _ _ ⟨p₁, p₂, p₃, p₄, fun e => hkk (ext' hv e),
        fun e => hbd (congrArg Sum.inl (ext' (v₂.trans v₃) e)), nD,
        fun e => nbd (S.newFaces.childAdj_inl_inl.2 ⟨v₂.trans v₃, e⟩)⟩ _ p₅ p₆).imp
        (fun e => congrArg Sum.inl (ext' (v₅.symm.trans v₁) e))
        fun e => congrArg Sum.inl (ext' (v₅.symm.trans v₄.symm) e)
  · have hm := S.isSquare_base h
    rcases S.model_square hm with ⟨s, t, r, q, ea, eb, ec, -⟩ |
      ⟨s, t, hR, hn, ⟨ea, ec⟩ | ⟨eb, ed⟩⟩ | ⟨p, q, r, r', hE, hpos⟩
    · exfalso
      have m₁ := hm.1
      have m₂ := hm.2.1
      rw [ea, eb] at m₁
      rw [eb, ec] at m₂
      obtain ⟨u, -, rfl, -⟩ := S.exists_inl_of_labelGraph (s := s) (t := t) m₁
      obtain ⟨-, v, -, rfl, -⟩ := S.exists_inl_of_labelGraph (s := t) (t := r) m₂
      obtain ⟨k, hk, -⟩ := S.exists_kept_of_base ea
      obtain ⟨k', hk', -⟩ := S.exists_kept_of_base ec
      exact hkept ⟨⟨k, hk⟩, k', hk'⟩
    · obtain ⟨u, v, rfl, rfl, -⟩ := hS.inl_of_relax hR hn
      obtain ⟨k, hk, -⟩ := S.exists_kept_of_base ea
      obtain ⟨k', hk', -⟩ := S.exists_kept_of_base ec
      exact absurd ⟨⟨k, hk⟩, k', hk'⟩ hkept
    · obtain ⟨u, v, rfl, rfl, -⟩ := hS.inl_of_relax hR hn
      obtain ⟨k, rfl, -⟩ := S.exists_kept_of_base eb
      obtain ⟨k', rfl, -⟩ := S.exists_kept_of_base ed
      have hkk : k ≠ k' := fun e => hbd (congrArg Sum.inl e)
      rcases a with k₀ | n
      · rcases c with k₁ | n
        · exact absurd ⟨⟨k₀, rfl⟩, k₁, rfl⟩ hkept
        · exact eq_or_eq_beside h₂ h₃.symm h₁.symm h₄ Sum.inr_ne_inl (fun e => nac e.symm)
            hkk hc ha
      · exact eq_or_eq_beside h₁.symm h₄ h₂ h₃.symm hac nac hkk ha hc
    · obtain ⟨pa, pb, pc, pd, ea, eb, ec, ed⟩ : ∃ pa pb pc pd : S.region.Face,
          S.base a = .inr pa ∧ S.base b = .inr pb ∧ S.base c = .inr pc ∧ S.base d = .inr pd := by
        rcases hpos with ⟨e₁, e₂, e₃, e₄⟩ | ⟨e₁, e₂, e₃, e₄⟩
        exacts [⟨_, _, _, _, e₁, e₃, e₂, e₄⟩, ⟨_, _, _, _, e₃, e₁, e₄, e₂⟩]
      rw [ea, eb, ec, ed] at hm
      have hsq : IsSquare S.faceGraph pa pb pc pd :=
        ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, fun e => hm.2.2.2.2.1 (congrArg Sum.inr e),
          fun e => hm.2.2.2.2.2.1 (congrArg Sum.inr e), hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2⟩
      obtain ⟨hva, mwa⟩ := S.childAdj_iff_model.1 ha
      obtain ⟨-, mwc⟩ := S.childAdj_iff_model.1 hc
      rw [ea] at mwa
      rw [ec] at mwc
      rcases hb : S.base w with t | r₀
      · exfalso
        rw [hb] at mwa mwc
        have inner : ∀ {q : S.region.Face} {t' a'}, q.1 = .inner t' a' → ¬ S.TouchAt t q := by
          intro q t' a' e ht
          obtain ⟨x, rfl⟩ := ht.mem_range
          exact S.region.faceBoundary_ne_inner x _ _ e
        rcases diagonal_mem_of_square hsq with hd | hd <;>
          obtain ⟨p', q', t', a', c', e, hp, hq, hne⟩ := S.sparse.1 _ hd
        · rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact inner hp mwa
          · exact inner hq mwa
        · have hG : ∀ {x y : S.region.Face}, S.faceGraph.Adj x y →
              S.region.fineRegion.graph.Adj x y := fun h => SimpleGraph.deleteEdges_le _ h
          rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          all_goals
            rcases common_neighbour_inner hp hq hne (z := pa)
              (by first | exact hG hsq.1.symm | exact hG hsq.2.2.2.1)
              (by first | exact hG hsq.1.symm | exact hG hsq.2.2.2.1) with
              ⟨_, e₁, -⟩ | ⟨e₁, he₁, hae₁, hce₁⟩
            · exact inner e₁ mwa
            rcases common_neighbour_inner hp hq hne (z := pc)
              (by first | exact hG hsq.2.1 | exact hG hsq.2.2.1.symm)
              (by first | exact hG hsq.2.1 | exact hG hsq.2.2.1.symm) with
              ⟨_, e₂, -⟩ | ⟨e₂, he₂, hae₂, hce₂⟩
            · exact inner e₂ mwc
            refine hsq.2.2.2.2.1 (Subtype.ext ?_)
            have v₁ := pa.2
            have v₂ := pc.2
            rw [he₁] at v₁
            rw [he₂] at v₂
            rw [he₁, he₂, pair_eq_of_mem v₁.2 v₂.2 hne hae₁ hce₁ hae₂ hce₂]
      · rw [hb] at mwa mwc
        have hres := eq_or_eq_of_square_deleteEdges (isClosedComplex_cliques _) S.sparse hsq
          mwa mwc
        refine hres.imp (fun e => ?_) fun e => ?_
        · exact S.base_injective (hva.symm.trans (S.childAdj_iff_model.1 h₁).1)
            (hb.trans (by rw [eb, e]))
        · exact S.base_injective (hva.symm.trans (S.childAdj_iff_model.1 h₄).1.symm)
            (hb.trans (by rw [ed, e]))

/-- Faces of the region adjacent on one side are adjacent in the child. -/
theorem childAdj_face {p q : S.region.Face} (s : Bool) (h : S.faceGraph.Adj p q) :
    S.newFaces.childAdj.Adj (.inr ((.inr p, s) : S.New)) (.inr ((.inr q, s) : S.New)) :=
  S.newFaces.childAdj_inr_inr.2 ⟨rfl, h⟩

/-- **The cells about a face of a child are connected.** -/
theorem IsCellular.link_connected (hS : S.IsCellular) {u a b : σ.Kept ⊕ S.New}
    (ha : S.newFaces.childAdj.Adj u a) (hb : S.newFaces.childAdj.Adj u b) :
    Relation.ReflTransGen (IsCorner S.newFaces.childAdj u) a b := by
  have : Std.Symm (IsCorner S.newFaces.childAdj u) := ⟨fun _ _ h => h.symm⟩
  rcases u with k | ⟨l | p, s⟩
  · exact hS.kept_link k a b ha hb
  · -- a line: the faces that touch it follow each other
    have face : ∀ {c}, S.newFaces.childAdj.Adj (.inr ((.inl l, s) : S.New)) c →
        ∃ q, c = Sum.inr ((.inr q, s) : S.New) ∧ S.TouchAt (.inr l) q := by
      rintro (k | ⟨l' | q, s'⟩) h
      · exact absurd (show false = true from (S.childAdj_iff_model.1 h).2) Bool.false_ne_true
      · exact (show False from (S.childAdj_iff_model.1 h).2).elim
      · obtain ⟨hs, hq⟩ := S.newFaces.childAdj_inr_inr.1 h
        obtain rfl : s = s' := hs
        exact ⟨q, rfl, hq⟩
    obtain ⟨q, rfl, hq⟩ := face ha
    obtain ⟨r, rfl, hr⟩ := face hb
    have hlev := (S.surfaceLevel_eq_of_adj (a := .inl l) (c := .inr q) hq).symm.trans
      (S.surfaceLevel_eq_of_adj (a := .inl l) (c := .inr r) hr)
    refine Relation.ReflTransGen.lift (fun q => Sum.inr ((.inr q, s) : S.New)) (fun x y h => ?_)
      _ _ (S.reflTransGen_touch hq hr hlev)
    exact ⟨S.newFaces.childAdj_inr_inr.2 ⟨rfl, h.2.1⟩, S.newFaces.childAdj_inr_inr.2 ⟨rfl, h.2.2⟩,
      .inl (childAdj_face s h.1)⟩
  · -- a face of the region
    have hH := S.isConvexBoundary_faceGraph.toIsInducedBoundary
    have toFace : ∀ {c}, S.newFaces.childAdj.Adj (.inr ((.inr p, s) : S.New)) c →
        ∃ q, S.faceGraph.Adj p q ∧ Relation.ReflTransGen
          (IsCorner S.newFaces.childAdj (.inr ((.inr p, s) : S.New))) c
            (.inr ((.inr q, s) : S.New)) := by
      intro c hc
      have mc := (S.childAdj_iff_model.1 hc).2
      rcases hbc : S.base c with t | q
      · rw [hbc] at mc
        obtain ⟨x, rfl, ht⟩ := (show S.TouchAt t p from mc)
        obtain ⟨q, hq⟩ : ∃ q, S.faceGraph.Adj
            (S.region.faceBoundary (doublePerm S.region.fineRegion.next x)) q ∧ S.TouchAt t q := by
          rcases ht with e | e
          · exact ⟨_, (touches_neighbour_iff hH S.isLabelling_label (.inl e)).2 (.inl ⟨rfl, e⟩)⟩
          · exact ⟨_, (touches_neighbour_iff hH S.isLabelling_label (.inr e)).2 (.inr ⟨rfl, e⟩)⟩
        refine ⟨q, hq.1, .single ⟨hc, childAdj_face s hq.1, .inl (S.childAdj_iff_model.2
          ⟨(S.childAdj_iff_model.1 hc).1.symm.trans
            (S.childAdj_iff_model.1 (childAdj_face s hq.1)).1, ?_⟩)⟩⟩
        rw [hbc]
        exact hq.2
      · rw [hbc] at mc
        refine ⟨q, mc, ?_⟩
        rw [S.base_injective (c := .inr ((.inr q, s) : S.New))
          ((S.childAdj_iff_model.1 hc).1.symm.trans
            (S.childAdj_iff_model.1 (childAdj_face s mc)).1) hbc]
    obtain ⟨q, hq, haq⟩ := toFace ha
    obtain ⟨r, hr, hbr⟩ := toFace hb
    refine haq.trans (Relation.ReflTransGen.trans ?_ (Relation.ReflTransGen.stdSymm.symm _ _ hbr))
    refine Relation.ReflTransGen.lift (fun q => Sum.inr ((.inr q, s) : S.New)) (fun x y h => ?_)
      _ _ (link_deleteEdges (isClosedComplex_cliques _) S.sparse hS.surface_face.link hq hr)
    obtain ⟨hx, hy, hxy | ⟨z, hz⟩⟩ := h
    · exact ⟨childAdj_face s hx, childAdj_face s hy, .inl (childAdj_face s hxy)⟩
    · refine ⟨childAdj_face s hx, childAdj_face s hy, .inr ⟨.inr ((.inr z, s) : S.New), ?_⟩⟩
      exact ⟨childAdj_face s hz.1, childAdj_face s hz.2.1, childAdj_face s hz.2.2.1,
        childAdj_face s hz.2.2.2.1,
        fun e => hz.2.2.2.2.1 (Sum.inr_injective (congrArg Prod.fst (Sum.inr_injective e))),
        fun e => hz.2.2.2.2.2.1 (Sum.inr_injective (congrArg Prod.fst (Sum.inr_injective e))),
        fun e => hz.2.2.2.2.2.2.1 (S.newFaces.childAdj_inr_inr.1 e).2,
        fun e => hz.2.2.2.2.2.2.2 (S.newFaces.childAdj_inr_inr.1 e).2⟩

/-- The sides of a new face form one chain, through vertices and ideal vertices. -/
theorem IsCellular.connected_link (hS : S.IsCellular) (n : S.New) (a b : σ.Kept ⊕ S.New)
    (ha : S.newFaces.childAdj.Adj (.inr n) a) (hb : S.newFaces.childAdj.Adj (.inr n) b) :
    Relation.ReflTransGen (fun c d => S.newFaces.childAdj.Adj (.inr n) c ∧
      S.newFaces.childAdj.Adj (.inr n) d ∧ (S.newFaces.childAdj.Adj c d ∨ ∃ e, e ≠ .inr n ∧
        S.newFaces.childAdj.Adj c e ∧ S.newFaces.childAdj.Adj d e)) a b :=
  Relation.ReflTransGen.mono (fun _ _ ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂, h₃.imp id
    fun ⟨e, he⟩ => ⟨e, he.2.2.2.2.2.1.symm, he.2.2.2.1.symm, he.2.2.1⟩⟩) _ _
      (hS.link_connected ha hb)

/-- Where the rim crosses a cusp the two parent faces are joined once more. -/
theorem IsCellular.isCrossed (hS : S.IsCellular) : S.newFaces.IsCrossed := by
  intro n k k' hne hk hk' ht ht' hD
  have h := S.newFaces.childAdj_inl_inr.2 ⟨hk, ht⟩
  have h' := S.newFaces.childAdj_inl_inr.2 ⟨hk', ht'⟩
  obtain ⟨c, ⟨hc, hc'⟩, hne'⟩ := Set.exists_ne_of_one_lt_encard
    (show 1 < {c | S.newFaces.childAdj.Adj (.inl k) c ∧
      S.newFaces.childAdj.Adj (.inl k') c}.encard by
      rw [hS.crossed n k k' hne h h' hD]; norm_num) (Sum.inr n)
  exact ⟨c, hne', hc, hc'⟩

/-- **The children are surface patterns.** -/
theorem IsCellular.isSurfacePattern (hS : S.IsCellular) {s : F → F → F → SignType}
    (𝒯 : TreeOfPieces G D s V σ.Kept S.New) (h𝒯 : 𝒯.D' = S.newFaces.childAdj) (x : V) :
    IsSurfacePattern (MulAction.stabilizer G x) (𝒯.childGraph x) :=
  𝒯.isSurfacePattern_child (h𝒯 ▸ S.cliqueFree_childAdj hS.cliqueFree)
    (fun a b h => by rw [h𝒯] at h ⊢; exact hS.encard_cells h)
    (fun a b c d h w ha hc => by rw [h𝒯] at h ha hc; exact hS.eq_or_eq_of_square h ha hc)
    (fun u a b ha hb => by rw [h𝒯] at ha hb ⊢; exact hS.link_connected ha hb) x

end CutRegion

end Manifold3.Pattern

end
