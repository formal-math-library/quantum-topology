/-
The sign of the children of a cut region orients their surfaces.
-/
import Canon.Lemmas.Manifold3.Pattern.CutRegionOrientation
import Canon.Lemmas.Manifold3.Pattern.CutRegionSurface

/-!
# The children of a cut region are oriented

A square of a child with a new face has a hinge, two opposite faces that are parent faces or a
deleted edge, and splits along it in triangles of the filled surfaces.  So the sign of the children
extends to all corners, and it is an orientation if it is one where two kept faces meet.

## Main definitions and results

* `Manifold3.Pattern.CutRegion.cornerSign`, `Manifold3.Pattern.CutRegion.IsTied`.
-/

noncomputable section

open FinePattern

namespace Manifold3.Pattern

attribute [local instance] Region.decEq Region.decEqColour Region.finite

namespace TreeOfPieces

variable {G F V K N : Type} [Group G] [MulAction G F] {D : SimpleGraph F} [MulAction G V]
  [MulAction G K] [MulAction G N] {σ : F → F → F → SignType} (𝒯 : TreeOfPieces G D σ V K N)

end TreeOfPieces

namespace CutRegion

variable {G F V L : Type} [Group G] [MulAction G F] {D : SimpleGraph F} [MulAction G V]
  [MulAction G L] {σ : Skeleton G D V} (S : CutRegion σ L)

/-- The diagonal along which a square is split: two kept faces or a deleted edge. -/
def IsHinge (b d : σ.Kept ⊕ S.New) : Prop :=
  (∃ k k', b = .inl k ∧ d = .inl k') ∨
    ∃ p q, S.base b = .inr p ∧ S.base d = .inr q ∧ s(p, q) ∈ S.ideal

open scoped Classical in
/-- The orientation of a square read as a cycle: that of the parent, or that of the triangle at a
new face beside its hinge. -/
def squareSign (τ : F → F → F → SignType) (s : F → F → F → SignType) :
    σ.Kept ⊕ S.New → σ.Kept ⊕ S.New → σ.Kept ⊕ S.New → σ.Kept ⊕ S.New → SignType
  | .inl a, .inl b, .inl _, .inl d => τ a.1.2 b.1.2 d.1.2
  | a, b, c, d =>
    if S.IsHinge b d then
      if ∃ n, a = .inr n then S.childSign s a b d else S.childSign s c d b
    else if ∃ n, b = .inr n then S.childSign s b c a else S.childSign s d a c

open scoped Classical in
/-- The sign of the children on all corners. -/
def cornerSign (τ : F → F → F → SignType) (s : F → F → F → SignType)
    (u a b : σ.Kept ⊕ S.New) : SignType :=
  if h : ∃ c, IsSquare S.newFaces.childAdj a u b c then S.squareSign τ s u a h.choose b
  else S.childSign s u a b

/-- What ties the sign to the surfaces: an extension of the parent sign to its corners, two new
faces where the rim crosses a cusp twice agree, and two cells at an edge of kept faces do. -/
structure IsTied (τ : F → F → F → SignType) (s : F → F → F → SignType) : Prop where
  /-- The two readings of a parent corner are opposite. -/
  corner : ∀ u a b, IsCorner D u a b → τ u a b ≠ 0 ∧ τ u b a = -τ u a b
  /-- It extends the sign of the parent triangles. -/
  triangle : ∀ u a b, D.Adj u a → D.Adj a b → D.Adj b u → τ u a b = s u a b ∧ τ a b u = τ u a b
  /-- The corners of one parent square agree. -/
  square : ∀ a b c d, IsSquare D a b c d → τ b c a = τ a b d
  /-- Two crossings of one cusp by the rim agree. -/
  crossed : ∀ (n m : S.New) (k k' : σ.Kept), k ≠ k' → n ≠ m → ¬ D.Adj k.1.2 k'.1.2 →
    S.newFaces.childAdj.Adj (.inl k) (.inr n) → S.newFaces.childAdj.Adj (.inl k') (.inr n) →
    S.newFaces.childAdj.Adj (.inl k) (.inr m) → S.newFaces.childAdj.Adj (.inl k') (.inr m) →
    S.childSign s (.inr n) (.inl k) (.inl k') = S.childSign s (.inr m) (.inl k') (.inl k)
  /-- The two cells at an edge of kept faces are oriented alike. -/
  kept_edge : ∀ (k k' : σ.Kept) b b', IsCorner S.newFaces.childAdj (.inl k) (.inl k') b →
    IsCorner S.newFaces.childAdj (.inl k) (.inl k') b' → b ≠ b' →
    S.cornerSign τ s (.inl k) (.inl k') b' = -S.cornerSign τ s (.inl k) (.inl k') b

/-- A hinge has no direction. -/
theorem isHinge_comm {b d : σ.Kept ⊕ S.New} (h : S.IsHinge b d) : S.IsHinge d b := by
  rcases h with ⟨k, k', h₁, h₂⟩ | ⟨p, q, h₁, h₂, h₃⟩
  · exact .inl ⟨k', k, h₂, h₁⟩
  · exact .inr ⟨q, p, h₂, h₁, Sym2.eq_swap ▸ h₃⟩

/-- A face on a deleted edge touches nothing. -/
theorem not_touchAt_of_mem_ideal {p q : S.region.Face} (h : s(p, q) ∈ S.ideal) (t : F ⊕ L) :
    ¬ S.TouchAt t p := by
  intro ht
  obtain ⟨x, rfl⟩ := ht.mem_range
  obtain ⟨p', q', t', a, c, e, hp, hq, -⟩ := S.sparse.1 _ h
  rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact S.region.faceBoundary_ne_inner x _ _ hp
  · exact S.region.faceBoundary_ne_inner x _ _ hq

/-- Adjacent new faces are on one side. -/
theorem sideSign_eq_of_adj {n m : S.New} (h : S.newFaces.childAdj.Adj (.inr n) (.inr m)) :
    S.sideSign m = S.sideSign n := by
  rw [sideSign, sideSign, (S.newFaces.childAdj_inr_inr.1 h).1]

/-- The sign of a triple with a new face next to the other two is that of the surface. -/
theorem childSign_of_adj (s : F → F → F → SignType) {n : S.New} {a b : σ.Kept ⊕ S.New}
    (ha : S.newFaces.childAdj.Adj (.inr n) a) (hb : S.newFaces.childAdj.Adj (.inr n) b) :
    S.childSign s (.inr n) a b =
        S.sideSign n * S.surfaceSign (S.base (.inr n)) (S.base a) (S.base b) ∧
      S.childSign s a b (.inr n) = S.childSign s (.inr n) a b ∧
      S.childSign s b (.inr n) a = S.childSign s (.inr n) a b := by
  have r₁ := S.surfaceSign_rotate (S.base (.inr n)) (S.base a) (S.base b)
  have r₂ := S.surfaceSign_rotate (S.base a) (S.base b) (S.base (.inr n))
  refine ⟨rfl, ?_, ?_⟩
  · rcases a with k | m
    · rcases b with k' | r
      · exact congrArg (S.sideSign n * ·) r₁
      · exact (congrArg (· * _) (S.sideSign_eq_of_adj hb)).trans (congrArg (S.sideSign n * ·) r₁)
    · exact (congrArg (· * _) (S.sideSign_eq_of_adj ha)).trans (congrArg (S.sideSign n * ·) r₁)
  · rcases b with k' | r
    · exact congrArg (S.sideSign n * ·) (r₂.trans r₁)
    · exact (congrArg (· * _) (S.sideSign_eq_of_adj hb)).trans
        (congrArg (S.sideSign n * ·) (r₂.trans r₁))

/-- A neighbour of a face of the region is one on the filled surfaces. -/
theorem filled_adj_of_childAdj {a b : σ.Kept ⊕ S.New} (h : S.newFaces.childAdj.Adj a b) :
    S.filled.Adj (S.base a) (S.base b) :=
  S.model_le_filled (S.childAdj_iff_model.1 h).2

/-- The ends of a hinge beside a face of the region are adjacent on the filled surfaces. -/
theorem filled_adj_of_hinge {n : S.New} {p : S.region.Face} (hn : n.1 = .inr p)
    {a b : σ.Kept ⊕ S.New} (ha : S.newFaces.childAdj.Adj (.inr n) a)
    (hb : S.newFaces.childAdj.Adj (.inr n) b) (hne : a ≠ b) (h : S.IsHinge a b) :
    S.filled.Adj (S.base a) (S.base b) := by
  have hbase : S.base (.inr n) = .inr p := congrArg (Sum.map Sum.inr id) hn
  rcases h with ⟨k, k', rfl, rfl⟩ | ⟨q, r, e₁, e₂, he⟩
  · have h₁ := (S.childAdj_iff_model.1 ha).2
    have h₂ := (S.childAdj_iff_model.1 hb).2
    rw [hbase] at h₁ h₂
    refine (Touches.eq_or_adj S.isConvexBoundary_faceGraph.injective S.isLabelling_label
      (show S.TouchAt (.inl k.1.2) p from h₁) (show S.TouchAt (.inl k'.1.2) p from h₂)).resolve_left
      fun e => hne (S.base_injective ((S.childAdj_iff_model.1 ha).1.symm.trans
        (S.childAdj_iff_model.1 hb).1) (congrArg Sum.inl e))
  · rw [e₁, e₂]
    exact adj_of_mem_sparse S.sparse he

/-- The hinge of a square: it is hinged at its second and fourth face. -/
def IsHinged (a b c d : σ.Kept ⊕ S.New) : Prop :=
  S.IsHinge b d ∧ ¬ S.IsHinge a c ∧
    ∃ (n : S.New) (p : S.region.Face), n.1 = .inr p ∧ (a = .inr n ∨ c = .inr n)

/-- Read from its third face it is hinged alike. -/
theorem IsHinged.swap {a b c d : σ.Kept ⊕ S.New} (h : S.IsHinged a b c d) :
    S.IsHinged c d a b :=
  ⟨S.isHinge_comm h.1, fun e => h.2.1 (S.isHinge_comm e),
    h.2.2.imp fun _ => Exists.imp fun _ e => ⟨e.1, e.2.symm⟩⟩

variable {S}

/-- **A square of a child is one of the parent or has a hinge.** -/
theorem IsCellular.kept_or_hinged (hS : S.IsCellular) {a b c d : σ.Kept ⊕ S.New}
    (h : IsSquare S.newFaces.childAdj a b c d) :
    (∃ i j k l : σ.Kept, a = .inl i ∧ b = .inl j ∧ c = .inl k ∧ d = .inl l) ∨
      S.IsHinged a b c d ∨ S.IsHinged b c d a := by
  -- a new neighbour of a parent face is a face of the region
  have face : ∀ {k : σ.Kept} {n : S.New}, S.newFaces.childAdj.Adj (.inl k) (.inr n) →
      ∃ p, n.1 = .inr p ∧ S.TouchAt (.inl k.1.2) p := fun h =>
    (S.newFaces.childAdj_inl_inr.1 h).2
  have cross : ∀ {a b c d : σ.Kept ⊕ S.New}, IsSquare S.newFaces.childAdj a b c d →
      (∃ k k', a = .inl k ∧ c = .inl k') →
      (∃ i j k l : σ.Kept, a = .inl i ∧ b = .inl j ∧ c = .inl k ∧ d = .inl l) ∨
        S.IsHinged b c d a := by
    rintro a b c d hq ⟨k, k', rfl, rfl⟩
    by_cases hn : ∃ n, b = Sum.inr n ∨ d = Sum.inr n
    · obtain ⟨n, hn⟩ := hn
      have hadj : S.newFaces.childAdj.Adj (.inl k) (.inr n) := by
        rcases hn with rfl | rfl
        exacts [hq.1, hq.2.2.2.1.symm]
      obtain ⟨p, hp, hpt⟩ := face hadj
      refine .inr ⟨.inl ⟨k', k, rfl, rfl⟩, ?_, n, p, hp, hn⟩
      rintro (⟨i, j, rfl, rfl⟩ | ⟨q, r, e₁, e₂, he⟩)
      · rcases hn with e | e <;> exact Sum.inl_ne_inr e
      · rcases hn with rfl | rfl
        · obtain rfl : p = q := Sum.inr_injective
            ((congrArg (Sum.map Sum.inr id) hp).symm.trans e₁)
          exact S.not_touchAt_of_mem_ideal he _ hpt
        · obtain rfl : p = r := Sum.inr_injective
            ((congrArg (Sum.map Sum.inr id) hp).symm.trans e₂)
          exact S.not_touchAt_of_mem_ideal (Sym2.eq_swap ▸ he) _ hpt
    · rcases b with j | n
      · rcases d with l | n
        · exact .inl ⟨k, j, k', l, rfl, rfl, rfl, rfl⟩
        · exact absurd ⟨n, .inr rfl⟩ hn
      · exact absurd ⟨n, .inl rfl⟩ hn
  have hm := S.isSquare_base h
  rcases S.model_square hm with ⟨s, t, r, q, ea, eb, ec, ed⟩ |
    ⟨s, t, hR, hn, ⟨ea, ec⟩ | ⟨eb, ed⟩⟩ | ⟨p, q, r, r', hE, hpos⟩
  · have label : ∀ {x y : σ.Kept ⊕ S.New} {s t : F ⊕ L}, S.base x = .inl s → S.base y = .inl t →
        S.newFaces.childAdj.Adj x y → ∃ k, x = Sum.inl k := by
      intro x y s t ex ey hxy
      have m₁ := (S.childAdj_iff_model.1 hxy).2
      rw [ex, ey] at m₁
      obtain ⟨u, -, rfl, -⟩ := S.exists_inl_of_labelGraph (s := s) (t := t) m₁
      obtain ⟨k, hk, -⟩ := S.exists_kept_of_base ex
      exact ⟨k, hk⟩
    obtain ⟨i, hi⟩ := label ea eb h.1
    obtain ⟨j, hj⟩ := label eb ec h.2.1
    obtain ⟨k, hk⟩ := label ec ed h.2.2.1
    obtain ⟨l, hl⟩ := label ed ea h.2.2.2.1
    exact .inl ⟨i, j, k, l, hi, hj, hk, hl⟩
  · obtain ⟨u, v, rfl, rfl, -⟩ := hS.inl_of_relax hR hn
    obtain ⟨k, hk, -⟩ := S.exists_kept_of_base ea
    obtain ⟨k', hk', -⟩ := S.exists_kept_of_base ec
    exact (cross h ⟨k, k', hk, hk'⟩).imp id .inr
  · obtain ⟨u, v, rfl, rfl, -⟩ := hS.inl_of_relax hR hn
    obtain ⟨k, hk, -⟩ := S.exists_kept_of_base eb
    obtain ⟨k', hk', -⟩ := S.exists_kept_of_base ed
    rcases cross h.rotate ⟨k, k', hk, hk'⟩ with ⟨i, j, l, o, hi, hj, hl, ho⟩ | hh
    · exact .inl ⟨o, i, j, l, ho, hi, hj, hl⟩
    · exact .inr (.inl hh.swap.swap.swap.swap.swap)
  · have deleted : ∀ {a b c d : σ.Kept ⊕ S.New} {pa pb pc pd : S.region.Face},
        IsSquare S.newFaces.childAdj a b c d → S.base a = .inr pa → S.base b = .inr pb →
        S.base c = .inr pc → S.base d = .inr pd → s(pb, pd) ∈ S.ideal →
        S.IsHinged a b c d := by
      intro a b c d pa pb pc pd hq ea eb ec ed he
      obtain ⟨n, hn, hnp⟩ : ∃ n : S.New, n.1 = .inr pa ∧ a = .inr n := by
        rcases a with k | ⟨l | p, s⟩
        · exact absurd ea Sum.inl_ne_inr
        · exact absurd ea Sum.inl_ne_inr
        · exact ⟨_, congrArg Sum.inr (Sum.inr_injective ea), rfl⟩
      refine ⟨.inr ⟨pb, pd, eb, ed, he⟩, ?_, n, pa, hn, .inl hnp⟩
      rintro (⟨k, k', rfl, -⟩ | ⟨p', q', e₁, e₂, he'⟩)
      · exact absurd ea Sum.inl_ne_inr
      · obtain rfl : pa = p' := Sum.inr_injective (ea.symm.trans e₁)
        obtain rfl : pc = q' := Sum.inr_injective (ec.symm.trans e₂)
        have hq' := S.isSquare_base hq
        rw [ea, eb, ec, ed] at hq'
        obtain ⟨x, x', -, hn', hset⟩ :=
          exists_common_pair (isClosedComplex_cliques _) S.sparse he
        have g : ∀ {i j}, S.faceGraph.Adj i j → S.region.fineRegion.graph.Adj i j :=
          fun h => SimpleGraph.deleteEdges_le _ h
        have ha' : pa = x ∨ pa = x' := hset.subset ⟨(g hq'.1).symm, g hq'.2.2.2.1⟩
        have hc' : pc = x ∨ pc = x' := hset.subset ⟨g hq'.2.1, (g hq'.2.2.1).symm⟩
        have hac := adj_of_mem_sparse S.sparse he'
        rcases ha' with rfl | rfl <;> rcases hc' with rfl | rfl
        exacts [hac.ne rfl, hn' hac, hn' hac.symm, hac.ne rfl]
    rcases hpos with ⟨e₁, e₂, e₃, e₄⟩ | ⟨e₁, e₂, e₃, e₄⟩
    · exact .inr (.inr (deleted h.rotate e₃ e₂ e₄ e₁ (Sym2.eq_swap ▸ hE)))
    · exact .inr (.inl (deleted h e₃ e₁ e₄ e₂ hE))

/-- The two triangles beside the hinge of a square are oriented alike. -/
theorem IsTied.childSign_agree {τ s : F → F → F → SignType} (hT : S.IsTied τ s)
    (hor : S.IsOriented) (hS : S.IsCellular) {n m : S.New} {b d : σ.Kept ⊕ S.New}
    (h : IsSquare S.newFaces.childAdj (.inr n) b (.inr m) d) (hh : S.IsHinge b d) :
    S.childSign s (.inr n) b d = S.childSign s (.inr m) d b := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := h
  rcases hh with ⟨k, k', rfl, rfl⟩ | ⟨p, q, eb, ed, he⟩
  · exact hT.crossed n m k k' (fun e => h₆ (congrArg Sum.inl e))
      (fun e => h₅ (congrArg Sum.inr e)) (fun e => h₈ (S.newFaces.childAdj_inl_inl.2
        ⟨(S.childAdj_iff_model.1 h₂).1.trans (S.childAdj_iff_model.1 h₃).1, e⟩))
      h₁.symm h₄ h₂ h₃.symm
  · rcases b with k | r
    · exact absurd eb Sum.inl_ne_inr
    obtain hside := S.sideSign_eq_of_adj h₂
    have hside' := S.sideSign_eq_of_adj h₁
    rw [(S.childSign_of_adj s h₁ h₄.symm).1, (S.childSign_of_adj s h₃ h₂.symm).1,
      hside, hside']
    congr 1
    have f₁ := S.filled_adj_of_childAdj h₁
    have f₂ := S.filled_adj_of_childAdj h₂
    have f₃ := S.filled_adj_of_childAdj h₃
    have f₄ := S.filled_adj_of_childAdj h₄
    rw [eb] at f₁ f₂ ⊢
    rw [ed] at f₃ f₄ ⊢
    have hpq : S.filled.Adj (.inr p : (F ⊕ L) ⊕ S.region.Face) (.inr q) :=
      adj_of_mem_sparse S.sparse he
    have hne : S.base (.inr n) ≠ S.base (.inr m) := fun e => h₅ (S.base_injective
      ((S.childAdj_iff_model.1 h₁).1.trans (S.childAdj_iff_model.1 h₂).1) e)
    have opp := hor.surfaceSign_opposite hS hpq f₁.symm f₄ f₂ f₃.symm hne
    have sw := S.surfaceSign_swap (p := p) (a := .inr q) (z := S.base (.inr m)) hpq f₂ f₃.symm
    rw [← S.surfaceSign_rotate (S.base (.inr n)) (.inr p) (.inr q),
      S.surfaceSign_rotate (.inr p) (S.base (.inr m)) (.inr q), sw, opp, neg_neg]

/-- The value at a hinged square, at either new face beside the hinge, read from either of its
first two faces. -/
theorem IsTied.squareSign_hinged {τ s : F → F → F → SignType} (hT : S.IsTied τ s)
    (hor : S.IsOriented) (hS : S.IsCellular) {a b c d : σ.Kept ⊕ S.New}
    (hq : IsSquare S.newFaces.childAdj a b c d) (hh : S.IsHinged a b c d) :
    S.squareSign τ s b c d a = S.squareSign τ s a b c d ∧
      (∀ n, a = .inr n → S.squareSign τ s a b c d = S.childSign s a b d) ∧
      (∀ n, c = .inr n → S.squareSign τ s a b c d = S.childSign s c d b) := by
  have hno : ¬ S.IsHinge c a := fun e => hh.2.1 (S.isHinge_comm e)
  obtain ⟨n, p, -, hn⟩ := hh.2.2
  have notKept : ∀ i k : σ.Kept, a = .inl i → c = .inl k → False := by
    intro i k ea ec
    rcases hn with e | e
    · exact Sum.inl_ne_inr (ea.symm.trans e)
    · exact Sum.inl_ne_inr (ec.symm.trans e)
  classical
  have e₁ : S.squareSign τ s a b c d =
      if ∃ n, a = .inr n then S.childSign s a b d else S.childSign s c d b := by
    unfold squareSign
    split
    · exact (notKept _ _ rfl rfl).elim
    · exact if_pos hh.1
  have e₂ : S.squareSign τ s b c d a =
      if ∃ n, c = .inr n then S.childSign s c d b else S.childSign s a b d := by
    unfold squareSign
    split
    · exact (notKept _ _ rfl rfl).elim
    · exact if_neg hno
  rcases a with i | na <;> rcases c with k | nc
  · exact (notKept i k rfl rfl).elim
  · simp only [Sum.inr.injEq, reduceCtorEq, exists_false, if_false, exists_eq', if_true] at e₁ e₂
    exact ⟨e₂.trans e₁.symm, fun _ e => absurd e Sum.inl_ne_inr, fun _ _ => e₁⟩
  · simp only [Sum.inr.injEq, reduceCtorEq, exists_false, if_false, exists_eq', if_true] at e₁ e₂
    exact ⟨e₂.trans e₁.symm, fun _ _ => e₁, fun _ e => absurd e Sum.inl_ne_inr⟩
  · simp only [Sum.inr.injEq, exists_eq', if_true] at e₁ e₂
    have hag := hT.childSign_agree hor hS hq hh.1
    exact ⟨e₂.trans (hag.symm.trans e₁.symm), fun _ _ => e₁, fun _ _ => e₁.trans hag⟩

/-- The sign of a square does not see which face is first. -/
theorem IsTied.squareSign_rotate {τ s : F → F → F → SignType} (hT : S.IsTied τ s)
    (hor : S.IsOriented) (hS : S.IsCellular) {a b c d : σ.Kept ⊕ S.New}
    (hq : IsSquare S.newFaces.childAdj a b c d) :
    S.squareSign τ s b c d a = S.squareSign τ s a b c d := by
  rcases hS.kept_or_hinged hq with ⟨i, j, k, l, rfl, rfl, rfl, rfl⟩ | hh | hh
  · obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := hq
    obtain ⟨v₁, d₁⟩ := S.newFaces.childAdj_inl_inl.1 h₁
    obtain ⟨v₂, d₂⟩ := S.newFaces.childAdj_inl_inl.1 h₂
    obtain ⟨v₃, d₃⟩ := S.newFaces.childAdj_inl_inl.1 h₃
    obtain ⟨-, d₄⟩ := S.newFaces.childAdj_inl_inl.1 h₄
    exact hT.square _ _ _ _ ⟨d₁, d₂, d₃, d₄,
      fun e => h₅ (congrArg Sum.inl (Subtype.ext (Prod.ext (v₁.trans v₂) e))),
      fun e => h₆ (congrArg Sum.inl (Subtype.ext (Prod.ext (v₂.trans v₃) e))),
      fun e => h₇ (S.newFaces.childAdj_inl_inl.2 ⟨v₁.trans v₂, e⟩),
      fun e => h₈ (S.newFaces.childAdj_inl_inl.2 ⟨v₂.trans v₃, e⟩)⟩
  · exact (hT.squareSign_hinged hor hS hq hh).1
  · -- read from the second or the fourth face it is hinged
    obtain ⟨-, hb, hd⟩ := hT.squareSign_hinged hor hS hq.rotate hh
    obtain ⟨hr, hd', hb'⟩ := hT.squareSign_hinged hor hS hq.rotate.rotate.rotate hh.swap
    obtain ⟨n, p, -, hn | hn⟩ := hh.2.2
    · rw [hb n hn, hr, hb' n hn]
    · rw [hd n hn, hr, hd' n hn]

/-- A triangle of a child does not see which face is first and has opposite readings. -/
theorem IsTied.childSign_triangle {τ s : F → F → F → SignType} (hT : S.IsTied τ s)
    {u a b : σ.Kept ⊕ S.New} (hua : S.newFaces.childAdj.Adj u a)
    (hab : S.newFaces.childAdj.Adj a b) (hbu : S.newFaces.childAdj.Adj b u) :
    S.childSign s u a b ≠ 0 ∧ S.childSign s a b u = S.childSign s u a b ∧
      S.childSign s u b a = -S.childSign s u a b := by
  -- at a face of the region
  have core : ∀ {n : S.New} {p : S.region.Face} {a b : σ.Kept ⊕ S.New}, n.1 = .inr p →
      S.newFaces.childAdj.Adj (.inr n) a → S.newFaces.childAdj.Adj a b →
      S.newFaces.childAdj.Adj b (.inr n) →
      S.childSign s (.inr n) a b ≠ 0 ∧
        S.childSign s a b (.inr n) = S.childSign s (.inr n) a b ∧
        S.childSign s b (.inr n) a = S.childSign s (.inr n) a b ∧
        S.childSign s (.inr n) b a = -S.childSign s (.inr n) a b ∧
        S.childSign s b a (.inr n) = -S.childSign s (.inr n) a b ∧
        S.childSign s a (.inr n) b = -S.childSign s (.inr n) a b := by
    intro n p a b hn ha hab hb
    obtain ⟨e, e', e''⟩ := S.childSign_of_adj s ha hb.symm
    obtain ⟨k, k', k''⟩ := S.childSign_of_adj s hb.symm ha
    have hsw : S.childSign s (.inr n) b a = -S.childSign s (.inr n) a b := by
      rw [k, e, ← mul_neg]
      congr 1
      have f₁ := S.filled_adj_of_childAdj ha
      have f₂ := S.filled_adj_of_childAdj hb.symm
      have hbase : S.base (.inr n) = .inr p := congrArg (Sum.map Sum.inr id) hn
      rw [hbase] at f₁ f₂ ⊢
      exact S.surfaceSign_swap f₁ f₂ (S.filled_adj_of_childAdj hab)
    refine ⟨?_, e', e'', hsw, k'.trans hsw, k''.trans hsw⟩
    rw [e]
    obtain ⟨x, s'⟩ := n
    cases s' <;> simp [sideSign, S.surfaceSign_ne_zero]
  -- a new neighbour of a kept face or of a line is a face of the region
  have face : ∀ {x : σ.Kept ⊕ S.New} {n : S.New}, S.newFaces.childAdj.Adj x (.inr n) →
      (∀ (m : S.New) (q : S.region.Face), x = .inr m → m.1 ≠ .inr q) → ∃ p, n.1 = .inr p := by
    rintro (k | ⟨l | q, t⟩) ⟨l' | p, t'⟩ h hx
    · obtain ⟨-, p, e, -⟩ := S.newFaces.childAdj_inl_inr.1 h
      exact ⟨p, e⟩
    · exact ⟨p, rfl⟩
    · exact absurd (S.newFaces.childAdj_inr_inr.1 h).2 S.surfaceGraph_inl_inl
    · exact ⟨p, rfl⟩
    · exact absurd rfl (hx _ q rfl)
    · exact ⟨p, rfl⟩
  by_cases hall : ∃ i j k : σ.Kept, u = .inl i ∧ a = .inl j ∧ b = .inl k
  · obtain ⟨i, j, k, rfl, rfl, rfl⟩ := hall
    have d₁ := (S.newFaces.childAdj_inl_inl.1 hua).2
    have d₂ := (S.newFaces.childAdj_inl_inl.1 hab).2
    have d₃ := (S.newFaces.childAdj_inl_inl.1 hbu).2
    obtain ⟨hne, hsw⟩ := hT.corner i.1.2 j.1.2 k.1.2 ⟨d₁, d₃.symm, .inl d₂⟩
    obtain ⟨e₁, e₂⟩ := hT.triangle _ _ _ d₁ d₂ d₃
    obtain ⟨e₃, -⟩ := hT.triangle _ _ _ d₂ d₃ d₁
    obtain ⟨e₄, -⟩ := hT.triangle _ _ _ d₃.symm d₂.symm d₁.symm
    show s _ _ _ ≠ 0 ∧ s _ _ _ = s _ _ _ ∧ s _ _ _ = -s _ _ _
    rw [← e₁, ← e₃, ← e₄]
    exact ⟨hne, e₂, hsw⟩
  · obtain ⟨n, p, hn, hx⟩ : ∃ (n : S.New) (p : S.region.Face), n.1 = .inr p ∧
        (u = .inr n ∨ a = .inr n ∨ b = .inr n) := by
      rcases u with i | ⟨l | p, t⟩
      · rcases a with j | ⟨l' | p, t'⟩
        · rcases b with k | m
          · exact absurd ⟨i, j, k, rfl, rfl, rfl⟩ hall
          · obtain ⟨p, hp⟩ := face hbu.symm (fun _ _ e => absurd e Sum.inl_ne_inr)
            exact ⟨m, p, hp, .inr (.inr rfl)⟩
        · obtain ⟨p, hp⟩ := face hua (fun _ _ e => absurd e Sum.inl_ne_inr)
          exact absurd hp Sum.inl_ne_inr
        · exact ⟨_, p, rfl, .inr (.inl rfl)⟩
      · rcases a with j | m
        · obtain ⟨p, hp⟩ := face hua.symm (fun _ _ e => absurd e Sum.inl_ne_inr)
          exact absurd hp Sum.inl_ne_inr
        · refine (face hua fun m' q e h' => ?_).elim fun p hp => ⟨m, p, hp, .inr (.inl rfl)⟩
          obtain rfl := Sum.inr_injective e
          exact Sum.inl_ne_inr h'
      · exact ⟨_, p, rfl, .inl rfl⟩
    rcases hx with rfl | rfl | rfl
    · obtain ⟨c₁, c₂, c₃, c₄, -, -⟩ := core hn hua hab hbu
      exact ⟨c₁, c₂, c₄⟩
    · obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆⟩ := core hn hab hbu hua
      exact ⟨c₃.symm ▸ c₁, c₃.symm, by rw [c₅, c₃]⟩
    · obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆⟩ := core hn hbu hua hab
      exact ⟨c₂.symm ▸ c₁, c₃.trans c₂.symm, by rw [c₆, c₂]⟩

/-- Reversing a square reverses its sign. -/
theorem IsTied.squareSign_reverse {τ s : F → F → F → SignType} (hT : S.IsTied τ s)
    (hor : S.IsOriented) (hS : S.IsCellular) {a b c d : σ.Kept ⊕ S.New}
    (hq : IsSquare S.newFaces.childAdj a b c d) :
    S.squareSign τ s a b c d ≠ 0 ∧ S.squareSign τ s a d c b = -S.squareSign τ s a b c d := by
  have hrev : IsSquare S.newFaces.childAdj a d c b := hq.reverse.rotate
  -- the triangle at a new face beside a hinge
  have beside : ∀ {n : S.New} {x y : σ.Kept ⊕ S.New}, S.newFaces.childAdj.Adj (.inr n) x →
      S.newFaces.childAdj.Adj (.inr n) y → x ≠ y → S.IsHinge x y →
      S.childSign s (.inr n) x y ≠ 0 ∧
        S.childSign s (.inr n) y x = -S.childSign s (.inr n) x y := by
    rintro ⟨l | p, t⟩ x y hx hy hne hh
    · exfalso
      have hx₂ := (S.childAdj_iff_model.1 hx).2
      rcases hh with ⟨k, k', rfl, -⟩ | ⟨q, r, e₁, -, he⟩
      · exact Bool.false_ne_true (show false = true from hx₂)
      · rw [e₁] at hx₂
        exact S.not_touchAt_of_mem_ideal he _ hx₂
    · have f₁ := S.filled_adj_of_childAdj hx
      have f₂ := S.filled_adj_of_childAdj hy
      have f₃ := S.filled_adj_of_hinge rfl hx hy hne hh
      have hbase : S.base (.inr (⟨.inr p, t⟩ : S.New)) = .inr p := rfl
      rw [(S.childSign_of_adj s hx hy).1, (S.childSign_of_adj s hy hx).1,
        hbase, S.surfaceSign_swap (p := p) f₁ f₂ f₃, mul_neg]
      exact ⟨by cases t <;> simp [sideSign, S.surfaceSign_ne_zero], rfl⟩
  rcases hS.kept_or_hinged hq with ⟨i, j, k, l, rfl, rfl, rfl, rfl⟩ | hh | hh
  · obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := hq
    obtain ⟨v₁, d₁⟩ := S.newFaces.childAdj_inl_inl.1 h₁
    obtain ⟨v₂, d₂⟩ := S.newFaces.childAdj_inl_inl.1 h₂
    obtain ⟨v₃, d₃⟩ := S.newFaces.childAdj_inl_inl.1 h₃
    obtain ⟨-, d₄⟩ := S.newFaces.childAdj_inl_inl.1 h₄
    refine hT.corner _ _ _ ⟨d₁, d₄.symm, .inr ⟨k.1.2, d₁.symm, d₄.symm, d₃.symm, d₂.symm,
      fun e => h₆ (congrArg Sum.inl (Subtype.ext (Prod.ext (v₂.trans v₃) e))),
      fun e => h₅ (congrArg Sum.inl (Subtype.ext (Prod.ext (v₁.trans v₂) e))),
      fun e => h₈ (S.newFaces.childAdj_inl_inl.2 ⟨v₂.trans v₃, e⟩),
      fun e => h₇ (S.newFaces.childAdj_inl_inl.2 ⟨v₁.trans v₂, e⟩)⟩⟩
  · have hh' : S.IsHinged a d c b := ⟨S.isHinge_comm hh.1, hh.2.1, hh.2.2⟩
    obtain ⟨-, ha, hc⟩ := hT.squareSign_hinged hor hS hq hh
    obtain ⟨-, ha', hc'⟩ := hT.squareSign_hinged hor hS hrev hh'
    obtain ⟨n, p, -, rfl | rfl⟩ := hh.2.2
    · rw [ha n rfl, ha' n rfl]
      exact beside hq.1 hq.2.2.2.1.symm hq.2.2.2.2.2.1 hh.1
    · rw [hc n rfl, hc' n rfl]
      exact beside hq.2.2.1 hq.2.1.symm hq.2.2.2.2.2.1.symm (S.isHinge_comm hh.1)
  · have hh' : S.IsHinged d c b a := ⟨hh.1, fun e => hh.2.1 (S.isHinge_comm e),
      hh.2.2.imp fun _ => Exists.imp fun _ e => ⟨e.1, e.2.symm⟩⟩
    obtain ⟨-, hb, hd⟩ := hT.squareSign_hinged hor hS hq.rotate hh
    obtain ⟨-, hd', hb'⟩ := hT.squareSign_hinged hor hS hrev.rotate hh'
    rw [← hT.squareSign_rotate hor hS hq, ← hT.squareSign_rotate hor hS hrev]
    obtain ⟨n, p, -, rfl | rfl⟩ := hh.2.2
    · rw [hb n rfl, hb' n rfl]
      exact beside hq.2.1 hq.1.symm hq.2.2.2.2.1.symm hh.1
    · rw [hd n rfl, hd' n rfl]
      exact beside hq.2.2.2.1 hq.2.2.1.symm hq.2.2.2.2.1 (S.isHinge_comm hh.1)

/-- The sign of a corner of a square is that of the square. -/
theorem IsCellular.cornerSign_of_square (hS : S.IsCellular) (τ s : F → F → F → SignType)
    {u a c b : σ.Kept ⊕ S.New} (h : IsSquare S.newFaces.childAdj u a c b) :
    S.cornerSign τ s u a b = S.squareSign τ s u a c b := by
  have hex : ∃ c, IsSquare S.newFaces.childAdj a u b c := ⟨c, h.reverse⟩
  rw [cornerSign, dif_pos hex]
  have hx := hex.choose_spec
  obtain e := (hS.eq_or_eq_of_square h.reverse hx.2.2.2.1.symm hx.2.2.1).resolve_left
    hx.2.2.2.2.2.1.symm
  rw [e]

/-- The sign of a corner of a triangle is that of the triangle. -/
theorem cornerSign_of_adj (τ s : F → F → F → SignType) {u a b : σ.Kept ⊕ S.New}
    (h : S.newFaces.childAdj.Adj a b) : S.cornerSign τ s u a b = S.childSign s u a b := by
  rw [cornerSign, dif_neg]
  rintro ⟨c, hc⟩
  exact hc.2.2.2.2.2.2.1 h

/-- The cells at an edge from a face of the region are oriented alike. -/
theorem IsTied.cornerSign_face {τ s : F → F → F → SignType} (hT : S.IsTied τ s)
    (hor : S.IsOriented) (hS : S.IsCellular) {n : S.New} {p : S.region.Face} (hn : n.1 = .inr p)
    {a b b' : σ.Kept ⊕ S.New} (h : IsCorner S.newFaces.childAdj (.inr n) a b)
    (h' : IsCorner S.newFaces.childAdj (.inr n) a b') (hne : b ≠ b') :
    S.cornerSign τ s (.inr n) a b' = -S.cornerSign τ s (.inr n) a b := by
  have hbase : S.base (.inr n) = .inr p := congrArg (Sum.map Sum.inr id) hn
  have ha := h.1
  -- the third vertex of the triangle that gives the sign of a corner
  have apex : ∀ {b}, IsCorner S.newFaces.childAdj (.inr n) a b → ∃ c,
      S.vertexOf c = S.vertexOf (.inr n) ∧ S.filled.Adj (.inr p) (S.base c) ∧
        S.filled.Adj (S.base a) (S.base c) ∧ S.cornerSign τ s (.inr n) a b =
          S.sideSign n * S.surfaceSign (.inr p) (S.base a) (S.base c) ∧
        (c = b ∨ IsSquare S.newFaces.childAdj (.inr n) a c b) := by
    intro b hb
    have hv := (S.childAdj_iff_model.1 hb.2.1).1.symm
    have f₂ : S.filled.Adj (.inr p) (S.base b) := hbase ▸ S.filled_adj_of_childAdj hb.2.1
    rcases hb.2.2 with hab | ⟨c, hc⟩
    · refine ⟨b, hv, f₂, S.filled_adj_of_childAdj hab, ?_, .inl rfl⟩
      rw [cornerSign_of_adj τ s hab, (S.childSign_of_adj s ha hb.2.1).1, hbase]
    · have hq : IsSquare S.newFaces.childAdj (.inr n) a c b := hc.reverse
      rw [hS.cornerSign_of_square τ s hq]
      rcases hS.kept_or_hinged hq with ⟨i, j, k, l, e, -⟩ | hh | hh
      · exact absurd e Sum.inr_ne_inl
      · refine ⟨b, hv, f₂, S.filled_adj_of_hinge hn ha hb.2.1 hq.2.2.2.2.2.1 hh.1, ?_, .inl rfl⟩
        rw [(hT.squareSign_hinged hor hS hq hh).2.1 n rfl, (S.childSign_of_adj s ha hb.2.1).1,
          hbase]
      · obtain ⟨_, _, -, e⟩ | ⟨q, r, ec, en, he⟩ := hh.1
        · exact absurd e Sum.inr_ne_inl
        obtain rfl : r = p := Sum.inr_injective (en.symm.trans hbase)
        obtain ⟨m, rfl⟩ : ∃ m, a = Sum.inr m := by
          rcases a with k | m
          · have hm := (S.childAdj_iff_model.1 ha).2
            rw [hbase] at hm
            exact absurd (show S.TouchAt (.inl k.1.2) r from hm)
              (S.not_touchAt_of_mem_ideal (Sym2.eq_swap ▸ he) _)
          · exact ⟨m, rfl⟩
        refine ⟨c, (S.childAdj_iff_model.1 hq.2.1).1.symm.trans
          (S.childAdj_iff_model.1 ha).1.symm, ?_, S.filled_adj_of_childAdj hq.2.1, ?_, .inr hq⟩
        · rw [ec]
          exact (adj_of_mem_sparse S.sparse he).symm
        · rw [← hT.squareSign_rotate hor hS hq, (hT.squareSign_hinged hor hS hq.rotate hh).2.1 m rfl,
            (S.childSign_of_adj s hq.2.1 ha.symm).1, hbase, S.sideSign_eq_of_adj ha,
            ← S.surfaceSign_rotate (.inr r) (S.base (.inr m)) (S.base c)]
  obtain ⟨c, hv, hc₁, hc₂, hval, hcase⟩ := apex h
  obtain ⟨c', hv', hc₁', hc₂', hval', hcase'⟩ := apex h'
  have hcc : S.base c ≠ S.base c' := fun e => by
    obtain rfl := S.base_injective (hv.trans hv'.symm) e
    rcases hcase with rfl | hq <;> rcases hcase' with rfl | hq'
    · exact hne rfl
    · exact hq'.2.2.2.2.2.2.1 h.2.1
    · exact hq.2.2.2.2.2.2.1 h'.2.1
    · exact hne ((hS.eq_or_eq_of_square hq hq'.2.2.2.1.symm hq'.2.2.1).resolve_left
        hq'.2.2.2.2.2.1.symm).symm
  have fa : S.filled.Adj (.inr p) (S.base a) := hbase ▸ S.filled_adj_of_childAdj ha
  rw [hval, hval', hor.surfaceSign_opposite hS fa hc₁ hc₂ hc₁' hc₂' hcc, mul_neg]

/-- **The sign of all corners of the children is a corner sign.** -/
theorem IsTied.isCornerSign_childAdj {τ s : F → F → F → SignType} (hT : S.IsTied τ s)
    (hor : S.IsOriented) (hS : S.IsCellular) :
    IsCornerSign S.newFaces.childAdj (S.childSign s) (S.cornerSign τ s) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u a b hc
    rcases hc.2.2 with hab | ⟨c, hq⟩
    · obtain ⟨h₁, -, h₃⟩ := hT.childSign_triangle hc.1 hab hc.2.1.symm
      rw [cornerSign_of_adj τ s hab, cornerSign_of_adj τ s hab.symm]
      exact ⟨h₁, h₃⟩
    · rw [hS.cornerSign_of_square τ s hq.reverse,
        hS.cornerSign_of_square τ s (hq.reverse.reverse.rotate)]
      exact hT.squareSign_reverse hor hS hq.reverse
  · intro u a b b' hc hc' hne
    by_cases hk : ∃ k k', u = Sum.inl k ∧ a = Sum.inl k'
    · obtain ⟨k, k', rfl, rfl⟩ := hk
      exact hT.kept_edge k k' b b' hc hc' hne
    by_cases hu : ∃ (n : S.New) (p : S.region.Face), u = .inr n ∧ n.1 = .inr p
    · obtain ⟨n, p, rfl, hn⟩ := hu
      exact hT.cornerSign_face hor hS hn hc hc' hne
    -- the reversed edge starts at a face of the region
    obtain ⟨n, p, rfl, hn⟩ : ∃ (n : S.New) (p : S.region.Face), a = .inr n ∧ n.1 = .inr p := by
      rcases a with j | ⟨l' | p, t'⟩
      · rcases u with i | ⟨l | p, t⟩
        · exact absurd ⟨i, j, rfl, rfl⟩ hk
        · obtain ⟨-, q, e, -⟩ := S.newFaces.childAdj_inl_inr.1 hc.1.symm
          exact absurd e Sum.inl_ne_inr
        · exact absurd ⟨_, p, rfl, rfl⟩ hu
      · rcases u with i | ⟨l | p, t⟩
        · obtain ⟨-, q, e, -⟩ := S.newFaces.childAdj_inl_inr.1 hc.1
          exact absurd e Sum.inl_ne_inr
        · exact absurd (S.newFaces.childAdj_inr_inr.1 hc.1).2 S.surfaceGraph_inl_inl
        · exact absurd ⟨_, p, rfl, rfl⟩ hu
      · exact ⟨_, p, rfl, rfl⟩
    have back : ∀ {b}, IsCorner S.newFaces.childAdj u (.inr n) b → ∃ z,
        IsCorner S.newFaces.childAdj (.inr n) u z ∧
        S.cornerSign τ s u (.inr n) b = -S.cornerSign τ s (.inr n) u z ∧
        (z = b ∧ S.newFaces.childAdj.Adj u z ∨
          IsSquare S.newFaces.childAdj u (.inr n) z b) := by
      intro b hb
      rcases hb.2.2 with hab | ⟨c, hq⟩
      · refine ⟨b, ⟨hb.1.symm, hab, .inl hb.2.1⟩, ?_, .inl ⟨rfl, hb.2.1⟩⟩
        obtain ⟨-, r₁, sw⟩ := hT.childSign_triangle hb.1 hab hb.2.1.symm
        obtain ⟨-, r₂, -⟩ := hT.childSign_triangle hb.2.1 hab.symm hb.1.symm
        obtain ⟨-, r₃, -⟩ := hT.childSign_triangle hab.symm hb.1.symm hb.2.1
        rw [cornerSign_of_adj τ s hab, cornerSign_of_adj τ s hb.2.1, r₃, r₂, sw, neg_neg]
      · refine ⟨c, ⟨hb.1.symm, hq.2.2.2.1.symm, .inr ⟨b, hq.reverse⟩⟩, ?_, .inr hq.reverse⟩
        rw [hS.cornerSign_of_square τ s hq.reverse, hS.cornerSign_of_square τ s hq,
          ← (hT.squareSign_rotate hor hS hq).trans rfl, (hT.squareSign_reverse hor hS hq.reverse).2,
          neg_neg]
    obtain ⟨z, hz, hzv, hzc⟩ := back hc
    obtain ⟨z', hz', hzv', hzc'⟩ := back hc'
    have hzne : z ≠ z' := fun e => by
      subst e
      rcases hzc with ⟨rfl, hadj⟩ | hq <;> rcases hzc' with ⟨e', hadj'⟩ | hq'
      · exact hne e'
      · exact hq'.2.2.2.2.2.2.1 hadj
      · exact hq.2.2.2.2.2.2.1 hadj'
      · exact hne ((hS.eq_or_eq_of_square hq hq'.2.2.2.1.symm hq'.2.2.1).resolve_left
          hq'.2.2.2.2.2.1.symm).symm
    rw [hzv, hzv', hT.cornerSign_face hor hS hn hz hz' hzne]
  · intro u a b hua hab hbu
    rw [cornerSign_of_adj τ s hab, cornerSign_of_adj τ s hbu]
    exact ⟨rfl, (hT.childSign_triangle hua hab hbu).2.1⟩
  · intro a b c d hq
    rw [hS.cornerSign_of_square τ s hq, hS.cornerSign_of_square τ s hq.rotate]
    exact hT.squareSign_rotate hor hS hq

end CutRegion

end Manifold3.Pattern

end
