/-
The cells of the children of a cut region at their new faces.
-/
import Canon.Lemmas.Combinatorics.FinePattern.AttachCells
import Canon.Lemmas.Manifold3.Pattern.CutRegionModel

/-!
# Cells of the children at new faces

An edge of a new face has two cells: two small triangles or chosen ideal vertices inside the
surface, a small triangle and a junction on its boundary, and with a parent face a junction and
either a corner or, where the rim crosses a cusp, one square.

## Main definitions and results

* `Manifold3.Pattern.CutRegion.IsCellular`: what the parent and the cut supply.
* `Manifold3.Pattern.CutRegion.cliqueFree_childAdj`.
* `Manifold3.Pattern.CutRegion.IsCellular.encard_cells`: two cells at every edge.
-/

noncomputable section

open FinePattern

namespace Manifold3.Pattern

attribute [local instance] Region.decEq Region.decEqColour Region.finite

namespace CutRegion

variable {G F V L : Type} [Group G] [MulAction G F] {D : SimpleGraph F} [MulAction G V]
  [MulAction G L] {σ : Skeleton G D V} (S : CutRegion σ L)

/-- What the parent and the cut supply for the cells of the children: a parent pattern without
four pairwise adjacent faces whose opposite faces at an ideal vertex meet nowhere else, a
triangulated surface with lines that are whole lines of the rim, one square where the rim crosses a
cusp, and the cells between kept faces. -/
structure IsCellular : Prop where
  /-- No four parent faces are pairwise adjacent. -/
  cliqueFree : D.CliqueFree 4
  /-- Opposite parent faces at an ideal vertex have two common neighbours. -/
  eq_or_eq : ∀ a b c d, IsSquare D a b c d → ∀ w, D.Adj a w → D.Adj c w → w = b ∨ w = d
  /-- The region is a surface. -/
  surface : IsSurfaceComplex S.region.faces S.region.bd S.region.next
  /-- A line of the rim in the cusps is a whole line of the boundary. -/
  line_iff : ∀ y l, S.label y = .inr l ↔ S.label (S.region.next y) = .inr l
  /-- Where the rim crosses a cusp the two parent faces have one more common neighbour. -/
  crossed : ∀ (n : S.New) (k k' : σ.Kept), k ≠ k' →
    S.newFaces.childAdj.Adj (.inl k) (.inr n) → S.newFaces.childAdj.Adj (.inl k') (.inr n) →
    ¬ D.Adj k.1.2 k'.1.2 →
    {c | S.newFaces.childAdj.Adj (.inl k) c ∧ S.newFaces.childAdj.Adj (.inl k') c}.encard = 2
  /-- An edge of two kept faces has two cells. -/
  kept_cells : ∀ k k' : σ.Kept, S.newFaces.childAdj.Adj (.inl k) (.inl k') →
    {w | S.newFaces.childAdj.Adj (.inl k) w ∧ S.newFaces.childAdj.Adj (.inl k') w}.encard +
      {e : (σ.Kept ⊕ S.New) × (σ.Kept ⊕ S.New) |
        IsSquare S.newFaces.childAdj (.inl k) (.inl k') e.1 e.2}.encard = 2
  /-- The cells at a kept face are connected about it. -/
  kept_link : ∀ (k : σ.Kept) a b, S.newFaces.childAdj.Adj (.inl k) a →
    S.newFaces.childAdj.Adj (.inl k) b →
    Relation.ReflTransGen (IsCorner S.newFaces.childAdj (.inl k)) a b

variable {S}

/-- The faces of the region are a surface. -/
theorem IsCellular.surface_face (hS : S.IsCellular) :
    IsSurfaceComplex (cliques S.region.fineRegion.graph) S.region.faceBoundary
      (doublePerm S.region.fineRegion.next) :=
  isSurfaceComplex_fine S.region.fineRegion.isBoundary
    (isSurfaceComplex_fine S.region.subdivide.isBoundary
      (isSurfaceComplex_fine S.region.isBoundary hS.surface))

/-- Where the label changes both labels are parent faces. -/
theorem IsCellular.exists_inl_of_change (hS : S.IsCellular)
    {x : S.region.fineRegion.Pos × Bool}
    (hne : S.region.faceLabel S.label x ≠
      S.region.faceLabel S.label (doublePerm S.region.fineRegion.next x)) :
    ∃ u v, S.region.faceLabel S.label x = .inl u ∧
      S.region.faceLabel S.label (doublePerm S.region.fineRegion.next x) = .inl v := by
  let Γ : SimpleGraph (F ⊕ L) :=
    SimpleGraph.fromRel fun a c => (∃ u, a = .inl u) ∧ ∃ v, c = .inl v
  have hΓ : ∀ y, S.label y = S.label (S.region.next y) ∨
      Γ.Adj (S.label y) (S.label (S.region.next y)) := fun y => by
    refine or_iff_not_imp_left.2 fun hne => ?_
    rcases h₁ : S.label y with u | l
    · rcases h₂ : S.label (S.region.next y) with v | l
      · rw [h₁, h₂] at hne
        exact ⟨hne, .inl ⟨⟨u, rfl⟩, v, rfl⟩⟩
      · exact absurd ((((hS.line_iff y l).2 h₂)).trans h₂.symm) hne
    · exact absurd (h₁.trans ((hS.line_iff y l).1 h₁).symm) hne
  rcases ((S.region.isLabelling_faceLabel hΓ).eq_or_adj x).resolve_left hne |>.2 with
    ⟨⟨u, hu⟩, v, hv⟩ | ⟨⟨v, hv⟩, u, hu⟩
  · exact ⟨u, v, hu, hv⟩
  · exact ⟨u, v, hu, hv⟩

variable (S)

/-- The squares of the model: old ones, crossings of cusps, and chosen ideal vertices. -/
theorem model_square {a c d e : (F ⊕ L) ⊕ S.region.Face} (h : IsSquare S.model a c d e) :
    (∃ s t r q, a = .inl s ∧ c = .inl t ∧ d = .inl r ∧ e = .inl q) ∨
      (∃ s t, S.relaxGraph.Adj s t ∧ ¬ S.labelGraph.Adj s t ∧
        ((a = .inl s ∧ d = .inl t) ∨ (c = .inl s ∧ e = .inl t))) ∨
      ∃ p q r r', s(p, q) ∈ S.ideal ∧
        ((a = .inr p ∧ d = .inr q ∧ c = .inr r ∧ e = .inr r') ∨
          (c = .inr p ∧ e = .inr q ∧ a = .inr r ∧ d = .inr r')) := by
  refine S.region.pattern_square (fun y => or_iff_not_imp_left.2 fun hne => ?_)
    S.labelGraph_le_relaxGraph S.sparse.1 h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1
    h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2
  rw [relaxGraph, SimpleGraph.fromRel_adj]
  exact ⟨hne, .inl (.inr ⟨y, rfl, rfl⟩)⟩

/-- The labels without the parent faces are isolated. -/
theorem exists_inl_of_labelGraph {s t : F ⊕ L} (h : S.labelGraph.Adj s t) :
    ∃ u v, s = .inl u ∧ t = .inl v ∧ D.Adj u v := by
  rcases s with u | l <;> rcases t with v | l'
  · exact ⟨u, v, rfl, rfl, h⟩
  · exact absurd (show false = true from h) Bool.false_ne_true
  · exact absurd (show false = true from h) Bool.false_ne_true
  · exact (show False from h).elim

/-- No four faces of a child are pairwise adjacent. -/
theorem cliqueFree_childAdj (hD : D.CliqueFree 4) : S.newFaces.childAdj.CliqueFree 4 := by
  classical
  have hlab : S.labelGraph.CliqueFree 4 := by
    intro s hs
    have hleft : ∀ a ∈ s, ∃ u, a = Sum.inl u := fun a ha => by
      obtain ⟨c, hc, hca⟩ := s.exists_mem_ne (by rw [hs.2]; norm_num) a
      obtain ⟨u, -, rfl, -⟩ := S.exists_inl_of_labelGraph (hs.1 ha hc hca.symm)
      exact ⟨u, rfl⟩
    refine hD (s.preimage Sum.inl Sum.inl_injective.injOn) ⟨fun u hu v hv hne => ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_preimage] at hu hv
      exact SimpleGraph.sum_adj_inl.1 (hs.1 hu hv fun e => hne (Sum.inl_injective e))
    · rw [← hs.2, ← Finset.card_map Function.Embedding.inl]
      congr 1
      ext a
      simp only [Finset.mem_map, Finset.mem_preimage, Function.Embedding.inl_apply]
      exact ⟨fun ⟨u, hu, e⟩ => e ▸ hu, fun ha => by
        obtain ⟨u, rfl⟩ := hleft a ha
        exact ⟨u, ha, rfl⟩⟩
  intro s hs
  have hmodel := attach_cliqueFree_four (G := S.labelGraph) S.isConvexBoundary_faceGraph.toIsInducedBoundary
    (fineGraph_cliqueFree_four.anti (SimpleGraph.deleteEdges_le S.ideal)) S.isLabelling_label hlab
  have hinj : Set.InjOn S.base s := fun a ha c hc e => by
    by_contra hne
    exact (S.childAdj_iff_model.1 (hs.1 ha hc hne)).2.ne e
  refine hmodel (s.image S.base) ⟨?_, (Finset.card_image_of_injOn hinj).trans hs.2⟩
  rw [Finset.coe_image]
  rintro _ ⟨a, ha, rfl⟩ _ ⟨c, hc, rfl⟩ hne
  exact (S.childAdj_iff_model.1 (hs.1 ha hc fun e => hne (congrArg S.base e))).2

variable {S}

/-- Two faces of the region have two cells at their edge. -/
theorem IsCellular.encard_cells_face (hS : S.IsCellular) {p q : S.region.Face}
    (h : S.faceGraph.Adj p q) :
    {z | S.model.Adj (.inr p) z ∧ S.model.Adj (.inr q) z}.encard +
      {e : ((F ⊕ L) ⊕ S.region.Face) × ((F ⊕ L) ⊕ S.region.Face) |
        IsSquare S.model (.inr p) (.inr q) e.1 e.2}.encard = 2 := by
  have hfine := SimpleGraph.deleteEdges_le _ h
  have hH := S.isConvexBoundary_faceGraph.toIsInducedBoundary
  have htri : {z | S.model.Adj (.inr p) z ∧ S.model.Adj (.inr q) z} =
      Sum.inr '' {r | S.faceGraph.Adj p r ∧ S.faceGraph.Adj q r} ∪
        Sum.inl '' {t | S.TouchAt t p ∧ S.TouchAt t q} := by
    ext (t | r) <;> simp [TouchAt]
  have hsq : {e : ((F ⊕ L) ⊕ S.region.Face) × ((F ⊕ L) ⊕ S.region.Face) |
      IsSquare S.model (.inr p) (.inr q) e.1 e.2} =
      Prod.map Sum.inr Sum.inr '' {e : S.region.Face × S.region.Face |
        IsSquare S.faceGraph p q e.1 e.2} := by
    ext ⟨z, w⟩
    constructor
    · intro hz
      rcases S.model_square hz with ⟨_, _, _, _, e, -⟩ | ⟨_, _, -, -, ⟨e, -⟩ | ⟨e, -⟩⟩ |
        ⟨_, _, r, r', -, ⟨-, rfl, -, rfl⟩ | ⟨-, rfl, -, rfl⟩⟩
      · exact absurd e Sum.inr_ne_inl
      · exact absurd e Sum.inr_ne_inl
      · exact absurd e Sum.inr_ne_inl
      all_goals
        refine ⟨(_, _), ⟨h, hz.2.1, hz.2.2.1, hz.2.2.2.1, ?_, ?_, hz.2.2.2.2.2.2.1,
          hz.2.2.2.2.2.2.2⟩, rfl⟩
        · exact fun e => hz.2.2.2.2.1 (congrArg Sum.inr e)
        · exact fun e => hz.2.2.2.2.2.1 (congrArg Sum.inr e)
    · rintro ⟨⟨r, r'⟩, hr, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
      exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1,
        fun e => hr.2.2.2.2.1 (Sum.inr_injective e),
        fun e => hr.2.2.2.2.2.1 (Sum.inr_injective e), hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2⟩
  have hcells : {r | S.faceGraph.Adj p r ∧ S.faceGraph.Adj q r}.encard +
      {e : S.region.Face × S.region.Face | IsSquare S.faceGraph p q e.1 e.2}.encard =
        {r | S.region.fineRegion.graph.Adj p r ∧ S.region.fineRegion.graph.Adj q r}.encard :=
    encard_cells_deleteEdges (isClosedComplex_cliques _) S.sparse h
  rw [htri, hsq, Set.encard_union_eq (by
      simp [Set.disjoint_left]),
    Sum.inr_injective.encard_image, Sum.inl_injective.encard_image,
    (Sum.inr_injective.prodMap Sum.inr_injective).encard_image,
    add_right_comm, hcells, ← trianglesAt_cliques hfine]
  by_cases hx : ∃ x, ({p, q} : Finset S.region.Face) =
      {S.region.faceBoundary x, S.region.faceBoundary (doublePerm S.region.fineRegion.next x)}
  · obtain ⟨x, hx⟩ := hx
    have hlabel : {t | S.TouchAt t p ∧ S.TouchAt t q} = {S.region.faceLabel S.label x} := by
      ext t
      refine Iff.trans ?_ (touches_consecutive_iff (t := t) (x := x) hH S.isLabelling_label)
      have hp : p ∈ ({p, q} : Finset S.region.Face) := by simp
      have hq : q ∈ ({p, q} : Finset S.region.Face) := by simp
      rw [hx, Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
      exacts [absurd h (SimpleGraph.irrefl _), Iff.rfl, and_comm,
        absurd h (SimpleGraph.irrefl _)]
    have h1 := hS.surface_face.boundary x
    rw [hlabel, Set.encard_singleton]
    have hp : p ∈ ({p, q} : Finset S.region.Face) := by simp
    have hq : q ∈ ({p, q} : Finset S.region.Face) := by simp
    rw [hx, Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · exact absurd h (SimpleGraph.irrefl _)
    · rw [h1]; norm_num
    · rw [trianglesAt_comm, h1]; norm_num
    · exact absurd h (SimpleGraph.irrefl _)
  · rw [hS.surface_face.interior p q h.ne (pair_mem_cliques hfine) fun x e => hx ⟨x, e⟩,
      show {t | S.TouchAt t p ∧ S.TouchAt t q} = ∅ from
        Set.eq_empty_of_forall_notMem fun t ⟨h₁, h₂⟩ => ?_, Set.encard_empty, add_zero]
    obtain ⟨x, ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩, -⟩ := attach_junction hH S.isLabelling_label h h₁ h₂
    · exact hx ⟨x, by rw [e₁, e₂]⟩
    · exact hx ⟨x, by rw [e₁, e₂, Finset.pair_comm]⟩

/-- A square through a face of the region and a label lies where the label changes between
parent faces that are not adjacent, the other label opposite the first. -/
theorem IsCellular.square_at_label (hS : S.IsCellular) {x : S.region.fineRegion.Pos × Bool}
    {t : F ⊕ L} (ht : t = S.region.faceLabel S.label x ∨
      t = S.region.faceLabel S.label (doublePerm S.region.fineRegion.next x))
    {z w : (F ⊕ L) ⊕ S.region.Face}
    (h : IsSquare S.model
      (.inr (S.region.faceBoundary (doublePerm S.region.fineRegion.next x))) (.inl t) z w) :
    ∃ u v, t = .inl u ∧ w = .inl (.inl v) ∧ u ≠ v ∧ ¬ D.Adj u v := by
  rcases S.model_square h with ⟨_, _, _, _, e, -⟩ | ⟨s, t', hR, hn, ⟨e, -⟩ | ⟨e, rfl⟩⟩ |
    ⟨_, _, _, _, -, ⟨-, -, e, -⟩ | ⟨e, -⟩⟩
  · exact absurd e Sum.inr_ne_inl
  · exact absurd e Sum.inr_ne_inl
  · obtain rfl := Sum.inl_injective e
    have ht' : t' = S.region.faceLabel S.label x ∨
        t' = S.region.faceLabel S.label (doublePerm S.region.fineRegion.next x) :=
      (touches_apply_iff S.isConvexBoundary_faceGraph.injective).1 h.2.2.2.1.symm
    have hne : S.region.faceLabel S.label x ≠
        S.region.faceLabel S.label (doublePerm S.region.fineRegion.next x) := fun e' => by
      rw [← e', or_self] at ht ht'
      exact hR.ne (ht.trans ht'.symm)
    obtain ⟨u, v, hu, hv⟩ := hS.exists_inl_of_change hne
    rw [hu, hv] at ht ht'
    rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl
    · exact absurd rfl hR.ne
    · exact ⟨u, v, rfl, rfl, fun e' => hR.ne (congrArg Sum.inl e'), hn⟩
    · exact ⟨v, u, rfl, rfl, fun e' => hR.ne (congrArg Sum.inl e'), hn⟩
    · exact absurd rfl hR.ne
  · exact absurd e Sum.inl_ne_inr
  · exact absurd e Sum.inl_ne_inr

/-- An edge of a face of the region and a label has two cells in the child. -/
theorem IsCellular.encard_cells_label (hS : S.IsCellular) {n : S.New} {p : S.region.Face}
    (hn : n.1 = .inr p) {a : σ.Kept ⊕ S.New} {t : F ⊕ L} (ha : S.base a = .inl t)
    (h : S.newFaces.childAdj.Adj (.inr n) a) :
    {w | S.newFaces.childAdj.Adj (.inr n) w ∧ S.newFaces.childAdj.Adj a w}.encard +
      {e : (σ.Kept ⊕ S.New) × (σ.Kept ⊕ S.New) |
        IsSquare S.newFaces.childAdj (.inr n) a e.1 e.2}.encard = 2 := by
  have hH := S.isConvexBoundary_faceGraph.toIsInducedBoundary
  have hl := S.isLabelling_label
  have hbase : S.base (.inr n) = .inr p := congrArg (Sum.map Sum.inr id) hn
  have hv := (S.childAdj_iff_model.1 h).1
  have htouch : S.TouchAt t p := by
    have := (S.childAdj_iff_model.1 h).2
    rw [hbase, ha] at this
    exact this
  obtain ⟨x, rfl, ht⟩ := htouch
  rw [S.encard_triangles_base h, hbase, ha]
  have sq : ∀ e : (σ.Kept ⊕ S.New) × (σ.Kept ⊕ S.New),
      IsSquare S.newFaces.childAdj (.inr n) a e.1 e.2 →
      ∃ u v, t = .inl u ∧ S.base e.2 = .inl (.inl v) ∧ u ≠ v ∧ ¬ D.Adj u v := by
    intro e he
    have := S.isSquare_base he
    rw [hbase, ha] at this
    exact hS.square_at_label ht this
  by_cases hne : S.region.faceLabel S.label x =
      S.region.faceLabel S.label (doublePerm S.region.fineRegion.next x)
  · have ht' : t = S.region.faceLabel S.label x := by rwa [← hne, or_self] at ht
    rw [ht', encard_common_same hH hl hne,
      Set.encard_eq_zero.2 (Set.eq_empty_of_forall_notMem fun e he => ?_), add_zero]
    obtain ⟨u, v, htu, hw, huv, -⟩ := sq e he
    have hw' := (S.childAdj_iff_model.1 he.2.2.2.1).2
    rw [hbase, hw] at hw'
    have hv' := (touches_apply_iff hH.injective).1
      (show S.TouchAt (.inl v) _ from hw'.symm)
    rw [← hne, or_self, ← ht', htu] at hv'
    exact huv (Sum.inl_injective hv').symm
  · obtain ⟨u, v, hu, hv'⟩ := hS.exists_inl_of_change hne
    by_cases hD : D.Adj u v
    · rw [encard_common_change_adj (G := S.labelGraph) hH hl hne
          (by rw [hu, hv']; exact hD) ht,
        Set.encard_eq_zero.2 (Set.eq_empty_of_forall_notMem fun e he => ?_), add_zero]
      obtain ⟨u', v', htu, hw, huv, hn'⟩ := sq e he
      have hw' := (S.childAdj_iff_model.1 he.2.2.2.1).2
      rw [hbase, hw] at hw'
      have h' := (touches_apply_iff hH.injective).1
        (show S.TouchAt (.inl v') _ from hw'.symm)
      rw [hu, hv', htu, Sum.inl.injEq, Sum.inl.injEq] at ht
      rw [hu, hv', Sum.inl.injEq, Sum.inl.injEq] at h'
      rcases ht with rfl | rfl <;> rcases h' with rfl | rfl
      exacts [huv rfl, hn' hD, hn' hD.symm, huv rfl]
    · rw [encard_common_change_not_adj (G := S.labelGraph) hH hl hne
          (by rw [hu, hv']; exact hD) ht]
      -- the other label, kept at the same vertex
      obtain ⟨u₁, v₁, htu, hother, huv₁, hD₁⟩ : ∃ u₁ v₁, t = .inl u₁ ∧
          S.TouchAt (.inl v₁)
            (S.region.faceBoundary (doublePerm S.region.fineRegion.next x)) ∧
          u₁ ≠ v₁ ∧ ¬ D.Adj u₁ v₁ := by
        rcases ht with rfl | rfl
        · exact ⟨u, v, hu, ⟨x, rfl, .inr hv'.symm⟩,
            fun e => hne (by rw [hu, hv', e]), hD⟩
        · exact ⟨v, u, hv', ⟨x, rfl, .inl hu.symm⟩,
            fun e => hne (by rw [hu, hv', e]), fun e => hD e.symm⟩
      obtain ⟨k', hk', hbk'⟩ := S.exists_child_of_model (n := n) (z := .inl (.inl v₁))
        (by rw [hbase]; exact hother)
      subst htu
      obtain ⟨k, rfl⟩ : ∃ k, a = Sum.inl k := by
        rcases a with k | ⟨l | q, s⟩
        · exact ⟨k, rfl⟩
        · exact absurd (Sum.inl_injective ha) Sum.inr_ne_inl
        · exact absurd ha Sum.inr_ne_inl
      obtain ⟨k', rfl⟩ : ∃ k, k' = Sum.inl k := by
        rcases k' with k | ⟨l | q, s⟩
        · exact ⟨k, rfl⟩
        · exact absurd (Sum.inl_injective hbk') Sum.inr_ne_inl
        · exact absurd hbk' Sum.inr_ne_inl
      have eu : k.1.2 = u₁ := Sum.inl_injective (Sum.inl_injective ha)
      have ev : k'.1.2 = v₁ := Sum.inl_injective (Sum.inl_injective hbk')
      have hkv : S.vertexOf (.inl k) = S.vertexOf (.inl k') :=
        hv.symm.trans (S.childAdj_iff_model.1 hk').1
      have hkk : ¬ S.newFaces.childAdj.Adj (.inl k) (.inl k') := fun e =>
        hD₁ (eu ▸ ev ▸ (S.newFaces.childAdj_inl_inl.1 e).2)
      have hne' : k ≠ k' := fun e => huv₁ (by rw [← eu, ← ev, e])
      obtain ⟨c, d, hcd, hset⟩ := Set.encard_eq_two.1
        (hS.crossed n k k' hne' h.symm hk'.symm (eu ▸ ev ▸ hD₁))
      obtain ⟨o, hon, ho, ho', honly⟩ : ∃ o, o ≠ Sum.inr n ∧
          S.newFaces.childAdj.Adj (.inl k) o ∧ S.newFaces.childAdj.Adj (.inl k') o ∧
          ∀ z, S.newFaces.childAdj.Adj (.inl k) z → S.newFaces.childAdj.Adj (.inl k') z →
            z ≠ Sum.inr n → z = o := by
        have all : ∀ z, S.newFaces.childAdj.Adj (.inl k) z →
            S.newFaces.childAdj.Adj (.inl k') z → z = c ∨ z = d := fun z h₁ h₂ => by
          simpa using hset.subset ⟨h₁, h₂⟩
        have hc := hset.superset (Set.mem_insert c _)
        have hd := hset.superset (Set.mem_insert_of_mem c (Set.mem_singleton d))
        rcases all (.inr n) h.symm hk'.symm with e | e
        · exact ⟨d, e ▸ hcd.symm, hd.1, hd.2,
            fun z h₁ h₂ h₃ => (all z h₁ h₂).resolve_left (e ▸ h₃)⟩
        · exact ⟨c, e ▸ hcd, hc.1, hc.2,
            fun z h₁ h₂ h₃ => (all z h₁ h₂).resolve_right (e ▸ h₃)⟩
      rw [show {e : (σ.Kept ⊕ S.New) × (σ.Kept ⊕ S.New) |
          IsSquare S.newFaces.childAdj (.inr n) (.inl k) e.1 e.2} = {(o, Sum.inl k')} from ?_,
        Set.encard_singleton]
      · norm_num
      ext ⟨y, z⟩
      constructor
      · intro he
        obtain ⟨u', w', hu', hw, huw, -⟩ := sq (y, z) he
        obtain rfl : u₁ = u' := Sum.inl_injective hu'
        have hz : z = Sum.inl k' := by
          refine S.base_injective ((S.childAdj_iff_model.1 he.2.2.2.1).1.trans
            (S.childAdj_iff_model.1 hk').1) ?_
          have hw' := (S.childAdj_iff_model.1 he.2.2.2.1).2
          rw [hbase, hw] at hw'
          have h₁ := (touches_apply_iff hH.injective).1
            (show S.TouchAt (.inl w') _ from hw'.symm)
          have h₂ := (touches_apply_iff hH.injective).1 hother
          rw [hu, hv', Sum.inl.injEq, Sum.inl.injEq] at ht h₁ h₂
          rw [hw, hbk']
          grind
        subst hz
        exact Prod.ext (honly y he.2.1 he.2.2.1.symm he.2.2.2.2.1.symm) rfl
      · intro e
        simp only [Set.mem_singleton_iff, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        refine ⟨h, ho, ho'.symm, hk'.symm, hon.symm, fun e => hne' (Sum.inl_injective e),
          fun e => ?_, hkk⟩
        -- a face beside the crossing would touch both labels
        have hm := (S.childAdj_iff_model.1 e).2
        have hm₁ := (S.childAdj_iff_model.1 ho).2
        have hm₂ := (S.childAdj_iff_model.1 ho').2
        rw [hbase] at hm
        rw [ha] at hm₁
        rw [hbk'] at hm₂
        rcases hb : S.base y with s | q
        · rw [hb] at hm hm₁ hm₂
          obtain ⟨i, j, hi, rfl, hij⟩ := S.exists_inl_of_labelGraph hm₁
          obtain ⟨i', j', hi', hj', hij'⟩ := S.exists_inl_of_labelGraph
            (s := .inl v₁) (t := .inl j) hm₂
          have h₁ := (touches_apply_iff hH.injective).1 (show S.TouchAt (.inl j) _ from hm.symm)
          have h₂ := (touches_apply_iff hH.injective).1 hother
          rw [hu, hv', Sum.inl.injEq, Sum.inl.injEq] at ht h₁ h₂
          obtain rfl := Sum.inl_injective hi
          obtain rfl := Sum.inl_injective hi'
          obtain rfl := Sum.inl_injective hj'
          grind [SimpleGraph.irrefl]
        · rw [hb] at hm hm₁ hm₂
          exact not_touches_both hH hl hm (fun e' => huv₁ (Sum.inl_injective e'))
            ⟨x, rfl, ht⟩ hother hm₁ hm₂

/-- **An edge of a child has two cells.** -/
theorem IsCellular.encard_cells (hS : S.IsCellular) {a c : σ.Kept ⊕ S.New}
    (h : S.newFaces.childAdj.Adj a c) :
    {w | S.newFaces.childAdj.Adj a w ∧ S.newFaces.childAdj.Adj c w}.encard +
      {e : (σ.Kept ⊕ S.New) × (σ.Kept ⊕ S.New) |
        IsSquare S.newFaces.childAdj a c e.1 e.2}.encard = 2 := by
  have new : ∀ {n : S.New} {b : σ.Kept ⊕ S.New}, S.newFaces.childAdj.Adj (.inr n) b →
      {w | S.newFaces.childAdj.Adj (.inr n) w ∧ S.newFaces.childAdj.Adj b w}.encard +
        {e : (σ.Kept ⊕ S.New) × (σ.Kept ⊕ S.New) |
          IsSquare S.newFaces.childAdj (.inr n) b e.1 e.2}.encard = 2 := by
    rintro ⟨l | p, s⟩ b hb
    · rcases b with k | ⟨l' | q, s'⟩
      · exact absurd (show false = true from (S.childAdj_iff_model.1 hb).2) Bool.false_ne_true
      · exact (show False from (S.childAdj_iff_model.1 hb).2).elim
      · rw [encard_cells_comm]
        exact hS.encard_cells_label rfl rfl hb.symm
    · rcases b with k | ⟨l' | q, s'⟩
      · exact hS.encard_cells_label rfl rfl hb
      · exact hS.encard_cells_label rfl rfl hb
      · rw [S.encard_triangles_base hb, S.encard_squares_base hb]
        exact hS.encard_cells_face (S.childAdj_iff_model.1 hb).2
  rcases a with k | n
  · rcases c with k' | m
    · exact hS.kept_cells k k' h
    · rw [encard_cells_comm]
      exact new h.symm
  · exact new h

end CutRegion

end Manifold3.Pattern

end
