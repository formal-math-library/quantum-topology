/-
The children of a cut region seen on the lifted surfaces.
-/
import Canon.Lemmas.Combinatorics.FinePattern.RegionPattern
import Canon.Lemmas.Manifold3.Pattern.CutRegionTree
import Canon.Lemmas.Manifold3.Pattern.IdealCells
import Mathlib.Combinatorics.SimpleGraph.Sum

/-!
# The model of the children of a cut region

Seen on the lifted surfaces the faces of a child are the labels and the faces of the region.  At
one vertex of the tree this view is injective and respects adjacency both ways, and it reaches all
neighbours of a new face, so cells at new faces can be counted in the model.

## Main definitions and results

* `Manifold3.Pattern.CutRegion.model`, `Manifold3.Pattern.CutRegion.relaxGraph`.
* `Manifold3.Pattern.CutRegion.childAdj_iff_model`: the view at one vertex.
* `Manifold3.Pattern.CutRegion.exists_child_of_model`: it reaches the neighbours of new faces.
-/

noncomputable section

open FinePattern

namespace Manifold3.Pattern

attribute [local instance] Region.decEq Region.decEqColour Region.finite

namespace CutRegion

variable {G F V L : Type} [Group G] [MulAction G F] {D : SimpleGraph F} [MulAction G V]
  [MulAction G L] {σ : Skeleton G D V} (S : CutRegion σ L)

/-- Adjacency of labels: that of the parent faces. -/
abbrev labelGraph (_S : CutRegion σ L) : SimpleGraph (F ⊕ L) := D ⊕g (⊥ : SimpleGraph L)

/-- Labels are also near if one follows the other on the boundary. -/
def relaxGraph : SimpleGraph (F ⊕ L) :=
  SimpleGraph.fromRel fun a c => S.labelGraph.Adj a c ∨
    ∃ y, a = S.label y ∧ c = S.label (S.region.next y)

/-- The labels with the faces of the region attached: the children seen on the surfaces. -/
abbrev model : SimpleGraph ((F ⊕ L) ⊕ S.region.Face) :=
  attach S.labelGraph S.faceGraph S.region.faceBoundary (doublePerm S.region.fineRegion.next)
    (S.region.faceLabel S.label)

/-- The vertex of the tree at which a face of a child is. -/
def vertexOf : σ.Kept ⊕ S.New → V :=
  Sum.elim (fun k => k.1.1) fun n => (S.newEdge n).1

/-- Parent adjacency is part of the relaxed one. -/
theorem labelGraph_le_relaxGraph : S.labelGraph ≤ S.relaxGraph := fun a c h => by
  rw [relaxGraph, SimpleGraph.fromRel_adj]
  exact ⟨h.ne, .inl (.inl h)⟩

/-- The labels are a labelling for the relaxed adjacency. -/
theorem isLabelling_label :
    IsLabelling S.relaxGraph (doublePerm S.region.fineRegion.next)
      (S.region.faceLabel S.label) := by
  refine S.region.isLabelling_faceLabel fun y => or_iff_not_imp_left.2 fun hne => ?_
  rw [relaxGraph, SimpleGraph.fromRel_adj]
  exact ⟨hne, .inl (.inr ⟨y, rfl, rfl⟩)⟩

/-- A face of the boundary is on no deleted edge. -/
theorem adj_faceGraph_iff_fine {x : S.region.fineRegion.Pos × Bool} {q : S.region.Face} :
    S.faceGraph.Adj (S.region.faceBoundary x) q ↔
      S.region.fineRegion.graph.Adj (S.region.faceBoundary x) q := by
  refine ⟨fun h => SimpleGraph.deleteEdges_le _ h,
    fun h => SimpleGraph.deleteEdges_adj.2 ⟨h, fun he => ?_⟩⟩
  obtain ⟨p', q', t, a, c, e, hp, hq, -⟩ := S.sparse.1 _ he
  rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact S.region.faceBoundary_ne_inner x _ _ hp
  · exact S.region.faceBoundary_ne_inner x _ _ hq

/-- The boundary stays convex without the chosen ideal edges. -/
theorem isConvexBoundary_faceGraph :
    IsConvexBoundary S.faceGraph S.region.faceBoundary (doublePerm S.region.fineRegion.next) where
  injective := S.region.subdivide.isConvexBoundary_subdivide.injective
  apply_ne := S.region.subdivide.isConvexBoundary_subdivide.apply_ne
  apply_apply_ne := S.region.subdivide.isConvexBoundary_subdivide.apply_apply_ne
  apply_apply_apply_ne := S.region.subdivide.isConvexBoundary_subdivide.apply_apply_apply_ne
  adj_iff x y := S.adj_faceGraph_iff_fine.trans
    (S.region.subdivide.isConvexBoundary_subdivide.adj_iff x y)
  mem_range x y q hne hn hx hy := S.region.subdivide.isConvexBoundary_subdivide.mem_range x y q hne
    (fun h => hn (S.adj_faceGraph_iff_fine.2 h)) (S.adj_faceGraph_iff_fine.1 hx)
    (S.adj_faceGraph_iff_fine.1 hy)

/-- One side of the new faces, in the model. -/
theorem surfaceGraph_iff_model {a c : L ⊕ S.region.Face} :
    S.surfaceGraph.Adj a c ↔ S.model.Adj (Sum.map Sum.inr id a) (Sum.map Sum.inr id c) := by
  rcases a with l | p <;> rcases c with l' | q
  · exact ⟨fun h => absurd h S.surfaceGraph_inl_inl, fun h => (show False from h).elim⟩
  all_goals exact Iff.rfl

/-- Faces of one surface at one vertex are on one side. -/
theorem side_eq {n m : S.New} (hv : S.vertexOf (.inr n) = S.vertexOf (.inr m))
    (hl : S.surfaceLevel n.1 = S.surfaceLevel m.1) : n.2 = m.2 := by
  obtain ⟨v, hv'⟩ := S.exists_surfaceLevel_eq m.1
  obtain ⟨a, s⟩ := n
  obtain ⟨c, t⟩ := m
  change (sideEdge (S.surfaceLevel a) s).1 = (sideEdge (S.surfaceLevel c) t).1 at hv
  change S.surfaceLevel a = S.surfaceLevel c at hl
  change S.surfaceLevel c = S.plane v at hv'
  show s = t
  rw [hl, hv'] at hv
  cases s <;> cases t <;> simp only [sideEdge_false, sideEdge_true, Prod.fst_swap] at hv ⊢
  · exact absurd hv (S.adj_plane v).ne
  · exact absurd hv.symm (S.adj_plane v).ne

/-- **At one vertex the view on the surfaces is injective.** -/
theorem base_injective {a c : σ.Kept ⊕ S.New} (hv : S.vertexOf a = S.vertexOf c)
    (h : S.base a = S.base c) : a = c := by
  rcases a with k | n <;> rcases c with k' | m
  · simp only [base, Sum.elim_inl, Sum.inl.injEq] at h
    exact congrArg Sum.inl (Subtype.ext (Prod.ext hv h))
  · obtain ⟨l | p, s⟩ := m
    · exact absurd (Sum.inl_injective h) Sum.inl_ne_inr
    · exact absurd h Sum.inl_ne_inr
  · obtain ⟨l | p, s⟩ := n
    · exact absurd (Sum.inl_injective h) Sum.inr_ne_inl
    · exact absurd h Sum.inr_ne_inl
  · have e : n.1 = m.1 :=
      Sum.map_injective.2 ⟨Sum.inr_injective, Function.injective_id⟩ h
    exact congrArg Sum.inr (Prod.ext e (S.side_eq hv (congrArg S.surfaceLevel e)))

/-- **Faces of a child are adjacent when they are at one vertex and adjacent on the surfaces.** -/
theorem childAdj_iff_model {a c : σ.Kept ⊕ S.New} :
    S.newFaces.childAdj.Adj a c ↔
      S.vertexOf a = S.vertexOf c ∧ S.model.Adj (S.base a) (S.base c) := by
  have mixed : ∀ {k : σ.Kept} {n : S.New}, S.newFaces.childAdj.Adj (.inl k) (.inr n) ↔
      S.vertexOf (.inl k) = S.vertexOf (.inr n) ∧
        S.model.Adj (S.base (.inl k)) (S.base (.inr n)) := by
    rintro k ⟨l | p, s⟩
    · refine S.newFaces.childAdj_inl_inr.trans ⟨fun ⟨_, p, e, _⟩ => by simp at e, fun h => ?_⟩
      exact absurd (show false = true from h.2) Bool.false_ne_true
    · refine S.newFaces.childAdj_inl_inr.trans (and_congr_right fun _ => ?_)
      exact ⟨fun ⟨_, e, h⟩ => by simp only [Sum.inr.injEq] at e; subst e; exact h,
        fun h => ⟨p, rfl, h⟩⟩
  rcases a with k | n <;> rcases c with k' | m
  · exact S.newFaces.childAdj_inl_inl.trans (and_congr_right fun _ => Iff.rfl)
  · exact mixed
  · exact ⟨fun h => ⟨(mixed.1 h.symm).1.symm, (mixed.1 h.symm).2.symm⟩,
      fun h => (mixed.2 ⟨h.1.symm, h.2.symm⟩).symm⟩
  · refine S.newFaces.childAdj_inr_inr.trans ⟨fun h => ⟨?_, S.surfaceGraph_iff_model.1 h.2⟩,
      fun h => ?_⟩
    · exact congrArg Prod.fst (S.newEdge_eq_of_adj h)
    · have h' := S.surfaceGraph_iff_model.2 h.2
      exact ⟨S.side_eq h.1 (S.surfaceLevel_eq_of_adj h'), h'⟩

/-- **A neighbour of a new face on the surfaces is a neighbour in its child.** -/
theorem exists_child_of_model {n : S.New} {z : (F ⊕ L) ⊕ S.region.Face}
    (h : S.model.Adj (S.base (.inr n)) z) :
    ∃ c, S.newFaces.childAdj.Adj (.inr n) c ∧ S.base c = z := by
  obtain ⟨a, s⟩ := n
  rcases z with (u | l) | q
  · rcases a with l | p
    · exact absurd (show false = true from h) Bool.false_ne_true
    · have ht : S.Touch u ((.inr p, s) : S.New) := ⟨p, rfl, h⟩
      let k : σ.Kept := ⟨((S.newEdge ((.inr p, s) : S.New)).1, u), (S.mem_of_touch ht).1⟩
      exact ⟨.inl k, ((S.childAdj_iff_model (a := .inl k) (c := .inr ((.inr p, s) : S.New))).2
        ⟨rfl, h.symm⟩).symm, rfl⟩
  all_goals
    first
      | exact ⟨.inr ((.inl l, s) : S.New), S.newFaces.childAdj_inr_inr.2
          ⟨rfl, S.surfaceGraph_iff_model.2 h⟩, rfl⟩
      | exact ⟨.inr ((.inr q, s) : S.New), S.newFaces.childAdj_inr_inr.2
          ⟨rfl, S.surfaceGraph_iff_model.2 h⟩, rfl⟩

/-- A square of a child is a square on the surfaces. -/
theorem isSquare_base {a b c d : σ.Kept ⊕ S.New}
    (h : IsSquare S.newFaces.childAdj a b c d) :
    IsSquare S.model (S.base a) (S.base b) (S.base c) (S.base d) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := h
  rw [S.childAdj_iff_model] at h₁ h₂ h₃ h₄ h₇ h₈
  have hac := h₁.1.trans h₂.1
  have hbd := h₂.1.trans h₃.1
  exact ⟨h₁.2, h₂.2, h₃.2, h₄.2, fun e => h₅ (S.base_injective hac e),
    fun e => h₆ (S.base_injective hbd e), fun e => h₇ ⟨hac, e⟩, fun e => h₈ ⟨hbd, e⟩⟩

/-- A square on the surfaces through faces of one child is a square of the child. -/
theorem isSquare_of_base {a b c d : σ.Kept ⊕ S.New} (hb : S.vertexOf b = S.vertexOf a)
    (hc : S.vertexOf c = S.vertexOf a) (hd : S.vertexOf d = S.vertexOf a)
    (h : IsSquare S.model (S.base a) (S.base b) (S.base c) (S.base d)) :
    IsSquare S.newFaces.childAdj a b c d := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := h
  exact ⟨S.childAdj_iff_model.2 ⟨hb.symm, h₁⟩, S.childAdj_iff_model.2 ⟨hb.trans hc.symm, h₂⟩,
    S.childAdj_iff_model.2 ⟨hc.trans hd.symm, h₃⟩, S.childAdj_iff_model.2 ⟨hd, h₄⟩,
    fun e => h₅ (congrArg S.base e), fun e => h₆ (congrArg S.base e),
    fun e => h₇ (S.childAdj_iff_model.1 e).2, fun e => h₈ (S.childAdj_iff_model.1 e).2⟩

/-- The triangles at an edge of a new face are those on the surfaces. -/
theorem encard_triangles_base {n : S.New} {a : σ.Kept ⊕ S.New}
    (h : S.newFaces.childAdj.Adj (.inr n) a) :
    {w | S.newFaces.childAdj.Adj (.inr n) w ∧ S.newFaces.childAdj.Adj a w}.encard =
      {z | S.model.Adj (S.base (.inr n)) z ∧ S.model.Adj (S.base a) z}.encard := by
  have hv := (S.childAdj_iff_model.1 h).1
  have hinj : Set.InjOn S.base
      {w | S.newFaces.childAdj.Adj (.inr n) w ∧ S.newFaces.childAdj.Adj a w} :=
    fun x hx y hy e => S.base_injective
      ((S.childAdj_iff_model.1 hx.1).1.symm.trans (S.childAdj_iff_model.1 hy.1).1) e
  rw [← hinj.encard_image]
  congr 1
  ext z
  constructor
  · rintro ⟨w, ⟨h₁, h₂⟩, rfl⟩
    exact ⟨(S.childAdj_iff_model.1 h₁).2, (S.childAdj_iff_model.1 h₂).2⟩
  · rintro ⟨h₁, h₂⟩
    obtain ⟨c, hc, rfl⟩ := S.exists_child_of_model h₁
    exact ⟨c, ⟨hc, S.childAdj_iff_model.2 ⟨hv.symm.trans (S.childAdj_iff_model.1 hc).1, h₂⟩⟩,
      rfl⟩

/-- The squares at an edge of two new faces are those on the surfaces. -/
theorem encard_squares_base {n m : S.New} (h : S.newFaces.childAdj.Adj (.inr n) (.inr m)) :
    {e : (σ.Kept ⊕ S.New) × (σ.Kept ⊕ S.New) |
        IsSquare S.newFaces.childAdj (.inr n) (.inr m) e.1 e.2}.encard =
      {e : ((F ⊕ L) ⊕ S.region.Face) × ((F ⊕ L) ⊕ S.region.Face) |
        IsSquare S.model (S.base (.inr n)) (S.base (.inr m)) e.1 e.2}.encard := by
  have hv := (S.childAdj_iff_model.1 h).1
  have hinj : Set.InjOn (Prod.map S.base S.base)
      {e | IsSquare S.newFaces.childAdj (.inr n) (.inr m) e.1 e.2} := by
    intro e he f hf eq
    exact Prod.ext
      (S.base_injective ((S.childAdj_iff_model.1 he.2.1).1.symm.trans
        (S.childAdj_iff_model.1 hf.2.1).1) (congrArg Prod.fst eq))
      (S.base_injective ((S.childAdj_iff_model.1 he.2.2.2.1).1.trans
        (S.childAdj_iff_model.1 hf.2.2.2.1).1.symm) (congrArg Prod.snd eq))
  rw [← hinj.encard_image]
  congr 1
  ext z
  constructor
  · rintro ⟨e, he, rfl⟩
    exact S.isSquare_base he
  · intro hz
    obtain ⟨c, hc, hc'⟩ := S.exists_child_of_model hz.2.1
    obtain ⟨d, hd, hd'⟩ := S.exists_child_of_model hz.2.2.2.1.symm
    refine ⟨(c, d), S.isSquare_of_base hv.symm
      ((S.childAdj_iff_model.1 hc).1.symm.trans hv.symm) (S.childAdj_iff_model.1 hd).1.symm ?_,
      Prod.ext hc' hd'⟩
    show IsSquare S.model _ _ (S.base c) (S.base d)
    rw [hc', hd']
    exact hz

end CutRegion

end Manifold3.Pattern

end
