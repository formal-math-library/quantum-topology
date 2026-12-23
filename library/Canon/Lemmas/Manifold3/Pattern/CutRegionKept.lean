/-
The cells of the children at an edge of two kept faces.
-/
import Canon.Lemmas.Manifold3.Pattern.CutRegionCells

/-!
# Cells at an edge of two kept faces

At an edge of two kept faces the cells of a child are the parent cells whose faces are all kept
there, a corner for each change of label between the two faces, and a square for each crossing of
a cusp beside the edge.  New faces touching two parent faces are the changes of label between them
on the boundary of the region.

## Main results

* `Manifold3.Pattern.CutRegion.encard_new_common`: new faces at changes of label.
* `Manifold3.Pattern.CutRegion.encard_common_kept`: the triangles at a kept edge.
* `Manifold3.Pattern.CutRegion.encard_squares_kept`: the squares there.
-/

noncomputable section

open FinePattern

namespace Manifold3.Pattern

attribute [local instance] Region.decEq Region.decEqColour Region.finite

namespace CutRegion

/-- A set in a sum counts by its two parts. -/
private theorem encard_eq_add {α β : Type} {A : Set (α ⊕ β)} {B : Set α} {C : Set β}
    (h : A = Sum.inl '' B ∪ Sum.inr '' C) : A.encard = B.encard + C.encard := by
  rw [h, Set.encard_union_eq (by simp [Set.disjoint_left]), Sum.inl_injective.encard_image,
    Sum.inr_injective.encard_image]

/-- A set of pairs from a sum without a pair of the second kind counts by its three parts. -/
private theorem encard_eq_add_add {α β : Type} {A : Set ((α ⊕ β) × (α ⊕ β))} {B : Set (α × α)}
    {C : Set (α × β)} {E : Set (β × α)}
    (h : A = Prod.map Sum.inl Sum.inl '' B ∪
      (Prod.map Sum.inl Sum.inr '' C ∪ Prod.map Sum.inr Sum.inl '' E)) :
    A.encard = B.encard + (C.encard + E.encard) := by
  rw [h, Set.encard_union_eq (by simp [Set.disjoint_left]),
    Set.encard_union_eq (by simp [Set.disjoint_left]),
    (Sum.inl_injective.prodMap Sum.inl_injective).encard_image,
    (Sum.inl_injective.prodMap Sum.inr_injective).encard_image,
    (Sum.inr_injective.prodMap Sum.inl_injective).encard_image]

variable {G F V L : Type} [Group G] [MulAction G F] {D : SimpleGraph F} [MulAction G V]
  [MulAction G L] {σ : Skeleton G D V} (S : CutRegion σ L)

/-- The face of the fine pattern in the middle between a position and the next. -/
def changeFace (w : S.region.Pos) : S.region.Face :=
  S.region.faceBoundary (((w, true), false), false)

/-- The face between two positions touches their labels. -/
theorem touchAt_changeFace (w : S.region.Pos) :
    S.TouchAt (S.label w) (S.changeFace w) ∧
      S.TouchAt (S.label (S.region.next w)) (S.changeFace w) :=
  ⟨⟨(((w, false), true), true), rfl, .inl rfl⟩, ⟨(((w, false), true), true), rfl, .inr rfl⟩⟩

/-- A face between two positions is on the surface of the first. -/
theorem faceLevel_changeFace (w : S.region.Pos) :
    S.region.faceLevel S.plane (S.changeFace w) = S.plane (S.region.bd w) :=
  S.region.faceLevel_faceBoundary S.isLevel (((w, true), false), false)

/-- The label changes only in the middle between two positions. -/
theorem exists_change_position {x : S.region.fineRegion.Pos × Bool}
    (hne : S.region.faceLabel S.label x ≠
      S.region.faceLabel S.label (doublePerm S.region.fineRegion.next x)) :
    ∃ w, S.region.faceBoundary (doublePerm S.region.fineRegion.next x) = S.changeFace w ∧
      S.region.faceLabel S.label x = S.label w ∧
      S.region.faceLabel S.label (doublePerm S.region.fineRegion.next x) =
        S.label (S.region.next w) := by
  obtain ⟨⟨⟨w, _ | _⟩, _ | _⟩, _ | _⟩ := x
  all_goals first
    | exact absurd rfl hne
    | exact ⟨w, rfl, rfl, rfl⟩

/-- A new face that touches two parent faces is at a change of label between them. -/
theorem exists_changeFace_of_touch {u v : F} (hne : u ≠ v) {n : S.New} (hu : S.Touch u n)
    (hv : S.Touch v n) : ∃ w, n.1 = .inr (S.changeFace w) ∧
      ((S.label w = .inl u ∧ S.label (S.region.next w) = .inl v) ∨
        (S.label w = .inl v ∧ S.label (S.region.next w) = .inl u)) := by
  obtain ⟨p, hp, ht⟩ := hu
  obtain ⟨p', hp', ht'⟩ := hv
  obtain rfl : p = p' := Sum.inr_injective (hp.symm.trans hp')
  obtain ⟨x, rfl, hlx, hcase⟩ := attach_corner S.isConvexBoundary_faceGraph.toIsInducedBoundary
    (fun e => hne (Sum.inl_injective e)) ht ht'
  obtain ⟨w, hw, hw₁, hw₂⟩ := S.exists_change_position hlx
  rw [hw₁, hw₂] at hcase
  exact ⟨w, hp.trans (congrArg Sum.inr hw),
    hcase.imp (fun h => ⟨h.1.symm, h.2.symm⟩) fun h => ⟨h.1.symm, h.2.symm⟩⟩

/-- **The new faces at a vertex that touch two kept faces there are the changes of label between
their parents** on the surfaces at the vertex. -/
theorem encard_new_common {k k' : σ.Kept} (hv : k.1.1 = k'.1.1) (hne : k ≠ k') :
    {n : S.New | S.newFaces.childAdj.Adj (.inl k) (.inr n) ∧
        S.newFaces.childAdj.Adj (.inl k') (.inr n)}.encard =
      {w | ((S.label w = .inl k.1.2 ∧ S.label (S.region.next w) = .inl k'.1.2) ∨
          (S.label w = .inl k'.1.2 ∧ S.label (S.region.next w) = .inl k.1.2)) ∧
        ((S.plane (S.region.bd w)).1 = k.1.1 ∨ (S.plane (S.region.bd w)).2 = k.1.1)}.encard := by
  classical
  let ψ : S.region.Pos → S.New := fun w =>
    (.inr (S.changeFace w), decide ((S.plane (S.region.bd w)).1 ≠ k.1.1))
  have hψ : Function.Injective ψ := fun w w' e => by
    have e' : S.changeFace w = S.changeFace w' := Sum.inr_injective (congrArg Prod.fst e)
    exact congrArg (fun z => z.1.1.1)
      (fineBoundary_injective S.region.fineRegion.isBoundary
        (show S.region.faceBoundary (((w, true), false), false) =
          S.region.faceBoundary (((w', true), false), false) from e'))
  have hside : ∀ w, ((S.plane (S.region.bd w)).1 = k.1.1 ∨ (S.plane (S.region.bd w)).2 = k.1.1) →
      (S.newEdge (ψ w)).1 = k.1.1 := by
    intro w hw
    show (sideEdge (S.region.faceLevel S.plane (S.changeFace w))
      (decide ((S.plane (S.region.bd w)).1 ≠ k.1.1))).1 = k.1.1
    rw [S.faceLevel_changeFace]
    by_cases h : (S.plane (S.region.bd w)).1 = k.1.1
    · rw [decide_eq_false (not_not.2 h)]
      exact h
    · rw [decide_eq_true h]
      exact hw.resolve_left h
  rw [← hψ.encard_image]
  congr 1
  ext n
  constructor
  · rintro ⟨hn, hn'⟩
    obtain ⟨hk, ht⟩ := S.newFaces.childAdj_inl_inr.1 hn
    have huv : k.1.2 ≠ k'.1.2 := fun e => hne (Subtype.ext (Prod.ext hv e))
    obtain ⟨w, hp, hcase⟩ :=
      S.exists_changeFace_of_touch huv ht (S.newFaces.childAdj_inl_inr.1 hn').2
    have hend : (S.plane (S.region.bd w)).1 = k.1.1 ∨ (S.plane (S.region.bd w)).2 = k.1.1 := by
      obtain ⟨a, s⟩ := n
      simp only at hp
      subst hp
      have hk' : k.1.1 = (sideEdge (S.region.faceLevel S.plane (S.changeFace w)) s).1 := hk
      rw [S.faceLevel_changeFace] at hk'
      cases s
      · exact .inl hk'.symm
      · exact .inr hk'.symm
    refine ⟨w, ⟨hcase, hend⟩, ?_⟩
    have e : (ψ w).1 = n.1 := hp.symm
    exact Prod.ext e (S.side_eq (n := ψ w) (m := n) ((hside w hend).trans hk)
      (congrArg S.surfaceLevel e))
  · rintro ⟨w, ⟨hcase, hend⟩, rfl⟩
    have hk := (hside w hend).symm
    obtain ⟨h₁, h₂⟩ := S.touchAt_changeFace w
    rcases hcase with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rw [e₁] at h₁ <;> rw [e₂] at h₂
    · exact ⟨S.newFaces.childAdj_inl_inr.2 ⟨hk, _, rfl, h₁⟩,
        S.newFaces.childAdj_inl_inr.2 ⟨hv.symm.trans hk, _, rfl, h₂⟩⟩
    · exact ⟨S.newFaces.childAdj_inl_inr.2 ⟨hk, _, rfl, h₂⟩,
        S.newFaces.childAdj_inl_inr.2 ⟨hv.symm.trans hk, _, rfl, h₁⟩⟩

/-- **The triangles at a kept edge**: kept faces and new faces touching both ends. -/
theorem encard_common_kept (k k' : σ.Kept) :
    {w | S.newFaces.childAdj.Adj (.inl k) w ∧ S.newFaces.childAdj.Adj (.inl k') w}.encard =
      {j : σ.Kept | (j.1.1 = k.1.1 ∧ D.Adj k.1.2 j.1.2) ∧
          (j.1.1 = k'.1.1 ∧ D.Adj k'.1.2 j.1.2)}.encard +
        {n : S.New | S.newFaces.childAdj.Adj (.inl k) (.inr n) ∧
          S.newFaces.childAdj.Adj (.inl k') (.inr n)}.encard := by
  refine encard_eq_add ?_
  ext (j | n)
  · simp [NewFaces.childAdj_inl_inl, @eq_comm _ k.1.1, @eq_comm _ k'.1.1]
  · simp

/-- **The squares at a kept edge**: parent squares with all four faces kept there, and crossings
of cusps beside either end. -/
theorem encard_squares_kept {k k' : σ.Kept}
    (h : S.newFaces.childAdj.Adj (.inl k) (.inl k')) :
    {e : (σ.Kept ⊕ S.New) × (σ.Kept ⊕ S.New) |
        IsSquare S.newFaces.childAdj (.inl k) (.inl k') e.1 e.2}.encard =
      {e : σ.Kept × σ.Kept | e.1.1.1 = k.1.1 ∧ e.2.1.1 = k.1.1 ∧
          IsSquare D k.1.2 k'.1.2 e.1.1.2 e.2.1.2}.encard +
        ({e : σ.Kept × S.New | e.1 ≠ k ∧ ¬ D.Adj k.1.2 e.1.1.2 ∧ D.Adj k'.1.2 e.1.1.2 ∧
            S.newFaces.childAdj.Adj (.inl k) (.inr e.2) ∧
            S.newFaces.childAdj.Adj (.inl e.1) (.inr e.2)}.encard +
          {e : S.New × σ.Kept | e.2 ≠ k' ∧ ¬ D.Adj k'.1.2 e.2.1.2 ∧ D.Adj k.1.2 e.2.1.2 ∧
            S.newFaces.childAdj.Adj (.inl k') (.inr e.1) ∧
            S.newFaces.childAdj.Adj (.inl e.2) (.inr e.1)}.encard) := by
  obtain ⟨hkv, hD⟩ := S.newFaces.childAdj_inl_inl.1 h
  refine encard_eq_add_add ?_
  have hkk : k ≠ k' := fun e => hD.ne (by rw [e])
  -- no new face beside an end touches three parent faces
  have three : ∀ {n : S.New} {i j l : σ.Kept}, i ≠ j → i ≠ l → j ≠ l →
      S.newFaces.childAdj.Adj (.inl i) (.inr n) → S.newFaces.childAdj.Adj (.inl j) (.inr n) →
      ¬ S.newFaces.childAdj.Adj (.inl l) (.inr n) := by
    intro n i j l hij hil hjl hi hj hl
    obtain ⟨vi, p, hp, ti⟩ := S.newFaces.childAdj_inl_inr.1 hi
    obtain ⟨vj, p₁, hp₁, tj⟩ := S.newFaces.childAdj_inl_inr.1 hj
    obtain ⟨vl, p₂, hp₂, tl⟩ := S.newFaces.childAdj_inl_inr.1 hl
    obtain rfl : p = p₁ := Sum.inr_injective (hp.symm.trans hp₁)
    obtain rfl : p = p₂ := Sum.inr_injective (hp.symm.trans hp₂)
    rcases ti.eq_of_three S.isConvexBoundary_faceGraph.injective tj tl with e | e | e
    · exact hij (Subtype.ext (Prod.ext (vi.trans vj.symm) (Sum.inl_injective e)))
    · exact hil (Subtype.ext (Prod.ext (vi.trans vl.symm) (Sum.inl_injective e)))
    · exact hjl (Subtype.ext (Prod.ext (vj.trans vl.symm) (Sum.inl_injective e)))
  ext ⟨a, b⟩
  constructor
  · intro he
    obtain ⟨-, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := id he
    rcases a with i | n <;> rcases b with j | m
    · obtain ⟨v₂, p₂⟩ := S.newFaces.childAdj_inl_inl.1 h₂
      obtain ⟨v₃, p₃⟩ := S.newFaces.childAdj_inl_inl.1 h₃
      obtain ⟨v₄, p₄⟩ := S.newFaces.childAdj_inl_inl.1 h₄
      refine .inl ⟨(i, j), ⟨v₂.symm.trans hkv.symm, v₄, hD, p₂, p₃, p₄, fun e => ?_,
        fun e => ?_, fun e => ?_, fun e => ?_⟩, rfl⟩
      · exact h₅ (congrArg Sum.inl (Subtype.ext (Prod.ext (hkv.trans v₂) e)))
      · exact h₆ (congrArg Sum.inl (Subtype.ext (Prod.ext (v₂.trans v₃) e)))
      · exact h₇ (S.newFaces.childAdj_inl_inl.2 ⟨hkv.trans v₂, e⟩)
      · exact h₈ (S.newFaces.childAdj_inl_inl.2 ⟨v₂.trans v₃, e⟩)
    · obtain ⟨v₂, p₂⟩ := S.newFaces.childAdj_inl_inl.1 h₂
      exact .inr (.inl ⟨(i, m), ⟨fun e => h₅ (congrArg Sum.inl e.symm),
        fun e => h₇ (S.newFaces.childAdj_inl_inl.2 ⟨hkv.trans v₂, e⟩), p₂, h₄.symm, h₃⟩, rfl⟩)
    · obtain ⟨v₄, p₄⟩ := S.newFaces.childAdj_inl_inl.1 h₄
      exact .inr (.inr ⟨(n, j), ⟨fun e => h₆ (congrArg Sum.inl e.symm),
        fun e => h₈ (S.newFaces.childAdj_inl_inl.2 ⟨hkv.symm.trans v₄.symm, e⟩), p₄.symm,
        h₂, h₃.symm⟩, rfl⟩)
    · exfalso
      rcases S.model_square (S.isSquare_base he) with ⟨_, _, _, _, -, -, e, -⟩ |
        ⟨s, t, -, -, ⟨-, e⟩ | ⟨-, e⟩⟩ | ⟨_, _, _, _, -, ⟨e, -⟩ | ⟨e, -⟩⟩
      · obtain ⟨l | p, s'⟩ := n
        · exact absurd (show false = true from (S.childAdj_iff_model.1 h₂).2) Bool.false_ne_true
        · exact absurd e Sum.inr_ne_inl
      · obtain ⟨l | p, s'⟩ := n
        · exact absurd (show false = true from (S.childAdj_iff_model.1 h₂).2) Bool.false_ne_true
        · exact absurd e Sum.inr_ne_inl
      · obtain ⟨l | p, s'⟩ := m
        · exact absurd (show false = true from (S.childAdj_iff_model.1 h₄.symm).2)
            Bool.false_ne_true
        · exact absurd e Sum.inr_ne_inl
      all_goals exact absurd e Sum.inl_ne_inr
  · rintro (⟨⟨i, j⟩, ⟨vi, vj, hs⟩, he⟩ | ⟨⟨i, m⟩, ⟨hik, hn, hk'i, hm, him⟩, he⟩ |
      ⟨⟨n, j⟩, ⟨hjk, hn, hkj, hk'n, hjn⟩, he⟩) <;>
      simp only [Prod.map, Prod.mk.injEq] at he <;> obtain ⟨rfl, rfl⟩ := he
    · obtain ⟨-, q₂, q₃, q₄, q₅, q₆, q₇, q₈⟩ := hs
      exact ⟨h, S.newFaces.childAdj_inl_inl.2 ⟨hkv.symm.trans vi.symm, q₂⟩,
        S.newFaces.childAdj_inl_inl.2 ⟨vi.trans vj.symm, q₃⟩,
        S.newFaces.childAdj_inl_inl.2 ⟨vj, q₄⟩,
        fun e => q₅ (congrArg (fun k : σ.Kept => k.1.2) (Sum.inl_injective e)),
        fun e => q₆ (congrArg (fun k : σ.Kept => k.1.2) (Sum.inl_injective e)),
        fun e => q₇ (S.newFaces.childAdj_inl_inl.1 e).2,
        fun e => q₈ (S.newFaces.childAdj_inl_inl.1 e).2⟩
    · have hvi : k'.1.1 = i.1.1 := hkv.symm.trans ((S.newFaces.childAdj_inl_inr.1 hm).1.trans
        (S.newFaces.childAdj_inl_inr.1 him).1.symm)
      refine ⟨h, S.newFaces.childAdj_inl_inl.2 ⟨hvi, hk'i⟩, him, hm.symm,
        fun e => hik (Sum.inl_injective e).symm, Sum.inl_ne_inr,
        fun e => hn (S.newFaces.childAdj_inl_inl.1 e).2, ?_⟩
      exact three hik.symm hkk (fun e => hk'i.ne (by rw [e])) hm him
    · have hvj : j.1.1 = k.1.1 := ((S.newFaces.childAdj_inl_inr.1 hjn).1.trans
        (S.newFaces.childAdj_inl_inr.1 hk'n).1.symm).trans hkv.symm
      refine ⟨h, hk'n, hjn.symm, S.newFaces.childAdj_inl_inl.2 ⟨hvj, hkj.symm⟩,
        Sum.inl_ne_inr, fun e => hjk (Sum.inl_injective e).symm, ?_,
        fun e => hn (S.newFaces.childAdj_inl_inl.1 e).2⟩
      exact three hjk.symm hkk.symm (fun e => hkj.ne (by rw [e])) hk'n hjn

end CutRegion

end Manifold3.Pattern

end
