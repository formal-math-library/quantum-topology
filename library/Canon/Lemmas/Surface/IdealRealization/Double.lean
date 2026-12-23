/-
The double of a family of ideal triangles glued along some of their sides.
-/
import Canon.Lemmas.Surface.IdealRealization.CuspChart
import Canon.Lemmas.Surface.IdealRealization.CuspCycleMirror

/-!
# The double of a glued space of ideal triangles

Let `side : F → Fin 3 → E` label the sides of a family of ideal triangles, so that the glued
space `Surface.IdealRealization side` may have boundary: the sides whose label is used once.
The *double* is made of the triangles and of a mirror image of every triangle; the sides of the
mirror images are glued as the sides of the triangles are, and every boundary side is glued to
its mirror image.  Its labelling `Surface.IdealRealization.doubleSide side` has no boundary side,
so that the chart around the cusps of a glued space without boundary is available on the double.

The mirror image of the triangle `f` is the triangle with its vertices `0` and `1` exchanged:
its side `k` is the side `-k` of `f`, and its corner at the vertex `i` is the corner of `f` at
the vertex `1 - i`.

## Main definitions

* `Surface.IdealRealization.doubleSide side`: the labelling of the sides of the double.
* `Surface.IdealRealization.mirrorCorner`: the corner of the mirror image.
* `Surface.IdealRealization.leftCorners`: the corners of the original triangles.

## Main statements

* `Surface.IdealRealization.sideLeTwo_doubleSide`, `not_isBoundarySide_doubleSide`: every label
  of the double is used exactly twice.
* `Surface.IdealRealization.cornerPerm_doubleSide_inl`, `cornerPerm_doubleSide_inr` and their
  variants at a boundary side: the next corner around a vertex of the double.
* `Surface.IdealRealization.isReflection_cornerPerm_doubleSide`: the mirror image is a reflection
  of the permutation of the corners of the double.
-/

open Function

namespace Surface

namespace IdealRealization

/-! ### Arithmetic in `Fin 3` -/

/-- In `Fin 3`, the negative of `i + 2` is `1 - i`. -/
theorem fin3_neg_add_two (i : Fin 3) : -(i + 2) = 1 - i := by revert i; decide

/-- In `Fin 3`, adding `2` to `1 - (-i)` gives `i`. -/
theorem fin3_one_sub_neg (i : Fin 3) : 1 - -i + 2 = i := by revert i; decide

variable {F E : Type*} (side : F → Fin 3 → E)

/-! ### The labelling of the double -/

open Classical in
/-- The labelling of the sides of the *double* of a family of glued ideal triangles: the
triangle `Sum.inl f` is the triangle `f`, with its labels; the triangle `Sum.inr f` is its mirror
image, whose side `k` is the side `-k` of `f`, with the same label if this is a boundary side and
with the mirror image of its label otherwise. -/
noncomputable def doubleSide : F ⊕ F → Fin 3 → E ⊕ E
  | Sum.inl f, k => Sum.inl (side f k)
  | Sum.inr f, k =>
    if IsBoundarySide side f (-k) then Sum.inl (side f (-k)) else Sum.inr (side f (-k))

/-- In the double, the sides of the triangle `Sum.inl f` have the labels of the sides of `f`. -/
@[simp] theorem doubleSide_inl (f : F) (k : Fin 3) :
    doubleSide side (Sum.inl f) k = Sum.inl (side f k) :=
  rfl

variable {side}

/-- In the double, the side `k` of the mirror image of the triangle `f` has the label of the
side `-k` of `f`, if this is a boundary side. -/
theorem doubleSide_inr_of_boundary {f : F} {k : Fin 3} (h : IsBoundarySide side f (-k)) :
    doubleSide side (Sum.inr f) k = Sum.inl (side f (-k)) :=
  if_pos h

/-- In the double, the side `k` of the mirror image of the triangle `f` has the mirror image of
the label of the side `-k` of `f`, if this side is glued to another side. -/
theorem doubleSide_inr_of_not_boundary {f : F} {k : Fin 3} (h : ¬ IsBoundarySide side f (-k)) :
    doubleSide side (Sum.inr f) k = Sum.inr (side f (-k)) :=
  if_neg h

/-- The side of the original triangles under a side of the double. -/
def doubleUnder : (F ⊕ F) × Fin 3 → F × Fin 3
  | (Sum.inl f, k) => (f, k)
  | (Sum.inr f, k) => (f, -k)

/-- The label of a side of the double is the label of the side under it, or its mirror image. -/
theorem elim_doubleSide (p : (F ⊕ F) × Fin 3) :
    Sum.elim id id (doubleSide side p.1 p.2) = side (doubleUnder p).1 (doubleUnder p).2 := by
  obtain ⟨f | f, k⟩ := p
  · rfl
  · by_cases h : IsBoundarySide side f (-k)
    · rw [doubleSide_inr_of_boundary h]
      rfl
    · rw [doubleSide_inr_of_not_boundary h]
      rfl

/-- Two different sides of the double with the same label, over the same side of the original
triangles, lie over a boundary side. -/
theorem isBoundarySide_of_doubleUnder_eq {p q : (F ⊕ F) × Fin 3}
    (h : doubleSide side p.1 p.2 = doubleSide side q.1 q.2) (hu : doubleUnder p = doubleUnder q)
    (hne : p ≠ q) : IsBoundarySide side (doubleUnder p).1 (doubleUnder p).2 := by
  obtain ⟨f | f, k⟩ := p <;> obtain ⟨g | g, l⟩ := q
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (f, k) = (g, l) from hu)
    exact absurd rfl hne
  · by_contra hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (f, k) = (g, -l) from hu)
    have hb' : ¬ IsBoundarySide side f (-l) := hb
    have h' : doubleSide side (Sum.inl f) (-l) = doubleSide side (Sum.inr f) l := h
    rw [doubleSide_inl, doubleSide_inr_of_not_boundary hb'] at h'
    exact Sum.inl_ne_inr h'
  · by_contra hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (f, -k) = (g, l) from hu)
    have hb' : ¬ IsBoundarySide side f (-k) := hb
    have h' : doubleSide side (Sum.inr f) k = doubleSide side (Sum.inl f) (-k) := h
    rw [doubleSide_inl, doubleSide_inr_of_not_boundary hb'] at h'
    exact Sum.inr_ne_inl h'
  · exfalso
    obtain ⟨rfl, hkl⟩ := Prod.mk.inj (show (f, -k) = (g, -l) from hu)
    rw [neg_inj] at hkl
    exact hne (by rw [hkl])

/-- Two sides of the double over the same side of the original triangles, both in the original
triangles or both in the mirror images, are equal. -/
theorem eq_of_doubleUnder_eq {p q : (F ⊕ F) × Fin 3} (hu : doubleUnder p = doubleUnder q)
    (ht : p.1.isLeft = q.1.isLeft) : p = q := by
  obtain ⟨f | f, k⟩ := p <;> obtain ⟨g | g, l⟩ := q
  · exact congrArg (fun c : F × Fin 3 => ((Sum.inl c.1 : F ⊕ F), c.2)) hu
  · simp at ht
  · simp at ht
  · obtain ⟨rfl, hkl⟩ := Prod.mk.inj (show (f, -k) = (g, -l) from hu)
    rw [neg_inj] at hkl
    rw [hkl]

/-- The sides under two sides of the double with the same label have the same label. -/
theorem side_doubleUnder_eq {p q : (F ⊕ F) × Fin 3}
    (h : doubleSide side p.1 p.2 = doubleSide side q.1 q.2) :
    side (doubleUnder p).1 (doubleUnder p).2 = side (doubleUnder q).1 (doubleUnder q).2 := by
  have h1 := congrArg (Sum.elim id id) h
  rwa [elim_doubleSide, elim_doubleSide] at h1

/-- No label of the double is used three times. -/
theorem sideLeTwo_doubleSide (hs : SideLeTwo side) : SideLeTwo (doubleSide side) := by
  have aux : ∀ p q r : (F ⊕ F) × Fin 3, doubleSide side p.1 p.2 = doubleSide side q.1 q.2 →
      doubleSide side q.1 q.2 = doubleSide side r.1 r.2 → doubleUnder p = doubleUnder q →
      p = q ∨ q = r ∨ p = r := by
    intro p q r hpq hqr hu
    by_cases hne : p = q
    · exact Or.inl hne
    have hb := isBoundarySide_of_doubleUnder_eq hpq hu hne
    have h1 : side (doubleUnder r).1 (doubleUnder r).2 =
        side (doubleUnder p).1 (doubleUnder p).2 := side_doubleUnder_eq (hpq.trans hqr).symm
    have hur : doubleUnder r = doubleUnder p := hb (doubleUnder r) h1
    by_cases ht : p.1.isLeft = r.1.isLeft
    · exact Or.inr (Or.inr (eq_of_doubleUnder_eq hur.symm ht))
    · refine Or.inr (Or.inl (eq_of_doubleUnder_eq (hu.symm.trans hur.symm) ?_))
      have ht' : p.1.isLeft ≠ q.1.isLeft := fun h => hne (eq_of_doubleUnder_eq hu h)
      revert ht ht'
      cases p.1.isLeft <;> cases q.1.isLeft <;> cases r.1.isLeft <;> simp
  intro p q r hpq hqr
  have h1 : side (doubleUnder p).1 (doubleUnder p).2 =
      side (doubleUnder q).1 (doubleUnder q).2 := side_doubleUnder_eq hpq
  have h2 : side (doubleUnder q).1 (doubleUnder q).2 =
      side (doubleUnder r).1 (doubleUnder r).2 := side_doubleUnder_eq hqr
  rcases hs (doubleUnder p) (doubleUnder q) (doubleUnder r) h1 h2 with hu | hu | hu
  · exact aux p q r hpq hqr hu
  · rcases aux q r p hqr (hpq.trans hqr).symm hu with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h.symm)
    · exact Or.inl h.symm
  · rcases aux p r q (hpq.trans hqr) hqr.symm hu with h | h | h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inl h

instance fact_sideLeTwo_doubleSide [hs : Fact (SideLeTwo side)] :
    Fact (SideLeTwo (doubleSide side)) :=
  ⟨sideLeTwo_doubleSide hs.out⟩

/-! ### The partners of the sides of the double -/

/-- The partner of a glued side is glued, and its partner is the side itself. -/
theorem partner_partner_of_not_boundary (hs : SideLeTwo side) {f : F} {k : Fin 3}
    (h : ¬ IsBoundarySide side f k) :
    ¬ IsBoundarySide side (partner side f k).1 (partner side f k).2 ∧
      partner side (partner side f k).1 (partner side f k).2 = (f, k) := by
  obtain ⟨h1, h2⟩ := partner_spec h
  refine ⟨fun hb => h1 (hb (f, k) h2.symm).symm, ?_⟩
  exact (eq_partner hs (g := f) (j := k) (Ne.symm h1) h2.symm).symm

/-- In the double, a glued side of an original triangle is glued to the same side as before. -/
theorem partner_doubleSide_inl_of_not_boundary (hs : SideLeTwo side) {f : F} {k : Fin 3}
    (h : ¬ IsBoundarySide side f k) :
    partner (doubleSide side) (Sum.inl f) k =
      (Sum.inl (partner side f k).1, (partner side f k).2) := by
  obtain ⟨h1, h2⟩ := partner_spec h
  refine (eq_partner (sideLeTwo_doubleSide hs) ?_ ?_).symm
  · intro he
    obtain ⟨he1, he2⟩ := Prod.mk.inj he
    exact h1 (Prod.ext (Sum.inl_injective he1) he2)
  · rw [doubleSide_inl, doubleSide_inl, h2]

/-- In the double, a boundary side `k` of the triangle `f` is glued to the side `-k` of the
mirror image of `f`. -/
theorem partner_doubleSide_inl_of_boundary (hs : SideLeTwo side) {f : F} {k : Fin 3}
    (h : IsBoundarySide side f k) :
    partner (doubleSide side) (Sum.inl f) k = (Sum.inr f, -k) := by
  refine (eq_partner (sideLeTwo_doubleSide hs) ?_ ?_).symm
  · intro he
    exact Sum.inr_ne_inl (Prod.mk.inj he).1
  · have h' : IsBoundarySide side f (- -k) := by rwa [neg_neg]
    rw [doubleSide_inr_of_boundary h', neg_neg, doubleSide_inl]

/-- In the double, the side `k` of the mirror image of the triangle `f` is glued to the side
`-k` of `f`, if this is a boundary side. -/
theorem partner_doubleSide_inr_of_boundary (hs : SideLeTwo side) {f : F} {k : Fin 3}
    (h : IsBoundarySide side f (-k)) :
    partner (doubleSide side) (Sum.inr f) k = (Sum.inl f, -k) := by
  refine (eq_partner (sideLeTwo_doubleSide hs) ?_ ?_).symm
  · intro he
    exact Sum.inl_ne_inr (Prod.mk.inj he).1
  · rw [doubleSide_inr_of_boundary h, doubleSide_inl]

/-- In the double, the side `k` of the mirror image of the triangle `f` is glued to the mirror
image of the partner of the side `-k` of `f`, if this side is glued to another side. -/
theorem partner_doubleSide_inr_of_not_boundary (hs : SideLeTwo side) {f : F} {k : Fin 3}
    (h : ¬ IsBoundarySide side f (-k)) :
    partner (doubleSide side) (Sum.inr f) k =
      (Sum.inr (partner side f (-k)).1, -(partner side f (-k)).2) := by
  obtain ⟨h1, h2⟩ := partner_spec h
  obtain ⟨h3, -⟩ := partner_partner_of_not_boundary hs h
  refine (eq_partner (sideLeTwo_doubleSide hs) ?_ ?_).symm
  · intro he
    obtain ⟨he1, he2⟩ := Prod.mk.inj he
    exact h1 (Prod.ext (Sum.inr_injective he1) (neg_eq_iff_eq_neg.1 he2))
  · have h3' : ¬ IsBoundarySide side (partner side f (-k)).1 (- -(partner side f (-k)).2) := by
      rwa [neg_neg]
    rw [doubleSide_inr_of_not_boundary h3', neg_neg, doubleSide_inr_of_not_boundary h, h2]

/-- No side of the double is a boundary side. -/
theorem not_isBoundarySide_doubleSide (hs : SideLeTwo side) (p : F ⊕ F) (k : Fin 3) :
    ¬ IsBoundarySide (doubleSide side) p k := by
  intro hb
  rcases p with f | f
  · by_cases h : IsBoundarySide side f k
    · have h' : IsBoundarySide side f (- -k) := by rwa [neg_neg]
      have := hb (Sum.inr f, -k) (by
        change doubleSide side (Sum.inr f) (-k) = doubleSide side (Sum.inl f) k
        rw [doubleSide_inr_of_boundary h', neg_neg, doubleSide_inl])
      exact Sum.inr_ne_inl (Prod.mk.inj this).1
    · obtain ⟨h1, h2⟩ := partner_spec h
      have := hb (Sum.inl (partner side f k).1, (partner side f k).2) (by
        change doubleSide side (Sum.inl _) _ = doubleSide side (Sum.inl f) k
        rw [doubleSide_inl, doubleSide_inl, h2])
      obtain ⟨he1, he2⟩ := Prod.mk.inj this
      exact h1 (Prod.ext (Sum.inl_injective he1) he2)
  · by_cases h : IsBoundarySide side f (-k)
    · have := hb (Sum.inl f, -k) (by
        change doubleSide side (Sum.inl f) (-k) = doubleSide side (Sum.inr f) k
        rw [doubleSide_inr_of_boundary h, doubleSide_inl])
      exact Sum.inl_ne_inr (Prod.mk.inj this).1
    · obtain ⟨h1, h2⟩ := partner_spec h
      obtain ⟨h3, -⟩ := partner_partner_of_not_boundary hs h
      have h3' : ¬ IsBoundarySide side (partner side f (-k)).1
          (- -(partner side f (-k)).2) := by rwa [neg_neg]
      have := hb (Sum.inr (partner side f (-k)).1, -(partner side f (-k)).2) (by
        change doubleSide side (Sum.inr _) _ = doubleSide side (Sum.inr f) k
        rw [doubleSide_inr_of_not_boundary h3', neg_neg, doubleSide_inr_of_not_boundary h, h2])
      obtain ⟨he1, he2⟩ := Prod.mk.inj this
      exact h1 (Prod.ext (Sum.inr_injective he1) (neg_eq_iff_eq_neg.1 he2))

/-! ### The permutation of the corners of the double -/

section Perm

variable (hs : SideLeTwo side) (hds : SideLeTwo (doubleSide side))
  (hdb : ∀ f k, ¬ IsBoundarySide (doubleSide side) f k)

include hs

/-- The corner of the double after a corner of an original triangle whose outgoing side is
glued: the next corner of the original triangles. -/
theorem cornerPerm_doubleSide_inl {f : F} {i : Fin 3} (h : ¬ IsBoundarySide side f (i + 2)) :
    cornerPerm hds hdb (Sum.inl f, i) =
      (Sum.inl (partner side f (i + 2)).1, (partner side f (i + 2)).2) := by
  rw [cornerPerm_apply]
  exact partner_doubleSide_inl_of_not_boundary hs h

/-- The corner of the double after a corner of an original triangle whose outgoing side is a
boundary side: the mirror image of the corner. -/
theorem cornerPerm_doubleSide_inl_of_boundary {f : F} {i : Fin 3}
    (h : IsBoundarySide side f (i + 2)) :
    cornerPerm hds hdb (Sum.inl f, i) = (Sum.inr f, 1 - i) := by
  rw [cornerPerm_apply, ← fin3_neg_add_two]
  exact partner_doubleSide_inl_of_boundary hs h

/-- The corner of the double after the mirror image of a corner whose incoming side is a
boundary side: the corner itself. -/
theorem cornerPerm_doubleSide_inr_of_boundary {f : F} {i : Fin 3}
    (h : IsBoundarySide side f (1 - i)) :
    cornerPerm hds hdb (Sum.inr f, i) = (Sum.inl f, 1 - i) := by
  rw [cornerPerm_apply, ← fin3_neg_add_two]
  rw [← fin3_neg_add_two] at h
  exact partner_doubleSide_inr_of_boundary hs h

/-- The corner of the double after the mirror image of a corner whose incoming side is glued:
the mirror image of the previous corner of the original triangles. -/
theorem cornerPerm_doubleSide_inr {f : F} {i : Fin 3} (h : ¬ IsBoundarySide side f (1 - i)) :
    cornerPerm hds hdb (Sum.inr f, i) =
      (Sum.inr (partner side f (1 - i)).1, -(partner side f (1 - i)).2) := by
  rw [cornerPerm_apply, ← fin3_neg_add_two]
  rw [← fin3_neg_add_two] at h
  exact partner_doubleSide_inr_of_not_boundary hs h

end Perm

/-- The mirror image of a corner of the double: the corner at the vertex `1 - i` of the other
copy of the triangle. -/
def mirrorCorner (c : (F ⊕ F) × Fin 3) : (F ⊕ F) × Fin 3 :=
  (c.1.swap, 1 - c.2)

/-- The corners of the original triangles among the corners of the double. -/
def leftCorners (F : Type*) : Set ((F ⊕ F) × Fin 3) :=
  {c | c.1.isLeft = true}

/-- A corner of a triangle `Sum.inl f` is a corner of the original triangles. -/
@[simp] theorem inl_mem_leftCorners (f : F) (i : Fin 3) :
    ((Sum.inl f : F ⊕ F), i) ∈ leftCorners F :=
  rfl

/-- A corner of the mirror image `Sum.inr f` of a triangle is not a corner of the original
triangles. -/
@[simp] theorem inr_notMem_leftCorners (f : F) (i : Fin 3) :
    ((Sum.inr f : F ⊕ F), i) ∉ leftCorners F := by
  simp [leftCorners]

/-- A corner of the original triangles is a corner of a triangle `Sum.inl f`. -/
theorem exists_eq_inl_of_mem_leftCorners {c : (F ⊕ F) × Fin 3} (h : c ∈ leftCorners F) :
    ∃ (f : F) (i : Fin 3), c = (Sum.inl f, i) := by
  obtain ⟨f | f, i⟩ := c
  · exact ⟨f, i, rfl⟩
  · exact absurd h (inr_notMem_leftCorners f i)

/-- **The mirror image is a reflection of the permutation of the corners of the double**: it
reverses the order of the corners around every vertex, and the corners around a vertex pass from
the original triangles to the mirror images, or back, only across a boundary side. -/
theorem isReflection_cornerPerm_doubleSide (hs : SideLeTwo side)
    (hds : SideLeTwo (doubleSide side)) (hdb : ∀ f k, ¬ IsBoundarySide (doubleSide side) f k) :
    CuspCycle.IsReflection (cornerPerm hds hdb) mirrorCorner (leftCorners F) where
  invol c := by
    obtain ⟨f | f, i⟩ := c <;> simp [mirrorCorner]
  conj c := by
    obtain ⟨f | f, i⟩ := c
    · by_cases h : IsBoundarySide side f (i + 2)
      · rw [cornerPerm_doubleSide_inl_of_boundary hs hds hdb h]
        change cornerPerm hds hdb (Sum.inl f, 1 - (1 - i)) = (Sum.inr f, 1 - i)
        rw [sub_sub_cancel]
        exact cornerPerm_doubleSide_inl_of_boundary hs hds hdb h
      · obtain ⟨h1, h2⟩ := partner_partner_of_not_boundary hs h
        rw [cornerPerm_doubleSide_inl hs hds hdb h]
        change cornerPerm hds hdb (Sum.inr (partner side f (i + 2)).1,
          1 - (partner side f (i + 2)).2) = (Sum.inr f, 1 - i)
        have h1' : ¬ IsBoundarySide side (partner side f (i + 2)).1
            (1 - (1 - (partner side f (i + 2)).2)) := by rwa [sub_sub_cancel]
        rw [cornerPerm_doubleSide_inr hs hds hdb h1', sub_sub_cancel, h2, fin3_neg_add_two]
    · by_cases h : IsBoundarySide side f (1 - i)
      · rw [cornerPerm_doubleSide_inr_of_boundary hs hds hdb h]
        change cornerPerm hds hdb (Sum.inr f, 1 - (1 - i)) = (Sum.inl f, 1 - i)
        rw [sub_sub_cancel]
        exact cornerPerm_doubleSide_inr_of_boundary hs hds hdb h
      · obtain ⟨h1, h2⟩ := partner_partner_of_not_boundary hs h
        rw [cornerPerm_doubleSide_inr hs hds hdb h]
        change cornerPerm hds hdb (Sum.inl (partner side f (1 - i)).1,
          1 - -(partner side f (1 - i)).2) = (Sum.inl f, 1 - i)
        have h1' : ¬ IsBoundarySide side (partner side f (1 - i)).1
            (1 - -(partner side f (1 - i)).2 + 2) := by rwa [fin3_one_sub_neg]
        rw [cornerPerm_doubleSide_inl hs hds hdb h1', fin3_one_sub_neg, h2]
  mem_iff c := by
    obtain ⟨f | f, i⟩ := c <;> simp [mirrorCorner, leftCorners]
  step c := by
    obtain ⟨f | f, i⟩ := c
    · by_cases h : IsBoundarySide side f (i + 2)
      · exact Or.inr (cornerPerm_doubleSide_inl_of_boundary hs hds hdb h)
      · left
        rw [cornerPerm_doubleSide_inl hs hds hdb h]
        simp
    · by_cases h : IsBoundarySide side f (1 - i)
      · exact Or.inr (cornerPerm_doubleSide_inr_of_boundary hs hds hdb h)
      · left
        rw [cornerPerm_doubleSide_inr hs hds hdb h]
        simp

end IdealRealization

end Surface
