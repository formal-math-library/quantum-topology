/-
A pattern of ideal triangles whose free sides are loops at different ideal vertices.
-/
import Canon.Lemmas.Surface.IdealRealization.CuspChart
import Canon.Lemmas.Surface.IdealRealization.ModelPatternExists

/-!
# Patterns of ideal triangles with loops as free sides

A labelling `side : F → Fin 3 → E` of the sides of a family of ideal triangles in which every
label is carried by exactly two sides describes a surface without boundary, with its ideal
vertices (the classes of corners under `Surface.CornerGlued`).  This file opens such a pattern
along a set `C` of sides: each side in `C` is separated from its partner, and a new triangle is
glued to both, so that its third side is free.  The free side starts and ends at the ideal vertex
at which the opened side starts.  Opening `m` sides that start at `m` different ideal vertices of
the pattern of genus `g` with `m + n` ideal vertices gives a pattern of the surface of genus `g`
with `m` boundary circles, each with one ideal vertex on it, and `n` further ideal vertices.
The punctured monogon and the annulus with one ideal vertex on each circle have patterns with
one and two triangles, given by hand; the monogon has none.

## Main definitions

* `Surface.IdealRealization.openedSide side C`: the labelling of the opened pattern, on the
  triangles `F ⊕ C` with the labels `E ⊕ (C ⊕ C)`.

## Main results

* `Surface.IdealRealization.eqvGen_faceLinked_of_connectedSpace`: in a connected glued space any
  two faces are joined by a chain of faces with a common label.
* `Surface.IdealRealization.sideLeTwo_openedSide`, `exists_openedSide_eq`,
  `isBoundarySide_openedSide_iff`, `connectedSpace_openedSide`: the opened pattern is a pattern,
  its free sides are the third sides of the new triangles, and its glued space is connected.
* `Surface.IdealRealization.quot_mk_openedSide_eq_iff`, `card_quot_cornerGlued_openedSide`: the
  ideal vertices of the opened pattern are those of the given pattern, when the opened sides
  start at different ideal vertices.
* `Surface.IdealRealization.exists_loopPattern`: the pattern of type `(g, m, n)`.
-/

open Set Sum

namespace Surface

variable {F E : Type*} {side : F → Fin 3 → E} {C : Set (F × Fin 3)}

namespace IdealRealization

/-- The faces of two points that are glued, in any number of steps, are joined by a chain of
faces in which consecutive faces have sides with the same label. -/
theorem eqvGen_faceLinked_of_eqvGen_sideGlued {p q : (_ : F) × idealTriangle}
    (h : Relation.EqvGen (SideGlued side) p q) : Relation.EqvGen (FaceLinked side) p.1 q.1 := by
  induction h with
  | rel x y hxy =>
    obtain ⟨k, l, -, hs, -⟩ := hxy
    exact Relation.EqvGen.rel _ _ ⟨k, l, hs⟩
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-- In a connected glued space any two faces are joined by a chain of faces in which
consecutive faces have sides with the same label: the converse of
`Surface.IdealRealization.connectedSpace_of_faceLinked`. -/
theorem eqvGen_faceLinked_of_connectedSpace [ConnectedSpace (IdealRealization side)] (f g : F) :
    Relation.EqvGen (FaceLinked side) f g := by
  -- the union of the faces joined to `f` is open and closed
  let X : Set (IdealRealization side) :=
    {z | ∃ f' x, mk side f' x = z ∧ Relation.EqvGen (FaceLinked side) f f'}
  have htrace : ∀ f' x, mk side f' x ∈ X ↔ Relation.EqvGen (FaceLinked side) f f' := by
    intro f' x
    constructor
    · rintro ⟨f'', y, hy, hf''⟩
      exact Relation.EqvGen.trans _ _ _ hf''
        (eqvGen_faceLinked_of_eqvGen_sideGlued (p := ⟨f'', y⟩) (q := ⟨f', x⟩)
          (Quot.eqvGen_exact hy))
    · exact fun h => ⟨f', x, rfl, h⟩
  have hopen : IsOpen X := by
    rw [isOpen_iff]
    intro f'
    by_cases h : Relation.EqvGen (FaceLinked side) f f'
    · convert isOpen_univ
      exact eq_univ_of_forall fun x => (htrace f' x).2 h
    · convert isOpen_empty
      exact eq_empty_of_forall_notMem fun x hx => h ((htrace f' x).1 hx)
  have hclosed : IsClosed X := by
    rw [← isOpen_compl_iff, isOpen_iff]
    intro f'
    by_cases h : Relation.EqvGen (FaceLinked side) f f'
    · convert isOpen_empty
      exact eq_empty_of_forall_notMem fun x hx => hx ((htrace f' x).2 h)
    · convert isOpen_univ
      exact eq_univ_of_forall fun x hx => h ((htrace f' x).1 hx)
  have huniv : X = univ :=
    IsClopen.eq_univ ⟨hclosed, hopen⟩
      ⟨mk side f centre, (htrace f centre).2 (Relation.EqvGen.refl f)⟩
  exact (htrace g centre).1 (huniv ▸ mem_univ _)

/-! ### Opening a pattern along a set of sides -/

open Classical in
/-- The labelling obtained from `side` by opening the sides in `C`: a side `s` in `C` gets a new
label `inr (inl s)`, and a new triangle `inr s` is put in, whose side `0` carries the old label of
`s`, whose side `1` carries the new label of `s`, and whose side `2` carries a label `inr (inr s)`
that no other side carries.  The new triangle is glued to the two sides of the opened edge, and
its free side is a loop at the ideal vertex where `s` starts. -/
noncomputable def openedSide (side : F → Fin 3 → E) (C : Set (F × Fin 3)) :
    F ⊕ C → Fin 3 → E ⊕ (C ⊕ C)
  | inl f, k => if h : (f, k) ∈ C then inr (inl ⟨(f, k), h⟩) else inl (side f k)
  | inr c, k => ![inl (side c.1.1 c.1.2), inr (inl c), inr (inr c)] k

open Classical in
/-- The side of the opened pattern that carries the old label of the side `s`: the side `s`
itself, or the side `0` of the new triangle if `s` has been opened. -/
noncomputable def openedProxy (C : Set (F × Fin 3)) (s : F × Fin 3) : (F ⊕ C) × Fin 3 :=
  if h : s ∈ C then (inr ⟨s, h⟩, 0) else (inl s.1, s.2)

/-- An opened side carries its new label. -/
theorem openedSide_inl_of_mem {f : F} {k : Fin 3} (h : (f, k) ∈ C) :
    openedSide side C (inl f) k = inr (inl ⟨(f, k), h⟩) :=
  dif_pos h

/-- A side that has not been opened keeps its label. -/
theorem openedSide_inl_of_notMem {f : F} {k : Fin 3} (h : (f, k) ∉ C) :
    openedSide side C (inl f) k = inl (side f k) :=
  dif_neg h

/-- The old label of an opened side is carried by the side `0` of its new triangle. -/
theorem openedProxy_of_mem {s : F × Fin 3} (h : s ∈ C) : openedProxy C s = (inr ⟨s, h⟩, 0) :=
  dif_pos h

/-- The old label of a side that has not been opened is carried by that side. -/
theorem openedProxy_of_notMem {s : F × Fin 3} (h : s ∉ C) : openedProxy C s = (inl s.1, s.2) :=
  dif_neg h

/-- The side of the opened pattern that stands for a side `s` carries the old label of `s`. -/
theorem openedSide_openedProxy (s : F × Fin 3) :
    openedSide side C (openedProxy C s).1 (openedProxy C s).2 = inl (side s.1 s.2) := by
  by_cases h : s ∈ C
  · rw [openedProxy_of_mem h]
    rfl
  · rw [openedProxy_of_notMem h]
    exact openedSide_inl_of_notMem h

/-- Different sides are stood for by different sides of the opened pattern. -/
theorem openedProxy_injective : Function.Injective (openedProxy C) := by
  intro s t hst
  by_cases hs : s ∈ C <;> by_cases ht : t ∈ C
  · rw [openedProxy_of_mem hs, openedProxy_of_mem ht] at hst
    simpa using hst
  · rw [openedProxy_of_mem hs, openedProxy_of_notMem ht] at hst
    simp at hst
  · rw [openedProxy_of_notMem hs, openedProxy_of_mem ht] at hst
    simp at hst
  · rw [openedProxy_of_notMem hs, openedProxy_of_notMem ht] at hst
    simp only [Prod.mk.injEq, inl.injEq] at hst
    exact Prod.ext hst.1 hst.2

/-- The sides of the opened pattern with an old label are the sides that stand for the sides
with that label. -/
theorem openedSide_eq_inl_iff {p : (F ⊕ C) × Fin 3} {e : E} :
    openedSide side C p.1 p.2 = inl e ↔
      ∃ s : F × Fin 3, side s.1 s.2 = e ∧ p = openedProxy C s := by
  constructor
  · obtain ⟨x, k⟩ := p
    rcases x with f | c
    · intro h
      by_cases hm : (f, k) ∈ C
      · rw [openedSide_inl_of_mem hm] at h
        simp at h
      · rw [openedSide_inl_of_notMem hm] at h
        exact ⟨(f, k), inl.inj h, (openedProxy_of_notMem hm).symm⟩
    · intro h
      fin_cases k
      · exact ⟨c.1, inl.inj h, (openedProxy_of_mem c.2).symm⟩
      · simp [openedSide] at h
      · simp [openedSide] at h
  · rintro ⟨s, rfl, rfl⟩
    exact openedSide_openedProxy s

/-- The two sides of the opened pattern with the new label of an opened side. -/
theorem openedSide_eq_inr_inl_iff {p : (F ⊕ C) × Fin 3} {c : C} :
    openedSide side C p.1 p.2 = inr (inl c) ↔ p = (inl c.1.1, c.1.2) ∨ p = (inr c, 1) := by
  constructor
  · obtain ⟨x, k⟩ := p
    rcases x with f | c'
    · intro h
      by_cases hm : (f, k) ∈ C
      · rw [openedSide_inl_of_mem hm] at h
        left
        have : (⟨(f, k), hm⟩ : C) = c := inl.inj (inr.inj h)
        subst this
        rfl
      · rw [openedSide_inl_of_notMem hm] at h
        simp at h
    · intro h
      fin_cases k
      · simp [openedSide] at h
      · right
        have : c' = c := inl.inj (inr.inj h)
        subst this
        rfl
      · simp [openedSide] at h
  · rintro (rfl | rfl)
    · exact openedSide_inl_of_mem c.2
    · rfl

/-- The free side of a new triangle is the only side with its label. -/
theorem openedSide_eq_inr_inr_iff {p : (F ⊕ C) × Fin 3} {c : C} :
    openedSide side C p.1 p.2 = inr (inr c) ↔ p = (inr c, 2) := by
  constructor
  · obtain ⟨x, k⟩ := p
    rcases x with f | c'
    · intro h
      by_cases hm : (f, k) ∈ C
      · rw [openedSide_inl_of_mem hm] at h
        simp at h
      · rw [openedSide_inl_of_notMem hm] at h
        simp at h
    · intro h
      fin_cases k
      · simp [openedSide] at h
      · simp [openedSide] at h
      · have : c' = c := inr.inj (inr.inj h)
        subst this
        rfl
  · rintro rfl
    rfl

/-- No label of the opened pattern is carried by three sides. -/
theorem sideLeTwo_openedSide (hs : SideLeTwo side) : SideLeTwo (openedSide side C) := by
  intro p q r hpq hqr
  rcases hl : openedSide side C q.1 q.2 with e | c | c
  · rw [hl] at hpq hqr
    obtain ⟨s₁, h₁, rfl⟩ := openedSide_eq_inl_iff.1 hpq
    obtain ⟨s₂, h₂, rfl⟩ := openedSide_eq_inl_iff.1 hl
    obtain ⟨s₃, h₃, rfl⟩ := openedSide_eq_inl_iff.1 hqr.symm
    rcases hs s₁ s₂ s₃ (h₁.trans h₂.symm) (h₂.trans h₃.symm) with h | h | h
    · exact Or.inl (congrArg _ h)
    · exact Or.inr (Or.inl (congrArg _ h))
    · exact Or.inr (Or.inr (congrArg _ h))
  · rw [hl] at hpq hqr
    rcases openedSide_eq_inr_inl_iff.1 hpq with rfl | rfl <;>
    rcases openedSide_eq_inr_inl_iff.1 hl with rfl | rfl <;>
    rcases openedSide_eq_inr_inl_iff.1 hqr.symm with rfl | rfl <;> simp
  · rw [hl] at hpq hqr
    exact Or.inl ((openedSide_eq_inr_inr_iff.1 hpq).trans (openedSide_eq_inr_inr_iff.1 hl).symm)

/-- Every label of the opened pattern is carried by a side. -/
theorem exists_openedSide_eq (hsurj : ∀ e, ∃ f k, side f k = e) (e' : E ⊕ (C ⊕ C)) :
    ∃ x k, openedSide side C x k = e' := by
  rcases e' with e | c | c
  · obtain ⟨f, k, rfl⟩ := hsurj e
    exact ⟨(openedProxy C (f, k)).1, (openedProxy C (f, k)).2, openedSide_openedProxy (f, k)⟩
  · exact ⟨inr c, 1, rfl⟩
  · exact ⟨inr c, 2, rfl⟩

/-- When every side of the given pattern has a partner, the sides of the opened pattern without
a partner are the sides `2` of the new triangles. -/
theorem isBoundarySide_openedSide_iff (hb : ∀ f k, ¬ IsBoundarySide side f k) {x : F ⊕ C}
    {k : Fin 3} : IsBoundarySide (openedSide side C) x k ↔ ∃ c, x = inr c ∧ k = 2 := by
  constructor
  · intro h
    rcases hl : openedSide side C x k with e | c | c
    · exfalso
      obtain ⟨s, hs, hp⟩ := (openedSide_eq_inl_iff (p := (x, k))).1 hl
      obtain ⟨h1, h2⟩ := partner_spec (hb s.1 s.2)
      have h3 : openedProxy C (partner side s.1 s.2) = (x, k) :=
        h _ (by rw [openedSide_openedProxy, h2, hs, hl])
      rw [hp] at h3
      exact h1 (openedProxy_injective h3)
    · exfalso
      rcases (openedSide_eq_inr_inl_iff (p := (x, k))).1 hl with hp | hp
      · have h3 := h (inr c, 1) (by rw [hl]; rfl)
        rw [hp] at h3
        simp at h3
      · have h3 := h (inl c.1.1, c.1.2) (by rw [hl]; exact openedSide_inl_of_mem c.2)
        rw [hp] at h3
        simp at h3
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((openedSide_eq_inr_inr_iff (p := (x, k))).1 hl)
      exact ⟨c, rfl, rfl⟩
  · rintro ⟨c, rfl, rfl⟩ p hp
    exact openedSide_eq_inr_inr_iff.1 hp

/-! ### The opened pattern is connected -/

/-- The face of the side that stands for a side `s` in the opened pattern is the face of `s`, or
the new triangle glued to it. -/
theorem eqvGen_faceLinked_openedProxy (s : F × Fin 3) :
    Relation.EqvGen (FaceLinked (openedSide side C)) (openedProxy C s).1 (inl s.1) := by
  by_cases h : s ∈ C
  · rw [openedProxy_of_mem h]
    exact Relation.EqvGen.rel _ _ ⟨1, s.2, (openedSide_inl_of_mem h).symm⟩
  · rw [openedProxy_of_notMem h]
    exact Relation.EqvGen.refl _

/-- Faces joined by a chain of linked faces stay so in the opened pattern. -/
theorem eqvGen_faceLinked_openedSide {f g : F} (h : Relation.EqvGen (FaceLinked side) f g) :
    Relation.EqvGen (FaceLinked (openedSide side C)) (inl f) (inl g) := by
  induction h with
  | rel f g hfg =>
    obtain ⟨k, l, hkl⟩ := hfg
    have h1 : FaceLinked (openedSide side C) (openedProxy C (f, k)).1 (openedProxy C (g, l)).1 :=
      ⟨_, _, by rw [openedSide_openedProxy, openedSide_openedProxy, hkl]⟩
    exact Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.symm _ _ (eqvGen_faceLinked_openedProxy (f, k)))
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ h1)
        (eqvGen_faceLinked_openedProxy (g, l)))
  | refl f => exact Relation.EqvGen.refl _
  | symm f g _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans f g h _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-- The glued space of the opened pattern is connected when that of the given pattern is. -/
theorem connectedSpace_openedSide [ConnectedSpace (IdealRealization side)] :
    ConnectedSpace (IdealRealization (openedSide side C)) := by
  obtain ⟨z⟩ := (inferInstance : Nonempty (IdealRealization side))
  obtain ⟨f₀, -, -⟩ := exists_rep z
  have h : ∀ x : F ⊕ C, Relation.EqvGen (FaceLinked (openedSide side C)) x (inl f₀) := by
    rintro (f | c)
    · exact eqvGen_faceLinked_openedSide (eqvGen_faceLinked_of_connectedSpace f f₀)
    · have h1 := eqvGen_faceLinked_openedProxy (side := side) (C := C) c.1
      rw [openedProxy_of_mem c.2] at h1
      exact Relation.EqvGen.trans _ _ _ h1
        (eqvGen_faceLinked_openedSide (eqvGen_faceLinked_of_connectedSpace c.1.1 f₀))
  have : Std.Symm (FaceLinked (openedSide side C)) := ⟨fun _ _ h => h.symm⟩
  refine connectedSpace_of_faceLinked (inl f₀) fun x => ?_
  rw [← Relation.EqvGen.eqvGen_eq_reflTransGen (FaceLinked (openedSide side C))]
  exact h x

/-! ### The ideal vertices of the opened pattern -/

/-- The corner of the given pattern at the ideal vertex of a corner of the opened pattern: the
corners `0` and `2` of a new triangle lie at the start of its opened side, and its corner `1` at
the end. -/
def openedCorner (C : Set (F × Fin 3)) : (F ⊕ C) × Fin 3 → F × Fin 3
  | (inl f, k) => (f, k)
  | (inr c, k) => if k = 1 then (c.1.1, c.1.2 + 1) else c.1

/-- The side that stands for a side `s` in the opened pattern starts at the ideal vertex at
which `s` starts. -/
theorem openedCorner_openedProxy (s : F × Fin 3) : openedCorner C (openedProxy C s) = s := by
  by_cases h : s ∈ C
  · rw [openedProxy_of_mem h]
    rfl
  · rw [openedProxy_of_notMem h]
    rfl

/-- The side that stands for a side `s` in the opened pattern ends at the ideal vertex at which
`s` ends. -/
theorem openedCorner_openedProxy_succ (s : F × Fin 3) :
    openedCorner C ((openedProxy C s).1, (openedProxy C s).2 + 1) = (s.1, s.2 + 1) := by
  by_cases h : s ∈ C
  · rw [openedProxy_of_mem h]
    rfl
  · rw [openedProxy_of_notMem h]
    rfl

/-- The start of an opened side is glued to the corner `2` of its new triangle. -/
theorem cornerGlued_openedSide_inl_inr (c : C) :
    CornerGlued (openedSide side C) (inl c.1.1, c.1.2) (inr c, 2) :=
  ⟨by simp, openedSide_inl_of_mem c.2⟩

/-- The corner `1` of a new triangle is glued to the end of its opened side. -/
theorem cornerGlued_openedSide_inr_inl (c : C) :
    CornerGlued (openedSide side C) (inr c, 1) (inl c.1.1, c.1.2 + 1) := by
  refine ⟨by simp, ?_⟩
  change _ = openedSide side C (inl c.1.1) (c.1.2 + 1 + 2)
  rw [add_one_add_two]
  exact (openedSide_inl_of_mem c.2).symm

/-- Corners of the opened pattern that are glued lie at the same ideal vertex of the given
pattern. -/
theorem quot_mk_openedCorner_eq_of_cornerGlued {P Q : (F ⊕ C) × Fin 3}
    (h : CornerGlued (openedSide side C) P Q) :
    Quot.mk (CornerGlued side) (openedCorner C P) =
      Quot.mk (CornerGlued side) (openedCorner C Q) := by
  obtain ⟨hne, hl⟩ := h
  obtain ⟨x, k⟩ := Q
  have hk : k = k + 2 + 1 := (add_two_add_one k).symm
  rcases hB : openedSide side C x (k + 2) with e | c | c
  · rw [hB] at hl
    obtain ⟨a, ha, hPa⟩ := (openedSide_eq_inl_iff (p := (P.1, P.2))).1 hl
    obtain ⟨b, hb, hQb⟩ := (openedSide_eq_inl_iff (p := (x, k + 2))).1 hB
    have hab : (a.1, a.2) ≠ (b.1, b.2) := by
      intro hab
      have hab' : a = b := hab
      exact hne (by rw [hPa, hQb, hab'])
    have hg : CornerGlued side (a.1, a.2) (b.1, b.2 + 1) :=
      cornerGlued_of_side_eq side (ha.trans hb.symm) hab
    have hP : openedCorner C P = a := by
      have : P = openedProxy C a := hPa
      rw [this, openedCorner_openedProxy]
    have hQ : openedCorner C (x, k) = (b.1, b.2 + 1) := by
      have h1 : x = (openedProxy C b).1 := congrArg Prod.fst hQb
      have h2 : k + 2 = (openedProxy C b).2 := congrArg Prod.snd hQb
      rw [hk, h1, h2, openedCorner_openedProxy_succ]
    rw [hP, hQ]
    exact Quot.sound hg
  · rw [hB] at hl
    rcases (openedSide_eq_inr_inl_iff (p := (P.1, P.2))).1 hl with hP | hP <;>
    rcases (openedSide_eq_inr_inl_iff (p := (x, k + 2))).1 hB with hQ | hQ
    · exact absurd (hP.trans hQ.symm) hne
    · have h1 : x = inr c := congrArg Prod.fst hQ
      have h2 : k + 2 = 1 := congrArg Prod.snd hQ
      have hP' : P = (inl c.1.1, c.1.2) := hP
      have hk2 : k = 2 := by
        rw [hk, h2]
        rfl
      subst h1 hP' hk2
      rfl
    · have h1 : x = inl c.1.1 := congrArg Prod.fst hQ
      have h2 : k + 2 = c.1.2 := congrArg Prod.snd hQ
      have hP' : P = (inr c, 1) := hP
      rw [hk, h2]
      subst h1 hP'
      rfl
    · exact absurd (hP.trans hQ.symm) hne
  · rw [hB] at hl
    exact absurd ((openedSide_eq_inr_inr_iff (p := (P.1, P.2))).1 hl |>.trans
      ((openedSide_eq_inr_inr_iff (p := (x, k + 2))).1 hB).symm) hne

/-- The end of the side that stands for a side `s` in the opened pattern lies at the same ideal
vertex of the opened pattern as the end of `s`. -/
theorem eqvGen_cornerGlued_openedProxy_succ (s : F × Fin 3) :
    Relation.EqvGen (CornerGlued (openedSide side C)) ((openedProxy C s).1, (openedProxy C s).2 + 1)
      (inl s.1, s.2 + 1) := by
  by_cases h : s ∈ C
  · rw [openedProxy_of_mem h]
    exact Relation.EqvGen.rel _ _ (cornerGlued_openedSide_inr_inl ⟨s, h⟩)
  · rw [openedProxy_of_notMem h]
    exact Relation.EqvGen.refl _

/-- Two glued corners of the given pattern stay at the same ideal vertex of the opened pattern
when the side that starts at the first one has not been opened. -/
theorem eqvGen_cornerGlued_openedSide_of_notMem {p q : F × Fin 3} (h : CornerGlued side p q)
    (hp : p ∉ C) :
    Relation.EqvGen (CornerGlued (openedSide side C)) (inl p.1, p.2) (inl q.1, q.2) := by
  obtain ⟨hne, hl⟩ := h
  have h1 : CornerGlued (openedSide side C) (inl p.1, p.2)
      ((openedProxy C (q.1, q.2 + 2)).1, (openedProxy C (q.1, q.2 + 2)).2 + 1) := by
    refine ⟨?_, ?_⟩
    · change (inl p.1, p.2) ≠
        ((openedProxy C (q.1, q.2 + 2)).1, (openedProxy C (q.1, q.2 + 2)).2 + 1 + 2)
      rw [add_one_add_two, ← openedProxy_of_notMem hp]
      exact fun h => hne (openedProxy_injective h)
    · change _ = openedSide side C (openedProxy C (q.1, q.2 + 2)).1
        ((openedProxy C (q.1, q.2 + 2)).2 + 1 + 2)
      rw [add_one_add_two, openedSide_openedProxy, openedSide_inl_of_notMem hp, hl]
  have h2 := eqvGen_cornerGlued_openedProxy_succ (side := side) (C := C) (q.1, q.2 + 2)
  rw [add_two_add_one] at h2
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ h1) h2

/-- The corners of a cycle of the permutation of the corners lie at one ideal vertex. -/
theorem quot_mk_cornerPerm_pow (hs : SideLeTwo side) (hb : ∀ f k, ¬ IsBoundarySide side f k)
    (c : F × Fin 3) (j : ℕ) :
    Quot.mk (CornerGlued side) ((cornerPerm hs hb ^ j) c) = Quot.mk (CornerGlued side) c := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ← ih]
    exact Quot.sound ((cornerGlued_iff hs hb _ _).2 rfl)

/-- The start of an opened side and the corner before it around its ideal vertex stay at the
same ideal vertex of the opened pattern, although they are no longer glued: the other corners
around the vertex join them. -/
theorem eqvGen_cornerGlued_openedSide_symm_cornerPerm [Finite F] (hs : SideLeTwo side)
    (hb : ∀ f k, ¬ IsBoundarySide side f k) (hC : InjOn (Quot.mk (CornerGlued side)) C)
    {c : F × Fin 3} (hc : c ∈ C) :
    Relation.EqvGen (CornerGlued (openedSide side C)) (inl c.1, c.2)
      (inl ((cornerPerm hs hb).symm c).1, ((cornerPerm hs hb).symm c).2) := by
  classical
  have hex : ∃ j, 0 < j ∧ (cornerPerm hs hb ^ j) c = c :=
    ⟨orderOf (cornerPerm hs hb), orderOf_pos _, by rw [pow_orderOf_eq_one]; rfl⟩
  have hmin : ∀ j, 0 < j → j < Nat.find hex → (cornerPerm hs hb ^ j) c ∉ C := by
    intro j hj hlt hmem
    exact Nat.find_min hex hlt ⟨hj, hC hmem hc (quot_mk_cornerPerm_pow hs hb c j)⟩
  have hchain : ∀ j, j < Nat.find hex →
      Relation.EqvGen (CornerGlued (openedSide side C)) (inl c.1, c.2)
        (inl ((cornerPerm hs hb ^ j) c).1, ((cornerPerm hs hb ^ j) c).2) := by
    intro j
    induction j with
    | zero => exact fun _ => Relation.EqvGen.refl _
    | succ j ih =>
      intro hlt
      have h1 : CornerGlued side ((cornerPerm hs hb ^ (j + 1)) c) ((cornerPerm hs hb ^ j) c) :=
        (cornerGlued_iff hs hb _ _).2 (by rw [pow_succ', Equiv.Perm.mul_apply])
      exact Relation.EqvGen.trans _ _ _ (ih (by omega)) (Relation.EqvGen.symm _ _
        (eqvGen_cornerGlued_openedSide_of_notMem h1 (hmin _ (by omega) hlt)))
  obtain ⟨hpos, hper⟩ := Nat.find_spec hex
  have hlast : (cornerPerm hs hb ^ (Nat.find hex - 1)) c = (cornerPerm hs hb).symm c := by
    rw [Equiv.eq_symm_apply, ← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hpos, hper]
  rw [← hlast]
  exact hchain _ (by omega)

/-- Corners at the same ideal vertex of the given pattern are at the same ideal vertex of the
opened pattern, when the opened sides start at different ideal vertices. -/
theorem eqvGen_cornerGlued_openedSide [Finite F] (hs : SideLeTwo side)
    (hb : ∀ f k, ¬ IsBoundarySide side f k) (hC : InjOn (Quot.mk (CornerGlued side)) C)
    {p q : F × Fin 3} (h : Relation.EqvGen (CornerGlued side) p q) :
    Relation.EqvGen (CornerGlued (openedSide side C)) (inl p.1, p.2) (inl q.1, q.2) := by
  induction h with
  | rel p q hpq =>
    by_cases hp : p ∈ C
    · have h1 := eqvGen_cornerGlued_openedSide_symm_cornerPerm hs hb hC hp
      have h2 : (cornerPerm hs hb).symm p = q := by
        rw [Equiv.symm_apply_eq]
        exact ((cornerGlued_iff hs hb p q).1 hpq).symm
      rwa [h2] at h1
    · exact eqvGen_cornerGlued_openedSide_of_notMem hpq hp
  | refl p => exact Relation.EqvGen.refl _
  | symm p q _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans p q r _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-- Every corner of the opened pattern is at the ideal vertex of its corner of the given
pattern. -/
theorem eqvGen_cornerGlued_openedCorner [Finite F] (hs : SideLeTwo side)
    (hb : ∀ f k, ¬ IsBoundarySide side f k) (hC : InjOn (Quot.mk (CornerGlued side)) C)
    (P : (F ⊕ C) × Fin 3) :
    Relation.EqvGen (CornerGlued (openedSide side C)) P
      (inl (openedCorner C P).1, (openedCorner C P).2) := by
  obtain ⟨x, k⟩ := P
  rcases x with f | c
  · exact Relation.EqvGen.refl _
  · fin_cases k
    · obtain ⟨h1, h2⟩ := partner_spec (hb c.1.1 c.1.2)
      have hg : CornerGlued (openedSide side C) (inr c, 0)
          ((openedProxy C (partner side c.1.1 c.1.2)).1,
            (openedProxy C (partner side c.1.1 c.1.2)).2 + 1) := by
        refine ⟨?_, ?_⟩
        · change (inr c, 0) ≠ ((openedProxy C (partner side c.1.1 c.1.2)).1,
            (openedProxy C (partner side c.1.1 c.1.2)).2 + 1 + 2)
          rw [add_one_add_two]
          intro h
          have h' : openedProxy C c.1 = openedProxy C (partner side c.1.1 c.1.2) := by
            rw [openedProxy_of_mem c.2]
            exact h
          exact h1 (openedProxy_injective h').symm
        · change _ = openedSide side C (openedProxy C (partner side c.1.1 c.1.2)).1
            ((openedProxy C (partner side c.1.1 c.1.2)).2 + 1 + 2)
          rw [add_one_add_two, openedSide_openedProxy, h2]
          rfl
      have hold : CornerGlued side (c.1.1, c.1.2)
          ((partner side c.1.1 c.1.2).1, (partner side c.1.1 c.1.2).2 + 1) :=
        cornerGlued_of_side_eq side h2.symm (Ne.symm h1)
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hg)
        (Relation.EqvGen.trans _ _ _ (eqvGen_cornerGlued_openedProxy_succ _)
          (Relation.EqvGen.symm _ _
            (eqvGen_cornerGlued_openedSide hs hb hC (Relation.EqvGen.rel _ _ hold))))
    · exact Relation.EqvGen.rel _ _ (cornerGlued_openedSide_inr_inl c)
    · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (cornerGlued_openedSide_inl_inr c))

/-- Two corners of the opened pattern are at the same ideal vertex exactly when their corners
of the given pattern are, if every side of the given pattern has a partner and the opened sides
start at different ideal vertices. -/
theorem quot_mk_openedSide_eq_iff [Finite F] (hs : SideLeTwo side)
    (hb : ∀ f k, ¬ IsBoundarySide side f k) (hC : InjOn (Quot.mk (CornerGlued side)) C)
    {P Q : (F ⊕ C) × Fin 3} :
    Quot.mk (CornerGlued (openedSide side C)) P = Quot.mk (CornerGlued (openedSide side C)) Q ↔
      Quot.mk (CornerGlued side) (openedCorner C P) =
        Quot.mk (CornerGlued side) (openedCorner C Q) := by
  constructor
  · intro h
    exact congrArg (Quot.lift (fun P => Quot.mk (CornerGlued side) (openedCorner C P))
      fun _ _ h => quot_mk_openedCorner_eq_of_cornerGlued h) h
  · intro h
    exact Quot.eqvGen_sound (Relation.EqvGen.trans _ _ _
      (eqvGen_cornerGlued_openedCorner hs hb hC P)
      (Relation.EqvGen.trans _ _ _ (eqvGen_cornerGlued_openedSide hs hb hC (Quot.eqvGen_exact h))
        (Relation.EqvGen.symm _ _ (eqvGen_cornerGlued_openedCorner hs hb hC Q))))

/-- The opened pattern has as many ideal vertices as the given pattern. -/
theorem card_quot_cornerGlued_openedSide [Finite F] (hs : SideLeTwo side)
    (hb : ∀ f k, ¬ IsBoundarySide side f k) (hC : InjOn (Quot.mk (CornerGlued side)) C) :
    Nat.card (Quot (CornerGlued (openedSide side C))) = Nat.card (Quot (CornerGlued side)) := by
  refine Nat.card_congr (Equiv.ofBijective
    (Quot.lift (fun P => Quot.mk (CornerGlued side) (openedCorner C P))
      fun _ _ h => quot_mk_openedCorner_eq_of_cornerGlued h) ⟨?_, ?_⟩)
  · rintro ⟨P⟩ ⟨Q⟩ h
    exact (quot_mk_openedSide_eq_iff hs hb hC).2 h
  · rintro ⟨p⟩
    exact ⟨Quot.mk _ (inl p.1, p.2), rfl⟩

/-! ### The pattern -/

/-- Two triangles whose sides `1`, and whose sides `2`, are glued: the annulus with one ideal vertex
on each of its two circles, cut along an arc between these vertices and then along a diagonal.
The free sides are the sides `0` of the two triangles. -/
def annulusSide : Bool → Fin 3 → Fin 4 :=
  fun f => cond f ![3, 1, 2] ![0, 1, 2]

/-- **The pattern of the annulus** with one ideal vertex on each circle. -/
theorem exists_annulusPattern :
    ∃ (F E : Type) (_ : Fintype F) (_ : Fintype E) (side : F → Fin 3 → E),
      SideLeTwo side ∧ (∀ e : E, ∃ f k, side f k = e) ∧
      ConnectedSpace (IdealRealization side) ∧
      Nat.card (Quot (CornerGlued side)) = 2 + 0 ∧
      Nat.card {p : F × Fin 3 // IsBoundarySide side p.1 p.2} = 2 ∧
      (∀ f k, IsBoundarySide side f k →
        Quot.mk (CornerGlued side) (f, k) = Quot.mk (CornerGlued side) (f, k + 1)) ∧
      (∀ f k f' k', IsBoundarySide side f k → IsBoundarySide side f' k' →
        Quot.mk (CornerGlued side) (f, k) = Quot.mk (CornerGlued side) (f', k') →
          (f, k) = (f', k')) ∧
      (Fintype.card E : ℤ) - 2 * Fintype.card F = 2 - 2 * ((0 : ℕ) : ℤ) - (2 + 0 : ℕ) := by
  have hbd : ∀ (f : Bool) (k : Fin 3), IsBoundarySide annulusSide f k ↔ k = 0 := by
    unfold IsBoundarySide
    decide
  -- the vertex of a corner: whether it lies on the circle of the side `0` of the face `true`
  let v : Bool × Fin 3 → Bool := fun p => cond p.1 (decide (p.2 ≠ 2)) (decide (p.2 = 2))
  have hv : ∀ p q, CornerGlued annulusSide p q → v p = v q := by
    unfold CornerGlued
    decide
  refine ⟨Bool, Fin 4, inferInstance, inferInstance, annulusSide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold SideLeTwo
    decide
  · decide
  · refine connectedSpace_of_faceLinked false fun f => ?_
    cases f
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨1, 1, rfl⟩
  · rw [card_quot_eq_of_forall v hv (by unfold Function.Surjective; decide) ?_,
      Nat.card_eq_fintype_card, Fintype.card_bool]
    have hg : ∀ p, ∃ q, q = (if v p then (true, (0 : Fin 3)) else (false, (0 : Fin 3))) ∧
        Relation.EqvGen (CornerGlued annulusSide) p q := by
      have h1 : CornerGlued annulusSide (true, 1) (false, 2) := by unfold CornerGlued; decide
      have h2 : CornerGlued annulusSide (false, 2) (true, 0) := by unfold CornerGlued; decide
      have h3 : CornerGlued annulusSide (false, 1) (true, 2) := by unfold CornerGlued; decide
      have h4 : CornerGlued annulusSide (true, 2) (false, 0) := by unfold CornerGlued; decide
      rintro ⟨f, k⟩
      refine ⟨_, rfl, ?_⟩
      fin_cases k <;> cases f
      · exact Relation.EqvGen.refl _
      · exact Relation.EqvGen.refl _
      · exact .trans _ _ _ (.rel _ _ h3) (.rel _ _ h4)
      · exact .trans _ _ _ (.rel _ _ h1) (.rel _ _ h2)
      · exact .rel _ _ h2
      · exact .rel _ _ h4
    intro p q hpq
    obtain ⟨a, rfl, ha⟩ := hg p
    obtain ⟨b, rfl, hb⟩ := hg q
    rw [hpq] at ha
    exact .trans _ _ _ ha (.symm _ _ hb)
  · refine (Nat.card_congr (Equiv.ofBijective (fun f : Bool =>
      (⟨(f, 0), (hbd f 0).2 rfl⟩ : {p : Bool × Fin 3 // IsBoundarySide annulusSide p.1 p.2}))
      ⟨fun a b h => congrArg (fun p => p.1.1) h, ?_⟩)).symm.trans
        (Nat.card_eq_fintype_card.trans Fintype.card_bool)
    rintro ⟨⟨f, k⟩, hk⟩
    obtain rfl : k = 0 := (hbd f k).1 hk
    exact ⟨f, rfl⟩
  · intro f k hk
    obtain rfl : k = 0 := (hbd f k).1 hk
    have h1 : CornerGlued annulusSide (true, 1) (false, 2) := by unfold CornerGlued; decide
    have h2 : CornerGlued annulusSide (false, 2) (true, 0) := by unfold CornerGlued; decide
    have h3 : CornerGlued annulusSide (false, 1) (true, 2) := by unfold CornerGlued; decide
    have h4 : CornerGlued annulusSide (true, 2) (false, 0) := by unfold CornerGlued; decide
    cases f
    · exact ((Quot.sound h3).trans (Quot.sound h4)).symm
    · exact ((Quot.sound h1).trans (Quot.sound h2)).symm
  · intro f k f' k' hk hk' h
    obtain rfl : k = 0 := (hbd f k).1 hk
    obtain rfl : k' = 0 := (hbd f' k').1 hk'
    have h' := congrArg (Quot.lift v hv) h
    change v (f, 0) = v (f', 0) at h'
    revert h'
    cases f <;> cases f' <;> simp [v]
  · simp

/-- **A pattern whose free sides are loops at different ideal vertices.**  For every genus `g`
and all numbers `m ≥ 1` and `n`, the case `g = 0`, `m + n = 1` of the monogon excepted, there are
finitely many ideal triangles with a labelling of their sides in which no label is carried by
three sides, whose glued space is connected, with `m + n` ideal vertices and `m` sides without a
partner, such that each of these sides starts and ends at the same ideal vertex, two of them
never start at the same ideal vertex, and the number of labels minus twice the number of
triangles is `2 - 2 g - (m + n)`. -/
theorem exists_loopPattern (g m n : ℕ) (hm : 0 < m) (hne : 0 < g ∨ 2 ≤ m + n) :
    ∃ (F E : Type) (_ : Fintype F) (_ : Fintype E) (side : F → Fin 3 → E),
      SideLeTwo side ∧ (∀ e : E, ∃ f k, side f k = e) ∧
      ConnectedSpace (IdealRealization side) ∧
      Nat.card (Quot (CornerGlued side)) = m + n ∧
      Nat.card {p : F × Fin 3 // IsBoundarySide side p.1 p.2} = m ∧
      (∀ f k, IsBoundarySide side f k →
        Quot.mk (CornerGlued side) (f, k) = Quot.mk (CornerGlued side) (f, k + 1)) ∧
      (∀ f k f' k', IsBoundarySide side f k → IsBoundarySide side f' k' →
        Quot.mk (CornerGlued side) (f, k) = Quot.mk (CornerGlued side) (f', k') →
          (f, k) = (f', k')) ∧
      (Fintype.card E : ℤ) - 2 * Fintype.card F = 2 - 2 * (g : ℤ) - (m + n : ℕ) := by
  by_cases h : 2 < 2 * g + (m + n)
  · -- the pattern without free sides of genus `g` with `m + n` ideal vertices, opened at `m`
    -- sides that start at different ideal vertices
    obtain ⟨F, E, _, _, side, hs, hsurj, hpart, hconn, hcard, hF, hE, -⟩ :=
      exists_modelPattern g (m + n) (by omega) h
    have hb : ∀ f k, ¬ IsBoundarySide side f k := fun f k hbd => by
      obtain ⟨q, hq, e⟩ := hpart (f, k)
      exact hq (hbd q e)
    obtain ⟨C, hC, hCcard⟩ : ∃ C : Set (F × Fin 3),
        InjOn (Quot.mk (CornerGlued side)) C ∧ Nat.card C = m := by
      obtain ⟨T, -, hT⟩ := Set.exists_subset_card_eq
        (s := (univ : Set (Quot (CornerGlued side)))) (n := m)
        (by rw [Set.ncard_univ, hcard]; omega)
      refine ⟨Quot.out '' T, ?_, ?_⟩
      · rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩ hab
        rw [Quot.out_eq, Quot.out_eq] at hab
        rw [hab]
      · rw [Nat.card_coe_set_eq, Set.ncard_image_of_injective T fun a b hab => by
          rw [← Quot.out_eq a, ← Quot.out_eq b, hab], hT]
    classical
    have : Fintype C := Fintype.ofFinite C
    refine ⟨F ⊕ C, E ⊕ (C ⊕ C), inferInstance, inferInstance, openedSide side C,
      sideLeTwo_openedSide hs, exists_openedSide_eq hsurj, connectedSpace_openedSide, ?_, ?_, ?_,
      ?_, ?_⟩
    · rw [card_quot_cornerGlued_openedSide hs hb hC, hcard]
    · rw [← hCcard]
      refine (Nat.card_congr (Equiv.ofBijective (fun c : C =>
        (⟨(inr c, 2), (isBoundarySide_openedSide_iff hb).2 ⟨c, rfl, rfl⟩⟩ :
          {p : (F ⊕ C) × Fin 3 // IsBoundarySide (openedSide side C) p.1 p.2}))
        ⟨fun c c' hcc => ?_, ?_⟩)).symm
      · simpa using hcc
      · rintro ⟨⟨x, k⟩, hx⟩
        obtain ⟨c, rfl, rfl⟩ := (isBoundarySide_openedSide_iff hb).1 hx
        exact ⟨c, rfl⟩
    · intro x k hx
      obtain ⟨c, rfl, rfl⟩ := (isBoundarySide_openedSide_iff hb).1 hx
      exact (quot_mk_openedSide_eq_iff hs hb hC).2 rfl
    · intro x k x' k' hx hx' heq
      obtain ⟨c, rfl, rfl⟩ := (isBoundarySide_openedSide_iff hb).1 hx
      obtain ⟨c', rfl, rfl⟩ := (isBoundarySide_openedSide_iff hb).1 hx'
      rw [Subtype.ext (hC c.2 c'.2 ((quot_mk_openedSide_eq_iff hs hb hC).1 heq))]
    · obtain ⟨k, hk⟩ : ∃ k, 2 * g + (m + n) = k + 2 := ⟨2 * g + (m + n) - 2, by omega⟩
      have hk' : 2 * g + (m + n) - 2 = k := by omega
      rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, hE, hF, hk',
        ← Nat.card_eq_fintype_card (α := C), hCcard]
      push_cast
      omega
  · by_cases hn : n = 0
    · obtain ⟨rfl, rfl, rfl⟩ : g = 0 ∧ m = 2 ∧ n = 0 := by omega
      exact exists_annulusPattern
    -- one triangle whose sides `0` and `1` are glued
    obtain ⟨rfl, rfl, rfl⟩ : g = 0 ∧ m = 1 ∧ n = 1 := by omega
    have hbd : ∀ (f : Unit) (k : Fin 3),
        IsBoundarySide (fun (_ : Unit) (k : Fin 3) => decide (k = 2)) f k ↔ k = 2 := by
      unfold IsBoundarySide
      decide
    have hg : CornerGlued (fun (_ : Unit) (k : Fin 3) => decide (k = 2)) ((), 0) ((), 2) := by
      unfold CornerGlued
      decide
    refine ⟨Unit, Bool, inferInstance, inferInstance, fun _ k => decide (k = 2), ?_, ?_,
      connectedSpace_of_faceLinked () fun _ => Relation.ReflTransGen.refl, ?_, ?_, ?_, ?_, ?_⟩
    · unfold SideLeTwo
      decide
    · decide
    · rw [card_quot_eq_of_forall (fun p : Unit × Fin 3 => decide (p.2 = 1)) (by
        unfold CornerGlued
        decide) (by
        unfold Function.Surjective
        decide) ?_, Nat.card_eq_fintype_card, Fintype.card_bool]
      rintro ⟨⟨⟩, a⟩ ⟨⟨⟩, b⟩ hab
      fin_cases a <;> fin_cases b <;>
        first
        | exact Relation.EqvGen.refl _
        | exact Relation.EqvGen.rel _ _ hg
        | exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hg)
        | exact absurd hab (by decide)
    · refine (Nat.card_congr (Equiv.ofBijective (fun _ : Unit =>
        (⟨((), 2), (hbd () 2).2 rfl⟩ : {p : Unit × Fin 3 //
          IsBoundarySide (fun (_ : Unit) (k : Fin 3) => decide (k = 2)) p.1 p.2}))
        ⟨fun _ _ _ => rfl, ?_⟩)).symm.trans Nat.card_unique
      rintro ⟨⟨⟨⟩, k⟩, hk⟩
      obtain rfl : k = 2 := (hbd () k).1 hk
      exact ⟨(), rfl⟩
    · rintro ⟨⟩ k hk
      obtain rfl : k = 2 := (hbd () k).1 hk
      exact (Quot.sound hg).symm
    · rintro ⟨⟩ k ⟨⟩ k' hk hk' -
      rw [(hbd () k).1 hk, (hbd () k').1 hk']
    · simp

end IdealRealization

end Surface
