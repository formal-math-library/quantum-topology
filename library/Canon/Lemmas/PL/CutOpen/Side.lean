/-
The sides of the simplices in the closure of a set of simplices.
-/
import Canon.Published2.OrderComplex
import Mathlib.Data.Set.Finite.Powerset
import Mathlib.Data.Set.Finite.Lattice

/-!
# Sides of simplices

Let `R` be a set of simplices on the vertices `V`, for instance those of a complex which lie in no
given subcomplex.  A face of a simplex of `R` has as many sides as there are classes, joined by
inclusions, of simplices of `R` that contain it: these are the ways in which the union of the open
simplices of `R` comes to the face.  The faces with their sides are ordered, and the chains of this
order form the complex cut open along the simplices outside `R`.

## Main definitions

* `PL.SameSide R s t u`: the simplices `t` and `u` of `R` lie on the same side of `s`.
* `PL.Side R`: the faces with their sides.
* `PL.Side.of`: the side of a face on which a simplex of `R` lies.

## Main results

* `PL.Side.eq_of_le`: below a side each face has one side.
* `PL.Side.eq_of_mem`: a simplex of `R` has one side.
* `PL.Side.instFinite`: there are finitely many sides if `R` is finite.
-/

open Set

namespace PL

variable {V : Type*} {R : Set (Finset V)} {s s' t u v : Finset V}

/-- Two simplices of `R` lie on the same side of `s` when they are joined by simplices of `R` which
contain `s`, each of them containing the next one or contained in it. -/
def SameSide (R : Set (Finset V)) (s : Finset V) : Finset V → Finset V → Prop :=
  Relation.EqvGen fun t u => t ∈ R ∧ u ∈ R ∧ s ⊆ t ∧ t ⊆ u

theorem SameSide.refl (t : Finset V) : SameSide R s t t := Relation.EqvGen.refl t

theorem SameSide.symm (h : SameSide R s t u) : SameSide R s u t := Relation.EqvGen.symm _ _ h

theorem SameSide.trans (h : SameSide R s t u) (h' : SameSide R s u v) : SameSide R s t v :=
  Relation.EqvGen.trans _ _ _ h h'

/-- A simplex lies on the same side as the simplices which contain it. -/
theorem SameSide.of_subset (ht : t ∈ R) (hu : u ∈ R) (hs : s ⊆ t) (h : t ⊆ u) :
    SameSide R s t u :=
  Relation.EqvGen.rel _ _ ⟨ht, hu, hs, h⟩

/-- The sides of a simplex lie in sides of its faces. -/
theorem SameSide.mono (hs : s' ⊆ s) (h : SameSide R s t u) : SameSide R s' t u :=
  Relation.EqvGen.mono (fun _ _ h => ⟨h.1, h.2.1, hs.trans h.2.2.1, h.2.2.2⟩) _ _ h

/-- The simplices on the side of a simplex of `R` are in `R` and contain the face. -/
theorem SameSide.mem (h : SameSide R s t u) : t ∈ R ∧ s ⊆ t ↔ u ∈ R ∧ s ⊆ u := by
  induction h with
  | rel t u h => exact iff_of_true ⟨h.1, h.2.2.1⟩ ⟨h.2.1, h.2.2.1.trans h.2.2.2⟩
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

variable (R) in
/-- A nonempty face of a simplex of `R` together with one of its sides, the set of the simplices of
`R` on it. -/
@[ext]
structure Side where
  /-- The face. -/
  face : Finset V
  /-- The simplices of `R` on the side. -/
  side : Set (Finset V)
  face_nonempty : face.Nonempty
  exists_eq : ∃ t ∈ R, face ⊆ t ∧ side = {u | SameSide R face t u}

namespace Side

variable {a b c : Side R}

/-- The side of the face `s` on which the simplex `t` of `R` lies. -/
def of (ht : t ∈ R) (hs : s ⊆ t) (hne : s.Nonempty) : Side R where
  face := s
  side := {u | SameSide R s t u}
  face_nonempty := hne
  exists_eq := ⟨t, ht, hs, rfl⟩

@[simp]
theorem face_of (ht : t ∈ R) (hs : s ⊆ t) (hne : s.Nonempty) : (of ht hs hne).face = s := rfl

theorem mem_side_of (ht : t ∈ R) (hs : s ⊆ t) (hne : s.Nonempty) : t ∈ (of ht hs hne).side :=
  .refl t

/-- Each side contains a simplex. -/
theorem side_nonempty (a : Side R) : a.side.Nonempty := by
  obtain ⟨t, -, -, h⟩ := a.exists_eq
  exact ⟨t, h ▸ SameSide.refl t⟩

/-- The simplices of a side are in `R` and contain the face. -/
theorem mem_and_subset (ht : t ∈ a.side) : t ∈ R ∧ a.face ⊆ t := by
  obtain ⟨u, hu, hau, h⟩ := a.exists_eq
  rw [h] at ht
  exact SameSide.mem ht |>.1 ⟨hu, hau⟩

/-- A side is given by any of its simplices. -/
theorem side_eq (ht : t ∈ a.side) : a.side = {u | SameSide R a.face t u} := by
  obtain ⟨u, -, -, h⟩ := a.exists_eq
  rw [h] at ht ⊢
  exact Set.ext fun v => ⟨fun hv => (SameSide.symm ht).trans hv, fun hv => SameSide.trans ht hv⟩

theorem eq_of_mem_side (ht : t ∈ a.side) :
    a = of (mem_and_subset ht).1 (mem_and_subset ht).2 a.face_nonempty :=
  Side.ext rfl (side_eq ht)

/-- A face with a side is below a larger face with a smaller side. -/
instance : PartialOrder (Side R) where
  le a b := a.face ⊆ b.face ∧ b.side ⊆ a.side
  le_refl _ := ⟨subset_rfl, subset_rfl⟩
  le_trans _ _ _ h h' := ⟨h.1.trans h'.1, h'.2.trans h.2⟩
  le_antisymm _ _ h h' := Side.ext (h.1.antisymm h'.1) (h'.2.antisymm h.2)

theorem le_def : a ≤ b ↔ a.face ⊆ b.face ∧ b.side ⊆ a.side := Iff.rfl

/-- Faces with the sides of one simplex are ordered as the faces. -/
theorem of_le_of (ht : t ∈ R) (hs : s ⊆ t) (hne : s.Nonempty) (hs' : s' ⊆ s)
    (hne' : s'.Nonempty) : of ht (hs'.trans hs) hne' ≤ of ht hs hne :=
  ⟨hs', fun _ h => SameSide.mono hs' h⟩

/-- Two faces with sides that have a simplex in common are ordered as the faces. -/
theorem le_iff (ht : t ∈ a.side) (ht' : t ∈ b.side) : a ≤ b ↔ a.face ⊆ b.face := by
  refine ⟨And.left, fun h => ?_⟩
  rw [eq_of_mem_side ht, eq_of_mem_side ht']
  exact of_le_of _ _ _ h _

/-- Below a side each face has one side. -/
theorem eq_of_le (ha : a ≤ c) (hb : b ≤ c) (h : a.face = b.face) : a = b := by
  obtain ⟨t, ht⟩ := c.side_nonempty
  exact le_antisymm ((le_iff (ha.2 ht) (hb.2 ht)).2 h.le) ((le_iff (hb.2 ht) (ha.2 ht)).2 h.ge)

/-- Below a side every face has a side. -/
theorem exists_le (a : Side R) (hs : s ⊆ a.face) (hne : s.Nonempty) : ∃ b ≤ a, b.face = s := by
  obtain ⟨t, ht⟩ := a.side_nonempty
  rw [eq_of_mem_side ht]
  exact ⟨_, of_le_of (mem_and_subset ht).1 (mem_and_subset ht).2 a.face_nonempty hs hne, rfl⟩

/-- A simplex of `R` lies on each of its sides. -/
theorem face_mem_side (h : a.face ∈ R) : a.face ∈ a.side := by
  obtain ⟨t, ht⟩ := a.side_nonempty
  obtain ⟨htR, hat⟩ := mem_and_subset ht
  rw [side_eq ht]
  exact (SameSide.of_subset h htR subset_rfl hat).symm

/-- A simplex of `R` has one side. -/
theorem eq_of_mem (ha : a.face ∈ R) (h : a.face = b.face) : a = b :=
  (eq_of_mem_side (face_mem_side ha)).trans <| by
    rw [eq_of_mem_side (h ▸ face_mem_side (h ▸ ha) : a.face ∈ b.side)]
    exact Side.ext h (by simp only [of, h])

/-- Finitely many simplices have finitely many sides. -/
instance instFinite [Finite R] : Finite (Side R) := by
  have hR : R.Finite := toFinite R
  have hF : {s : Finset V | ∃ t ∈ R, s ⊆ t}.Finite := by
    refine (hR.biUnion fun t _ => t.powerset.finite_toSet).subset ?_
    rintro s ⟨t, ht, hs⟩
    exact mem_biUnion ht (Finset.mem_coe.2 (Finset.mem_powerset.2 hs))
  refine @Finite.of_injective _ _ (hF.prod hR.powerset).to_subtype
    (fun a : Side R => ⟨(a.face, a.side), ?_, fun t ht => (mem_and_subset ht).1⟩) fun a b h => ?_
  · obtain ⟨t, ht⟩ := a.side_nonempty
    exact ⟨t, mem_and_subset ht⟩
  · have h' := congrArg Subtype.val h
    exact Side.ext (congrArg Prod.fst h') (congrArg Prod.snd h')

end Side

end PL
