/-
Group values of walks in a patterned complex and in its boundary off the marks.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.BoundarySurface
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Tactic.Group

/-!
# Values of walks in groups

A cochain of a patterned complex in a group gives a value to crossing a glued region and potentials
along the edges and at the corners of the boundary, so that closed walks in the boundary get values
that agree on homotopic walks in the complex. A face cochain does the same in the boundary minus
the marked edges. The two universal groups decide which walks are null in the complex and in the
faces.

## Main definitions

* `PatternedComplex.Cochain`, `PatternedComplex.FaceCochain`, with the universal groups
  `PatternedComplex.Pi` and `PatternedComplex.FacePi`.
* `PatternedComplex.crossing`, `PatternedComplex.walkValue`, `PatternedComplex.IsWalk`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv

variable (C : PatternedComplex) {H : Type*} [Group H]

/-- The value of crossing the edge of a dart out of its region, from potentials at the corners. -/
noncomputable def crossing (q : Fin C.size → H) (d : Fin C.size) : H :=
  q d * (q (C.turn d))⁻¹

/-- The value of a walk that crosses the edges of the listed darts. -/
noncomputable def walkValue (q : Fin C.size → H) (l : List (Fin C.size)) : H :=
  (l.map (C.crossing q)).prod

/-- A closed walk in the lakes: it leaves each listed dart's region across its edge, and the region
where it arrives is that of the dart after it, cyclically. -/
def IsWalk (l : List (Fin C.size)) : Prop :=
  (∀ d ∈ l, C.kind d = .lake) ∧
    ∀ p ∈ l.zip (l.rotate 1), C.SameRegion (C.boundaryMate p.1) p.2

/-- A cochain in a group: values of crossing regions, potentials along the edges and at the
corners of the boundary, with the laws that make values of closed walks invariant. -/
structure Cochain (H : Type*) [Group H] where
  /-- The value of crossing the region of a dart. -/
  cross : Fin C.size → H
  /-- The potential along an edge. -/
  edge : Fin C.size → H
  /-- The potential at a corner. -/
  corner : Fin C.size → H
  /-- A region has one value. -/
  cross_next : ∀ d, cross (C.next d) = cross d
  /-- Crossing back inverts. -/
  cross_glue : ∀ d, C.kind d = .glued → cross (C.glue d) * cross d = 1
  /-- Along an edge the potential changes by the regions crossed. -/
  edge_step : ∀ d, C.kind d = .glued → edge d = cross d * edge (C.flip (C.glue d))
  /-- Round a vertex of the boundary the potential changes by the crossings of the edges. -/
  edge_corner : ∀ d, C.kind d ≠ .glued →
    edge (C.flip d) * (edge (C.boundaryMate d))⁻¹ = C.crossing corner d

/-- A cochain on the faces: potentials at the corners, such that crossing an unmarked edge back
inverts. -/
structure FaceCochain (H : Type*) [Group H] where
  /-- The potential at a corner. -/
  corner : Fin C.size → H
  /-- Crossing back inverts. -/
  crossing_mate : ∀ d, C.kind d ≠ .glued → C.mark d = false →
    C.crossing corner (C.boundaryMate d) * C.crossing corner d = 1

variable {C}

/-- A homomorphism carries crossings along. -/
theorem map_crossing {K : Type*} [Group K] (f : H →* K) (q : Fin C.size → H) (d : Fin C.size) :
    f (C.crossing q d) = C.crossing (fun x => f (q x)) d := by
  simp [crossing]

/-- A homomorphism carries values of walks along. -/
theorem map_walkValue {K : Type*} [Group K] (f : H →* K) (q : Fin C.size → H)
    (l : List (Fin C.size)) : f (C.walkValue q l) = C.walkValue (fun x => f (q x)) l := by
  rw [walkValue, map_list_prod, List.map_map, walkValue]
  congr 1
  exact List.map_congr_left fun d _ => map_crossing f q d

/-- The empty walk has value one. -/
@[simp]
theorem walkValue_nil (q : Fin C.size → H) : C.walkValue q [] = 1 := rfl

/-- The value of a walk from its first crossing. -/
@[simp]
theorem walkValue_cons (q : Fin C.size → H) (d : Fin C.size) (l : List (Fin C.size)) :
    C.walkValue q (d :: l) = C.crossing q d * C.walkValue q l := by
  simp [walkValue]

/-- Values multiply along walks. -/
theorem walkValue_append (q : Fin C.size → H) (l₁ l₂ : List (Fin C.size)) :
    C.walkValue q (l₁ ++ l₂) = C.walkValue q l₁ * C.walkValue q l₂ := by
  simp [walkValue]

namespace Cochain

variable (c : C.Cochain H)

/-- Crossing an edge back inverts its value. -/
theorem crossing_mate {d : Fin C.size} (hd : C.kind d ≠ .glued) :
    C.crossing c.corner (C.boundaryMate d) * C.crossing c.corner d = 1 := by
  obtain ⟨x, hx, hxe⟩ := exists_apply_eq_chainEnd C.flip_flip C.flip_ne C.glue_glue
    (glue_eq_self_iff.2 hd)
    (P := fun x => (c.edge x)⁻¹ * c.edge (C.flip x) = (c.edge d)⁻¹ * c.edge (C.flip d)) rfl
    fun x hx hne => by
      set z := C.flip x with hz
      have hg : C.kind z = .glued := (C.glue_ne_iff z).1 hne
      have h₁ := c.edge_step z hg
      have h₂ := c.edge_step (C.glue z) ((C.kind_glue z).trans hg)
      rw [C.glue_glue] at h₂
      have hzx : C.flip z = x := by rw [hz, C.flip_flip]
      rw [hzx] at h₂
      rw [← hx, h₁, h₂, eq_inv_of_mul_eq_one_left (c.cross_glue z hg)]
      group
  have hflip : C.flip x = C.boundaryMate d := hxe
  have hx' : x = C.flip (C.boundaryMate d) := by rw [← hflip, C.flip_flip]
  rw [← c.edge_corner d hd, ← c.edge_corner _ (kind_boundaryMate_ne hd), boundaryMate_boundaryMate,
    ← hx']
  rw [hflip] at hx
  rw [← mul_assoc, mul_assoc (c.edge x), ← hx]
  group

/-- A cochain is a face cochain. -/
def toFaceCochain : C.FaceCochain H where
  corner := c.corner
  crossing_mate _ hd _ := c.crossing_mate hd

end Cochain

/-- The generators of the universal group: crossings, edge potentials and corner potentials. -/
inductive PiGen (C : PatternedComplex)
  /-- Crossing a region. -/
  | cross (d : Fin C.size)
  /-- The potential along an edge. -/
  | edge (d : Fin C.size)
  /-- The potential at a corner. -/
  | corner (d : Fin C.size)

variable (C)

/-- The relations of the universal group of cochains. -/
noncomputable def piRels : Set (FreeGroup C.PiGen) :=
  {r | (∃ d, r = .of (.cross (C.next d)) * (.of (.cross d))⁻¹) ∨
    (∃ d, C.kind d = .glued ∧ r = .of (.cross (C.glue d)) * .of (.cross d)) ∨
    (∃ d, C.kind d = .glued ∧
      r = .of (.edge d) * (.of (.cross d) * .of (.edge (C.flip (C.glue d))))⁻¹) ∨
    ∃ d, C.kind d ≠ .glued ∧ r = .of (.edge (C.flip d)) * (.of (.edge (C.boundaryMate d)))⁻¹ *
      (C.crossing (fun x => FreeGroup.of (PiGen.corner x)) d)⁻¹}

/-- The universal group of cochains. -/
abbrev Pi : Type :=
  PresentedGroup C.piRels

/-- The relations of the universal group of face cochains. -/
noncomputable def faceRels : Set (FreeGroup (Fin C.size)) :=
  {r | ∃ d, C.kind d ≠ .glued ∧ C.mark d = false ∧
    r = C.crossing FreeGroup.of (C.boundaryMate d) * C.crossing FreeGroup.of d}

/-- The universal group of face cochains. -/
abbrev FacePi : Type :=
  PresentedGroup C.faceRels

/-- The universal cochain. -/
noncomputable def piCochain : C.Cochain C.Pi where
  cross d := PresentedGroup.of (.cross d)
  edge d := PresentedGroup.of (.edge d)
  corner d := PresentedGroup.of (.corner d)
  cross_next d := PresentedGroup.mk_eq_mk_of_mul_inv_mem (Or.inl ⟨d, rfl⟩)
  cross_glue d hd :=
    PresentedGroup.one_of_mem (rels := C.piRels) (Or.inr (Or.inl ⟨d, hd, rfl⟩))
  edge_step d hd :=
    PresentedGroup.mk_eq_mk_of_mul_inv_mem (Or.inr (Or.inr (Or.inl ⟨d, hd, rfl⟩)))
  edge_corner d hd :=
    (PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := C.piRels)
      (Or.inr (Or.inr (Or.inr ⟨d, hd, rfl⟩)))).trans
      (map_crossing (PresentedGroup.mk C.piRels) _ d)

/-- The universal face cochain. -/
noncomputable def faceCochain : C.FaceCochain C.FacePi where
  corner := PresentedGroup.of
  crossing_mate d hd hm := by
    have := PresentedGroup.one_of_mem (rels := C.faceRels) ⟨d, hd, hm, rfl⟩
    rwa [map_mul, map_crossing, map_crossing] at this

variable {C}

/-- The homomorphism from the universal group that a cochain gives. -/
noncomputable def Cochain.hom (c : C.Cochain H) : C.Pi →* H :=
  PresentedGroup.toGroup
    (f := fun x => match x with
      | .cross d => c.cross d
      | .edge d => c.edge d
      | .corner d => c.corner d) (by
    rintro r (⟨d, rfl⟩ | ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩)
    · simp [-next_apply, c.cross_next]
    · simp [c.cross_glue d hd]
    · simp [c.edge_step d hd]
    · rw [map_mul, map_mul, map_inv, map_inv, map_crossing]
      simp only [FreeGroup.lift_apply_of]
      rw [c.edge_corner d hd, mul_inv_cancel])

/-- The homomorphism of a cochain sends the universal corner potentials to its own. -/
@[simp]
theorem Cochain.hom_corner (c : C.Cochain H) (d : Fin C.size) :
    c.hom (C.piCochain.corner d) = c.corner d :=
  PresentedGroup.toGroup.of _

/-- The homomorphism of a cochain sends the universal value of a walk to its own. -/
theorem Cochain.hom_walkValue (c : C.Cochain H) (l : List (Fin C.size)) :
    c.hom (C.walkValue C.piCochain.corner l) = C.walkValue c.corner l := by
  simp [map_walkValue]

/-- The homomorphism from the universal face group that a face cochain gives. -/
noncomputable def FaceCochain.hom (c : C.FaceCochain H) : C.FacePi →* H :=
  PresentedGroup.toGroup (f := c.corner) (by
    rintro r ⟨d, hd, hm, rfl⟩
    rw [map_mul, map_crossing, map_crossing]
    simpa using c.crossing_mate d hd hm)

/-- The homomorphism of a face cochain sends the universal corner potentials to its own. -/
@[simp]
theorem FaceCochain.hom_corner (c : C.FaceCochain H) (d : Fin C.size) :
    c.hom (C.faceCochain.corner d) = c.corner d :=
  PresentedGroup.toGroup.of _

end NormalSurfaces.Knottedness.PatternedComplex
