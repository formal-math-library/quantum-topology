import Canon.Other.Proofs.Lemmas.Knot.Flyping.FirstReturn
import Canon.Other.Proofs.Lemmas.Knot.Flyping.FrameCode

/-!
# Ribbon complexes and the codes of their systems

A surface cut along finitely many arcs is a family of oriented polygons whose sides, two for each
arc, are glued in pairs, each pair untwisted or with a half twist. The twisted arcs form a system;
gluing along the others leaves polygons, which follow each other as the white faces of a frame.
Turning some polygons over changes the twists of the arcs that join them to the rest, and so the
system.
-/

open Function

namespace Canon.Flyping

/-- Oriented polygons with the sides `A × Bool`, each arc untwisted or half twisted. -/
structure Ribbon (A : Type) where
  /-- The side that follows round its polygon. -/
  next : Equiv.Perm (A × Bool)
  /-- Whether an arc is glued with a half twist. -/
  twist : A → Bool

/-- The function of sides that is constant round each polygon. -/
abbrev IsSide {A : Type} (σ : Equiv.Perm (A × Bool)) (g : A × Bool → Bool) : Prop :=
  ∀ h, g (σ h) = g h

theorem IsSide.xor {A : Type} {σ : Equiv.Perm (A × Bool)} {f g : A × Bool → Bool} (hf : IsSide σ f)
    (hg : IsSide σ g) : IsSide σ fun h => xor (f h) (g h) := fun h => by
  simp only [hf h, hg h]

namespace Ribbon

variable {A : Type} (R : Ribbon A)

/-- Crosses to the other side of an arc that is glued untwisted. -/
def glue (t : A → Bool) : Equiv.Perm (A × Bool) :=
  Involutive.toPerm (fun h => (h.1, if t h.1 then h.2 else !h.2)) fun h => by
    cases ht : t h.1 <;> simp [ht]

theorem glue_apply (t : A → Bool) (h : A × Bool) :
    glue t h = (h.1, if t h.1 then h.2 else !h.2) := rfl

theorem glue_glue (t : A → Bool) (h : A × Bool) : glue t (glue t h) = h :=
  Involutive.toPerm_involutive _ h

/-- The walk round the polygons glued along the untwisted arcs. -/
def walk (t : A → Bool) : Equiv.Perm (A × Bool) := (glue t).trans R.next

/-- The arcs of a system. -/
abbrev Mem (t : A → Bool) : Type := {a // t a = true}

/-- A side of a system as a side of the complex. -/
def incl (t : A → Bool) : Mem t × Bool → A × Bool := Prod.map Subtype.val id

theorem incl_injective (t : A → Bool) : Injective (incl t) :=
  Subtype.val_injective.prodMap injective_id

theorem mem_range_incl {t : A → Bool} {h : A × Bool} :
    h ∈ Set.range (incl t) ↔ t h.1 = true :=
  ⟨by rintro ⟨⟨⟨a, ha⟩, i⟩, rfl⟩; exact ha, fun ht => ⟨(⟨h.1, ht⟩, h.2), rfl⟩⟩

theorem glue_incl (t : A → Bool) (x : Mem t × Bool) : glue t (incl t x) = incl t x := by
  simp [glue_apply, incl, x.1.2, Prod.map]

/-- Turns over the polygons on which `g` is true. -/
def switch (g : A × Bool → Bool) (hg : IsSide R.next g) : Ribbon A where
  next := switchPerm R.next g hg
  twist a := xor (R.twist a) (xor (g (a, false)) (g (a, true)))

theorem isSide_switch_iff {g : A × Bool → Bool} (hg : IsSide R.next g) {f : A × Bool → Bool} :
    IsSide (R.switch g hg).next f ↔ IsSide R.next f := by
  refine ⟨fun hf h => ?_, fun hf h => ?_⟩
  · cases hh : g h
    · simpa [switch, switchPerm_apply, hh] using hf h
    · have h' := hf (R.next h)
      simpa [switch, switchPerm_apply, hg h, hh] using h'.symm
  · show f (switchPerm R.next g hg h) = f h
    rw [switchPerm_apply]
    split
    · conv_rhs => rw [← R.next.apply_symm_apply h, hf]
    · exact hf h

/-- Turning over twice turns over where exactly one turn is made. -/
theorem switch_switch {f g : A × Bool → Bool} (hf : IsSide R.next f)
    (hg : IsSide (R.switch f hf).next g) :
    (R.switch f hf).switch g hg =
      R.switch (fun h => Bool.xor (f h) (g h)) (hf.xor ((R.isSide_switch_iff hf).1 hg)) := by
  have hn : switchPerm (switchPerm R.next f hf) g hg = switchPerm R.next
      (fun h => Bool.xor (f h) (g h)) (hf.xor ((R.isSide_switch_iff hf).1 hg)) := by
    refine Equiv.ext fun h => ?_
    have hs : (switchPerm R.next f hf).symm h =
        if f h then R.next h else R.next.symm h := by rfl
    show (if g h then (switchPerm R.next f hf).symm h else switchPerm R.next f hf h) =
      if Bool.xor (f h) (g h) then R.next.symm h else R.next h
    rw [hs, switchPerm_apply]
    cases f h <;> cases g h <;> rfl
  simp only [switch, hn, Ribbon.mk.injEq, true_and]
  funext a
  cases R.twist a <;> cases f (a, false) <;> cases f (a, true) <;> cases g (a, false) <;>
    cases g (a, true) <;> rfl

section Finite

variable [Finite A] (t : A → Bool)

/-- The sides of the system in the order round the polygons glued along the other arcs. -/
noncomputable def order : Equiv.Perm (Mem t × Bool) :=
  (exists_isFirstReturn (R.walk t) (incl_injective t)).choose

theorem isFirstReturn_order : IsFirstReturn (R.walk t) (incl t) (R.order t) :=
  (exists_isFirstReturn (R.walk t) (incl_injective t)).choose_spec

/-- The frame of the system of twisted arcs: the sides are its white corners. -/
noncomputable def frame : Frame (Mem R.twist) := (Frame.mk (R.order R.twist)).mirror

@[simp] theorem frame_whiteNext : R.frame.whiteNext = R.order R.twist := Frame.mirror_whiteNext _

theorem frame_under_symm (k : Mem R.twist × Bool) :
    R.frame.under.symm k = Frame.flip (R.order R.twist k) := by
  rw [Equiv.symm_apply_eq]
  simp [frame, Frame.mirror]

/-- The code of the system of twisted arcs. -/
noncomputable def code : UnorientedDiagram :=
  letI := Fintype.ofFinite (Mem R.twist)
  R.frame.code

end Finite

end Ribbon

end Canon.Flyping
