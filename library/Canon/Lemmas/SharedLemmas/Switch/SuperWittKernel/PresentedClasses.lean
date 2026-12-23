import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.GroupTheory.PresentedGroup

/-!
# Groups presented by objects and their products

Let the elements of a type be objects with an equivalence `r` and a relation `p C D P`, read as
"`P` is a product of `C` and `D`". If the products make the classes for `r` a group, then this group
is the one presented by the objects with the relations `C = D` for equivalent `C` and `D` and
`P = C * D` for the products `P` of `C` and `D`: two objects are equal in the presented group
exactly when they are equivalent.
-/

namespace SharedLemmas

variable {X : Type*} {r : X → X → Prop} {p : X → X → X → Prop} {V : X}

/-- **Equality of generators.** Let products exist and be compatible with an equivalence `r`,
associative up to `r`, with a left unit and with left inverses. In the group presented by the
objects, in which equivalent objects are equal and products are multiplied, two objects are equal
exactly when they are equivalent. -/
theorem presentedGroup_of_eq_of_iff (hr : Equivalence r) (hp : ∀ C D, ∃ P, p C D P)
    (hcongr : ∀ {C C' D D' P P'}, r C C' → r D D' → p C D P → p C' D' P' → r P P')
    (hassoc : ∀ {C D E P Q R S}, p C D P → p P E Q → p D E R → p C R S → r Q S)
    (hone : ∀ {C P}, p V C P → r P C) (hinv : ∀ C, ∃ D P, p D C P ∧ r P V) {C D : X} :
    (PresentedGroup.of C : PresentedGroup
      ({x | ∃ C D, r C D ∧ x = FreeGroup.of C * (FreeGroup.of D)⁻¹} ∪
        {x | ∃ C D P, p C D P ∧ x = FreeGroup.of P * (FreeGroup.of C * FreeGroup.of D)⁻¹})) =
      PresentedGroup.of D ↔ r C D := by
  refine ⟨fun h => ?_, fun h => mul_inv_eq_one.1 (PresentedGroup.one_of_mem (.inl ⟨C, D, h, rfl⟩))⟩
  choose m hm using hp
  choose i P hi hP using hinv
  let s : Setoid X := ⟨r, hr⟩
  let _ : Mul (Quotient s) := ⟨Quotient.map₂ m fun _ _ h _ _ h' => hcongr h h' (hm _ _) (hm _ _)⟩
  let _ : One (Quotient s) := ⟨⟦V⟧⟩
  let _ : Inv (Quotient s) := ⟨fun x => ⟦i x.out⟧⟩
  have hmul {C D P : X} (h : p C D P) : (⟦P⟧ : Quotient s) = ⟦C⟧ * ⟦D⟧ :=
    Quotient.sound (hcongr (hr.refl C) (hr.refl D) h (hm C D))
  let _ : Group (Quotient s) := Group.ofLeftAxioms
    (fun x y z => by
      induction x, y using Quotient.inductionOn₂ with | _ C D
      induction z using Quotient.inductionOn with | _ E
      exact Quotient.sound (hassoc (hm C D) (hm _ E) (hm D E) (hm C _)))
    (fun x => by
      induction x using Quotient.inductionOn with | _ C
      exact Quotient.sound (hone (hm V C)))
    (fun x => by
      conv_lhs => arg 2; rw [← x.out_eq]
      exact (hmul (hi x.out)).symm.trans (Quotient.sound (hP x.out)))
  let φ := PresentedGroup.toGroup (f := fun C => (⟦C⟧ : Quotient s))
    (rels := {x | ∃ C D, r C D ∧ x = FreeGroup.of C * (FreeGroup.of D)⁻¹} ∪
        {x | ∃ C D P, p C D P ∧ x = FreeGroup.of P * (FreeGroup.of C * FreeGroup.of D)⁻¹}) (by
      rintro _ (⟨C, D, h, rfl⟩ | ⟨C, D, P, h, rfl⟩)
      · simpa [mul_inv_eq_one] using Quotient.sound (s := s) h
      · simp [hmul h])
  have h' := congrArg φ h
  simp only [φ, PresentedGroup.toGroup.of] at h'
  exact Quotient.exact h'

end SharedLemmas
