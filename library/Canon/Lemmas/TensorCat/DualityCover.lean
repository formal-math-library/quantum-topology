/-
Projective covers of simple objects and their duals.
-/
import Canon.Lemmas.TensorCat.CoverFPdim
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.TensorCat.Simples

/-!
# Projective covers of simple objects and their duals

A projective cover of an object `X` is an epimorphism `p : P ⟶ X` from a projective object
that is essential: a morphism `z` to `P` is an epimorphism as soon as `z ≫ p` is one.
Everything is in terms of Mathlib and of `TensorCat.SimpleClass`; no notion is defined here.

* `TensorCat.nonempty_iso_of_essential_epi_of_epi`: in an abelian category the target of an
  essential epimorphism onto a simple object is the only simple quotient of its source.
* `TensorCat.dite_choose_eq_of_covers`: for a relation between objects that determines its
  second argument up to isomorphism, the class of simple objects whose projective cover is
  related to the projective cover of a given class, picked by choice, is every such class.
* `TensorCat.dite_choose_congr`: a choice among the elements with a property does not change
  when the property is replaced by an equivalent one.
* `TensorCat.nonempty_iso_of_exactPairing`, `TensorCat.nonempty_iso_of_iso`: duals of
  isomorphic objects are isomorphic, and so are objects isomorphic to them.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

section Top

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- In an abelian category, if `p : P ⟶ S` is an essential epimorphism onto a simple object
then `S` is the only simple quotient of `P`: the kernel of an epimorphism `p'` from `P` onto a
simple object is not mapped onto `S` by `p`, or it would be all of `P`; so `p` vanishes on it
and factors through `p'`, by a morphism of simple objects that is not zero. -/
theorem nonempty_iso_of_essential_epi_of_epi {P S S' : C} [Simple S] [Simple S'] (p : P ⟶ S)
    [Epi p] (hp : ∀ (Z : C) (z : Z ⟶ P), Epi (z ≫ p) → Epi z) (p' : P ⟶ S') [Epi p'] :
    Nonempty (S' ≅ S) := by
  have hp0 : p ≠ 0 := fun h => Simple.not_isZero S (IsZero.of_epi_eq_zero p h)
  have hp0' : p' ≠ 0 := fun h => Simple.not_isZero S' (IsZero.of_epi_eq_zero p' h)
  have hker : kernel.ι p' ≫ p = 0 := by
    by_contra hne
    have hepi : Epi (kernel.ι p') := hp _ _ (epi_of_nonzero_to_simple hne)
    have : IsIso (kernel.ι p') := isIso_of_mono_of_epi _
    apply hp0'
    rw [← cancel_epi (kernel.ι p'), kernel.condition, comp_zero]
  have hg : Abelian.epiDesc p' p hker ≠ 0 := fun h => by
    apply hp0
    rw [← Abelian.comp_epiDesc p' p hker, h, comp_zero]
  have := isIso_of_hom_simple hg
  exact ⟨asIso (Abelian.epiDesc p' p hker)⟩

end Top

section Choice

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]

open Classical in
/-- Let `R` be a relation between objects that determines its second argument up to
isomorphism, when the first is given up to isomorphism. In a linear abelian category with
finite-dimensional morphism spaces, the class `b` of simple objects such that some projective
cover of the class `a` is related by `R` to some projective cover of `b`, picked by choice
with the value `a` if there is none, is every class with this property. -/
theorem dite_choose_eq_of_covers (hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y))
    (R : C → C → Prop)
    (hR : ∀ P P' Q Q' : C, Nonempty (P ≅ P') → R P Q → R P' Q' → Nonempty (Q ≅ Q'))
    {a b : SimpleClass C} {P Q : C} (p : P ⟶ a.out) (q : Q ⟶ b.out) (hPQ : R P Q)
    (hp : Projective P ∧ Epi p ∧ ∀ (Z : C) (z : Z ⟶ P), Epi (z ≫ p) → Epi z)
    (hq : Projective Q ∧ Epi q ∧ ∀ (Z : C) (z : Z ⟶ Q), Epi (z ≫ q) → Epi z) :
    (if h : ∃ b : SimpleClass C, ∃ (P Q : C) (p : P ⟶ a.out) (q : Q ⟶ b.out), R P Q ∧
        (Projective P ∧ Epi p ∧ ∀ (Z : C) (z : Z ⟶ P), Epi (z ≫ p) → Epi z) ∧
        (Projective Q ∧ Epi q ∧ ∀ (Z : C) (z : Z ⟶ Q), Epi (z ≫ q) → Epi z)
      then h.choose else a) = b := by
  have hex : ∃ b : SimpleClass C, ∃ (P Q : C) (p : P ⟶ a.out) (q : Q ⟶ b.out), R P Q ∧
      (Projective P ∧ Epi p ∧ ∀ (Z : C) (z : Z ⟶ P), Epi (z ≫ p) → Epi z) ∧
      (Projective Q ∧ Epi q ∧ ∀ (Z : C) (z : Z ⟶ Q), Epi (z ≫ q) → Epi z) :=
    ⟨b, P, Q, p, q, hPQ, hp, hq⟩
  rw [dif_pos hex]
  obtain ⟨P', Q', p', q', hPQ', ⟨hP', hp', hess'⟩, ⟨hQ', hq', hessq'⟩⟩ := hex.choose_spec
  obtain ⟨hP, hpe, hess⟩ := hp
  obtain ⟨hQ, hqe, hessq⟩ := hq
  obtain ⟨i⟩ := nonempty_iso_of_projectiveCover_of_iso k hfin (Iso.refl a.out) p p' hess hess'
  obtain ⟨j⟩ := hR P P' Q Q' ⟨i⟩ hPQ hPQ'
  have : Epi (j.hom ≫ q') := epi_comp _ _
  obtain ⟨e⟩ := nonempty_iso_of_essential_epi_of_epi q hessq (j.hom ≫ q')
  exact SimpleClass.eq_of_nonempty_out_iso ⟨e⟩

end Choice

section Constant

open Classical in
/-- A choice among the elements with a property, with a default value when there is none,
is the same for two properties that hold for the same elements, whatever the two default
values, as soon as some element has the property. -/
theorem dite_choose_congr {α : Type*} (p p' : α → Prop) (hpp : ∀ b, p b ↔ p' b) (a a' : α)
    (hb : ∃ b, p b) :
    (if h : ∃ b, p b then h.choose else a) = if h : ∃ b, p' b then h.choose else a' := by
  have h1 : p = p' := funext fun b => propext (hpp b)
  subst h1
  rw [dif_pos hb, dif_pos hb]

end Constant

section Dual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Objects isomorphic to isomorphic objects are isomorphic. -/
theorem nonempty_iso_of_iso {C : Type u} [Category.{v} C] (P P' Q Q' : C)
    (i : Nonempty (P ≅ P')) (h : Nonempty (P ≅ Q)) (h' : Nonempty (P' ≅ Q')) :
    Nonempty (Q ≅ Q') := by
  obtain ⟨i⟩ := i
  obtain ⟨e⟩ := h
  obtain ⟨e'⟩ := h'
  exact ⟨e.symm ≪≫ i ≪≫ e'⟩

/-- Duals of isomorphic objects are isomorphic. -/
theorem nonempty_iso_of_exactPairing (P P' Q Q' : C) (i : Nonempty (P ≅ P'))
    (h : Nonempty (ExactPairing P Q)) (h' : Nonempty (ExactPairing P' Q')) :
    Nonempty (Q ≅ Q') := by
  obtain ⟨i⟩ := i
  obtain ⟨e⟩ := h
  obtain ⟨e'⟩ := h'
  exact ⟨rightDualIso e (exactPairingCongrLeft (X' := P') (Y := Q') i)⟩

end Dual

end TensorCat
