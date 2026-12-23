/-
Decompositions into chosen representatives of the isomorphism classes of simple objects.
-/
import Canon.TensorCat.Simples
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Decompositions into chosen representatives of the simple classes

* `TensorCat.exists_bilimit_simpleClass_out`: an object of a semisimple category is a finite
  direct sum of chosen representatives of classes of simple objects.
* `TensorCat.exists_eq_smul_id_out`, `TensorCat.hom_eq_zero_of_ne`: Schur's lemma for these
  representatives, in a locally finite category over an algebraically closed field.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- An object of a semisimple category is a finite direct sum of chosen representatives of
classes of simple objects, with repetitions. -/
theorem exists_bilimit_simpleClass_out [IsSemisimple C] (X : C) :
    ∃ (n : ℕ) (f : Fin n → SimpleClass C) (b : Bicone fun x => (f x).out),
      Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ X) := by
  classical
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := IsSemisimple.isSemisimpleObject X
  have := hS
  let r : ∀ x, (SimpleClass.mk (S x)).out ≅ S x := fun x =>
    (Quotient.exact (Quotient.out_eq (SimpleClass.mk (S x)))).some
  let b' : Bicone fun x => (SimpleClass.mk (S x)).out :=
    { pt := b.pt
      π := fun x => b.π x ≫ (r x).inv
      ι := fun x => (r x).hom ≫ b.ι x
      ι_π := fun x y => by
        rcases eq_or_ne x y with rfl | h
        · simp
        · simp [dif_neg h, bicone_ι_π_ne_assoc b h] }
  refine ⟨n, _, b', ⟨isBilimitOfTotal b' ?_⟩, ⟨e.symm⟩⟩
  simpa [b'] using IsBilimit.total hb

variable (k : Type w) [Field k] [Linear k C] [IsAlgClosed k] [IsLocallyFinite k C]

/-- The endomorphisms of a chosen representative of a class of simple objects are the scalars. -/
theorem exists_eq_smul_id_out (i : SimpleClass C) (f : i.out ⟶ i.out) :
    ∃ r : k, f = r • 𝟙 i.out := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian k (C := C)
  subst ha
  have := IsLocallyFinite.finite_hom (k := k) i.out i.out
  obtain ⟨r, hr⟩ := endomorphism_simple_eq_smul_id k f
  exact ⟨r, hr.symm⟩

include k in
omit [IsAlgClosed k] in
/-- Chosen representatives of two different classes of simple objects have no non-zero morphism
between them. -/
theorem hom_eq_zero_of_ne {i j : SimpleClass C} (h : i ≠ j) (f : i.out ⟶ j.out) : f = 0 := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian k (C := C)
  subst ha
  by_contra hf
  obtain ⟨e⟩ : Nonempty (i.out ≅ j.out) := ⟨@asIso _ _ _ _ f (isIso_of_hom_simple hf)⟩
  refine h ?_
  rw [← Quotient.out_eq i, ← Quotient.out_eq j]
  exact Quotient.sound ⟨e⟩

end TensorCat
