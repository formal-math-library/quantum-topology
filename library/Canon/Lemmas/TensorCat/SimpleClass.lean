import Canon.TensorCat.Simples
import Canon.Lemmas.TensorCat.FusionMultiplicity
import Canon.Lemmas.TensorCat.SemisimpleDirectSum

/-!
# Isomorphism classes of simple objects: representatives and sums

Basic facts on `TensorCat.SimpleClass C`, the isomorphism classes of simple objects, and its
chosen representatives `a.out`: two classes are equal when their representatives are isomorphic,
every simple object is isomorphic to a representative, and a finite abelian linear category has
finitely many classes.

The main result `TensorCat.cyclic_id_eq_sum_simpleClass` expresses the value at an identity of
an additive cyclic family of maps on endomorphisms (a trace) as the sum over the simple classes
of multiplicity times the value at the representative.
-/

open CategoryTheory CategoryTheory.Limits Module MonoidalCategory

universe w v u

namespace TensorCat

namespace SimpleClass

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- The chosen representative of the class of a simple object `X` is isomorphic to `X`. -/
theorem nonempty_out_mk_iso (X : C) [Simple X] : Nonempty ((mk X).out ≅ X) :=
  Quotient.exact (Quotient.out_eq (mk X))

/-- The class of the chosen representative of a class is that class. -/
@[simp]
theorem mk_out (a : SimpleClass C) : mk a.out = a :=
  Quotient.out_eq a

/-- Two simple objects have the same class if and only if they are isomorphic. -/
theorem mk_eq_mk_iff (X Y : C) [Simple X] [Simple Y] : mk X = mk Y ↔ Nonempty (X ≅ Y) :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- Classes whose chosen representatives are isomorphic are equal. -/
theorem eq_of_nonempty_out_iso {a b : SimpleClass C} (h : Nonempty (a.out ≅ b.out)) : a = b := by
  rw [← mk_out a, ← mk_out b]
  exact (mk_eq_mk_iff _ _).mpr h

/-- Every simple object is isomorphic to the chosen representative of some class. -/
theorem exists_nonempty_iso_out (X : C) (_hX : Simple X) :
    ∃ a : SimpleClass C, Nonempty (X ≅ a.out) :=
  ⟨mk X, ⟨(nonempty_out_mk_iso X).some.symm⟩⟩

end SimpleClass

section Finite

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]

/-- A finite linear abelian category has finitely many isomorphism classes of simple
objects. -/
theorem SimpleClass.finite_of_isFiniteAbelian [IsFiniteAbelian k C] : Finite (SimpleClass C) := by
  obtain ⟨n, S, hS, h⟩ := IsFiniteAbelian.finite_simples (k := k) (C := C)
  have : Function.Surjective (fun i : Fin n => @SimpleClass.mk C _ _ (S i) (hS i)) := by
    intro a
    obtain ⟨i, ⟨e⟩⟩ := h a.out inferInstance
    refine ⟨i, ?_⟩
    have := hS i
    rw [← SimpleClass.mk_out a]
    exact (SimpleClass.mk_eq_mk_iff _ _).mpr ⟨e.symm⟩
  exact Finite.of_surjective _ this

end Finite

section Sum

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [IsLocallyFinite k C] [IsSemisimple C] [Fintype (SimpleClass C)]

/-- **Additivity of a cyclic trace over the simple classes.** In a locally finite semisimple
linear category over an algebraically closed field with finitely many classes of simple
objects, an additive family of maps `τ A : End A → M` with `τ (f ≫ g) = τ (g ≫ f)` satisfies
`τ A (𝟙 A) = ∑ w, dim Hom(w, A) • τ w (𝟙 w)`, the sum over the chosen representatives of the
classes of simple objects. -/
theorem cyclic_id_eq_sum_simpleClass {M : Type*} [AddCommMonoid M] (τ : ∀ A : C, (A ⟶ A) → M)
    (hzero : ∀ A : C, τ A 0 = 0)
    (hadd : ∀ (A : C) (f g : A ⟶ A), τ A (f + g) = τ A f + τ A g)
    (hcyc : ∀ (A B : C) (f : A ⟶ B) (g : B ⟶ A), τ A (f ≫ g) = τ B (g ≫ f)) (A : C) :
    τ A (𝟙 A) = ∑ w : SimpleClass C, finrank k (w.out ⟶ A) • τ w.out (𝟙 w.out) := by
  obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  obtain ⟨n, S, _, _, ⟨e⟩⟩ := IsSemisimpleObject.exists_iso_biproduct (exists_bicone_simple k A)
  exact Semisimple.cyclic_id_eq_sum_finrank τ hzero hadd hcyc (fun w : SimpleClass C => w.out)
    SimpleClass.exists_nonempty_iso_out (fun _ _ h => SimpleClass.eq_of_nonempty_out_iso h) e

end Sum

end TensorCat
