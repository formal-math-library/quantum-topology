/-
Finite semisimple categories as finite semisimple abelian categories.
-/
import Canon.CategoryTheory.Monoidal.Fusion.GlobalDimension
import Canon.Lemmas.Links3.Category.SemisimpleRegular
import Canon.Lemmas.SemisimpleAbelian.Indecomposable

/-!
# Finite semisimple categories are finite abelian and semisimple

Over any field the finite semisimple linear categories of `CategoryTheory.IsFiniteSemisimpleCategory`
are the finite linear abelian categories in which every object is semisimple.
-/

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Preadditive C] {k : Type w} [Field k] [Linear k C]

/-- A linear category is finite semisimple exactly when it is a finite abelian category and each of
its objects is a finite direct sum of simple objects. -/
theorem isFiniteSemisimpleCategory_iff_isFiniteAbelian_and_isSemisimple :
    IsFiniteSemisimpleCategory C k ↔ TensorCat.IsFiniteAbelian k C ∧ TensorCat.IsSemisimple C := by
  refine ⟨fun h => ?_, fun ⟨h, hs⟩ => ?_⟩
  · have := h.finite_simpleClasses
    have hreg : ∀ {A B : C} (f : A ⟶ B), ∃ g : B ⟶ A, f ≫ g ≫ f = f :=
      fun f => Published3.exists_regular f
    refine ⟨SemisimpleAbelian.isFiniteAbelian_of_regular k hreg h.finiteDimensional_hom
      (fun x : {x : Quotient (isIsomorphicSetoid C) // Simple x.out} => x.1.out) fun A hA => ?_,
      SemisimpleAbelian.isSemisimple_of_regular k hreg fun A => h.finiteDimensional_hom A A⟩
    obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := IsPresemisimple.isSemisimpleObject A
    by_contra! h0
    refine hA ?_
    rw [← e.inv_hom_id, ← Category.id_comp e.hom, ← IsBilimit.total hb, Preadditive.sum_comp,
      Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    let i : (⟦S j⟧ : Quotient (isIsomorphicSetoid C)).out ≅ S j :=
      (Quotient.mk_out (s := isIsomorphicSetoid C) (S j)).some
    have := hS j
    have hj : b.ι j ≫ e.hom = 0 := by
      rw [← cancel_epi i.hom, comp_zero]
      exact h0 ⟨⟦S j⟧, Simple.of_iso i⟩ _
    rw [Category.assoc, hj, comp_zero, comp_zero]
  · obtain ⟨a, rfl⟩ := h.abelian
    obtain ⟨n, S, -, hS⟩ := h.finite_simples
    refine
      { isSemisimpleObject := fun A => ?_
        comp_ne_zero := fun {A B D} hA hB hD f g hf hg => ?_
        out := (Abelian.hasFiniteBiproducts (C := C)).out
        idempotents_split := (Idempotents.isIdempotentComplete_of_abelian C).idempotents_split
        finiteDimensional_hom := h.finite_hom
        finite_simpleClasses := ?_ }
    · obtain ⟨n, S, b, hS, hb, ⟨e⟩⟩ := hs.isSemisimpleObject A
      exact ⟨n, S, b, hS, hb, ⟨e.symm⟩⟩
    · have := isIso_of_hom_simple hf
      exact fun h0 => hg ((cancel_epi f).1 (h0.trans comp_zero.symm))
    · choose i hi using fun x : {x : Quotient (isIsomorphicSetoid C) // Simple x.out} =>
        hS x.1.out x.2
      refine Finite.of_injective i fun x y hxy => Subtype.ext ?_
      rw [← Quotient.out_eq x.1, ← Quotient.out_eq y.1]
      exact Quotient.sound ⟨(hi x).some ≪≫ eqToIso (congrArg S hxy) ≪≫ (hi y).some.symm⟩

end CategoryTheory
