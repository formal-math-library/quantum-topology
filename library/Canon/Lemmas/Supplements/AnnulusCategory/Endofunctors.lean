/-
Module categories over the annulus, through the functor to the endofunctors.
-/
import Canon.Lemmas.Supplements.AnnulusCategory.Basic
import Canon.FurtherTheorems.AnnulusTensor
import Mathlib.CategoryTheory.Monoidal.Action.End

/-!
# Loops as automorphisms of the functor to the endofunctors

A left module category `M` over a braided category `A` is a tensor functor `A → End(M)`, which takes
the disc `a` to `m ↦ a ⊙ₗ m`.  The loops which make `M` a module category over the annulus are the
automorphisms of this tensor functor that obey the two laws of the category of the annulus.

* `Supplements.isAnnulusModule_iff_exists_isAnnulusAutomorphism`
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction

namespace Supplements

attribute [local instance] endofunctorMonoidalCategory

/-- **Module categories over the annulus and endofunctors.**  The isomorphisms `ν` make the left
module category `M` over `A` a module category over the annulus exactly if they are the components
of an automorphism of the tensor functor `A → End(M)`, `a ↦ (m ↦ a ⊙ₗ m)`, which obeys the laws
(3.4) and (3.5). -/
theorem isAnnulusModule_iff_exists_isAnnulusAutomorphism {A : Type*} [Category* A]
    [MonoidalCategory A] [BraidedCategory A] {M : Type*} [Category* M] [MonoidalLeftAction A M]
    {ν : ∀ (a : A) (m : M), a ⊙ₗ m ≅ a ⊙ₗ m} :
    IsAnnulusModule ν ↔ ∃ η : curriedActionMop A M ≅ curriedActionMop A M,
      AnnulusTensor.IsAnnulusAutomorphism (curriedActionMop A M) η ∧
        ∀ a m, (η.hom.app a).unmop.app m = (ν a m).hom := by
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    have hm {m n : M} (a : A) (g : m ⟶ n) : a ⊴ₗ g ≫ (ν a n).hom = (ν a m).hom ≫ a ⊴ₗ g := by
      simpa using h₁ (𝟙 a) g
    have ha {a b : A} (f : a ⟶ b) (m : M) : f ⊵ₗ m ≫ (ν b m).hom = (ν a m).hom ≫ f ⊵ₗ m := by
      simpa using h₁ f (𝟙 m)
    let η : curriedActionMop A M ≅ curriedActionMop A M :=
      NatIso.ofComponents (fun a => Iso.mop (NatIso.ofComponents (ν a) fun g => hm a g))
        fun f => MonoidalOpposite.hom_ext (NatTrans.ext (funext fun m => ha f m))
    refine ⟨η, ⟨fun a b => MonoidalOpposite.hom_ext (NatTrans.ext (funext fun m => h₂ a b m)),
      fun a b => MonoidalOpposite.hom_ext (NatTrans.ext (funext fun m => ?_))⟩, fun _ _ => rfl⟩
    refine (h₃ a b m).trans ?_
    change _ = (β_ a b).hom ⊵ₗ m ≫ (β_ b a).hom ⊵ₗ m ≫ (αₗ a b m).hom ≫
      ((ν a (b ⊙ₗ m)).hom ≫ a ⊴ₗ (ν b m).hom) ≫ (αₗ a b m).inv
    rw [reassoc_of% hm a (ν b m).hom, Category.assoc]
  · rintro ⟨η, ⟨h₂, h₃⟩, h⟩
    have hm {m n : M} (a : A) (g : m ⟶ n) : a ⊴ₗ g ≫ (ν a n).hom = (ν a m).hom ≫ a ⊴ₗ g := by
      have e := (η.hom.app a).unmop.naturality g
      rw [h, h] at e
      exact e
    have ha {a b : A} (f : a ⟶ b) (m : M) : f ⊵ₗ m ≫ (ν b m).hom = (ν a m).hom ≫ f ⊵ₗ m := by
      rw [← h, ← h]
      exact congrArg (fun t => t.unmop.app m) (η.hom.naturality f)
    refine ⟨fun {a b m n} f g => ?_, fun a b m => ?_, fun a b m => ?_⟩
    · rw [MonoidalLeftAction.actionHom_def, Category.assoc, hm, reassoc_of% ha]
    · rw [← h, ← h]
      exact congrArg (fun t => t.unmop.app m) (h₂ a b)
    · rw [reassoc_of% hm a (ν b m).hom, ← Category.assoc (ν a (b ⊙ₗ m)).hom, ← h, ← h, ← h]
      exact congrArg (fun t => t.unmop.app m) (h₃ a b)

end Supplements
