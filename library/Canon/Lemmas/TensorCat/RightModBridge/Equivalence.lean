/-
Right modules over a separable commutative algebra and retracts of free modules for the reverse
braiding: the monoidal equivalence.
-/
import Canon.Lemmas.CategoryTheory.KaroubiMonoidalExtension
import Canon.Lemmas.DrinfeldCenter.Transport
import Canon.Lemmas.TensorCat.Equivalence.Tensor
import Canon.Lemmas.TensorCat.FreeMod.Fusion
import Canon.Lemmas.TensorCat.Functor
import Canon.Lemmas.TensorCat.RightModBridge.Functor
import Canon.Lemmas.TensorCat.RightModBridge.Retract

/-!
# Right modules are the retracts of free modules of the reverse braiding

Let `A` be a separable commutative algebra of a braided linear monoidal category `C` in which
idempotents split and whose tensor product preserves coequalizers.

* `TensorCat.RightMod.isTensorEquivalent_projMod`: the category `RightMod A` of right modules,
  with the tensor product over `A`, is tensor equivalent to `ProjMod (RevBraided.of A)`, the
  idempotent completion of the free modules for the reverse braiding.
* `TensorCat.RightMod.isFusion_of_isCondensable`: for a condensable algebra of a braided fusion
  category, `RightMod A` is a fusion category.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits MonObj Idempotents

attribute [local instance] CategoryTheory.Idempotents.Karoubi.monoidalCategory
  CategoryTheory.Idempotents.Karoubi.linear

namespace TensorCat

namespace RightMod

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  (A : C) [MonObj A] [IsCommMonObj A]

/-- Right modules over a separable commutative algebra are, as a linear monoidal category, the
retracts of free modules for the reverse braiding. -/
theorem isTensorEquivalent_projMod [IsIdempotentComplete C] (hA : IsSeparableAlgebra A) :
    IsTensorEquivalent k (ProjMod (RevBraided.of A)) (RightMod A) := by
  have : IsIdempotentComplete (RightMod A) := isIdempotentComplete
  -- the extension of the free module functor to the idempotent completions
  let G := (functorExtension₂ (FreeMod (RevBraided.of A)) (RightMod A)).obj (freeFunctor A)
  let hGm : G.Monoidal := Karoubi.functorExtensionMonoidal (freeFunctor A)
  have : G.Additive :=
    { map_add := fun {P Q f g} => Karoubi.hom_ext _ _ ((freeFunctor A).map_add) }
  have : G.Linear k :=
    { map_smul := fun f r => Karoubi.hom_ext _ _ (Functor.map_smul (freeFunctor A) r f.f) }
  have : G.IsEquivalence :=
    { faithful := functorExtension₂_obj_faithful (freeFunctor A)
      full := functorExtension₂_obj_full (freeFunctor A)
      essSurj := functorExtension₂_obj_essSurj (freeFunctor A) fun M => by
        obtain ⟨i, p, h⟩ := exists_retract_free hA M
        exact ⟨FreeMod.of (RevBraided.of M.X), i, p, h⟩ }
  have h₁ : IsTensorEquivalent k (ProjMod (RevBraided.of A)) (Karoubi (RightMod A)) :=
    ⟨G, hGm, IsTensorFunctor.of_isEquivalence G, inferInstance⟩
  -- an idempotent complete category is its own completion
  have : (toKaroubi (RightMod A)).Linear k :=
    { map_smul := fun f r => Karoubi.hom_ext _ _ rfl }
  have : (toKaroubi (RightMod A)).IsEquivalence :=
    inferInstanceAs (toKaroubiEquivalence (RightMod A)).functor.IsEquivalence
  have h₂ : IsTensorEquivalent k (RightMod A) (Karoubi (RightMod A)) :=
    ⟨toKaroubi (RightMod A), inferInstance,
      IsTensorFunctor.of_isEquivalence (toKaroubi (RightMod A)), inferInstance⟩
  exact h₁.trans h₂.symm

/-- The category of right modules over a condensable algebra of a braided fusion category, with
the tensor product over the algebra, is a fusion category. -/
theorem isFusion_of_isCondensable [IsFusion k C] (hA : IsCondensable k A) :
    IsFusion k (RightMod A) := by
  have : IsIdempotentComplete C :=
    SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite (k := k)
  have hA' : IsCondensable k (RevBraided.of A) := ⟨inferInstance, hA.2.1, hA.2.2⟩
  have : IsFusion k (ProjMod (RevBraided.of A)) := ProjMod.isFusion k hA'
  obtain ⟨e, he, ha, hl⟩ :=
    (isTensorEquivalent_iff k _ _).1 (isTensorEquivalent_projMod k A hA.2.1)
  exact IsFusion.of_equivalence k e

end RightMod

end TensorCat
