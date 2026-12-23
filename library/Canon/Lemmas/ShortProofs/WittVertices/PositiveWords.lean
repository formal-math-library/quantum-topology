import Canon.Lemmas.HigherFusion.FusionTwo.SuperWords
import Canon.Lemmas.TensorCat.Suspension.ModHoms
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# Positive words

The signed words without negative letters form a full monoidal subcategory of the signed words,
closed under concatenation on the nose and equivalent to the category of letters, an object
going to its word of one letter.  A strict monoidal functor out of it is determined by its values
on words of one letter, which is not so for the signed words.

## Main definitions

* `ShortProofs.HigherFusion.WittVertices.PositiveWord C`: the positive words.
* `ShortProofs.HigherFusion.WittVertices.single C`: the word of one positive letter.
* `ShortProofs.HigherFusion.WittVertices.positiveEquiv C`: the equivalence with `C`.

## Main results

* `ShortProofs.HigherFusion.WittVertices.isMultifusion_positiveWord`: those of a multifusion
  category form a multifusion category.
-/

universe w u

open CategoryTheory Limits MonoidalCategory DouglasReutter TensorCat

namespace ShortProofs.HigherFusion.WittVertices

variable (C : Type u) [Category.{u} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The words without negative letters. -/
def positive : ObjectProperty (SignedWord C) := fun w => ∀ a ∈ w.letters, a.2 = true

instance : (positive C).IsMonoidal where
  prop_unit := fun _ h => absurd h List.not_mem_nil
  prop_tensor _ _ h₁ h₂ := fun a h => (List.mem_append.1 h).elim (h₁ a) (h₂ a)

/-- The category of positive words. -/
abbrev PositiveWord : Type u := (positive C).FullSubcategory

/-- Forgetting the word of a positive word. -/
abbrev forgetPositive : PositiveWord C ⥤ C := (positive C).ι ⋙ SignedWord.forget C

/-- The word of one positive letter. -/
def single : C ⥤ PositiveWord C where
  obj a := ⟨⟨[(a, true)]⟩, fun _ h => (List.mem_singleton.1 h) ▸ rfl⟩
  map {a b} h := ObjectProperty.homMk ⟨(ρ_ a).hom ≫ h ≫ (ρ_ b).inv⟩
  map_id a := ObjectProperty.hom_ext _ (SignedWord.hom_ext (by
    change (ρ_ a).hom ≫ 𝟙 a ≫ (ρ_ a).inv = 𝟙 (a ⊗ 𝟙_ C)
    simp))
  map_comp {a b c} g h := ObjectProperty.hom_ext _ (SignedWord.hom_ext (by
    change (ρ_ a).hom ≫ (g ≫ h) ≫ (ρ_ c).inv =
      ((ρ_ a).hom ≫ g ≫ (ρ_ b).inv) ≫ (ρ_ b).hom ≫ h ≫ (ρ_ c).inv
    simp))

/-- Positive words are equivalent to the category of their letters, through the words of one
letter. -/
def positiveEquiv : PositiveWord C ≌ C where
  functor := forgetPositive C
  inverse := single C
  unitIso := NatIso.ofComponents
    (fun w => (positive C).isoMk (SignedWord.fullyFaithfulForget.preimageIso
      ((ρ_ ((forgetPositive C).obj w)).symm)))
    (fun {v w} h => ObjectProperty.hom_ext _ (SignedWord.hom_ext (by
      change h.hom.hom ≫ (ρ_ w.obj.obj).inv =
        (ρ_ v.obj.obj).inv ≫ (ρ_ v.obj.obj).hom ≫ h.hom.hom ≫ (ρ_ w.obj.obj).inv
      simp)))
  counitIso := NatIso.ofComponents (fun a => ρ_ a) (fun {a b} h => by
    change ((ρ_ a).hom ≫ h ≫ (ρ_ b).inv) ≫ (ρ_ b).hom = (ρ_ a).hom ≫ h
    simp)
  functor_unitIso_comp w := by
    change (ρ_ w.obj.obj).inv ≫ (ρ_ w.obj.obj).hom = 𝟙 _
    simp

instance : (positive C).ι.EssSurj :=
  ⟨fun w => ⟨(single C).obj w.obj, ⟨SignedWord.fullyFaithfulForget.preimageIso (ρ_ w.obj)⟩⟩⟩

instance : (positive C).ι.IsEquivalence where

section Linear

variable (k : Type w) [Field k] [Preadditive C] [Linear k C]

instance : (positiveEquiv C).functor.Additive := inferInstanceAs (forgetPositive C).Additive

instance : (positiveEquiv C).functor.Linear k :=
  inferInstanceAs ((forgetPositive C).Linear k)

instance : (single C).Additive :=
  inferInstanceAs (positiveEquiv C).inverse.Additive

instance : (single C).Linear k :=
  inferInstanceAs ((positiveEquiv C).inverse.Linear k)

/-- The positive words of a multifusion category form a multifusion category. -/
theorem isMultifusion_positiveWord [IsMultifusion k C] : IsMultifusion k (PositiveWord C) :=
  haveI : (positiveEquiv C).functor.Monoidal := inferInstanceAs (forgetPositive C).Monoidal
  letI := (positiveEquiv C).inverseMonoidal
  haveI : (positiveEquiv C).symm.functor.Monoidal := (positiveEquiv C).inverseMonoidal
  haveI : (positiveEquiv C).symm.functor.Additive := inferInstanceAs (single C).Additive
  haveI : (positiveEquiv C).symm.functor.Linear k := inferInstanceAs ((single C).Linear k)
  IsMultifusion.of_equivalence k (positiveEquiv C).symm

/-- The positive words of a fusion category form a fusion category. -/
theorem isFusion_positiveWord [IsFusion k C] : IsFusion k (PositiveWord C) :=
  haveI : (positiveEquiv C).functor.Monoidal := inferInstanceAs (forgetPositive C).Monoidal
  letI := (positiveEquiv C).inverseMonoidal
  haveI : (positiveEquiv C).symm.functor.Monoidal := (positiveEquiv C).inverseMonoidal
  haveI : (positiveEquiv C).symm.functor.Additive := inferInstanceAs (single C).Additive
  haveI : (positiveEquiv C).symm.functor.Linear k := inferInstanceAs ((single C).Linear k)
  IsFusion.of_equivalence k (positiveEquiv C).symm

/-- The positive words of a multifusion category are finite semisimple. -/
theorem isFiniteSemisimple_positiveWord [IsMultifusion k C] :
    Linear.IsFiniteSemisimple k (PositiveWord C) :=
  haveI := isMultifusion_positiveWord C k
  linearIsFiniteSemisimple_of_isFiniteAbelian k (PositiveWord C)

end Linear

noncomputable instance : (positiveEquiv C).functor.Monoidal :=
  inferInstanceAs (forgetPositive C).Monoidal

noncomputable instance singleMonoidal : (single C).Monoidal := (positiveEquiv C).inverseMonoidal

/-- The word of one letter stands for its letter. -/
def singleForgetIso : single C ⋙ forgetPositive C ≅ 𝟭 C := (positiveEquiv C).counitIso

instance singleForgetIso_isMonoidal : NatTrans.IsMonoidal (singleForgetIso C).hom :=
  letI := (positiveEquiv C).inverseMonoidal
  haveI := TensorCat.isMonoidal_inverseMonoidal (positiveEquiv C)
  (inferInstance : NatTrans.IsMonoidal (positiveEquiv C).counit)

/-- A positive word is isomorphic to the word of one letter standing for it. -/
def singleUnitIso : 𝟭 (PositiveWord C) ≅ forgetPositive C ⋙ single C := (positiveEquiv C).unitIso

instance singleUnitIso_isMonoidal : NatTrans.IsMonoidal (singleUnitIso C).hom :=
  letI := (positiveEquiv C).inverseMonoidal
  haveI := TensorCat.isMonoidal_inverseMonoidal (positiveEquiv C)
  (inferInstance : NatTrans.IsMonoidal (positiveEquiv C).unit)

section Braided

variable [BraidedCategory C]

noncomputable instance : (positiveEquiv C).functor.Braided :=
  inferInstanceAs (forgetPositive C).Braided

noncomputable instance singleBraided : (single C).Braided where
  __ := singleMonoidal C
  braided := (TensorCat.inverseBraided (positiveEquiv C)).braided

end Braided

end ShortProofs.HigherFusion.WittVertices
