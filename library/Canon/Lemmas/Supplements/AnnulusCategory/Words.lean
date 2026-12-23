/-
The tensor products of a family of objects.
-/
import Canon.Lemmas.Supplements.AnnulusCategory.LoopedFunctor
import Canon.Lemmas.FurtherNotions.KellyProduct.Generators
import Mathlib.CategoryTheory.Monoidal.Free.Basic
import Mathlib.CategoryTheory.Monoidal.Transport
import Mathlib.CategoryTheory.Presentable.LocallyPresentable

/-!
# Words

The words in a family of objects of a monoidal category `A` are a monoidal category, with the
morphisms of their tensor products in `A`.

* `Supplements.Loops.Words c`, `Supplements.Loops.words c`: the words in a family `c`, and their
  tensor products.
* `Supplements.Loops.LoopedFunctor.words`: a functor with loops, on the words.
* `Supplements.Loops.exists_words`: in a locally presentable category, the words in some small
  family are dense.
-/

open CategoryTheory MonoidalCategory FurtherNotions.KellyProduct

universe v u w v' u'

namespace Supplements.Loops

open FreeMonoidalCategory (projectObj)

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] {C : Type w} (c : C → A)

/-- The words in a family of objects. -/
def Words : Type w := InducedCategory A (projectObj c)

instance : Category.{v} (Words c) := inferInstanceAs (Category (InducedCategory A (projectObj c)))

/-- The tensor product of a word. -/
def words : Words c ⥤ A := inducedFunctor (projectObj c)

instance : (words c).Faithful := inferInstanceAs (inducedFunctor (projectObj c)).Faithful

instance : (words c).Full := inferInstanceAs (inducedFunctor (projectObj c)).Full

instance : MonoidalCategoryStruct (Words c) where
  tensorObj x y := FreeMonoidalCategory.tensor x y
  whiskerLeft x _ _ g := InducedCategory.homMk (projectObj c x ◁ g.hom)
  whiskerRight f y := InducedCategory.homMk (f.hom ▷ projectObj c y)
  tensorHom f g := InducedCategory.homMk (f.hom ⊗ₘ g.hom)
  tensorUnit := FreeMonoidalCategory.unit
  associator x y z := InducedCategory.isoMk (α_ (projectObj c x) (projectObj c y) (projectObj c z))
  leftUnitor x := InducedCategory.isoMk (λ_ (projectObj c x))
  rightUnitor x := InducedCategory.isoMk (ρ_ (projectObj c x))

/-- The tensor product of two words is that of `A`. -/
def wordsData : Monoidal.InducingFunctorData (words c) where
  μIso _ _ := Iso.refl _
  εIso := Iso.refl _
  whiskerLeft_eq _ _ _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
  whiskerRight_eq _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
  tensorHom_eq _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
  associator_eq x y z := (by simp : ∀ a b d : A, (α_ a b d).hom = (((Iso.refl _).symm ≪≫
    ((Iso.refl _).symm ⊗ᵢ .refl _)) ≪≫ α_ a b d ≪≫ ((.refl _ ⊗ᵢ Iso.refl _) ≪≫
      Iso.refl _)).hom) (projectObj c x) (projectObj c y) (projectObj c z)
  leftUnitor_eq x := (by simp : ∀ a : A, (λ_ a).hom = (((Iso.refl _).symm ≪≫
    ((Iso.refl _).symm ⊗ᵢ .refl _)) ≪≫ λ_ a).hom) (projectObj c x)
  rightUnitor_eq x := (by simp : ∀ a : A, (ρ_ a).hom = (((Iso.refl _).symm ≪≫
    (.refl _ ⊗ᵢ (Iso.refl _).symm)) ≪≫ ρ_ a).hom) (projectObj c x)

instance : MonoidalCategory (Words c) := Monoidal.induced (words c) (wordsData c)

instance : (words c).Monoidal := Monoidal.fromInducedMonoidal (words c) (wordsData c)

section Braided

variable [BraidedCategory A]

instance : BraidedCategory (Words c) :=
  .ofFaithful (words c) (fun x y => InducedCategory.isoMk (β_ (projectObj c x) (projectObj c y)))
    fun _ _ => (Category.id_comp _).trans (Category.comp_id _).symm

instance : (words c).Braided where
  braided _ _ := (Category.id_comp _).trans (Category.comp_id _).symm

variable {c} {L : Type u'} [Category.{v'} L]

/-- A functor with loops, on the words. -/
def LoopedFunctor.words (Φ : LoopedFunctor A L) : LoopedFunctor (Words c) L where
  functor := Loops.words c ⋙ Φ.functor
  loop x y := Φ.loop ((Loops.words c).obj x) ((Loops.words c).obj y)
  loop_left f _ := Φ.loop_left f.hom _
  loop_right _ _ _ g := Φ.loop_right _ g.hom
  loop_tensor _ _ _ := Φ.loop_tensor _ _ _

end Braided

/-- In a locally presentable monoidal category, the words in some small family are dense. -/
theorem exists_words (k : Type u) [Field k] (A : Type (u + 1)) [Category.{u} A]
    [Preadditive A] [Linear k A] [IsLocallyPresentable.{u} A] [MonoidalCategory A] :
    ∃ (C : Type u) (c : C → A), (nerve k (words c)).Full ∧ (nerve k (words c)).Faithful := by
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{u} A
  obtain ⟨S, _, hS⟩ := HasCardinalFilteredGenerator.exists_small_generator A κ
  let c (i : Shrink.{u} (Subtype S)) : A := ((equivShrink _).symm i).1
  exact ⟨_, c, full_faithful_nerve hS (words c) fun X hX =>
    ⟨FreeMonoidalCategory.of (equivShrink _ ⟨X, hX⟩), ⟨eqToIso
      (congrArg Subtype.val ((equivShrink (Subtype S)).symm_apply_apply ⟨X, hX⟩))⟩⟩⟩

end Supplements.Loops
