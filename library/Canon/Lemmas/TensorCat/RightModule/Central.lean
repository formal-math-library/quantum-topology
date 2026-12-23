/-
The free module functor is a monoidal and a central functor.
-/
import Canon.Lemmas.DrinfeldCenter.Transport
import Canon.Lemmas.TensorCat.FreeMod.Central
import Canon.Lemmas.TensorCat.RightModBridge.Equivalence

/-!
# The free module functor into the right modules is central

Let `A` be a commutative algebra of a braided monoidal category `C`.

* `TensorCat.RightMod.exists_free_monoidal`: the free module functor `X ↦ X ⊗ A` is a monoidal
  functor to the right modules with the tensor product over `A`.
* `TensorCat.RightMod.exists_free_central`: when `A` is separable and idempotents split in `C`,
  it lifts to a braided functor from `C`, with the reverse braiding, to the Drinfeld centre of
  the right modules.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits MonObj Idempotents

attribute [local instance] CategoryTheory.Idempotents.Karoubi.monoidalCategory

namespace TensorCat.RightMod

/-- A monoidal equivalence carries a braided functor into the centre of its source to one into
the centre of its target. -/
theorem exists_braided_center_of_equivalence {B : Type*} [Category B] [MonoidalCategory B]
    [BraidedCategory B] {P : Type*} [Category P] [MonoidalCategory P] {D : Type*} [Category D]
    [MonoidalCategory D] (e : P ≌ D) (_he : e.functor.Monoidal)
    (Z : B ⥤ Center P) (_hZ : Z.Braided) :
    ∃ (F : B ⥤ Center D) (_ : F.Braided),
      ∀ X, Nonempty ((F.obj X).1 ≅ e.functor.obj (Z.obj X).1) :=
  ⟨Z ⋙ CenterTransport.centerFunctor e, inferInstance, fun _ => ⟨Iso.refl _⟩⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  (A : C) [MonObj A] [IsCommMonObj A]

/-- The free module functor is monoidal. -/
theorem exists_free_monoidal :
    ∃ (F : RevBraided C ⥤ RightMod A) (_ : F.Monoidal) (i : ∀ X : C, F.obj X ≅ free A X),
      ∀ {X Y : C} (f : X ⟶ Y), (i X).inv.1 ≫ (F.map f).1 ≫ (i Y).hom.1 = f ▷ A := by
  refine ⟨FreeMod.free (RevBraided.of A) ⋙ freeFunctor A, inferInstance,
    fun X => Iso.refl (free A X), fun {X Y} f => ?_⟩
  refine (Category.id_comp _).trans ((Category.comp_id _).trans ?_)
  change (f ≫ FreeMod.unit A Y) ▷ A ≫ (free A Y).act = f ▷ A
  exact (congrArg (· ≫ (free A Y).act) (comp_whiskerRight f (FreeMod.unit A Y) A)).trans
    ((Category.assoc _ _ _).trans
      ((congrArg (f ▷ A ≫ ·) (FreeMod.unit_whiskerRight_act (A := A) Y)).trans
        (Category.comp_id _)))

variable [IsIdempotentComplete C]

/-- The free module functor lifts to a braided functor into the Drinfeld centre of the right
modules, for the reverse braiding on `C`. -/
theorem exists_free_central (hA : IsSeparableAlgebra A) :
    ∃ (F : RevBraided C ⥤ Center (RightMod A)) (_ : F.Braided),
      ∀ X : C, Nonempty ((F.obj X).1 ≅ free A X) := by
  have : IsIdempotentComplete (RightMod A) := isIdempotentComplete
  let G := (functorExtension₂ (FreeMod (RevBraided.of A)) (RightMod A)).obj (freeFunctor A)
  let hGm : G.Monoidal := Karoubi.functorExtensionMonoidal (freeFunctor A)
  have : G.IsEquivalence :=
    { faithful := functorExtension₂_obj_faithful (freeFunctor A)
      full := functorExtension₂_obj_full (freeFunctor A)
      essSurj := functorExtension₂_obj_essSurj (freeFunctor A) fun M => by
        obtain ⟨i, p, h⟩ := exists_retract_free hA M
        exact ⟨FreeMod.of (RevBraided.of M.X), i, p, h⟩ }
  have : (toKaroubi (RightMod A)).IsEquivalence :=
    inferInstanceAs (toKaroubiEquivalence (RightMod A)).functor.IsEquivalence
  obtain ⟨F₁, hF₁, h₁⟩ := exists_braided_center_of_equivalence G.asEquivalence hGm
    (FreeMod.centerFunctor (RevBraided.of A) ⋙
      Karoubi.centerFunctor (FreeMod (RevBraided.of A))) inferInstance
  let hK : (toKaroubi (RightMod A)).asEquivalence.functor.Monoidal :=
    (inferInstance : (toKaroubi (RightMod A)).Monoidal)
  obtain ⟨F₂, hF₂, h₂⟩ := exists_braided_center_of_equivalence
    (toKaroubi (RightMod A)).asEquivalence.symm
    (toKaroubi (RightMod A)).asEquivalence.inverseMonoidal F₁ hF₁
  refine ⟨F₂, hF₂, fun X => ?_⟩
  obtain ⟨a⟩ := h₁ X
  obtain ⟨b⟩ := h₂ X
  refine ⟨b ≪≫ (toKaroubi (RightMod A)).asEquivalence.inverse.mapIso a ≪≫
    (toKaroubi (RightMod A)).asEquivalence.inverse.mapIso
      (eqToIso ?_ : _ ≅ (toKaroubi (RightMod A)).obj (free A X)) ≪≫
    ((toKaroubi (RightMod A)).asEquivalence.unitIso.app (free A X)).symm⟩
  exact Karoubi.ext rfl ((Category.comp_id _).trans
    (((freeFunctor A).map_id _).trans (Category.id_comp _).symm))

end TensorCat.RightMod
