/-
The unitary model of the centralizer of the central functor and the centralizer itself are
equivalent extensions.
-/
import Canon.Lemmas.ModularExtension.Mext.Step
import Canon.Lemmas.TensorCat.FreeMod.CentralRevCentralizer
import Canon.ModularExtension.EquivalentExtension

/-!
# The unitary model of the centralizer, as an extension

Let `C` be a unitary braided fusion category, `A` a commutative dagger Frobenius algebra of `C`
and `G : B ⥤ C` a braided functor whose values centralize `A`. The second central functor takes its
values in the centralizer `K'` of the image of the central functor, and in the unitary model of
`K'`, the full subcategory of the objects cut out by self-adjoint idempotents.

* `TensorCat.ProjMod.isEquivalentExtension_centralRevLift_centralRevCentralizer`: with the
  reverse braidings, the unitary model with `TensorCat.ProjMod.centralRevLift` and `K'` with
  `TensorCat.ProjMod.centralRevCentralizer` are equivalent extensions of `B`, by the inclusion
  of the unitary model.
-/

open CategoryTheory MonoidalCategory MonObj

universe v₁ v u₁ u

namespace TensorCat

open DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [BraidedCategory C] [IsUnitaryBraidedFusion C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {A : C} [MonObj A] [IsDaggerFrobenius A]
  [IsCommMonObj A]
  {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] [BraidedCategory B]

namespace ProjMod

variable (G : B ⥤ C) [G.Braided] (h : ∀ c, Centralize (G.obj c) A)

/-- **The unitary model and the centralizer are equivalent extensions.** Let `C` be a unitary
braided fusion category, `A` a commutative dagger Frobenius algebra of `C` and `G : B ⥤ C` a
braided functor whose values centralize `A`. The inclusion of the unitary model of the centralizer
of the image of the central functor into that centralizer, both with the reverse braiding, is a
braided equivalence that carries the second central functor to the unitary model to the second
central functor to the centralizer. -/
theorem isEquivalentExtension_centralRevLift_centralRevCentralizer :
    IsEquivalentExtension (centralRevLift G h) (centralRevCentralizer G h) := by
  let J := ObjectProperty.ιOfLE (unitaryCentralizer_le (A := A))
  have : J.IsEquivalence := isEquivalence_ιOfLE_unitaryCentralizer
  have : J.Additive := ⟨rfl⟩
  have : J.Linear ℂ := ⟨fun _ _ => rfl⟩
  have e1 : Functor.LaxMonoidal.ε (centralRevLift G h ⋙ RevBraided.map J) =
      Functor.LaxMonoidal.ε (centralRevCentralizer G h) := by
    rw [Functor.LaxMonoidal.comp_ε]
    exact ObjectProperty.hom_ext _ (Category.id_comp _)
  have e2 : ∀ X Y : B, Functor.LaxMonoidal.μ (centralRevLift G h ⋙ RevBraided.map J) X Y =
      Functor.LaxMonoidal.μ (centralRevCentralizer G h) X Y := by
    intro X Y
    rw [Functor.LaxMonoidal.comp_μ]
    exact ObjectProperty.hom_ext _ (Category.id_comp _)
  refine ⟨RevBraided.map J, inferInstance, inferInstance, inferInstance, inferInstance,
    Iso.refl _, ⟨?_, fun X Y => ?_⟩⟩
  · exact (Category.comp_id _).trans e1
  · exact (Category.comp_id _).trans ((e2 X Y).trans ((Category.id_comp _).symm.trans
      (congrArg (· ≫ Functor.LaxMonoidal.μ (centralRevCentralizer G h) X Y)
        (MonoidalCategory.id_tensorHom_id _ _).symm)))

end ProjMod

end TensorCat
