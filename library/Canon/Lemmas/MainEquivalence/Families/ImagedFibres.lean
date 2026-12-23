import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.DeRhamEquivalence
import Canon.Lemmas.MainEquivalence.Families.ImagedObjects

/-!
# Objects with chosen images over one algebra

The objects over an operation with chosen images along all maps out of it have the same points, up
to equivalence, as the objects themselves.

## Main definitions and results

* `SatakeTheory.MainEquivalence.forgetImages`: the objects without their images.
* `SatakeTheory.MainEquivalence.isEquivalence_forgetImages`: this is an equivalence over each algebra.
-/

universe u

open CategoryTheory DerivedGeometry LanglandsSpectral ClassicalPrestack

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [CommRing k] {B : Type (u + 1)} [Category.{0} B]
  {C : Type (u + 1)} [Category.{u} C] (p : C ⥤ B × CommAlgCat.{u} k)
  (hlift : ∀ (a : C) {d : B × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g) (ρ : B)

/-- **The objects over an operation without their images**, as a morphism of prestacks. -/
def forgetImages : (imagedPrestack p hlift hfac ρ).toBasedCategory ⥤ᵇ
    (operationFibre p hlift hfac ρ).toBasedCategory where
  toFunctor := inducedFunctor ImagedObject.source
  w := rfl

/-- Images can be chosen for all objects over an algebra, and maps do not see them. -/
theorem isEquivalence_forgetImages (R : CommAlgCat.{u} k) : (Functor.Fiber.inducedFunctor
    (fiberInclusion_comp_eq (forgetImages p hlift hfac ρ) R)).IsEquivalence where
  faithful := ⟨fun {a b f g} h => Functor.Fiber.hom_ext
    (InducedCategory.hom_ext (congrArg Subtype.val h))⟩
  full := ⟨fun {a b} f => by
    have := f.2
    exact ⟨⟨InducedCategory.homMk f.1, IsHomLift.of_fac' _ _ _ a.2 b.2
      (IsHomLift.fac' (operationFibre p hlift hfac ρ).p (𝟙 R) f.1)⟩, rfl⟩⟩
  essSurj := ⟨fun b => by
    obtain ⟨b, hb⟩ := b
    obtain ⟨E, rfl⟩ := exists_imagedObject p hlift b
    exact ⟨⟨E, hb⟩, ⟨Iso.refl _⟩⟩⟩

end SatakeTheory.MainEquivalence

end
