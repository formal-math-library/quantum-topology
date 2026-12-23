import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Constructor
import Mathlib.CategoryTheory.Localization.Prod

/-!
# Resolutions in the second variable

Let `Φ` be a localizer morphism with resolutions, for instance the inclusion of the fibrant objects
of a model category. A functor of two variables can be derived with resolutions of the second
variable alone: the product of the identity of a category and of `Φ` is a right derivability
structure.

## Main definitions and results

* `WebsterWilliamson.secondVariable W Φ`: the localizer morphism `Φ` in the second variable.
* `WebsterWilliamson.isRightDerivabilityStructure_secondVariable`
-/

open CategoryTheory

namespace WebsterWilliamson

variable {C C₁ C₂ : Type*} [Category* C] [Category* C₁] [Category* C₂] (W : MorphismProperty C)
  {W₁ : MorphismProperty C₁} {W₂ : MorphismProperty C₂} (Φ : LocalizerMorphism W₁ W₂)

/-- The localizer morphism that is the identity in the first variable and `Φ` in the second. -/
@[simps]
def secondVariable : LocalizerMorphism (W.prod W₁) (W.prod W₂) where
  functor := (𝟭 C).prod Φ.functor
  map _ _ _ hf := ⟨hf.1, Φ.map _ hf.2⟩

variable [W.ContainsIdentities]

instance [W₁.ContainsIdentities] [W₂.ContainsIdentities] [Φ.IsLocalizedEquivalence] :
    (secondVariable W Φ).IsLocalizedEquivalence :=
  have : ((secondVariable W Φ).functor ⋙ W.Q.prod W₂.Q).IsLocalization (W.prod W₁) :=
    inferInstanceAs ((W.Q.prod (Φ.functor ⋙ W₂.Q)).IsLocalization (W.prod W₁))
  .of_isLocalization_of_isLocalization _ (W.Q.prod W₂.Q)

instance [Φ.arrow.HasRightResolutions] : (secondVariable W Φ).arrow.HasRightResolutions := by
  intro f
  let ρ : Φ.arrow.RightResolution (Arrow.mk f.hom.2) := Classical.arbitrary _
  let g : (f.left.1, ρ.X₁.left) ⟶ (f.right.1, ρ.X₁.right) := (f.hom.1, ρ.X₁.hom)
  let a : f.left ⟶ (f.left.1, Φ.functor.obj ρ.X₁.left) := (𝟙 _, ρ.w.left)
  let b : f.right ⟶ (f.right.1, Φ.functor.obj ρ.X₁.right) := (𝟙 _, ρ.w.right)
  exact ⟨{
    X₁ := Arrow.mk g
    w := Arrow.homMk a b (Prod.ext ((Category.id_comp _).trans (Category.comp_id _).symm) ρ.w.w)
    hw := ⟨⟨W.id_mem _, ρ.hw.1⟩, W.id_mem _, ρ.hw.2⟩ }⟩

/-- The resolutions of the second variable. -/
@[simps]
def resolutionSecond (X : C × C₂) :
    Φ.RightResolution X.2 ⥤ (secondVariable W Φ).RightResolution X where
  obj ρ := { X₁ := (X.1, ρ.X₁), w := (𝟙 _, ρ.w), hw := ⟨W.id_mem _, ρ.hw⟩ }
  map φ := { f := (𝟙 _, φ.f), comm := Prod.ext (Category.comp_id _) φ.comm }

instance [∀ X, IsConnected (Φ.RightResolution X)] (X : C × C₂) :
    IsConnected ((secondVariable W Φ).RightResolution X) := by
  let T (ρ : (secondVariable W Φ).RightResolution X) : Φ.RightResolution X.2 :=
    { w := ρ.w.2, hw := ρ.hw.2 }
  have h (ρ) : Zigzag ((resolutionSecond W Φ X).obj (T ρ)) ρ :=
    .of_hom { f := (ρ.w.1, 𝟙 _)
              comm := Prod.ext (Category.id_comp _)
                ((congrArg (ρ.w.2 ≫ ·) (Φ.functor.map_id _)).trans (Category.comp_id _)) }
  have : Nonempty ((secondVariable W Φ).RightResolution X) :=
    ⟨(resolutionSecond W Φ X).obj (Classical.arbitrary _)⟩
  exact zigzag_isConnected fun ρ ρ' ↦ (h ρ).symm.trans
    ((zigzag_obj_of_zigzag _ (isPreconnected_zigzag (T ρ) (T ρ'))).trans (h ρ'))

/-- Functors of two variables can be derived with resolutions of the second variable. -/
instance isRightDerivabilityStructure_secondVariable [W₁.ContainsIdentities]
    [W₂.ContainsIdentities] [Φ.IsLocalizedEquivalence] [Φ.arrow.HasRightResolutions]
    [∀ X, IsConnected (Φ.RightResolution X)] :
    (secondVariable W Φ).IsRightDerivabilityStructure :=
  have : (W.prod W₂).ContainsIdentities := ⟨fun _ ↦ ⟨W.id_mem _, W₂.id_mem _⟩⟩
  .mk' _

end WebsterWilliamson
