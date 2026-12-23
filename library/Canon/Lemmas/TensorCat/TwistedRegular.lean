import Canon.Lemmas.TensorCat.RadfordFourth.Extend
import Canon.TensorCat.Bimodule
import Canon.TensorCat.LinearFunctor
import Canon.TensorCat.QuadrupleDual
import Mathlib.CategoryTheory.Monoidal.Action.End

/-!
# The regular bimodule category twisted by the double dual

For a monoidal endofunctor `Φ` of a monoidal category `C`, the actions `c ⊙ m = Φ c ⊗ m` and
`m ⊙ d = m ⊗ d` commute by the associator, so that they make `C` a bimodule category over
itself.
For `Φ` the double dual this is the regular bimodule category twisted by the double dual.

* `TensorCat.TwistedRegular.leftAction Φ`: the twisted left action.
* `TensorCat.TwistedRegular.bimodule Φ`: it commutes with the right regular action.
* `TensorCat.TwistedRegular.isRightExactBilinear_leftAction`: it is right exact and linear in each
  variable when the tensor product is and `Φ` is a linear equivalence.
* `TensorCat.TwistedRegular.isEquivalence_doubleDual`,
  `TensorCat.TwistedRegular.additive_doubleDual`, `TensorCat.TwistedRegular.linear_doubleDual`:
  in a rigid linear monoidal category the double dual is a linear equivalence.
-/

namespace TensorCat.TwistedRegular

open CategoryTheory CategoryTheory.Limits MonoidalCategory Functor.OplaxMonoidal

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

attribute [local instance] endofunctorMonoidalCategory

/-- The left action `c ⊙ₗ m = Φ c ⊗ m`. -/
@[instance_reducible]
noncomputable def leftAction (Φ : C ⥤ C) [Φ.Monoidal] : MonoidalLeftAction C C :=
  MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop
    (Φ ⋙ MonoidalLeftAction.curriedActionMop C C)

/-- The twisted left action and the right regular action commute by the associator. -/
@[instance_reducible]
noncomputable def bimodule (Φ : C ⥤ C) [Φ.Monoidal] :
    @BimoduleCategory C _ _ C _ _ C _ (leftAction Φ) (selRightfAction C) :=
  letI := leftAction Φ
  { middleAssocIso := fun c m d => α_ (Φ.obj c) m d
    middleAssocIso_hom_naturality := fun {c c' m m' d d'} f g h =>
      show ((Φ.map f ▷ m ≫ Φ.obj c' ◁ g) ⊗ₘ h) ≫ (α_ (Φ.obj c') m' d').hom =
        (α_ (Φ.obj c) m d).hom ≫ Φ.map f ▷ (m ⊗ d) ≫ Φ.obj c' ◁ (g ⊗ₘ h) by
      rw [← MonoidalCategory.tensorHom_def, ← MonoidalCategory.tensorHom_def,
        associator_naturality]
    pentagon_left := fun c c' m d =>
      show (δ Φ c c' ▷ m ≫ (α_ (Φ.obj c) (Φ.obj c') m).hom) ▷ d ≫
          (α_ (Φ.obj c) (Φ.obj c' ⊗ m) d).hom ≫ Φ.obj c ◁ (α_ (Φ.obj c') m d).hom =
        (α_ (Φ.obj (c ⊗ c')) m d).hom ≫ δ Φ c c' ▷ (m ⊗ d) ≫
          (α_ (Φ.obj c) (Φ.obj c') (m ⊗ d)).hom by simp
    pentagon_right := fun c m d d' =>
      show (α_ (Φ.obj c) m (d ⊗ d')).hom ≫ Φ.obj c ◁ (α_ m d d').inv =
        (α_ (Φ.obj c ⊗ m) d d').inv ≫ (α_ (Φ.obj c) m d).hom ▷ d' ≫
          (α_ (Φ.obj c) (m ⊗ d) d').hom by simp
    triangle_left := fun m d =>
      show (α_ (Φ.obj (𝟙_ C)) m d).hom ≫ η Φ ▷ (m ⊗ d) ≫ (λ_ (m ⊗ d)).hom =
        (η Φ ▷ m ≫ (λ_ m).hom) ▷ d by simp
    triangle_right := fun c m =>
      show (α_ (Φ.obj c) m (𝟙_ C)).hom ≫ Φ.obj c ◁ (ρ_ m).hom = (ρ_ (Φ.obj c ⊗ m)).hom by
        simp }

variable {k : Type w} [Field k] [Preadditive C] [Linear k C]

/-- The twisted left action is right exact and linear in each variable. -/
theorem isRightExactBilinear_leftAction (Φ : C ⥤ C) [Φ.Monoidal] [Φ.Additive] [Φ.Linear k]
    [Φ.IsEquivalence] (h : IsRightExactBilinear k (curriedTensor C)) :
    letI := leftAction Φ
    IsRightExactBilinear k (MonoidalLeftAction.curriedAction C C) := by
  refine ⟨fun c => h.1 (Φ.obj c), fun m => ?_⟩
  obtain ⟨ha, hl, hc⟩ := h.2 m
  exact ⟨inferInstanceAs (Φ ⋙ (curriedTensor C).flip.obj m).Additive,
    inferInstanceAs ((Φ ⋙ (curriedTensor C).flip.obj m).Linear k),
    inferInstanceAs (PreservesFiniteColimits (Φ ⋙ (curriedTensor C).flip.obj m))⟩

section DoubleDual

variable [RigidCategory C]

omit [Preadditive C] in
/-- In a rigid category the double dual is an equivalence. -/
theorem isEquivalence_doubleDual : (doubleDualFunctor C).IsEquivalence :=
  doubleDualFunctor_isEquivalence fun _ => ⟨inferInstance⟩

/-- The double dual is additive. -/
theorem additive_doubleDual [MonoidalPreadditive C] : (doubleDualFunctor C).Additive where
  map_add := by
    intro X Y f g
    simp only [doubleDualFunctor, rightAdjointMate_add]
    rfl

/-- The double dual is linear. -/
theorem linear_doubleDual [MonoidalPreadditive C] [MonoidalLinear k C] :
    (doubleDualFunctor C).Linear k where
  map_smul f r := by
    simp only [doubleDualFunctor, rightAdjointMate_smul]
    rfl

end DoubleDual

end TensorCat.TwistedRegular
