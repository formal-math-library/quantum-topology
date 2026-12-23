/-
Moving the value at the unit past an object costs the fourth dual.
-/
import Canon.Lemmas.CategoryTheory.DoubleDualIso
import Canon.Lemmas.TensorCat.RadfordFourth.Comparison
import Canon.Lemmas.TensorCat.RadfordFourth.Extend
import Canon.TensorCat.Pivotal
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# The isomorphism `W ⊗ D ≅ D ⊗ Wᘁᘁᘁᘁ`

For a presentation of the unit with Serre traces, the two comparisons of the Serre object of
`Wᘁᘁ` give an isomorphism `W ⊗ D ≅ D ⊗ Wᘁᘁᘁᘁ` at projective objects `W`; it is natural and
multiplicative, and extends to all objects.

* `TensorCat.projective_of_exactPairing_right`: right duals of projective objects are projective.
* `TensorCat.Presentation.theta`: the isomorphism at projective objects.
* `TensorCat.Presentation.theta_tensor`: its multiplicativity.
* `TensorCat.fourthDualTensorHom`: the comparison of fourth duals of a tensor product.
* `TensorCat.Presentation.exists_natIso`: the natural isomorphism on all of the category.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory ExactPairing Limits

section Projective

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

/-- A right dual of a projective object is projective. -/
theorem projective_of_exactPairing_right (P P' : C) [ExactPairing P P'] [Projective P] :
    Projective P' := by
  refine Projective.of_iso (ρ_ P') ⟨fun {E Z} f e _ => ?_⟩
  have : Projective (P ⊗ Z) := by
    have := (tensorRightAdjunction (Zᘁ : C) ((Zᘁ : C)ᘁ)).isLeftAdjoint
    exact (tensorRightAdjunction Z Zᘁ).map_projective P inferInstance
  have := (tensorLeftAdjunction (ᘁP : C) P).isLeftAdjoint
  have : Epi (P ◁ e) := (tensorLeft P).map_epi e
  obtain ⟨s, hs⟩ := Projective.factors (P := P ⊗ Z) (𝟙 (P ⊗ Z)) (P ◁ e)
  refine ⟨(tensorLeftHomEquiv (𝟙_ C) P P' E).symm (tensorLeftHomEquiv (𝟙_ C) P P' Z f ≫ s), ?_⟩
  apply (tensorLeftHomEquiv (𝟙_ C) P P' Z).injective
  rw [tensorLeftHomEquiv_naturality, Equiv.apply_symm_apply, Category.assoc, hs, Category.comp_id]

end Projective

section FourthDual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The comparison `(X ⊗ Y)ᘁᘁᘁᘁ ⟶ Xᘁᘁᘁᘁ ⊗ Yᘁᘁᘁᘁ`: the double dual of the comparison of double
duals, then that comparison at the double duals. -/
def fourthDualTensorHom (X Y : C) :
    (((((X ⊗ Y)ᘁ : C)ᘁ : C)ᘁ : C)ᘁ : C) ⟶
      ((((Xᘁ : C)ᘁ : C)ᘁ : C)ᘁ : C) ⊗ ((((Yᘁ : C)ᘁ : C)ᘁ : C)ᘁ : C) :=
  rightAdjointMate (rightAdjointMate (doubleDualTensorHom X Y)) ≫
    doubleDualTensorHom ((Xᘁ : C)ᘁ : C) ((Yᘁ : C)ᘁ : C)

end FourthDual

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]

namespace Presentation

variable (A : Presentation k C)

section At

variable (W W₁ W₂ W₃ W₄ : C) [ExactPairing W W₁] [ExactPairing W₁ W₂] [ExactPairing W₂ W₃]
  [ExactPairing W₃ W₄] [Projective W₂] {Z : C} {t : (W₂ ⟶ Z) →ₗ[k] k} (ht : IsSerreTrace t)

/-- The isomorphism `W ⊗ D ≅ D ⊗ W''''` through the Serre object of the projective `W''`. -/
noncomputable def theta : W ⊗ A.obj ≅ A.obj ⊗ W₄ :=
  have := A.isIso_left W W₁ W₂ ht
  have := A.isIso_right W₂ W₃ W₄ ht
  asIso (A.left W W₁ W₂ ht) ≪≫ (asIso (A.right W₂ W₃ W₄ ht)).symm

/-- The defining equation of `theta`. -/
@[reassoc (attr := simp)]
theorem theta_hom_right :
    (A.theta W W₁ W₂ W₃ W₄ ht).hom ≫ A.right W₂ W₃ W₄ ht = A.left W W₁ W₂ ht := by
  have := A.isIso_left W W₁ W₂ ht
  have := A.isIso_right W₂ W₃ W₄ ht
  simp [theta]

variable {W W₁ W₂ W₃ W₄}
  {V V₁ V₂ V₃ V₄ : C} [ExactPairing V V₁] [ExactPairing V₁ V₂] [ExactPairing V₂ V₃]
  [ExactPairing V₃ V₄] [Projective V₂] {Z' : C} {t' : (V₂ ⟶ Z') →ₗ[k] k}
  (ht' : IsSerreTrace t')

/-- `theta` is natural for iterated mates. -/
theorem theta_naturality {f : W ⟶ V} {f₁ : V₁ ⟶ W₁} {f₂ : W₂ ⟶ V₂} {f₃ : V₃ ⟶ W₃}
    {f₄ : W₄ ⟶ V₄} (h₁ : AreMates f f₁) (h₂ : AreMates f₁ f₂) (h₃ : AreMates f₂ f₃)
    (h₄ : AreMates f₃ f₄) :
    f ▷ A.obj ≫ (A.theta V V₁ V₂ V₃ V₄ ht').hom =
      (A.theta W W₁ W₂ W₃ W₄ ht).hom ≫ A.obj ◁ f₄ := by
  have := A.isIso_right V₂ V₃ V₄ ht'
  rw [← cancel_mono (A.right V₂ V₃ V₄ ht'), Category.assoc, Category.assoc, theta_hom_right,
    A.left_naturality h₁ h₂ ht ht', A.right_naturality h₃ h₄ ht ht', theta_hom_right_assoc]

variable [Projective (W₂ ⊗ V₂)] {Z₂ : C} {t₂ : (W₂ ⊗ V₂ ⟶ Z₂) →ₗ[k] k}
  (ht₂ : IsSerreTrace t₂)

/-- `theta` of a tensor product is made of those of the factors. -/
theorem theta_tensor :
    (A.theta (W ⊗ V) (V₁ ⊗ W₁) (W₂ ⊗ V₂) (V₃ ⊗ W₃) (W₄ ⊗ V₄) ht₂).hom =
      (α_ W V A.obj).hom ≫ W ◁ (A.theta V V₁ V₂ V₃ V₄ ht').hom ≫ (α_ W A.obj V₄).inv ≫
        (A.theta W W₁ W₂ W₃ W₄ ht).hom ▷ V₄ ≫ (α_ A.obj W₄ V₄).hom := by
  have := A.isIso_right (W₂ ⊗ V₂) (V₃ ⊗ W₃) (W₄ ⊗ V₄) ht₂
  rw [← cancel_mono (A.right (W₂ ⊗ V₂) (V₃ ⊗ W₃) (W₄ ⊗ V₄) ht₂), theta_hom_right,
    A.left_tensor ht' ht₂, A.right_tensor ht ht₂]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc, theta_hom_right, ← A.left_right_square ht ht' ht₂,
    Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, theta_hom_right]

end At

/-- A natural isomorphism `X ⊗ D ≅ D ⊗ Xᘁᘁᘁᘁ`, compatible with the tensor product of two
projective objects, when every projective object has a Serre trace. -/
theorem exists_natIso [EnoughProjectives C]
    (hS : ∀ P : C, Projective P → ∃ (Z : C) (t : (P ⟶ Z) →ₗ[k] k), IsSerreTrace t) :
    ∃ e : tensorRight A.obj ≅
        (doubleDualFunctor C ⋙ doubleDualFunctor C) ⋙ tensorLeft A.obj,
      ∀ X Y : C, Projective X → Projective Y →
        e.hom.app (X ⊗ Y) ≫ A.obj ◁ fourthDualTensorHom X Y =
          (α_ X Y A.obj).hom ≫ X ◁ e.hom.app Y ≫ (α_ X A.obj _).inv ≫
            e.hom.app X ▷ _ ≫ (α_ A.obj _ _).hom := by
  have hdd : ∀ P : C, Projective P → Projective ((Pᘁ : C)ᘁ : C) := fun P _ =>
    have := projective_of_exactPairing_right P Pᘁ
    projective_of_exactPairing_right (Pᘁ : C) _
  choose Z t ht using hS
  let θ : ∀ P : C, Projective P → (P ⊗ A.obj ≅ A.obj ⊗ ((((Pᘁ : C)ᘁ : C)ᘁ : C)ᘁ : C)) :=
    fun P hP =>
      have := hdd P hP
      A.theta P Pᘁ ((Pᘁ : C)ᘁ : C) (((Pᘁ : C)ᘁ : C)ᘁ : C) ((((Pᘁ : C)ᘁ : C)ᘁ : C)ᘁ : C)
        (ht _ (hdd P hP))
  have := doubleDualFunctor_isEquivalence (C := C) fun X => ⟨inferInstance⟩
  have : (doubleDualFunctor C).Additive :=
    Functor.additive_of_preserves_binary_products _
  have hG : PreservesFiniteColimits
      ((doubleDualFunctor C ⋙ doubleDualFunctor C) ⋙ tensorLeft A.obj) := by
    have := preservesFiniteColimits_tensorLeft_of_exactPairing (ᘁA.obj : C) A.obj
    infer_instance
  have := preservesFiniteColimits_tensorRight_of_exactPairing A.obj A.objᘁ
  obtain ⟨e, he⟩ := exists_natIso_of_projective (F := tensorRight A.obj)
    (G := (doubleDualFunctor C ⋙ doubleDualFunctor C) ⋙ tensorLeft A.obj) θ fun P Q hP hQ f => by
      have := hdd P hP
      have := hdd Q hQ
      exact A.theta_naturality (ht _ (hdd P hP)) (ht _ (hdd Q hQ)) (areMates_rightAdjointMate f)
        (areMates_rightAdjointMate _) (areMates_rightAdjointMate _) (areMates_rightAdjointMate _)
  refine ⟨e, fun X Y hX hY => ?_⟩
  have := hdd X hX
  have := hdd Y hY
  have hXY : Projective (X ⊗ Y) :=
    have := (tensorRightAdjunction (Yᘁ : C) ((Yᘁ : C)ᘁ)).isLeftAdjoint
    (tensorRightAdjunction Y Yᘁ).map_projective X hX
  have := hdd _ hXY
  have h2 : Projective (((Xᘁ : C)ᘁ : C) ⊗ ((Yᘁ : C)ᘁ : C)) :=
    have := (tensorRightAdjunction (((Yᘁ : C)ᘁ : C)ᘁ : C) ((((Yᘁ : C)ᘁ : C)ᘁ : C)ᘁ)).isLeftAdjoint
    (tensorRightAdjunction ((Yᘁ : C)ᘁ : C) (((Yᘁ : C)ᘁ : C)ᘁ : C)).map_projective _ (hdd X hX)
  have eX : e.hom.app X = (θ X hX).hom := congrArg Iso.hom (he X hX)
  have eY : e.hom.app Y = (θ Y hY).hom := congrArg Iso.hom (he Y hY)
  have eXY : e.hom.app (X ⊗ Y) = (θ _ hXY).hom := congrArg Iso.hom (he _ hXY)
  rw [eX, eY, eXY]
  -- the chain of mates from the chosen duals of `X ⊗ Y` to the tensor products of the duals
  have m₁ : AreMates (𝟙 (X ⊗ Y)) (rightDualTensorIso X Y).inv := areMates_rightDualIso_hom _ _
  have m₂ : AreMates (rightDualTensorIso X Y).inv (doubleDualTensorHom X Y) := by
    have h := (areMates_rightDualIso_hom (HasRightDual.exact (X := (Yᘁ : C) ⊗ (Xᘁ : C)))
      (ExactPairing.tensor (X₁ := (Yᘁ : C)) (X₂ := (Xᘁ : C)) (Y₁ := ((Yᘁ : C)ᘁ : C))
        (Y₂ := ((Xᘁ : C)ᘁ : C)))).comp
      (areMates_rightAdjointMate (rightDualTensorIso X Y).inv)
    rwa [Category.id_comp] at h
  let f₃ := (rightDualTensorIso ((Xᘁ : C)ᘁ : C) ((Yᘁ : C)ᘁ : C)).inv ≫
    (doubleDualTensorHom X Y)ᘁ
  have m₃ : AreMates (doubleDualTensorHom X Y) f₃ := by
    have h := (areMates_rightAdjointMate (doubleDualTensorHom X Y)).comp
      (areMates_rightDualIso_hom (ExactPairing.tensor (X₁ := ((Xᘁ : C)ᘁ : C))
        (X₂ := ((Yᘁ : C)ᘁ : C)) (Y₁ := (((Xᘁ : C)ᘁ : C)ᘁ : C))
        (Y₂ := (((Yᘁ : C)ᘁ : C)ᘁ : C))) HasRightDual.exact)
    rwa [Category.comp_id] at h
  have m₄ : AreMates f₃ (fourthDualTensorHom X Y) := by
    have h := (areMates_rightDualIso_hom
      (HasRightDual.exact (X := (((Yᘁ : C)ᘁ : C)ᘁ : C) ⊗ (((Xᘁ : C)ᘁ : C)ᘁ : C)))
      (ExactPairing.tensor (X₁ := (((Yᘁ : C)ᘁ : C)ᘁ : C)) (X₂ := (((Xᘁ : C)ᘁ : C)ᘁ : C))
        (Y₁ := ((((Yᘁ : C)ᘁ : C)ᘁ : C)ᘁ : C)) (Y₂ := ((((Xᘁ : C)ᘁ : C)ᘁ : C)ᘁ : C)))).comp
      (areMates_rightAdjointMate f₃)
    rw [Category.id_comp, comp_rightAdjointMate, Category.assoc] at h
    exact h
  have key := A.theta_naturality (ht _ (hdd _ hXY)) (ht _ h2) m₁ m₂ m₃ m₄
  rw [id_whiskerRight, Category.id_comp,
    A.theta_tensor (ht _ (hdd X hX)) (ht _ (hdd Y hY))] at key
  exact key.symm

end Presentation

end TensorCat
