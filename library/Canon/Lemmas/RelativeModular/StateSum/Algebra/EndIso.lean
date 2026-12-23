/-
Isomorphisms of coloured ends and the naturality of the theta pairing.
-/
import Canon.Lemmas.ModifiedTrace.Pairwise.SixJInvariance
import Canon.Lemmas.ModifiedTrace.Pairwise.RelativeSpherical
import Canon.Lemmas.TensorCat.PivotalDim
import Canon.Lemmas.RelativeModular.StateSum.Basic.Theta

/-!
# Isomorphisms of coloured ends

An edge may be coloured by an isomorphic object in the same direction or by an object isomorphic
to the dual in the other direction. The objects of its two ends then correspond by isomorphisms
that respect the evaluations, and the theta pairing does not see them.

## Main definitions

* `CategoryTheory.PivotalCategoryB.directionIso`.

## Main results

* `CategoryTheory.PivotalCategoryB.directionIso_comp_evaluation`.
* `RelativeModular.IsAmbidextrousSpherical.thetaPairing_naturality`.
-/

open CategoryTheory MonoidalCategory StringDiagram

universe w₁ w v u

namespace CategoryTheory.PivotalCategoryB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

attribute [local instance] leftDualPairing

/-- An isomorphism transposed to the right duals. -/
def rightDualIsoOfIso {V W : C} (f : V ≅ W) : (Wᘁ : C) ≅ (Vᘁ : C) where
  hom := f.homᘁ
  inv := f.invᘁ
  hom_inv_id := by rw [← comp_rightAdjointMate, f.inv_hom_id, rightAdjointMate_id]
  inv_hom_id := by rw [← comp_rightAdjointMate, f.hom_inv_id, rightAdjointMate_id]

/-- For a new colour `W` of an edge coloured `V`, in the other direction if `r`: the isomorphisms
of the objects of its ends. -/
def directionIso {V W : C} : ∀ (r : Bool), ((bif r then (Vᘁ : C) else V) ≅ W) → ∀ b : Bool,
    signedEnd id (V, b) ≅ signedEnd id (W, xor b r)
  | false, f, true => f
  | false, f, false => rightDualIsoOfIso f.symm
  | true, f, true => pivotalIso V ≪≫ rightDualIsoOfIso f.symm
  | true, f, false => f

omit [PivotalCategoryB C] in
/-- An isomorphism and the transpose of its inverse respect the evaluation. -/
theorem rightDual_inv_tensor_comp_evaluation {V W : C} (f : V ≅ W) :
    (f.invᘁ ⊗ₘ f.hom) ≫ ε_ W (Wᘁ : C) = ε_ V (Vᘁ : C) := by
  rw [tensorHom_def', Category.assoc, rightAdjointMate_comp_evaluation,
    ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]

/-- An isomorphism and the transpose of its inverse respect the pivotal evaluation. -/
theorem tensor_rightDual_inv_comp_evaluation {V W : C} (f : V ≅ W) :
    (f.hom ⊗ₘ f.invᘁ) ≫ (pivotalIso W).hom ▷ (Wᘁ : C) ≫ ε_ (Wᘁ : C) ((Wᘁ : C)ᘁ : C) =
      (pivotalIso V).hom ▷ (Vᘁ : C) ≫ ε_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C) := by
  rw [tensorHom_def', Category.assoc, ← comp_whiskerRight_assoc, pivotalIso_naturality,
    comp_whiskerRight, Category.assoc, whisker_exchange_assoc,
    rightAdjointMate_comp_evaluation, ← MonoidalCategory.whiskerLeft_comp_assoc,
    ← comp_rightAdjointMate, Iso.hom_inv_id, rightAdjointMate_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- The isomorphisms of the two ends respect the evaluations. -/
theorem directionIso_comp_evaluation {V W : C} (r : Bool)
    (f : (bif r then (Vᘁ : C) else V) ≅ W) (b b' : Bool) (hb : b' = !b) {e e' : C × Bool}
    (he : e = (W, xor b r)) (he' : e' = (W, xor b' r)) (h : e = (e'.1, !e'.2)) :
    ((directionIso r f b ≪≫ eqToIso (congrArg (signedEnd id) he.symm)).hom ⊗ₘ
        (directionIso r f b' ≪≫ eqToIso (congrArg (signedEnd id) he'.symm)).hom) ≫
        @ExactPairing.evaluation _ _ _ (signedEnd id e') (signedEnd id e) (endPairing h) =
      @ExactPairing.evaluation _ _ _ (signedEnd id (V, b')) (signedEnd id (V, b))
        (endPairing (by subst hb; simp : (V, b) = (V, !b'))) := by
  subst hb he he'
  simp only [eqToIso_refl, Iso.trans_refl]
  cases r <;> cases b
  · exact rightDual_inv_tensor_comp_evaluation f
  · exact tensor_rightDual_inv_comp_evaluation f
  · have key : ∀ g : (Vᘁ : C) ≅ W, (g.hom ⊗ₘ ((pivotalIso V).hom ≫ g.invᘁ)) ≫
        (pivotalIso W).hom ▷ (Wᘁ : C) ≫ ε_ (Wᘁ : C) ((Wᘁ : C)ᘁ : C) = ε_ V (Vᘁ : C) := by
      intro g
      rw [← Category.id_comp g.hom, ← tensorHom_comp_tensorHom, Category.assoc,
        tensor_rightDual_inv_comp_evaluation, id_tensorHom, whisker_exchange_assoc,
        ← rightAdjointMate_comp_evaluation, ← comp_whiskerRight_assoc,
        pivotalIso_rightDual_hom_comp]
      simp
    exact key f
  · have key : ∀ g : (Vᘁ : C) ≅ W, (((pivotalIso V).hom ≫ g.invᘁ) ⊗ₘ g.hom) ≫ ε_ W (Wᘁ : C) =
        (pivotalIso V).hom ▷ (Vᘁ : C) ≫ ε_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C) := by
      intro g
      rw [← Category.id_comp g.hom, ← tensorHom_comp_tensorHom, Category.assoc,
        rightDual_inv_tensor_comp_evaluation, tensorHom_id]
    exact key f

end CategoryTheory.PivotalCategoryB

namespace RelativeModular

open PivotalCategoryB TensorCat

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {G : Type w₁} [AddCommGroup G] {𝒞 : G → ObjectProperty C} {X : Set G}
  {d : C → k}

attribute [local instance] leftDualPairing flipPairing flipPairing'

/-- Isomorphisms of the six ends that respect the evaluations keep the theta pairing. -/
theorem IsAmbidextrousSpherical.thetaPairing_naturality (hC : IsAmbidextrousSpherical k 𝒞 X d)
    {e₁ e₂ e₃ e₁' e₂' e₃' : C × Bool} (h₁ : IsGenericSimple k 𝒞 X e₁.1)
    (h₁' : IsGenericSimple k 𝒞 X e₁'.1) (u₁ : signedEnd id e₁ ≅ signedEnd id e₁')
    (u₂ : signedEnd id e₂ ⟶ signedEnd id e₂') (u₃ : signedEnd id e₃ ⟶ signedEnd id e₃')
    (v₁ : signedEnd id (flipEnd e₁) ⟶ signedEnd id (flipEnd e₁'))
    (v₂ : signedEnd id (flipEnd e₂) ⟶ signedEnd id (flipEnd e₂'))
    (v₃ : signedEnd id (flipEnd e₃) ⟶ signedEnd id (flipEnd e₃'))
    (hv₁ : (v₁ ⊗ₘ u₁.hom) ≫ ε_ (signedEnd id e₁') (signedEnd id (flipEnd e₁')) =
      ε_ (signedEnd id e₁) (signedEnd id (flipEnd e₁)))
    (hu₂ : (u₂ ⊗ₘ v₂) ≫ ε_ (signedEnd id (flipEnd e₂')) (signedEnd id e₂') =
      ε_ (signedEnd id (flipEnd e₂)) (signedEnd id e₂))
    (hu₃ : (u₃ ⊗ₘ v₃) ≫ ε_ (signedEnd id (flipEnd e₃')) (signedEnd id e₃') =
      ε_ (signedEnd id (flipEnd e₃)) (signedEnd id e₃))
    (x : 𝟙_ C ⟶ rowObj (endRow id [e₁, e₂, e₃]))
    (y : 𝟙_ C ⟶ rowObj (endRow id [flipEnd e₃, flipEnd e₂, flipEnd e₁])) :
    thetaPairing k (IsGenericSimple k 𝒞 X) d (e₁ := e₁') (e₂ := e₂') (e₃ := e₃')
        (x ≫ (u₁.hom ⊗ₘ (u₂ ⊗ₘ u₃))) (y ≫ (v₃ ⊗ₘ (v₂ ⊗ₘ v₁))) =
      thetaPairing k (IsGenericSimple k 𝒞 X) d x y := by
  have hp := hC.isPairwiseAmbidextrous
  have key : ∀ (e₁ e₂ e₃ : C × Bool) (_ : IsGenericSimple k 𝒞 X e₁.1)
      (x : 𝟙_ C ⟶ rowObj (endRow id [e₁, e₂, e₃]))
      (y : 𝟙_ C ⟶ rowObj (endRow id [flipEnd e₃, flipEnd e₂, flipEnd e₁])),
      thetaPairing k (IsGenericSimple k 𝒞 X) d x y = d (signedEnd id e₁) * endScalar k
        (Pivotal.thetaEnd (A := signedEnd id e₁) (B := signedEnd id e₂) (D := signedEnd id e₃)
          (signedEnd id (flipEnd e₁)) (signedEnd id (flipEnd e₂)) (signedEnd id (flipEnd e₃))
          x y) :=
    fun _ _ _ h x y => hp.isTrivalentAmbidextrous.thetaPairing_eq h x y
  rw [key e₁ e₂ e₃ h₁ x y, key e₁' e₂' e₃' h₁' _ _]
  refine congrArg₂ (· * ·) (hC.dim_eq_of_iso _ _ (hp.signedEnd h₁').1 (hp.signedEnd h₁).1 u₁.symm)
    ?_
  refine (endScalar_eq_of_iso k u₁ ?_).symm
  dsimp only [Pivotal.thetaEnd]
  have a := Pivotal.splitLast_naturality (signedEnd id e₁) (signedEnd id e₁') v₃ v₂ v₁ u₁.hom
    hv₁ y
  have b := Pivotal.lowerRight_naturality (signedEnd id (flipEnd e₂)) (signedEnd id (flipEnd e₂'))
    u₁.hom u₂ v₂ v₃ hu₂ _ _
    (Pivotal.splitLast_naturality (signedEnd id (flipEnd e₃)) (signedEnd id (flipEnd e₃')) u₁.hom
      u₂ u₃ v₃ hu₃ x).symm
  rw [Category.assoc, ← b, reassoc_of% a.symm]

end RelativeModular
