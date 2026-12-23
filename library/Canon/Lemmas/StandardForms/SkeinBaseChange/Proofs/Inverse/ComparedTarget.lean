/-
The category of compared objects with the morphisms of the target.
-/
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Forward.Compared
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Transport

/-!
# Compared objects with the morphisms of the target

For a monoidal functor `F : C ⥤ V` the category `ComparedTarget F` has the objects of
`Compared F` and the morphisms of `V`. It is equivalent to `V` when every object of `V` is, up
to isomorphism, the image of one of `C`; a choice of such objects is then a ribbon functor from
`V` to it, and `Compared F` maps to it without change of objects. So the colours of a graph
change in a first step and the morphisms of the coupons alone in a second.

## Main definitions

* `StandardForms.SkeinBaseChange.ComparedTarget F`: the category, with its projection
  `ComparedTarget.proj` to `V` and its twist `ComparedTarget.twist`.
* `StandardForms.SkeinBaseChange.toTarget F`: the functor from `Compared F`.
* `StandardForms.SkeinBaseChange.chooseObjects`: the functor from `V` given by a choice of objects.

## Main results

* `StandardForms.SkeinBaseChange.isRecolouring_toTarget`,
  `StandardForms.SkeinBaseChange.ComparedTarget.isRecolouring_proj`.
-/

open CategoryTheory MonoidalCategory LatticeConjectures.Skein

universe v u v' u'

noncomputable section

namespace StandardForms.SkeinBaseChange

variable {C : Type u} [Category.{v} C] {V : Type u'} [Category.{v'} V]

/-- The category of compared objects, with the morphisms of the target. -/
abbrev ComparedTarget (F : C ⥤ V) : Type max u u' v' :=
  InducedCategory V (ComparedObj.right : ComparedObj F → V)

namespace ComparedTarget

variable {F : C ⥤ V}

variable (F) in
/-- The projection to the target. -/
@[simps]
def proj : ComparedTarget F ⥤ V where
  obj P := P.right
  map f := f.hom

/-- The projection is faithful. -/
instance : (proj F).Faithful where
  map_injective h := InducedCategory.hom_ext h

/-- The projection is additive. -/
instance [Preadditive V] : (proj F).Additive where
  map_add := rfl

/-- The projection is linear. -/
instance {L : Type*} [Semiring L] [Preadditive V] [Linear L V] : (proj F).Linear L where
  map_smul _ _ := rfl

variable [MonoidalCategory C] [MonoidalCategory V] [F.Monoidal]

/-- The tensor product of compared objects, with the morphisms of the target. -/
instance instMonoidalCategoryStruct : MonoidalCategoryStruct (ComparedTarget F) where
  tensorObj P Q := ComparedObj.mk (P.left ⊗ Q.left) (P.right ⊗ Q.right)
    ((Functor.Monoidal.μIso F _ _).symm ≪≫ (P.iso ⊗ᵢ Q.iso))
  whiskerLeft P _ _ f := InducedCategory.homMk (P.right ◁ f.hom)
  whiskerRight f P := InducedCategory.homMk (f.hom ▷ P.right)
  tensorHom f g := InducedCategory.homMk (f.hom ⊗ₘ g.hom)
  tensorUnit := ComparedObj.mk (𝟙_ C) (𝟙_ V) (Functor.Monoidal.εIso F).symm
  associator P Q R := InducedCategory.isoMk (α_ P.right Q.right R.right)
  leftUnitor P := InducedCategory.isoMk (λ_ P.right)
  rightUnitor P := InducedCategory.isoMk (ρ_ P.right)

/-- The projection keeps the data of the monoidal structure. -/
def inducingData : Monoidal.InducingFunctorData (proj F) where
  μIso _ _ := Iso.refl _
  εIso := Iso.refl _
  whiskerLeft_eq P _ _ f := ((Category.id_comp _).trans (Category.comp_id _)).symm
  whiskerRight_eq f P := ((Category.id_comp _).trans (Category.comp_id _)).symm
  tensorHom_eq f g := ((Category.id_comp _).trans (Category.comp_id _)).symm
  associator_eq P Q R := by
    change (α_ P.right Q.right R.right).hom = (𝟙 _ ≫ (𝟙 (P.right ⊗ Q.right) ⊗ₘ 𝟙 R.right)) ≫
      (α_ P.right Q.right R.right).hom ≫ (𝟙 P.right ⊗ₘ 𝟙 (Q.right ⊗ R.right)) ≫ 𝟙 _
    simp
  leftUnitor_eq P := by
    change (λ_ P.right).hom = (𝟙 _ ≫ (𝟙 (𝟙_ V) ⊗ₘ 𝟙 P.right)) ≫ (λ_ P.right).hom
    simp
  rightUnitor_eq P := by
    change (ρ_ P.right).hom = (𝟙 _ ≫ (𝟙 P.right ⊗ₘ 𝟙 (𝟙_ V))) ≫ (ρ_ P.right).hom
    simp

/-- Compared objects with the morphisms of the target form a monoidal category. -/
instance instMonoidalCategory : MonoidalCategory (ComparedTarget F) :=
  Monoidal.induced (proj F) inducingData

/-- The projection is monoidal with identities as comparisons. -/
instance instMonoidalProj : (proj F).Monoidal :=
  Monoidal.fromInducedMonoidal (proj F) inducingData

/-- The tensor product is additive in each variable. -/
instance [Preadditive V] [MonoidalPreadditive V] : MonoidalPreadditive (ComparedTarget F) :=
  monoidalPreadditive_of_faithful (proj F)

/-- The tensor product is linear in each variable. -/
instance {L : Type*} [CommRing L] [Preadditive V] [Linear L V] [MonoidalPreadditive V]
    [MonoidalLinear L V] : MonoidalLinear L (ComparedTarget F) :=
  MonoidalLinear.ofFaithful L (proj F)

section Rigid

variable [RightRigidCategory C] [RightRigidCategory V]

/-- The dual of a compared object is its componentwise dual. -/
instance instRightRigidCategory : RightRigidCategory (ComparedTarget F) where
  rightDual P :=
    { rightDual := (@HasRightDual.rightDual (Compared F) _ _ P _ : Compared F)
      exact :=
        { coevaluation' := InducedCategory.homMk (η_ P.right P.rightᘁ)
          evaluation' := InducedCategory.homMk (ε_ P.right P.rightᘁ)
          coevaluation_evaluation' := InducedCategory.hom_ext
            (ExactPairing.coevaluation_evaluation P.right P.rightᘁ)
          evaluation_coevaluation' := InducedCategory.hom_ext
            (ExactPairing.evaluation_coevaluation P.right P.rightᘁ) } }

end Rigid

variable [BraidedCategory V]

/-- The braiding of the target. -/
instance instBraidedCategory : BraidedCategory (ComparedTarget F) :=
  BraidedCategory.ofFaithful (proj F) (fun P Q => InducedCategory.isoMk (β_ P.right Q.right))
    fun P Q => by
      change 𝟙 _ ≫ (β_ P.right Q.right).hom = (β_ P.right Q.right).hom ≫ 𝟙 _
      simp

/-- The projection is braided. -/
instance instBraidedProj : (proj F).Braided where
  braided P Q := by
    change 𝟙 _ ≫ (β_ P.right Q.right).hom = (β_ P.right Q.right).hom ≫ 𝟙 _
    simp

variable (F) in
/-- The twist of the target on compared objects. -/
def twist (θ : 𝟭 V ≅ 𝟭 V) : 𝟭 (ComparedTarget F) ≅ 𝟭 (ComparedTarget F) :=
  NatIso.ofComponents (fun P => InducedCategory.isoMk (θ.app P.right))
    fun f => InducedCategory.hom_ext (θ.hom.naturality f.hom)

variable [RightRigidCategory C] [RightRigidCategory V]

/-- The twist of the target is a ribbon structure. -/
theorem isRibbon_twist {θ : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ) :
    TensorCat.IsRibbon (twist F θ) :=
  ⟨fun P Q => InducedCategory.hom_ext (hθ.1 P.right Q.right),
    fun P => InducedCategory.hom_ext (hθ.2 P.right)⟩

/-- The projection is a recolouring. -/
theorem isRecolouring_proj (θ : 𝟭 V ≅ 𝟭 V) :
    LatticeConjectures.Skein.IsRecolouring (proj F) (twist F θ) θ where
  obj_unit := rfl
  obj_tensor _ _ := rfl
  obj_dual _ := rfl
  map_ε := HEq.rfl
  map_μ _ _ := HEq.rfl
  map_coevaluation _ := HEq.rfl
  map_evaluation _ := HEq.rfl
  map_twist _ := rfl

end ComparedTarget

variable (F : C ⥤ V)

/-- Compared objects with the morphisms of the source map to those with the morphisms of the
target. -/
@[simps]
def toTarget : Compared F ⥤ ComparedTarget F where
  obj P := P
  map f := InducedCategory.homMk ((Compared.snd F).map f)
  map_id P := InducedCategory.hom_ext ((Compared.snd F).map_id P)
  map_comp f g := InducedCategory.hom_ext ((Compared.snd F).map_comp f g)

/-- The map to the morphisms of the target is faithful when the functor is. -/
instance [F.Faithful] : (toTarget F).Faithful where
  map_injective {P Q} _ _ h := InducedCategory.hom_ext (F.map_injective
    ((cancel_mono Q.iso.hom).1 ((cancel_epi P.iso.inv).1
      (congrArg InducedCategory.Hom.hom h))))

variable [MonoidalCategory C] [MonoidalCategory V]

section Monoidal

variable [F.Monoidal]

/-- The map to the morphisms of the target is monoidal with identities as comparisons. -/
instance : (toTarget F).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun f R =>
        InducedCategory.hom_ext (Functor.LaxMonoidal.μ_natural_left (Compared.snd F) f R)
      μIso_hom_natural_right := fun R f =>
        InducedCategory.hom_ext (Functor.LaxMonoidal.μ_natural_right (Compared.snd F) R f)
      associativity := fun P Q R =>
        InducedCategory.hom_ext (Functor.LaxMonoidal.associativity (Compared.snd F) P Q R)
      left_unitality := fun P =>
        InducedCategory.hom_ext (Functor.LaxMonoidal.left_unitality (Compared.snd F) P)
      right_unitality := fun P =>
        InducedCategory.hom_ext (Functor.LaxMonoidal.right_unitality (Compared.snd F) P) }

/-! ### A choice of objects -/

section Choice

variable {F} (ch : V → C) (ι : ∀ v, F.obj (ch v) ≅ v)

omit [MonoidalCategory C] [MonoidalCategory V] [F.Monoidal] in
/-- An object for every object of the target gives a functor to compared objects. -/
@[simps]
def chooseObjects : V ⥤ ComparedTarget F where
  obj v := ComparedObj.mk (ch v) v (ι v)
  map f := InducedCategory.homMk f

/-- The functor given by a choice of objects is monoidal, with identities of the target as
comparisons. -/
instance : (chooseObjects ch ι).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := InducedCategory.isoMk
        (show (𝟙_ (ComparedTarget F)).right ≅ ((chooseObjects ch ι).obj (𝟙_ V)).right from
          Iso.refl (𝟙_ V))
      μIso := fun v w => InducedCategory.isoMk
        (show ((chooseObjects ch ι).obj v ⊗ (chooseObjects ch ι).obj w).right ≅
            ((chooseObjects ch ι).obj (v ⊗ w)).right from Iso.refl (v ⊗ w))
      μIso_hom_natural_left := fun f w => InducedCategory.hom_ext
        ((Category.comp_id _).trans (Category.id_comp _).symm)
      μIso_hom_natural_right := fun w f => InducedCategory.hom_ext
        ((Category.comp_id _).trans (Category.id_comp _).symm)
      associativity := fun v w x => InducedCategory.hom_ext (by
        change 𝟙 (v ⊗ w) ▷ x ≫ 𝟙 _ ≫ (α_ v w x).hom = (α_ v w x).hom ≫ v ◁ 𝟙 (w ⊗ x) ≫ 𝟙 _
        simp)
      left_unitality := fun v => InducedCategory.hom_ext (by
        change (λ_ v).hom = 𝟙 (𝟙_ V) ▷ v ≫ 𝟙 _ ≫ (λ_ v).hom
        simp)
      right_unitality := fun v => InducedCategory.hom_ext (by
        change (ρ_ v).hom = v ◁ 𝟙 (𝟙_ V) ≫ 𝟙 _ ≫ (ρ_ v).hom
        simp) }

omit [MonoidalCategory C] [MonoidalCategory V] [F.Monoidal] in
/-- The functor given by a choice of objects is additive. -/
instance [Preadditive V] : (chooseObjects ch ι).Additive where
  map_add := InducedCategory.hom_ext rfl

omit [MonoidalCategory C] [MonoidalCategory V] [F.Monoidal] in
/-- The functor given by a choice of objects is linear. -/
instance {L : Type*} [Semiring L] [Preadditive V] [Linear L V] :
    (chooseObjects ch ι).Linear L where
  map_smul _ _ := InducedCategory.hom_ext rfl

/-- The functor given by a choice of objects is braided. -/
instance [BraidedCategory V] : (chooseObjects ch ι).Braided where
  braided v w := InducedCategory.hom_ext (by
    change 𝟙 _ ≫ (β_ v w).hom = (β_ v w).hom ≫ 𝟙 _
    simp)

end Choice

end Monoidal

/-! ### The map is a recolouring -/

variable [RightRigidCategory C] [RightRigidCategory V] [BraidedCategory C] [BraidedCategory V]
  [F.Braided]

/-- The map to the morphisms of the target is braided. -/
instance : (toTarget F).Braided where
  braided P Q := InducedCategory.hom_ext (Functor.LaxBraided.braided (F := Compared.snd F) P Q)

variable {F} in
/-- The map to the morphisms of the target is a recolouring. -/
theorem isRecolouring_toTarget {θ : 𝟭 C ≅ 𝟭 C} {θV : 𝟭 V ≅ 𝟭 V}
    (hF : ∀ X, F.map (θ.hom.app X) = θV.hom.app (F.obj X)) :
    LatticeConjectures.Skein.IsRecolouring (toTarget F) (Compared.twist F θ)
      (ComparedTarget.twist F θV) where
  obj_unit := rfl
  obj_tensor _ _ := rfl
  obj_dual _ := rfl
  map_ε := HEq.rfl
  map_μ _ _ := HEq.rfl
  map_coevaluation P := heq_of_eq (InducedCategory.hom_ext
    (eq_of_heq ((Compared.isRecolouring_snd hF).map_coevaluation P)))
  map_evaluation P := heq_of_eq (InducedCategory.hom_ext
    (eq_of_heq ((Compared.isRecolouring_snd hF).map_evaluation P)))
  map_twist P := InducedCategory.hom_ext ((Compared.isRecolouring_snd hF).map_twist P)

end StandardForms.SkeinBaseChange

end
