import Canon.HigherFusion.FusionTwo.Classification.WeakEquivalence
import Canon.Lemmas.ShortProofs.WittVertices.PositiveWords

/-!
# The delooping on positive words

The positive words of a braided multifusion category are the 1-morphisms of a linear Gray monoid
with the braiding as interchange.

## Main definition

* `ShortProofs.HigherFusion.WittVertices.positiveGray C k`: the linear Gray monoid.

## Main results

* `ShortProofs.HigherFusion.WittVertices.hasAdjoints_positive`: its 1-morphisms have adjoints.
-/

universe w u

open CategoryTheory Bicategory MonoidalCategory DouglasReutter HigherFusion

namespace ShortProofs.HigherFusion.WittVertices

variable (C : Type u) [Category.{u} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The type of the only object of the 2-category of positive words of `C`. -/
structure PositiveDeloop (C : Type u) : Type u where

namespace PositiveDeloop

instance : Bicategory.{u, u} (PositiveDeloop C) where
  Hom _ _ := PositiveWord C
  id _ := 𝟙_ (PositiveWord C)
  comp X Y := MonoidalCategory.tensorObj X Y
  whiskerLeft X _ _ f := MonoidalCategoryStruct.whiskerLeft X f
  whiskerRight f Z := MonoidalCategoryStruct.whiskerRight f Z
  associator X Y Z := MonoidalCategoryStruct.associator X Y Z
  leftUnitor X := MonoidalCategoryStruct.leftUnitor X
  rightUnitor X := MonoidalCategoryStruct.rightUnitor X
  whisker_exchange := MonoidalCategory.whisker_exchange

/-- The letters of a 1-morphism. -/
def letters {a b : PositiveDeloop C} (f : a ⟶ b) : List (C × Bool) :=
  SignedWord.letters (ObjectProperty.FullSubcategory.obj (P := positive C) f)

/-- A 1-morphism is determined by its letters. -/
theorem hom_eq_of_letters_eq {a b : PositiveDeloop C} {f g : a ⟶ b}
    (h : letters C f = letters C g) : f = g :=
  ObjectProperty.FullSubcategory.ext (SignedWord.ext h)

instance : Bicategory.Strict (PositiveDeloop C) where
  id_comp f := hom_eq_of_letters_eq C (List.nil_append (letters C f))
  comp_id f := hom_eq_of_letters_eq C (List.append_nil (letters C f))
  assoc f g h := hom_eq_of_letters_eq C
    (List.append_assoc (letters C f) (letters C g) (letters C h))
  leftUnitor_eqToIso f := Iso.ext ((positive C).ι.map_injective
    ((eqToHom_map (positive C).ι
      (hom_eq_of_letters_eq C (List.nil_append (letters C f)) : 𝟙 _ ≫ f = f)).symm))
  rightUnitor_eqToIso f := Iso.ext ((positive C).ι.map_injective
    ((eqToHom_map (positive C).ι
      (hom_eq_of_letters_eq C (List.append_nil (letters C f)) : f ≫ 𝟙 _ = f)).symm))
  associator_eqToIso f g h := Iso.ext ((positive C).ι.map_injective
    ((eqToHom_map (positive C).ι
      (hom_eq_of_letters_eq C
        (List.append_assoc (letters C f) (letters C g) (letters C h)) :
          (f ≫ g) ≫ h = f ≫ g ≫ h)).symm))

variable [Preadditive C]

instance (a b : PositiveDeloop C) : Preadditive (a ⟶ b) :=
  (inferInstance : Preadditive (PositiveWord C))

variable {k : Type w} [Field k] [Linear k C]

instance (a b : PositiveDeloop C) : Linear k (a ⟶ b) :=
  (inferInstance : Linear k (PositiveWord C))

end PositiveDeloop

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [TensorCat.IsMultifusion k C]

/-- The linear 2-category with one object whose 1-morphisms are the positive words of `C`. -/
def positiveTwoCat : LinearTwoCat.{w, u} k where
  Obj := PositiveDeloop C
  locallyLinear :=
    haveI := isMultifusion_positiveWord C k
    haveI := TensorCat.IsMultitensor.monoidalPreadditiveB (k := k) (C := PositiveWord C)
    haveI := TensorCat.IsMultitensor.monoidalLinear (k := k) (C := PositiveWord C)
    { homFinite := fun _ _ => ⟨fun X Y =>
        TensorCat.IsLocallyFinite.finite_hom (k := k) (C := PositiveWord C) X Y⟩
      whiskerLeft_add := @fun _ _ _ f _ _ η θ =>
        MonoidalPreadditive.whiskerLeft_add (C := PositiveWord C) (X := f) η θ
      whiskerLeft_smul := @fun _ _ _ f _ _ r η =>
        MonoidalLinear.whiskerLeft_smul (C := PositiveWord C) f r η
      add_whiskerRight := @fun _ _ _ _ _ η θ h =>
        MonoidalPreadditive.add_whiskerRight (C := PositiveWord C) (X := h) η θ
      smul_whiskerRight := @fun _ _ _ _ _ r η h =>
        MonoidalLinear.smul_whiskerRight (C := PositiveWord C) r η h }

/-- Tensoring with the only object, the identity 2-functor. -/
def positiveTensorWith (f : positiveTwoCat C k → positiveTwoCat C k) :
    LinearTwoFun (positiveTwoCat C k) (positiveTwoCat C k) f where
  map _ _ := 𝟭 (PositiveWord C)
  linear x y := ⟨inferInstanceAs (𝟭 (x ⟶ y)).Additive, inferInstanceAs ((𝟭 (x ⟶ y)).Linear k)⟩
  map_id _ := rfl
  map_comp _ _ := rfl
  map_whiskerLeft _ _ _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
  map_whiskerRight _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The 1-morphisms of the 2-category of positive words have both adjoints. -/
theorem hasAdjoints_positiveTwoCat {x y : positiveTwoCat C k} (f : x ⟶ y) : HasAdjoints f := by
  have := isMultifusion_positiveWord C k
  let r := (TensorCat.IsMultitensor.rigid (k := k) (C := PositiveWord C)).some
  have key : ∀ {a b : PositiveDeloop C} (g : a ⟶ b) (h : b ⟶ a)
      (_ : ExactPairing (C := PositiveWord C) g h), Nonempty (Bicategory.Adjunction g h) :=
    fun {a b} g h p => ⟨
      { unit := @ExactPairing.coevaluation (PositiveWord C) _ _ g h p
        counit := @ExactPairing.evaluation (PositiveWord C) _ _ g h p
        left_triangle := by
          have e := @ExactPairing.evaluation_coevaluation (PositiveWord C) _ _ g h p
          simp only [Bicategory.leftZigzag, bicategoricalComp, BicategoricalCoherence.iso,
            Iso.trans_hom, Iso.refl_hom, Bicategory.whiskerRightIso_hom, Category.comp_id,
            Bicategory.id_whiskerRight]
          exact e
        right_triangle := by
          have e := @ExactPairing.coevaluation_evaluation (PositiveWord C) _ _ g h p
          simp only [Bicategory.rightZigzag, bicategoricalComp, BicategoricalCoherence.iso,
            Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom,
            Category.id_comp, Bicategory.id_whiskerRight]
          exact e }⟩
  let g : PositiveWord C := f
  exact ⟨⟨(gᘁ : PositiveWord C), key f _ (inferInstanceAs (ExactPairing g (gᘁ)))⟩,
    (ᘁg : PositiveWord C), key _ f (inferInstanceAs (ExactPairing (ᘁg) g))⟩

variable [BraidedCategory C]

/-- The delooping of a braided multifusion category on positive words. -/
noncomputable def positiveGray : LinearGrayCat.{w, u} k (Fin 1) where
  hom _ _ := positiveTwoCat C k
  unit _ := ⟨⟩
  tensor _ _ := ⟨⟩
  tensor_assoc _ _ _ := rfl
  unit_tensor _ := rfl
  tensor_unit _ := rfl
  left _ := positiveTensorWith C k _
  right _ := positiveTensorWith C k _
  left_unit _ _ := HEq.rfl
  right_unit _ _ := HEq.rfl
  left_tensor _ _ _ _ := HEq.rfl
  right_tensor _ _ _ _ := HEq.rfl
  left_right _ _ _ _ := HEq.rfl
  interchange f g := (BraidedCategory.braiding (C := PositiveWord C) g f).symm
  interchange_natural_left η g :=
    BraidedCategory.braiding_inv_naturality_left (C := PositiveWord C) η g
  interchange_natural_right f _ _ θ :=
    BraidedCategory.braiding_inv_naturality_right (C := PositiveWord C) f θ
  interchange_comp_left f f' g := by
    refine (BraidedCategory.braiding_tensor_right_inv (C := PositiveWord C) g f f').trans ?_
    exact ((Category.id_comp _).trans (congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
      (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.comp_id _)))))).symm
  interchange_comp_right f g g' := by
    refine (BraidedCategory.braiding_tensor_left_inv (C := PositiveWord C) g g' f).trans ?_
    exact ((Category.id_comp _).trans (congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
      (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.comp_id _)))))).symm
  left_interchange _ _ _ _ _ _ _ := HEq.rfl
  right_interchange _ _ _ _ _ _ _ := HEq.rfl
  middle_interchange _ _ _ _ _ _ _ := HEq.rfl

/-- The 1-morphisms of the delooping on positive words have both adjoints. -/
theorem hasAdjoints_positive {i j : Fin 1} {x y : (positiveGray C k).hom i j} (f : x ⟶ y) :
    HasAdjoints f :=
  hasAdjoints_positiveTwoCat C k f

/-- The only object of the delooping on positive words is its own dual. -/
theorem hasDuals_positive : (positiveGray C k).HasDuals := by
  intro i j x
  have h : ∀ {i j : Fin 1} (x : (positiveGray C k).hom i j) (y : (positiveGray C k).hom j i),
      (positiveGray C k).IsDualPair x y := fun x y => by
    refine ⟨𝟙 (⟨⟩ : PositiveDeloop C), 𝟙 (⟨⟩ : PositiveDeloop C), ⟨eqToIso ?_⟩,
      ⟨eqToIso ?_⟩⟩ <;>
    exact PositiveDeloop.hom_eq_of_letters_eq C (by rfl)
  exact ⟨⟨(positiveGray C k).unit 0, h _ _⟩, (positiveGray C k).unit 0, h _ _⟩

end ShortProofs.HigherFusion.WittVertices
