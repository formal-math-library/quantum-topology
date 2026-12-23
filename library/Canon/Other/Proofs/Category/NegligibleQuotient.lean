import Canon.Other.Proofs.Category.Pivotal
import Canon.Other.Proofs.Lemmas.Category.Pivotal.Negligible
import Mathlib.CategoryTheory.Quotient.Linear
import Mathlib.CategoryTheory.Quotient.Preadditive
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The quotient of a spherical category by its negligible morphisms

`NegligibleQuotient C` has the objects of `C`; two morphisms are identified when their difference
is negligible. The quotient functor carries the preadditive, linear, monoidal and rigid structures
of `C` over to it; the pivotal structure is in `Canon.Category.NegligibleQuotient.Pivotal`.
-/

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon

universe v u w

variable (C : Type u) [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategory C]

/-- The relation modulo the negligible morphisms: two parallel morphisms are related when their
difference is negligible.

-/
def negligibleRel : HomRel C := fun _ _ f g => IsNegligible (f - g)

/-- The quotient category `C/J` by the negligible morphisms: the objects of `C`, with morphisms
identified when their difference is negligible. It is Mathlib's quotient by that relation, that
is, by the congruence that the relation generates.

-/
abbrev NegligibleQuotient : Type u := CategoryTheory.Quotient (negligibleRel C)

namespace NegligibleQuotient

/-- Classes of morphisms compose as their representatives do. -/
instance instCategory : Category (NegligibleQuotient C) := CategoryTheory.Quotient.category _

/-- The quotient functor from `C` to `C/J`: it is the identity on objects and sends a morphism to
its class.

-/
abbrev functor : C ⥤ NegligibleQuotient C := CategoryTheory.Quotient.functor _

variable [MonoidalPreadditive C]

section Rel

variable {C}

/-- The relation is reflexive. -/
lemma rel_refl {X Y : C} (f : X ⟶ Y) : negligibleRel C f f := by
  simpa [negligibleRel] using IsNegligible.zero

/-- The relation is symmetric. -/
lemma rel_symm {X Y : C} {f g : X ⟶ Y} (h : negligibleRel C f g) : negligibleRel C g f := by
  simpa [negligibleRel, neg_sub] using IsNegligible.neg h

/-- The relation is transitive. -/
lemma rel_trans {X Y : C} {f g g' : X ⟶ Y} (h : negligibleRel C f g)
    (h' : negligibleRel C g g') : negligibleRel C f g' := by
  simpa [negligibleRel] using IsNegligible.add h h'

omit [MonoidalPreadditive C] in
/-- The relation is stable under composition on the left. -/
lemma rel_comp_left {X Y Z : C} (f : X ⟶ Y) {g g' : Y ⟶ Z} (h : negligibleRel C g g') :
    negligibleRel C (f ≫ g) (f ≫ g') := by
  show IsNegligible (f ≫ g - f ≫ g')
  rw [← Preadditive.comp_sub]
  exact IsNegligible.comp_left h f

omit [MonoidalPreadditive C] in
/-- The relation is stable under composition on the right. -/
lemma rel_comp_right {X Y Z : C} {f f' : X ⟶ Y} (h : negligibleRel C f f') (g : Y ⟶ Z) :
    negligibleRel C (f ≫ g) (f' ≫ g) := by
  show IsNegligible (f ≫ g - f' ≫ g)
  rw [← Preadditive.sub_comp]
  exact IsNegligible.comp_right h g

/-- The relation is stable under addition. -/
lemma rel_add {X Y : C} {f₁ f₂ g₁ g₂ : X ⟶ Y} (h : negligibleRel C f₁ f₂)
    (h' : negligibleRel C g₁ g₂) : negligibleRel C (f₁ + g₁) (f₂ + g₂) := by
  show IsNegligible (f₁ + g₁ - (f₂ + g₂))
  rw [add_sub_add_comm]
  exact IsNegligible.add h h'

/-- The relation is stable under scalars. -/
lemma rel_smul {k : Type w} [Semiring k] [Linear k C] [MonoidalLinear k C] (a : k) {X Y : C}
    {f g : X ⟶ Y} (h : negligibleRel C f g) : negligibleRel C (a • f) (a • g) := by
  show IsNegligible (a • f - a • g)
  rw [← smul_sub]
  exact IsNegligible.smul h a

variable [IsSpherical C]

/-- The relation is stable under tensoring with an object on the left. -/
lemma rel_whiskerLeft (Z : C) {X Y : C} {f g : X ⟶ Y} (h : negligibleRel C f g) :
    negligibleRel C (Z ◁ f) (Z ◁ g) := by
  show IsNegligible (Z ◁ f - Z ◁ g)
  rw [show Z ◁ f - Z ◁ g = Z ◁ (f - g) by
    rw [sub_eq_iff_eq_add, ← MonoidalPreadditive.whiskerLeft_add, sub_add_cancel]]
  exact IsNegligible.whiskerLeft h _

omit [IsSpherical C] in
/-- The relation is stable under tensoring with an object on the right. -/
lemma rel_whiskerRight (Z : C) {X Y : C} {f g : X ⟶ Y} (h : negligibleRel C f g) :
    negligibleRel C (f ▷ Z) (g ▷ Z) := by
  show IsNegligible (f ▷ Z - g ▷ Z)
  rw [show f ▷ Z - g ▷ Z = (f - g) ▷ Z by
    rw [sub_eq_iff_eq_add, ← MonoidalPreadditive.add_whiskerRight, sub_add_cancel]]
  exact IsNegligible.whiskerRight h _

end Rel

instance instCongruence : Congruence (negligibleRel C) where
  comp_left f _ _ h := rel_comp_left f h
  comp_right g h := rel_comp_right h g
  equivalence := ⟨rel_refl, rel_symm, rel_trans⟩

variable {C} in
/-- Two morphisms have the same class exactly when their difference is negligible. -/
lemma map_eq_map_iff {X Y : C} (f g : X ⟶ Y) :
    (functor C).map f = (functor C).map g ↔ IsNegligible (f - g) :=
  CategoryTheory.Quotient.functor_map_eq_iff _ f g

/-- The induced additive structure of `C/J`: the sum of two classes is the class of the sum of
representatives. -/
instance instPreadditive : Preadditive (NegligibleQuotient C) :=
  CategoryTheory.Quotient.preadditive _ fun _ _ _ _ _ _ h h' =>
    rel_add h h'

instance instAdditive : (functor C).Additive :=
  CategoryTheory.Quotient.functor_additive _ _

section Linear

variable (k : Type w) [Semiring k] [Linear k C] [MonoidalLinear k C]

/-- The induced linear structure of `C/J`: a scalar times a class is the class of the scalar times
a representative. -/
instance instLinear : Linear k (NegligibleQuotient C) :=
  CategoryTheory.Quotient.linear k _ fun a _ _ _ _ h => rel_smul a h

lemma map_smul {X Y : C} (c : k) (f : X ⟶ Y) :
    (functor C).map (c • f) = c • (functor C).map f :=
  rfl

end Linear

variable [IsSpherical C]

/-- The tensor product of classes is the class of the tensor product; unit object, associator and
unitors are those of `C`.

-/
instance instMonoidalCategory : MonoidalCategory (NegligibleQuotient C) where
  tensorObj X Y := ⟨X.as ⊗ Y.as⟩
  tensorUnit := ⟨𝟙_ C⟩
  whiskerLeft X {_ _} f :=
    Quot.liftOn f (fun f => (functor C).map (X.as ◁ f)) fun f g h =>
      CategoryTheory.Quotient.sound _
        (rel_whiskerLeft _ (HomRel.compClosure_iff_self _ f g |>.1 h))
  whiskerRight {_ _} f X :=
    Quot.liftOn f (fun f => (functor C).map (f ▷ X.as)) fun f g h =>
      CategoryTheory.Quotient.sound _
        (rel_whiskerRight _ (HomRel.compClosure_iff_self _ f g |>.1 h))
  associator X Y Z := (functor C).mapIso (α_ X.as Y.as Z.as)
  leftUnitor X := (functor C).mapIso (λ_ X.as)
  rightUnitor X := (functor C).mapIso (ρ_ X.as)
  tensorHom_def _ _ := rfl
  id_tensorHom_id X Y :=
    congrArg (functor C).map (show 𝟙 X.as ▷ Y.as ≫ X.as ◁ 𝟙 Y.as = 𝟙 (X.as ⊗ Y.as) by simp)
  tensorHom_comp_tensorHom := by
    rintro _ _ _ _ _ _ ⟨f₁⟩ ⟨f₂⟩ ⟨g₁⟩ ⟨g₂⟩
    exact congrArg (functor C).map (by simp [whisker_exchange_assoc])
  whiskerLeft_id X Y := congrArg (functor C).map (MonoidalCategory.whiskerLeft_id X.as Y.as)
  id_whiskerRight X Y := congrArg (functor C).map (id_whiskerRight X.as Y.as)
  associator_naturality := by
    rintro _ _ _ _ _ _ ⟨f₁⟩ ⟨f₂⟩ ⟨f₃⟩
    exact congrArg (functor C).map (by simp)
  leftUnitor_naturality := by
    rintro _ _ ⟨f⟩
    exact congrArg (functor C).map (leftUnitor_naturality f)
  rightUnitor_naturality := by
    rintro _ _ ⟨f⟩
    exact congrArg (functor C).map (rightUnitor_naturality f)
  pentagon W X Y Z := congrArg (functor C).map (pentagon W.as X.as Y.as Z.as)
  triangle X Y := congrArg (functor C).map (triangle X.as Y.as)

/-- Tensoring with an object on the left sends the zero class to zero. -/
lemma whiskerLeft_map_zero (X : NegligibleQuotient C) {Y Z : NegligibleQuotient C} :
    X ◁ (0 : Y ⟶ Z) = 0 :=
  congrArg (functor C).map MonoidalPreadditive.whiskerLeft_zero

/-- Tensoring with an object on the right sends the zero class to zero. -/
lemma map_zero_whiskerRight (X : NegligibleQuotient C) {Y Z : NegligibleQuotient C} :
    (0 : Y ⟶ Z) ▷ X = 0 :=
  congrArg (functor C).map MonoidalPreadditive.zero_whiskerRight

/-- Tensoring classes with an object on the left is additive. -/
lemma whiskerLeft_map_add (X : NegligibleQuotient C) {Y Z : NegligibleQuotient C} (f g : Y ⟶ Z) :
    X ◁ (f + g) = X ◁ f + X ◁ g := by
  obtain ⟨f⟩ := f
  obtain ⟨g⟩ := g
  exact congrArg (functor C).map (MonoidalPreadditive.whiskerLeft_add f g)

/-- Tensoring classes with an object on the right is additive. -/
lemma map_add_whiskerRight (X : NegligibleQuotient C) {Y Z : NegligibleQuotient C} (f g : Y ⟶ Z) :
    (f + g) ▷ X = f ▷ X + g ▷ X := by
  obtain ⟨f⟩ := f
  obtain ⟨g⟩ := g
  exact congrArg (functor C).map (MonoidalPreadditive.add_whiskerRight f g)

instance instMonoidalPreadditive : MonoidalPreadditive (NegligibleQuotient C) where
  whiskerLeft_zero := whiskerLeft_map_zero C _
  zero_whiskerRight := map_zero_whiskerRight C _
  whiskerLeft_add := whiskerLeft_map_add C _
  add_whiskerRight := map_add_whiskerRight C _

/-- Tensoring classes with an object on the left commutes with scalars. -/
lemma whiskerLeft_map_smul {k : Type w} [Semiring k] [Linear k C] [MonoidalLinear k C]
    (X : NegligibleQuotient C) {Y Z : NegligibleQuotient C} (c : k) (f : Y ⟶ Z) :
    X ◁ (c • f) = c • (X ◁ f) := by
  obtain ⟨f⟩ := f
  exact congrArg (functor C).map (MonoidalLinear.whiskerLeft_smul X.as c f)

/-- Tensoring classes with an object on the right commutes with scalars. -/
lemma map_smul_whiskerRight {k : Type w} [Semiring k] [Linear k C] [MonoidalLinear k C]
    (X : NegligibleQuotient C) {Y Z : NegligibleQuotient C} (c : k) (f : Y ⟶ Z) :
    (c • f) ▷ X = c • (f ▷ X) := by
  obtain ⟨f⟩ := f
  exact congrArg (functor C).map (MonoidalLinear.smul_whiskerRight c f X.as)

instance instMonoidalLinear (k : Type w) [Semiring k] [Linear k C] [MonoidalLinear k C] :
    MonoidalLinear k (NegligibleQuotient C) where
  whiskerLeft_smul X _ _ c f := whiskerLeft_map_smul C X c f
  smul_whiskerRight c _ _ f X := map_smul_whiskerRight C X c f

/-- The classes of coevaluation and evaluation satisfy the first zigzag identity. -/
lemma map_coevaluation_evaluation (X : NegligibleQuotient C) :
    (⟨X.asᘁ⟩ : NegligibleQuotient C) ◁ (functor C).map (η_ X.as X.asᘁ) ≫
        (α_ (⟨X.asᘁ⟩ : NegligibleQuotient C) X ⟨X.asᘁ⟩).inv ≫
          (functor C).map (ε_ X.as X.asᘁ) ▷ (⟨X.asᘁ⟩ : NegligibleQuotient C) =
      (ρ_ (⟨X.asᘁ⟩ : NegligibleQuotient C)).hom ≫ (λ_ (⟨X.asᘁ⟩ : NegligibleQuotient C)).inv :=
  congrArg (functor C).map (coevaluation_evaluation X.as X.asᘁ)

/-- The classes of coevaluation and evaluation satisfy the second zigzag identity. -/
lemma map_evaluation_coevaluation (X : NegligibleQuotient C) :
    (functor C).map (η_ X.as X.asᘁ) ▷ X ≫ (α_ X ⟨X.asᘁ⟩ X).hom ≫
        X ◁ (functor C).map (ε_ X.as X.asᘁ) =
      (λ_ X).hom ≫ (ρ_ X).inv :=
  congrArg (functor C).map (evaluation_coevaluation X.as X.asᘁ)

/-- The right dual of an object is its right dual in `C`, with the classes of evaluation and
coevaluation.

-/
instance instRightRigidCategory : RightRigidCategory (NegligibleQuotient C) where
  rightDual X :=
    { rightDual := ⟨X.asᘁ⟩
      exact :=
        { coevaluation' := (functor C).map (η_ X.as X.asᘁ)
          evaluation' := (functor C).map (ε_ X.as X.asᘁ)
          coevaluation_evaluation' := map_coevaluation_evaluation C X
          evaluation_coevaluation' := map_evaluation_coevaluation C X } }

end NegligibleQuotient

end Canon
