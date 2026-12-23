/-
Gauge transformations of constraints.
-/
import Mathlib.CategoryTheory.Monoidal.Transport
import Canon.Lemmas.Ocneanu.Constraint
import Canon.Lemmas.Ocneanu.GaugeSpace
import Canon.Lemmas.TensorCat.Functor

/-!
# Gauge transformations of constraints

A unit `u` of the algebra of gauges carries constraints `x` to constraints `y` with
`y.toChange = gaugeAct (u, u⁻¹, x.toChange)`, and the identity functor with the tensor
structure `u` is a tensor equivalence between the two monoidal categories.

The pentagon and the triangle identity of `y` are those of the monoidal structure induced on a
type synonym of `C` along the identity functor into `Twisted x`, with the components of `u⁻¹` as
the comparison isomorphisms (`CategoryTheory.Monoidal.induced`).
-/

namespace TensorCat.Ocneanu

open CategoryTheory MonoidalCategory

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

omit [Preadditive C] in
/-- Constraints are determined by their components. -/
theorem Constraint.toChange_injective :
    Function.Injective (Constraint.toChange (C := C)) := by
  intro x y h
  have ha : x.assoc = y.assoc := by
    funext X Y Z
    exact Iso.ext (congrArg (fun c : Change C => c.a X Y Z) h)
  have hl : x.leftUnitor = y.leftUnitor := by
    funext X
    exact Iso.ext (congrArg (fun c : Change C => c.l X) h)
  have hr : x.rightUnitor = y.rightUnitor := by
    funext X
    exact Iso.ext (congrArg (fun c : Change C => c.r X) h)
  cases x
  cases y
  cases ha
  cases hl
  cases hr
  rfl

namespace Gauge

/-- The component of a unit of the algebra of gauges at two objects, as an isomorphism. -/
def unitsMIso (u : (Gauge C)ˣ) (X Y : C) : X ⊗ Y ≅ X ⊗ Y where
  hom := (u : Gauge C).m X Y
  inv := ((u⁻¹ : (Gauge C)ˣ) : Gauge C).m X Y
  hom_inv_id := congrArg (fun g : Gauge C => g.m X Y) u.mul_inv
  inv_hom_id := congrArg (fun g : Gauge C => g.m X Y) u.inv_mul

/-- The component of a unit of the algebra of gauges at the unit object, as an isomorphism. -/
def unitsEIso (u : (Gauge C)ˣ) : 𝟙_ C ≅ 𝟙_ C where
  hom := (u : Gauge C).e
  inv := ((u⁻¹ : (Gauge C)ˣ) : Gauge C).e
  hom_inv_id := congrArg (fun g : Gauge C => g.e) u.mul_inv
  inv_hom_id := congrArg (fun g : Gauge C => g.e) u.inv_mul

omit [Preadditive C] in
/-- The components of a gauge commute with right whiskerings. -/
@[reassoc]
theorem whiskerRight_comp_m (g : Gauge C) {X X' : C} (f : X ⟶ X') (Y : C) :
    f ▷ Y ≫ g.m X' Y = g.m X Y ≫ f ▷ Y := by
  have h := g.m_naturality f (𝟙 Y)
  rwa [tensorHom_id] at h

omit [Preadditive C] in
/-- The components of a gauge commute with left whiskerings. -/
@[reassoc]
theorem whiskerLeft_comp_m (g : Gauge C) (X : C) {Y Y' : C} (f : Y ⟶ Y') :
    X ◁ f ≫ g.m X Y' = g.m X Y ≫ X ◁ f := by
  have h := g.m_naturality (𝟙 X) f
  rwa [id_tensorHom] at h

attribute [reassoc] Gauge.m_naturality

/-- The component at two objects of a unit of the algebra of gauges, followed by the component
of its inverse, is the identity. -/
theorem units_m_comp_inv_m (u : (Gauge C)ˣ) (X Y : C) :
    (u : Gauge C).m X Y ≫ ((u⁻¹ : (Gauge C)ˣ) : Gauge C).m X Y = 𝟙 (X ⊗ Y) :=
  (unitsMIso u X Y).hom_inv_id

/-- The component at two objects of the inverse of a unit of the algebra of gauges, followed by
the component of the unit, is the identity. -/
theorem units_inv_m_comp_m (u : (Gauge C)ˣ) (X Y : C) :
    ((u⁻¹ : (Gauge C)ˣ) : Gauge C).m X Y ≫ (u : Gauge C).m X Y = 𝟙 (X ⊗ Y) :=
  (unitsMIso u X Y).inv_hom_id

/-- Conjugation by a unit of the algebra of gauges fixes a left whiskering. -/
theorem units_conj_whiskerLeft (u : (Gauge C)ˣ) (X : C) {Y₁ Y₂ : C} (f : Y₁ ⟶ Y₂) :
    X ◁ f = (u : Gauge C).m X Y₁ ≫ X ◁ f ≫ ((u⁻¹ : (Gauge C)ˣ) : Gauge C).m X Y₂ := by
  rw [← Gauge.whiskerLeft_comp_m_assoc, units_m_comp_inv_m, Category.comp_id]

/-- Conjugation by a unit of the algebra of gauges fixes a right whiskering. -/
theorem units_conj_whiskerRight (u : (Gauge C)ˣ) {X₁ X₂ : C} (f : X₁ ⟶ X₂) (Y : C) :
    f ▷ Y = (u : Gauge C).m X₁ Y ≫ f ▷ Y ≫ ((u⁻¹ : (Gauge C)ˣ) : Gauge C).m X₂ Y := by
  rw [← Gauge.whiskerRight_comp_m_assoc, units_m_comp_inv_m, Category.comp_id]

/-- Conjugation by a unit of the algebra of gauges fixes a tensor product of morphisms. -/
theorem units_conj_tensorHom (u : (Gauge C)ˣ) {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    f ⊗ₘ g = (u : Gauge C).m X₁ X₂ ≫ (f ⊗ₘ g) ≫ ((u⁻¹ : (Gauge C)ˣ) : Gauge C).m Y₁ Y₂ := by
  rw [← Gauge.m_naturality_assoc, units_m_comp_inv_m, Category.comp_id]

/-- The associativity constraint twisted by a unit of the algebra of gauges, with the
comparison isomorphisms in the other order. -/
theorem units_twist_assoc (u : (Gauge C)ˣ) {X Y Z : C} (a : (X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z)) :
    (u : Gauge C).m X Y ▷ Z ≫ (u : Gauge C).m (X ⊗ Y) Z ≫ a ≫
        ((u⁻¹ : (Gauge C)ˣ) : Gauge C).m X (Y ⊗ Z) ≫ X ◁ ((u⁻¹ : (Gauge C)ˣ) : Gauge C).m Y Z =
      ((u : Gauge C).m (X ⊗ Y) Z ≫ ((u : Gauge C).m X Y ⊗ₘ 𝟙 Z)) ≫ a ≫
        (𝟙 X ⊗ₘ ((u⁻¹ : (Gauge C)ˣ) : Gauge C).m Y Z) ≫
          ((u⁻¹ : (Gauge C)ˣ) : Gauge C).m X (Y ⊗ Z) := by
  rw [tensorHom_id, id_tensorHom, ← Gauge.whiskerRight_comp_m, Gauge.whiskerLeft_comp_m]
  simp only [Category.assoc]

/-- The left unit constraint twisted by a unit of the algebra of gauges, with the comparison
isomorphisms in the other order. -/
theorem units_twist_leftUnitor (u : (Gauge C)ˣ) {X : C} (l : 𝟙_ C ⊗ X ⟶ X) :
    (u : Gauge C).e ▷ X ≫ (u : Gauge C).m (𝟙_ C) X ≫ l =
      ((u : Gauge C).m (𝟙_ C) X ≫ ((u : Gauge C).e ⊗ₘ 𝟙 X)) ≫ l := by
  rw [tensorHom_id, ← Gauge.whiskerRight_comp_m]
  simp only [Category.assoc]

/-- The right unit constraint twisted by a unit of the algebra of gauges, with the comparison
isomorphisms in the other order. -/
theorem units_twist_rightUnitor (u : (Gauge C)ˣ) {X : C} (r : X ⊗ 𝟙_ C ⟶ X) :
    X ◁ (u : Gauge C).e ≫ (u : Gauge C).m X (𝟙_ C) ≫ r =
      ((u : Gauge C).m X (𝟙_ C) ≫ (𝟙 X ⊗ₘ (u : Gauge C).e)) ≫ r := by
  rw [id_tensorHom, ← Gauge.whiskerLeft_comp_m]
  simp only [Category.assoc]

/-- The associativity constraint twisted by a unit of the algebra of gauges, followed by the
components of the unit, is the components of the unit followed by the constraint. -/
theorem units_twist_assoc_comp (u : (Gauge C)ˣ) {X Y Z : C} (a : (X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z)) :
    ((u : Gauge C).m X Y ▷ Z ≫ (u : Gauge C).m (X ⊗ Y) Z ≫ a ≫
        ((u⁻¹ : (Gauge C)ˣ) : Gauge C).m X (Y ⊗ Z) ≫ X ◁ ((u⁻¹ : (Gauge C)ˣ) : Gauge C).m Y Z) ≫
        X ◁ (u : Gauge C).m Y Z ≫ (u : Gauge C).m X (Y ⊗ Z) =
      (u : Gauge C).m X Y ▷ Z ≫ (u : Gauge C).m (X ⊗ Y) Z ≫ a := by
  simp only [Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, units_inv_m_comp_m,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, units_inv_m_comp_m, Category.comp_id]

end Gauge

/-- A copy of `C` that carries the tensor product of `C` and the constraints `x` twisted by the
unit `u`, before these are known to satisfy the pentagon and the triangle identity. -/
@[nolint unusedArguments]
def GaugeAux (_ : Constraint C) (_ : (Gauge C)ˣ) : Type u := C

namespace GaugeAux

variable (x : Constraint C) (u : (Gauge C)ˣ)

/-- The copy has the morphisms of `C`. -/
instance : Category.{v} (GaugeAux x u) := inferInstanceAs (Category.{v} C)

/-- The associativity constraint twisted by `u`. -/
def assoc (X Y Z : C) : (X ⊗ Y) ⊗ Z ≅ X ⊗ (Y ⊗ Z) :=
  whiskerRightIso (Gauge.unitsMIso u X Y) Z ≪≫ Gauge.unitsMIso u (X ⊗ Y) Z ≪≫ x.assoc X Y Z ≪≫
    (Gauge.unitsMIso u X (Y ⊗ Z)).symm ≪≫ (whiskerLeftIso X (Gauge.unitsMIso u Y Z)).symm

/-- The left unit constraint twisted by `u`. -/
def leftUnitor (X : C) : 𝟙_ C ⊗ X ≅ X :=
  whiskerRightIso (Gauge.unitsEIso u) X ≪≫ Gauge.unitsMIso u (𝟙_ C) X ≪≫ x.leftUnitor X

/-- The right unit constraint twisted by `u`. -/
def rightUnitor (X : C) : X ⊗ 𝟙_ C ≅ X :=
  whiskerLeftIso X (Gauge.unitsEIso u) ≪≫ Gauge.unitsMIso u X (𝟙_ C) ≪≫ x.rightUnitor X

/-- The copy has the tensor product and the unit object of `C`, and the twisted constraints. -/
instance : MonoidalCategoryStruct (GaugeAux x u) where
  tensorObj X Y := tensorObj (C := C) X Y
  whiskerLeft X _ _ f := whiskerLeft (C := C) X f
  whiskerRight f Y := whiskerRight (C := C) f Y
  tensorHom f g := tensorHom (C := C) f g
  tensorUnit := 𝟙_ C
  associator X Y Z := assoc x u X Y Z
  leftUnitor X := leftUnitor x u X
  rightUnitor X := rightUnitor x u X

/-- The identity functor from the copy to `C` with the constraints `x`. -/
def toTwisted : GaugeAux x u ⥤ Twisted x where
  obj X := X
  map f := f

/-- The identity functor from the copy is faithful. -/
instance : (toTwisted x u).Faithful := ⟨fun h => h⟩

/-- The identity functor preserves the operations, through the components of `u⁻¹`. -/
def inducingData : Monoidal.InducingFunctorData (toTwisted x u) where
  μIso X Y := (Gauge.unitsMIso u X Y).symm
  whiskerLeft_eq X _ _ f := Gauge.units_conj_whiskerLeft u X f
  whiskerRight_eq f Y := Gauge.units_conj_whiskerRight u f Y
  tensorHom_eq f g := Gauge.units_conj_tensorHom u f g
  εIso := (Gauge.unitsEIso u).symm
  associator_eq X Y Z := Gauge.units_twist_assoc u (x.assoc X Y Z).hom
  leftUnitor_eq X := Gauge.units_twist_leftUnitor u (x.leftUnitor X).hom
  rightUnitor_eq X := Gauge.units_twist_rightUnitor u (x.rightUnitor X).hom

/-- The copy is a monoidal category: the laws are induced along the identity functor. -/
instance : MonoidalCategory (GaugeAux x u) :=
  Monoidal.induced (toTwisted x u) (inducingData x u)

end GaugeAux

/-- The constraints `x` twisted by a unit `u` of the algebra of gauges: the associativity
constraint `u.m X Y ▷ Z ≫ u.m (X ⊗ Y) Z ≫ x.assoc X Y Z ≫ u⁻¹.m X (Y ⊗ Z) ≫ X ◁ u⁻¹.m Y Z` and the
unit constraints `u.e ▷ X ≫ u.m 𝟙 X ≫ x.leftUnitor X` and `X ◁ u.e ≫ u.m X 𝟙 ≫ x.rightUnitor X`. -/
def Constraint.gaugeTwist (x : Constraint C) (u : (Gauge C)ˣ) : Constraint C where
  assoc := GaugeAux.assoc x u
  leftUnitor := GaugeAux.leftUnitor x u
  rightUnitor := GaugeAux.rightUnitor x u
  assoc_naturality f₁ f₂ f₃ :=
    (gaugeAct ((u : Gauge C), ((u⁻¹ : (Gauge C)ˣ) : Gauge C), x.toChange)).a_naturality f₁ f₂ f₃
  leftUnitor_naturality f :=
    (gaugeAct ((u : Gauge C), ((u⁻¹ : (Gauge C)ˣ) : Gauge C), x.toChange)).l_naturality f
  rightUnitor_naturality f :=
    (gaugeAct ((u : Gauge C), ((u⁻¹ : (Gauge C)ˣ) : Gauge C), x.toChange)).r_naturality f
  pentagon W X Y Z := MonoidalCategory.pentagon (C := GaugeAux x u) W X Y Z
  triangle X Y := MonoidalCategory.triangle (C := GaugeAux x u) X Y

namespace Constraint

variable (x : Constraint C) (u : (Gauge C)ˣ)

/-- The identity functor from `C` with the constraints `x` to `C` with the constraints twisted
by `u`. -/
def twistFunctor : Twisted x ⥤ Twisted (x.gaugeTwist u) where
  obj X := X
  map f := f

/-- The identity functor to the twisted constraints is faithful. -/
instance : (twistFunctor x u).Faithful := ⟨fun h => h⟩

/-- The identity functor to the twisted constraints is full. -/
instance : (twistFunctor x u).Full := ⟨fun f => ⟨f, rfl⟩⟩

/-- The identity functor to the twisted constraints is essentially surjective. -/
instance : (twistFunctor x u).EssSurj := ⟨fun Y => ⟨Y, ⟨Iso.refl _⟩⟩⟩

/-- The identity functor to the twisted constraints is an equivalence of categories. -/
instance : (twistFunctor x u).IsEquivalence where

/-- The identity functor to the twisted constraints is additive. -/
instance : (twistFunctor x u).Additive := ⟨rfl⟩

/-- The identity functor to the twisted constraints is linear. -/
instance (k : Type w) [Field k] [Linear k C] : (twistFunctor x u).Linear k := ⟨fun _ _ => rfl⟩

/-- The tensor structure of the identity functor: the components of `u`. -/
def twistCoreMonoidal : (twistFunctor x u).CoreMonoidal where
  εIso := Gauge.unitsEIso (C := C) u
  μIso X Y := Gauge.unitsMIso (C := C) u X Y
  μIso_hom_natural_left f X' := Gauge.whiskerRight_comp_m (C := C) (u : Gauge C) f X'
  μIso_hom_natural_right X' f := Gauge.whiskerLeft_comp_m (C := C) (u : Gauge C) X' f
  associativity X Y Z := (Gauge.units_twist_assoc_comp (C := C) u (x.assoc X Y Z).hom).symm
  left_unitality _ := rfl
  right_unitality _ := rfl

/-- The identity functor to the twisted constraints is monoidal, with the components of `u` as its
tensor structure. -/
instance : (twistFunctor x u).Monoidal := (twistCoreMonoidal x u).toMonoidal

end Constraint

/-- **Gauge transformations**.  For constraints `x` and a unit `u` of the
algebra of gauges, the family `gaugeAct (u, u⁻¹, x)` is again a system of constraints, and the
two monoidal categories are tensor equivalent. -/
theorem exists_constraint_gaugeAct (k : Type w) [Field k] [Linear k C] (x : Constraint C)
    (u : (Gauge C)ˣ) :
    ∃ y : Constraint C,
      y.toChange = gaugeAct ((u : Gauge C), ((u⁻¹ : (Gauge C)ˣ) : Gauge C), x.toChange) ∧
      IsTensorEquivalent k (Twisted x) (Twisted y) :=
  ⟨x.gaugeTwist u, rfl, Constraint.twistFunctor x u, inferInstance,
    IsTensorFunctor.of_isEquivalence _, inferInstance⟩

end TensorCat.Ocneanu
