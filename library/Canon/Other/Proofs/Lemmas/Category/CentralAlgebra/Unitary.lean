import Canon.Other.Proofs.Lemmas.Category.CentralAlgebra.Linear
import Canon.Other.Proofs.Lemmas.Category.Unitary.Karoubi

/-!
# Unitary free modules

Let the half-braiding of a central algebra `A` be unitary and let `s` be an automorphism of `A`
commuting with it. With `κ = s ≫ s†`, the comultiplication `κ ≫ μ† ≫ κ⁻¹ ▷ A` is an adjoint of
the multiplication. When some pairing turns it back into the multiplication, the conjugates
`(Y ◁ κ) ≫ f† ≫ (X ◁ κ⁻¹)` of module maps are module maps and make the free modules a unitary
category, with definite sums of `f ≫ f†` when the category has them.
-/

noncomputable section

open CategoryTheory MonoidalCategory ComplexConjugate

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]

namespace MonoidalUnitaryStructure

variable (U : MonoidalUnitaryStructure C)

/-- The dagger of a left whiskering. -/
theorem dagger_leftWhiskering (X : C) {Y Z : C} (f : Y ⟶ Z) :
    U.dagger (X ◁ f) = X ◁ U.dagger f := by
  rw [← id_tensorHom, U.dagger_tensorHom, U.dagger_one, id_tensorHom]

/-- The dagger of a right whiskering. -/
theorem dagger_rightWhiskering {Y Z : C} (f : Y ⟶ Z) (X : C) :
    U.dagger (f ▷ X) = U.dagger f ▷ X := by
  rw [← tensorHom_id, U.dagger_tensorHom, U.dagger_one, tensorHom_id]

/-- The dagger of an inverse associator. -/
theorem dagger_associator_inverse (X Y Z : C) : U.dagger (α_ X Y Z).inv = (α_ X Y Z).hom := by
  rw [← U.dagger_associator, U.dagger_dagger]

end MonoidalUnitaryStructure

variable (U : MonoidalUnitaryStructure C) (A : Center C) [MonObj A]

open CentralAlgebra

/-- An automorphism and a pairing by which the adjoints of maps of free modules are module maps. -/
structure CentralAlgebra.AdjointData where
  /-- The half-braiding is unitary. -/
  dagger_halfBraiding : ∀ X : C, U.dagger (A.2.β X).hom = (A.2.β X).inv
  /-- The automorphism. -/
  scale : A.1 ≅ A.1
  /-- The automorphism commutes with the half-braiding. -/
  scale_halfBraiding : ∀ X : C, scale.hom ▷ X ≫ (A.2.β X).hom = (A.2.β X).hom ≫ X ◁ scale.hom
  /-- The pairing. -/
  pairing : A.1 ⊗ A.1 ⟶ 𝟙_ C
  /-- The pairing turns the adjoint of the multiplication back into the multiplication. -/
  mul_eq : mul A = ((scale.hom ≫ U.dagger scale.hom) ≫ U.dagger (mul A) ≫
      (U.dagger scale.inv ≫ scale.inv) ▷ A.1) ▷ A.1 ≫ (α_ A.1 A.1 A.1).hom ≫
        A.1 ◁ pairing ≫ (ρ_ A.1).hom

namespace CentralAlgebra.AdjointData

variable {U A} (D : AdjointData U A)

/-- The positive automorphism `s ≫ s†`. -/
def weight : A.1 ≅ A.1 where
  hom := D.scale.hom ≫ U.dagger D.scale.hom
  inv := U.dagger D.scale.inv ≫ D.scale.inv
  hom_inv_id := by
    rw [Category.assoc, ← reassoc_of% U.dagger_comp, D.scale.inv_hom_id, U.dagger_one,
      Category.id_comp, D.scale.hom_inv_id]
  inv_hom_id := by
    rw [Category.assoc, D.scale.inv_hom_id_assoc, ← U.dagger_comp, D.scale.hom_inv_id, U.dagger_one]

/-- The weight is self-adjoint. -/
theorem dagger_weight : U.dagger D.weight.hom = D.weight.hom := by
  simp [weight, U.dagger_comp, U.dagger_dagger]

/-- The inverse weight is self-adjoint. -/
theorem dagger_weight_inv : U.dagger D.weight.inv = D.weight.inv := by
  simp [weight, U.dagger_comp, U.dagger_dagger]

/-- The weight commutes with the half-braiding. -/
@[reassoc]
theorem weight_halfBraiding (X : C) :
    D.weight.hom ▷ X ≫ (A.2.β X).hom = (A.2.β X).hom ≫ X ◁ D.weight.hom := by
  have h := congrArg U.dagger (D.scale_halfBraiding X)
  simp only [U.dagger_comp, D.dagger_halfBraiding, U.dagger_rightWhiskering,
    U.dagger_leftWhiskering] at h
  simp only [weight, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← reassoc_of% (D.scale_halfBraiding X)]
  congr 1
  rw [← cancel_mono (A.2.β X).inv, Category.assoc, Category.assoc, Iso.hom_inv_id,
    Category.comp_id, ← h, Iso.hom_inv_id_assoc]

/-- The adjoint of a map between free modules, conjugated by the weight. -/
def adjointMap {X Y : C} (f : X ⊗ A.1 ⟶ Y ⊗ A.1) : Y ⊗ A.1 ⟶ X ⊗ A.1 :=
  Y ◁ D.weight.hom ≫ U.dagger f ≫ X ◁ D.weight.inv

/-- The adjoint of a module map is a module map. -/
theorem adjointMap_comm {X Y : FreeModule A} (f : X ⟶ Y) :
    D.adjointMap f.map ▷ A.1 ≫ (α_ X.of A.1 A.1).hom ≫ X.of ◁ mul A =
      (α_ Y.of A.1 A.1).hom ≫ Y.of ◁ mul A ≫ D.adjointMap f.map := by
  set g := D.adjointMap f.map with hg
  set Δ := D.weight.hom ≫ U.dagger (mul A) ≫ D.weight.inv ▷ A.1 with hΔ
  have hd : Y.of ◁ U.dagger (mul A) ≫ (α_ Y.of A.1 A.1).inv ≫ U.dagger f.map ▷ A.1 =
      U.dagger f.map ≫ X.of ◁ U.dagger (mul A) ≫ (α_ X.of A.1 A.1).inv := by
    have h := congrArg U.dagger f.comm
    simpa only [U.dagger_comp, U.dagger_leftWhiskering, U.dagger_rightWhiskering,
      U.dagger_associator, Category.assoc] using h
  have hc : Y.of ◁ Δ ≫ (α_ Y.of A.1 A.1).inv ≫ g ▷ A.1 = g ≫ X.of ◁ Δ ≫ (α_ X.of A.1 A.1).inv := by
    calc _ = Y.of ◁ D.weight.hom ≫ Y.of ◁ U.dagger (mul A) ≫ (α_ Y.of A.1 A.1).inv ≫
          (Y.of ◁ (D.weight.inv ≫ D.weight.hom)) ▷ A.1 ≫ U.dagger f.map ▷ A.1 ≫
            (X.of ◁ D.weight.inv) ▷ A.1 := by simp [hg, hΔ, adjointMap]
      _ = Y.of ◁ D.weight.hom ≫ (Y.of ◁ U.dagger (mul A) ≫ (α_ Y.of A.1 A.1).inv ≫
          U.dagger f.map ▷ A.1) ≫ (X.of ◁ D.weight.inv) ▷ A.1 := by
            rw [Iso.inv_hom_id]; simp
      _ = _ := by rw [hd]; simp [hg, hΔ, adjointMap]
  have hm : mul A = Δ ▷ A.1 ≫ (α_ A.1 A.1 A.1).hom ≫ A.1 ◁ D.pairing ≫ (ρ_ A.1).hom := by
    simpa only [hΔ, weight, Category.assoc] using D.mul_eq
  rw [hm]
  symm
  calc _ = 𝟙 _ ⊗≫ (Y.of ◁ Δ) ▷ A.1 ⊗≫ ((Y.of ⊗ A.1) ◁ D.pairing ≫ g ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (Y.of ◁ Δ ≫ (α_ Y.of A.1 A.1).inv ≫ g ▷ A.1) ▷ A.1 ⊗≫
          (X.of ⊗ A.1) ◁ D.pairing ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = _ := by rw [hc]; monoidal

/-- The adjoint of a module map. -/
def adjoint {X Y : FreeModule A} (f : X ⟶ Y) : Y ⟶ X :=
  ⟨D.adjointMap f.map, D.adjointMap_comm f⟩

include D in
/-- The exchange is unitary. -/
theorem dagger_swap (X Z : C) :
    U.dagger (FreeModule.swap A X Z).hom = (FreeModule.swap A X Z).inv := by
  simp [FreeModule.swap, U.dagger_comp, U.dagger_associator, U.dagger_associator_inverse,
    U.dagger_leftWhiskering, ← D.dagger_halfBraiding, U.dagger_dagger]

/-- The weight commutes with the exchange. -/
@[reassoc]
theorem weight_swap (X Z : C) :
    (X ⊗ Z) ◁ D.weight.hom ≫ (FreeModule.swap A X Z).hom =
      (FreeModule.swap A X Z).hom ≫ (X ◁ D.weight.hom) ▷ Z := by
  have h : Z ◁ D.weight.hom ≫ (A.2.β Z).inv = (A.2.β Z).inv ≫ D.weight.hom ▷ Z := by
    rw [Iso.comp_inv_eq, Category.assoc, D.weight_halfBraiding, Iso.inv_hom_id_assoc]
  calc _ = 𝟙 _ ⊗≫ X ◁ (Z ◁ D.weight.hom ≫ (A.2.β Z).inv) ⊗≫ 𝟙 _ := by
        simp [FreeModule.swap]; monoidal
    _ = _ := by rw [h]; simp [FreeModule.swap]; monoidal

/-- The adjoint of a right whiskering. -/
theorem adjoint_whiskerRightHom {X Y : FreeModule A} (f : X ⟶ Y) (Z : C) :
    D.adjoint (FreeModule.whiskerRightHom f Z) = FreeModule.whiskerRightHom (D.adjoint f) Z := by
  refine FreeModule.hom_ext ?_
  have hinv : (FreeModule.swap A X.of Z).inv ≫ (X.of ⊗ Z) ◁ D.weight.inv =
      (X.of ◁ D.weight.inv) ▷ Z ≫ (FreeModule.swap A X.of Z).inv := by
    have e : whiskerLeftIso (X.of ⊗ Z) D.weight ≪≫ FreeModule.swap A X.of Z =
        FreeModule.swap A X.of Z ≪≫ whiskerRightIso (whiskerLeftIso X.of D.weight) Z :=
      Iso.ext (D.weight_swap X.of Z)
    exact congrArg Iso.inv e
  simp only [adjoint, adjointMap, FreeModule.whiskerRightHom_map, U.dagger_comp,
    U.dagger_rightWhiskering, D.dagger_swap]
  rw [← D.dagger_swap Y.of Z, U.dagger_dagger]
  simp only [Category.assoc]
  rw [hinv, D.weight_swap_assoc]
  simp

/-- The adjoint of a left whiskering. -/
theorem adjoint_whiskerLeftHom (X : C) {Y Z : FreeModule A} (f : Y ⟶ Z) :
    D.adjoint (FreeModule.whiskerLeftHom X f) = FreeModule.whiskerLeftHom X (D.adjoint f) := by
  refine FreeModule.hom_ext ?_
  simp only [adjoint, adjointMap, FreeModule.whiskerLeftHom_map, U.dagger_comp,
    U.dagger_leftWhiskering, U.dagger_associator, U.dagger_associator_inverse, Category.assoc]
  monoidal

/-- Adjoints reverse composition. -/
theorem adjoint_comp {X Y Z : FreeModule A} (f : X ⟶ Y) (g : Y ⟶ Z) :
    D.adjoint (f ≫ g) = D.adjoint g ≫ D.adjoint f := by
  refine FreeModule.hom_ext ?_
  simp [adjoint, adjointMap, U.dagger_comp, whiskerLeft_inv_hom_assoc]

/-- The adjoint of a map induced from the category. -/
theorem adjoint_free {X Y : FreeModule A} (g : X.of ⟶ Y.of) (h) :
    D.adjoint (⟨g ▷ A.1, h⟩ : X ⟶ Y) = (FreeModule.free A).map (U.dagger g) := by
  refine FreeModule.hom_ext ?_
  change Y.of ◁ D.weight.hom ≫ U.dagger (g ▷ A.1) ≫ X.of ◁ D.weight.inv = U.dagger g ▷ A.1
  rw [U.dagger_rightWhiskering, ← whisker_exchange, ← MonoidalCategory.whiskerLeft_comp_assoc,
    Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]

variable [IsCommMonObj A] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- Free modules form a unitary category. -/
def unitaryStructure : MonoidalUnitaryStructure (FreeModule A) where
  dagger f := D.adjoint f
  dagger_comp f g := D.adjoint_comp f g
  dagger_dagger f := FreeModule.hom_ext <| by
    simp [adjoint, adjointMap, U.dagger_comp, U.dagger_leftWhiskering, U.dagger_dagger,
      D.dagger_weight, D.dagger_weight_inv]
  dagger_add f g := FreeModule.hom_ext <| by
    simp [adjoint, adjointMap, U.dagger_add, Preadditive.comp_add, Preadditive.add_comp]
  dagger_smul z f := FreeModule.hom_ext <| by
    simp [adjoint, adjointMap, U.dagger_smul]
  eq_zero_of_dagger_comp_self {X Y} f h := FreeModule.hom_ext <| by
    have h' : D.adjointMap f.map ≫ f.map = 0 := congrArg FreeModule.Hom.map h
    have hκ : U.dagger f.map ≫ X.of ◁ D.weight.inv ≫ f.map = 0 := by
      have := congrArg (fun t => Y.of ◁ D.weight.inv ≫ t) h'
      simpa [adjointMap, whiskerLeft_inv_hom_assoc] using this
    have hg := U.eq_zero_of_dagger_comp_self (X.of ◁ D.scale.inv ≫ f.map) (by
      simpa [U.dagger_comp, U.dagger_leftWhiskering, weight] using hκ)
    rw [← whiskerLeft_hom_inv_assoc X.of D.scale f.map, hg, Limits.comp_zero]
    rfl
  dagger_tensorHom {X Y X' Y'} f g := by
    change D.adjoint (FreeModule.whiskerRightHom f X'.of ≫ FreeModule.whiskerLeftHom Y.of g) =
      FreeModule.whiskerRightHom (D.adjoint f) Y'.of ≫ FreeModule.whiskerLeftHom X.of (D.adjoint g)
    rw [D.adjoint_comp, D.adjoint_whiskerLeftHom, D.adjoint_whiskerRightHom,
      FreeModule.whiskerHom_exchange]
  dagger_associator X Y Z := (D.adjoint_free _ _).trans <| FreeModule.hom_ext <| by
    change U.dagger (α_ X.of Y.of Z.of).hom ▷ A.1 = (α_ X.of Y.of Z.of).inv ▷ A.1
    rw [U.dagger_associator]
  dagger_leftUnitor X := (D.adjoint_free _ _).trans <| FreeModule.hom_ext <| by
    change U.dagger (λ_ X.of).hom ▷ A.1 = (λ_ X.of).inv ▷ A.1
    rw [U.dagger_leftUnitor]
  dagger_rightUnitor X := (D.adjoint_free _ _).trans <| FreeModule.hom_ext <| by
    change U.dagger (ρ_ X.of).hom ▷ A.1 = (ρ_ X.of).inv ▷ A.1
    rw [U.dagger_rightUnitor]

/-- Sums of `f ≫ f†` stay definite on free modules. -/
theorem isSumPositive (hU : U.IsSumPositive) : D.unitaryStructure.IsSumPositive := by
  intro X ι _ Y f h i
  have h' : ∑ j, (f j).map ≫ D.adjointMap (f j).map = 0 := by
    have e := congrArg FreeModule.Hom.map h
    let L : (X ⟶ X) →+ (X.of ⊗ A.1 ⟶ X.of ⊗ A.1) :=
      { toFun := FreeModule.Hom.map, map_zero' := rfl, map_add' := fun _ _ => rfl }
    change L (∑ j, f j ≫ D.adjoint (f j)) = 0 at e
    rwa [map_sum] at e
  have h'' : ∑ j, ((f j).map ≫ (Y j).of ◁ D.scale.hom) ≫
      U.dagger ((f j).map ≫ (Y j).of ◁ D.scale.hom) = 0 := by
    have e := congrArg (fun t => t ≫ X.of ◁ D.weight.hom) h'
    have hsc : U.dagger D.scale.inv ≫ U.dagger D.scale.hom = 𝟙 A.1 := by
      rw [← U.dagger_comp, D.scale.hom_inv_id, U.dagger_one]
    simp [adjointMap, weight, Preadditive.sum_comp, ← MonoidalCategory.whiskerLeft_comp, hsc] at e
    simpa [U.dagger_comp, U.dagger_leftWhiskering] using e
  refine FreeModule.hom_ext ?_
  rw [← cancel_mono ((Y i).of ◁ D.scale.hom), hU _ ι _ _ h'' i]
  exact (Limits.zero_comp).symm

end CentralAlgebra.AdjointData

end Canon
