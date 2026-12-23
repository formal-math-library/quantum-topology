/-
The pairing of a coend.
-/
import Canon.Lemmas.TensorCat.DualCoendTensor
import Canon.TensorCat.CoendPairing

/-!
# The pairing of a coend

A coend in a braided rigid category has exactly one pairing whose values on the summands are the
double braidings closed by evaluations.

## Main results

* `TensorCat.whiskerRight_comp_coendPairingTangle`,
  `TensorCat.whiskerLeft_comp_coendPairingTangle`: the morphism
  `(ev_X ⊗ ev_Y) ∘ (X ⊗ (c_{Y,X∨} ∘ c_{X∨,Y}) ⊗ Y∨)` is dinatural in `X` and in `Y`.
* `TensorCat.IsDualCoend.existsUnique_isPairingOfCoend`: a coend in a rigid category has a
  pairing, and only one.
-/

universe v₁ v₂ u₁ u₂ u

namespace TensorCat

open CategoryTheory MonoidalCategory Limits

section Tangle

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]

/-- The double braiding is natural in its first variable. -/
theorem whiskerRight_comp_doubleBraiding {V V' : C} (g : V ⟶ V') (Y : C) :
    g ▷ Y ≫ (β_ V' Y).hom ≫ (β_ Y V').hom = ((β_ V Y).hom ≫ (β_ Y V).hom) ≫ g ▷ Y := by
  rw [BraidedCategory.braiding_naturality_left_assoc, BraidedCategory.braiding_naturality_right,
    Category.assoc]

/-- The double braiding is natural in its second variable. -/
theorem whiskerLeft_comp_doubleBraiding (V : C) {Y Y' : C} (f : Y ⟶ Y') :
    V ◁ f ≫ (β_ V Y').hom ≫ (β_ Y' V).hom = ((β_ V Y).hom ≫ (β_ Y V).hom) ≫ V ◁ f := by
  rw [BraidedCategory.braiding_naturality_right_assoc, BraidedCategory.braiding_naturality_left,
    Category.assoc]

/-- The double braiding of `V` with `Y`, next to an object `Z`: the endomorphism
`(c_{Y,V} ∘ c_{V,Y}) ⊗ Z` of `V ⊗ (Y ⊗ Z)`. -/
def doubleBraidingLink (V Y Z : C) : V ⊗ (Y ⊗ Z) ⟶ V ⊗ (Y ⊗ Z) :=
  (α_ V Y Z).inv ≫ ((β_ V Y).hom ≫ (β_ Y V).hom) ▷ Z ≫ (α_ V Y Z).hom

/-- The double braiding next to an object is natural in the first variable. -/
theorem whiskerRight_comp_doubleBraidingLink {V V' : C} (g : V ⟶ V') (Y Z : C) :
    g ▷ (Y ⊗ Z) ≫ doubleBraidingLink V' Y Z = doubleBraidingLink V Y Z ≫ g ▷ (Y ⊗ Z) := by
  unfold doubleBraidingLink
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
    whiskerRight_comp_doubleBraiding, comp_whiskerRight_assoc, associator_naturality_left]
  simp only [Category.assoc]

/-- The double braiding next to an object is natural in the second variable. -/
theorem whiskerLeft_whiskerRight_comp_doubleBraidingLink (V : C) {Y Y' : C} (f : Y ⟶ Y')
    (Z : C) :
    V ◁ (f ▷ Z) ≫ doubleBraidingLink V Y' Z = doubleBraidingLink V Y Z ≫ V ◁ (f ▷ Z) := by
  unfold doubleBraidingLink
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    whiskerLeft_comp_doubleBraiding, comp_whiskerRight_assoc, associator_naturality_middle]
  simp only [Category.assoc]

/-- The double braiding next to an object is natural in that object. -/
theorem whiskerLeft_whiskerLeft_comp_doubleBraidingLink (V Y : C) {Z Z' : C} (h : Z ⟶ Z') :
    V ◁ (Y ◁ h) ≫ doubleBraidingLink V Y Z' = doubleBraidingLink V Y Z ≫ V ◁ (Y ◁ h) := by
  unfold doubleBraidingLink
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right]
  simp only [Category.assoc]

variable [LeftRigidCategory C]

/-- The morphism `(ev_X ⊗ ev_Y) ∘ (X ⊗ (c_{Y,X∨} ∘ c_{X∨,Y}) ⊗ Y∨)` written with the double
braiding of `X∨` with `Y` next to `Y∨`. -/
theorem coendPairingTangle_eq (X Y : C) :
    coendPairingTangle X Y =
      (α_ X (ᘁX : C) (Y ⊗ (ᘁY : C))).hom ≫ X ◁ doubleBraidingLink (ᘁX : C) Y (ᘁY : C) ≫
        (α_ X (ᘁX : C) (Y ⊗ (ᘁY : C))).inv ≫ (ε_ (ᘁX : C) X ⊗ₘ ε_ (ᘁY : C) Y) ≫
          (λ_ (𝟙_ C)).hom := by
  simp [coendPairingTangle, doubleBraidingLink]

/-- The morphism `(ev_X ⊗ ev_Y) ∘ (X ⊗ (c_{Y,X∨} ∘ c_{X∨,Y}) ⊗ Y∨)` is dinatural in `X`. -/
theorem whiskerRight_comp_coendPairingTangle {A B : C} (f : A ⟶ B) (Y : C) :
    (f ▷ (ᘁB : C)) ▷ (Y ⊗ (ᘁY : C)) ≫ coendPairingTangle B Y =
      (A ◁ (ᘁf)) ▷ (Y ⊗ (ᘁY : C)) ≫ coendPairingTangle A Y := by
  have key : (f ▷ (ᘁB : C)) ▷ (Y ⊗ (ᘁY : C)) ≫ (ε_ (ᘁB : C) B ⊗ₘ ε_ (ᘁY : C) Y) =
      (A ◁ (ᘁf)) ▷ (Y ⊗ (ᘁY : C)) ≫ (ε_ (ᘁA : C) A ⊗ₘ ε_ (ᘁY : C) Y) := by
    rw [whiskerRight_comp_tensorHom, whiskerRight_comp_tensorHom,
      leftAdjointMate_comp_evaluation]
  rw [coendPairingTangle_eq, coendPairingTangle_eq, associator_naturality_left_assoc,
    ← whisker_exchange_assoc, associator_inv_naturality_left_assoc, reassoc_of% key,
    ← associator_inv_naturality_middle_assoc, ← whiskerLeft_comp_assoc,
    ← whiskerRight_comp_doubleBraidingLink, whiskerLeft_comp_assoc,
    ← associator_naturality_middle_assoc]

/-- The morphism `(ev_X ⊗ ev_Y) ∘ (X ⊗ (c_{Y,X∨} ∘ c_{X∨,Y}) ⊗ Y∨)` is dinatural in `Y`. -/
theorem whiskerLeft_comp_coendPairingTangle (X : C) {A B : C} (f : A ⟶ B) :
    (X ⊗ (ᘁX : C)) ◁ (f ▷ (ᘁB : C)) ≫ coendPairingTangle X B =
      (X ⊗ (ᘁX : C)) ◁ (A ◁ (ᘁf)) ≫ coendPairingTangle X A := by
  have key : (X ⊗ (ᘁX : C)) ◁ (f ▷ (ᘁB : C)) ≫ (ε_ (ᘁX : C) X ⊗ₘ ε_ (ᘁB : C) B) =
      (X ⊗ (ᘁX : C)) ◁ (A ◁ (ᘁf)) ≫ (ε_ (ᘁX : C) X ⊗ₘ ε_ (ᘁA : C) A) := by
    rw [whiskerLeft_comp_tensorHom, whiskerLeft_comp_tensorHom,
      leftAdjointMate_comp_evaluation]
  rw [coendPairingTangle_eq, coendPairingTangle_eq, associator_naturality_right_assoc,
    ← whiskerLeft_comp_assoc, whiskerLeft_whiskerRight_comp_doubleBraidingLink,
    whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc, reassoc_of% key,
    ← associator_inv_naturality_right_assoc, ← whiskerLeft_comp_assoc,
    ← whiskerLeft_whiskerLeft_comp_doubleBraidingLink, whiskerLeft_comp_assoc,
    ← associator_naturality_right_assoc]

end Tangle

section General

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  [LeftRigidCategory C] {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {ι : C ⥤ D} [ι.Monoidal] {F : D} {i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F}

/-- A coend in a rigid category has a pairing, and only one: if the coend `F` has a left dual
and the objects of `Ĉ` have right duals, the object `F ⊗ F` is the coend of
`(X ⊗ X∨) ⊗ (Y ⊗ Y∨)` in the two variables, and the morphisms
`(ev_X ⊗ ev_Y) ∘ (X ⊗ (c_{Y,X∨} ∘ c_{X∨,Y}) ⊗ Y∨)` are dinatural in `X` and in `Y`. -/
theorem IsDualCoend.existsUnique_isPairingOfCoend [RightRigidCategory D] [HasLeftDual F]
    (h : IsDualCoend ι F i) : ∃! ω : F ⊗ F ⟶ 𝟙_ D, IsPairingOfCoend ι F i ω := by
  obtain ⟨ω, hω, huniq⟩ := h.existsUnique_tensorHom_comp
    (fun X Y => Functor.LaxMonoidal.μ ι (X ⊗ (ᘁX : C)) (Y ⊗ (ᘁY : C)) ≫
      ι.map (coendPairingTangle X Y) ≫ Functor.OplaxMonoidal.η ι)
    (fun A B f Y => by
      rw [Functor.LaxMonoidal.μ_natural_left_assoc, Functor.LaxMonoidal.μ_natural_left_assoc,
        ← ι.map_comp_assoc, ← ι.map_comp_assoc, whiskerRight_comp_coendPairingTangle])
    (fun X A B f => by
      rw [Functor.LaxMonoidal.μ_natural_right_assoc, Functor.LaxMonoidal.μ_natural_right_assoc,
        ← ι.map_comp_assoc, ← ι.map_comp_assoc, whiskerLeft_comp_coendPairingTangle])
  exact ⟨ω, ⟨h, hω⟩, fun ω' h' => huniq ω' h'.2⟩

end General

end TensorCat
