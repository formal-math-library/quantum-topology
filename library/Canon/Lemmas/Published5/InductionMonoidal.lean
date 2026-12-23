/-
The lax monoidal structure of the induction functor to an equivariantization.
-/
import Canon.Published5.InductionTensor

/-!
# The induction functor is lax monoidal

Let a finite group `G` act on an additive monoidal category `C`. The canonical maps
`Ind X ⊗ Ind Y ⟶ Ind (X ⊗ Y)` between induced equivariant objects, together with the map
`𝟙 ⟶ Ind 𝟙` whose components are the isomorphisms `𝟙 ≅ T_g 𝟙`, make induction a lax monoidal
functor.

## Main results

* `Published5.inductionTensor_π`: the components of the canonical maps.
* `Published5.laxMonoidalInduction`: the lax monoidal structure.
-/

noncomputable section

namespace Published5

open CategoryTheory MonoidalCategory Limits TensorCat
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

universe w v u

variable {G : Type w} [Group G] [Finite G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [HasFiniteBiproducts C] (T : GroupAction G C) [∀ g, (T.F g).Additive]

@[reassoc (attr := simp)]
theorem inductionTensor_π (X Y : C) (g : G) : (inductionTensor T X Y).1 ≫
    biproduct.π (fun g => (T.F g).obj (X ⊗ Y)) g = (biproduct.π (fun g => (T.F g).obj X) g ⊗ₘ
      biproduct.π (fun g => (T.F g).obj Y) g) ≫ μ (T.F g) X Y :=
  biproduct.lift_π _ _

/-- The morphism from the unit object to the object that it induces, whose component at `g` is the
isomorphism from the unit object to its translate by `g`. -/
def inductionUnit : 𝟙_ (Equivariant T) ⟶ inductionObj T (𝟙_ C) :=
  ⟨biproduct.lift fun g => ε (T.F g), isHom_inductionObj _ fun h g => by
    rw [biproduct.lift_π, biproduct.lift_π]
    have h1 := NatTrans.IsMonoidal.unit (τ := (T.γ h g).hom)
    rw [← h1]
    change η (T.F h) ≫ ε (T.F g ⋙ T.F h) ≫ _ = _
    simp⟩

@[reassoc (attr := simp)]
theorem inductionUnit_π (g : G) :
    (inductionUnit T).1 ≫ biproduct.π (fun g => (T.F g).obj (𝟙_ C)) g = ε (T.F g) :=
  biproduct.lift_π _ _

/-- The lax monoidal structure of the induction functor: the canonical morphisms
`Ind X ⊗ Ind Y ⟶ Ind (X ⊗ Y)`, and the morphism `𝟙 ⟶ Ind 𝟙` made of the isomorphisms
`𝟙 ≅ T_g 𝟙`. -/
instance laxMonoidalInduction : (induction T).LaxMonoidal where
  ε := inductionUnit T
  μ := inductionTensor T
  μ_natural_left {X Y} f Z := Equivariant.hom_ext (biproduct.hom_ext _ _ fun g => by
    change ((biproduct.map fun g => (T.F g).map f) ▷ (⨁ fun g => (T.F g).obj Z) ≫
        (inductionTensor T Y Z).1) ≫ _ =
      ((inductionTensor T X Z).1 ≫ (biproduct.map fun g => (T.F g).map (f ▷ Z))) ≫ _
    simp [-μ_natural_left, ← μ_natural_left, whiskerRight_comp_tensorHom_assoc,
      tensorHom_comp_whiskerRight_assoc])
  μ_natural_right {X Y} Z f := Equivariant.hom_ext (biproduct.hom_ext _ _ fun g => by
    change ((⨁ fun g => (T.F g).obj Z) ◁ (biproduct.map fun g => (T.F g).map f) ≫
        (inductionTensor T Z Y).1) ≫ _ =
      ((inductionTensor T Z X).1 ≫ (biproduct.map fun g => (T.F g).map (Z ◁ f))) ≫ _
    simp [-μ_natural_right, ← μ_natural_right, whiskerLeft_comp_tensorHom_assoc,
      tensorHom_comp_whiskerLeft_assoc])
  associativity X Y Z := Equivariant.hom_ext (biproduct.hom_ext _ _ fun g => by
    change ((inductionTensor T X Y).1 ▷ (⨁ fun g => (T.F g).obj Z) ≫
        (inductionTensor T (X ⊗ Y) Z).1 ≫ (biproduct.map fun g => (T.F g).map (α_ X Y Z).hom)) ≫ _ =
      ((α_ _ _ _).hom ≫ (⨁ fun g => (T.F g).obj X) ◁ (inductionTensor T Y Z).1 ≫
        (inductionTensor T X (Y ⊗ Z)).1) ≫ _
    simp only [Category.assoc, biproduct.map_π, inductionTensor_π_assoc, inductionTensor_π,
      whiskerLeft_comp_tensorHom_assoc, whiskerRight_comp_tensorHom_assoc]
    rw [← tensorHom_comp_whiskerRight_assoc, ← tensorHom_comp_whiskerLeft_assoc,
      Functor.LaxMonoidal.associativity, associator_naturality_assoc])
  left_unitality X := Equivariant.hom_ext (biproduct.hom_ext _ _ fun g => by
    change (λ_ _).hom ≫ _ = ((inductionUnit T).1 ▷ (⨁ fun g => (T.F g).obj X) ≫
      (inductionTensor T (𝟙_ C) X).1 ≫ (biproduct.map fun g => (T.F g).map (λ_ X).hom)) ≫ _
    simp [whiskerRight_comp_tensorHom_assoc, ← tensorUnit_whiskerLeft_comp_leftUnitor_hom])
  right_unitality X := Equivariant.hom_ext (biproduct.hom_ext _ _ fun g => by
    change (ρ_ _).hom ≫ _ = ((⨁ fun g => (T.F g).obj X) ◁ (inductionUnit T).1 ≫
      (inductionTensor T X (𝟙_ C)).1 ≫ (biproduct.map fun g => (T.F g).map (ρ_ X).hom)) ≫ _
    simp [whiskerLeft_comp_tensorHom_assoc, ← whiskerRight_tensorUnit_comp_rightUnitor_hom])

end Published5

end
