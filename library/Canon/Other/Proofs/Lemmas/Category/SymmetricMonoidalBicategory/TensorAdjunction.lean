import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Data
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Adjunctions and the tensor product

The tensor product of two adjunctions is an adjunction, a braiding is adjoint to the opposite one,
adjunctions are carried along invertible 2-cells, and adjoints are unique up to isomorphism.
-/

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace BicatAdjunction

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]

/-- An adjunction with the right adjoint replaced by an isomorphic 1-morphism. -/
def ofIsoRight {a b : B} {f : a ⟶ b} {g g' : b ⟶ a} (adj : f ⊣ g) (i : g ≅ g') : f ⊣ g' where
  unit := adj.unit ≫ f ◁ i.hom
  counit := i.inv ▷ f ≫ adj.counit
  left_triangle := by
    calc _ = adj.unit ▷ f ⊗≫ f ◁ ((i.hom ≫ i.inv) ▷ f) ⊗≫ f ◁ adj.counit := by
          dsimp [leftZigzag]; bicategory
      _ = leftZigzag adj.unit adj.counit := by
          rw [Iso.hom_inv_id]; dsimp [leftZigzag]; bicategory
      _ = _ := adj.left_triangle
  right_triangle := by
    calc _ = g' ◁ adj.unit ⊗≫ ((g' ≫ f) ◁ i.hom ≫ (i.inv ▷ f ≫ adj.counit) ▷ g') ⊗≫ 𝟙 _ := by
          dsimp [rightZigzag]; bicategory
      _ = 𝟙 _ ⊗≫ (g' ◁ adj.unit ≫ i.inv ▷ (f ≫ g)) ⊗≫ adj.counit ▷ g ⊗≫ i.hom ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ i.inv ⊗≫ rightZigzag adj.unit adj.counit ⊗≫ i.hom ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; dsimp [rightZigzag]; bicategory
      _ = 𝟙 _ ⊗≫ (i.inv ≫ i.hom) ⊗≫ 𝟙 _ := by rw [adj.right_triangle]; bicategory
      _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- An adjunction with the left adjoint replaced by an isomorphic 1-morphism. -/
def ofIsoLeft {a b : B} {f f' : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) (i : f ≅ f') : f' ⊣ g where
  unit := adj.unit ≫ i.hom ▷ g
  counit := g ◁ i.inv ≫ adj.counit
  left_triangle := by
    calc _ = adj.unit ▷ f' ⊗≫ (i.hom ▷ (g ≫ f') ≫ f' ◁ (g ◁ i.inv ≫ adj.counit)) ⊗≫ 𝟙 _ := by
          dsimp [leftZigzag]; bicategory
      _ = 𝟙 _ ⊗≫ (adj.unit ▷ f' ≫ (f ≫ g) ◁ i.inv) ⊗≫ f ◁ adj.counit ⊗≫ i.hom ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ i.inv ⊗≫ leftZigzag adj.unit adj.counit ⊗≫ i.hom ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; dsimp [leftZigzag]; bicategory
      _ = 𝟙 _ ⊗≫ (i.inv ≫ i.hom) ⊗≫ 𝟙 _ := by rw [adj.left_triangle]; bicategory
      _ = _ := by rw [Iso.inv_hom_id]; bicategory
  right_triangle := by
    calc _ = g ◁ adj.unit ⊗≫ g ◁ ((i.hom ≫ i.inv) ▷ g) ⊗≫ adj.counit ▷ g := by
          dsimp [rightZigzag]; bicategory
      _ = rightZigzag adj.unit adj.counit := by
          rw [Iso.hom_inv_id]; dsimp [rightZigzag]; bicategory
      _ = _ := adj.right_triangle

/-- Two left adjoints of one 1-morphism are isomorphic. -/
def leftAdjointIso {a b : B} {l l' : a ⟶ b} {r : b ⟶ a} (adj : l ⊣ r) (adj' : l' ⊣ r) : l ≅ l' :=
  (conjugateIsoEquiv adj' adj).symm (Iso.refl r)

variable {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- A pair of adjunctions as an adjunction in the product. -/
def prod {a b : B} {f : a ⟶ b} {g : b ⟶ a} {a' b' : C} {f' : a' ⟶ b'} {g' : b' ⟶ a'}
    (adj : f ⊣ g) (adj' : f' ⊣ g') :
    Bicategory.Adjunction (B := B × C) (a := (a, a')) (b := (b, b')) (f ×ₘ f') (g ×ₘ g') where
  unit := adj.unit ×ₘ adj'.unit
  counit := adj.counit ×ₘ adj'.counit
  left_triangle := by
    refine CategoryTheory.Prod.hom_ext ?_ ?_
    · refine Eq.trans ?_ adj.left_triangle
      simp [leftZigzag, bicategoricalComp, BicategoricalCoherence.iso]
    · refine Eq.trans ?_ adj'.left_triangle
      simp [leftZigzag, bicategoricalComp, BicategoricalCoherence.iso]
  right_triangle := by
    refine CategoryTheory.Prod.hom_ext ?_ ?_
    · refine Eq.trans ?_ adj.right_triangle
      simp [rightZigzag, bicategoricalComp, BicategoricalCoherence.iso]
    · refine Eq.trans ?_ adj'.right_triangle
      simp [rightZigzag, bicategoricalComp, BicategoricalCoherence.iso]

variable [SymmetricMonoidalBicategoryData B]

/-- The tensor product of two adjunctions. -/
def tensor {a b a' b' : B} {f : a ⟶ b} {g : b ⟶ a} {f' : a' ⟶ b'} {g' : b' ⟶ a'}
    (adj : f ⊣ g) (adj' : f' ⊣ g') : tensorHom f f' ⊣ tensorHom g g' :=
  SymmetricMonoidalBicategoryData.tensor.mapAdjunction (prod adj adj')

/-- A braiding is left adjoint to the opposite braiding. -/
def braiding (a b : B) :
    SymmetricMonoidalBicategoryData.braiding a b ⊣ SymmetricMonoidalBicategoryData.braiding b a :=
  let e := Bicategory.Equivalence.mkOfAdjointifyCounit (syllepsis a b) (syllepsis b a).symm
  ⟨e.unit.hom, e.counit.hom, e.left_triangle_hom, e.right_triangle_hom⟩

end BicatAdjunction

end Canon
