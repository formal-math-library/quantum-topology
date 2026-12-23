/-
The mate of the vertex of a disc, with a loop around the marked point.
-/
import Canon.Lemmas.DrinfeldCenter.Dual
import Canon.Lemmas.StringNet.ContractDress
import Canon.Lemmas.StringNet.ExtendedFunctorial
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The leaf of a tree

The vertex of a disc with one side is a morphism `y ⟶ A'`; bent through the pairing of the two
legs of its edge it is a morphism `A ⟶ yᘁ`.  With a loop around the marked point the strand of
the loop passes this morphism as the inverse half-braiding of the dual.

## Main definitions

* `mateThrough`: the bent vertex.
* `loopLegVertex`: the vertex with the loop around the marked point.

## Main results

* `crossClose_one_side`: the loop around a disc with one side.
* `whiskerLeft_mateThrough_loopLegVertex`: the strand of the loop passes the bent vertex.
-/

universe v u

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory StringNet

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A morphism `ψ : y ⟶ A'` bent through the pairing `e` of `A` with `A'`. -/
def mateThrough {A A' y yd : C} [ExactPairing y yd] (e : A ⊗ A' ⟶ 𝟙_ C) (ψ : y ⟶ A') :
    A ⟶ yd :=
  (ρ_ A).inv ≫ A ◁ η_ y yd ≫ (α_ A y yd).inv ≫ (A ◁ ψ ≫ e) ▷ yd ≫ (λ_ yd).hom

/-- A morphism on the legs passes into the pairing. -/
theorem comp_mateThrough {A B A' B' y yd : C} [ExactPairing y yd] (e : B ⊗ B' ⟶ 𝟙_ C)
    (f : A ⟶ B) (g : A' ⟶ B') (ψ : y ⟶ A') :
    f ≫ mateThrough (yd := yd) e (ψ ≫ g) = mateThrough (yd := yd) ((f ⊗ₘ g) ≫ e) ψ := by
  dsimp only [mateThrough]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc]
  have h : f ▷ y ≫ B ◁ (ψ ≫ g) ≫ e = A ◁ ψ ≫ (f ⊗ₘ g) ≫ e := by
    rw [tensorHom_def, MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc,
      whisker_exchange_assoc]
  rw [h]

/-- The vertex `ψ` of a disc coloured by `b` with a loop around its marked point: the strand
from the marked point crosses the loop by the half-braiding. -/
def loopLegVertex (b : Center C) {A' P H : C} (cl : 𝟙_ C ⟶ P ⊗ H) (ψ : b.1 ⟶ A') :
    b.1 ⟶ (P ⊗ A') ⊗ H :=
  (ρ_ b.1).inv ≫ b.1 ◁ cl ≫ (α_ b.1 P H).inv ≫ ((b.2.β P).hom ≫ P ◁ ψ) ▷ H

/-- A loop around the vertex of a disc with one side. -/
theorem crossClose_one_side (b : Center C) {A' P H : C} [ExactPairing H P]
    (cl : 𝟙_ C ⟶ P ⊗ H) (ψ : b.1 ⟶ A' ⊗ 𝟙_ C) :
    crossClose (b.2.β P).hom cl (ε_ H P)
        (threadStep (P := P) (A := A') (η_ H P) ((ρ_ P).hom ≫ (λ_ P).inv)) ψ =
      loopLegVertex b cl (ψ ≫ (ρ_ A').hom) ≫ (ρ_ _).inv := by
  calc _ = 𝟙 _ ⊗≫ b.1 ◁ cl ⊗≫ ((b.2.β P).hom ≫ P ◁ ψ) ▷ H ⊗≫
        (P ⊗ A') ◁ (η_ H P ▷ H ⊗≫ H ◁ ε_ H P) ⊗≫ 𝟙 _ := by
        dsimp only [crossClose, threadStep, insertCorner]
        monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation'']
      dsimp only [loopLegVertex]
      monoidal

/-- A crossing bent around is the inverse half-braiding of the other strand. -/
theorem bent_halfBraiding (b : Center C) {P H : C} (cl : 𝟙_ C ⟶ P ⊗ H) (ei : H ⊗ P ⟶ 𝟙_ C)
    (hz : (ρ_ H).inv ≫ H ◁ cl ≫ (α_ H P H).inv ≫ ei ▷ H ≫ (λ_ H).hom = 𝟙 H) :
    (𝟙 _ ⊗≫ (H ⊗ b.1) ◁ cl ⊗≫ H ◁ (b.2.β P).hom ▷ H ⊗≫ ei ▷ (b.1 ⊗ H) ⊗≫ 𝟙 _ :
        H ⊗ b.1 ⟶ b.1 ⊗ H) = (b.2.β H).inv := by
  have h1 : b.1 ◁ cl ≫ (α_ b.1 P H).inv ≫ (b.2.β P).hom ▷ H ≫ (α_ P b.1 H).hom =
      (b.2.β (𝟙_ C)).hom ≫ cl ▷ b.1 ≫ (α_ P H b.1).hom ≫ P ◁ (b.2.β H).inv := by
    have n := b.2.naturality cl
    rw [b.2.monoidal] at n
    rw [← reassoc_of% n]
    simp
  have hu : (b.2.β (𝟙_ C)).hom = (ρ_ b.1).hom ≫ (λ_ b.1).inv :=
    HalfBraiding.β_tensorUnit_hom_eq b.2
  calc _ = 𝟙 _ ⊗≫ H ◁ (b.1 ◁ cl ≫ (α_ b.1 P H).inv ≫ (b.2.β P).hom ▷ H ≫
        (α_ P b.1 H).hom) ⊗≫ ei ▷ (b.1 ⊗ H) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ H ◁ cl ▷ b.1 ⊗≫ ((H ⊗ P) ◁ (b.2.β H).inv ≫ ei ▷ (b.1 ⊗ H)) ⊗≫ 𝟙 _ := by
      rw [h1, hu]
      monoidal
    _ = 𝟙 _ ⊗≫ ((ρ_ H).inv ≫ H ◁ cl ≫ (α_ H P H).inv ≫ ei ▷ H ≫ (λ_ H).hom) ▷ b.1 ⊗≫
        (b.2.β H).inv := by
      rw [whisker_exchange]
      monoidal
    _ = _ := by
      rw [hz]
      monoidal

/-- **The strand of a loop around a marked point passes the leaf.**  Here `z` is a crossing of
the dual `yd` of the colour of the disc that the coevaluation carries to the half-braiding. -/
theorem whiskerLeft_mateThrough_loopLegVertex (b : Center C) {A A' P H yd : C}
    [ExactPairing H P] [ExactPairing b.1 yd] (cl : 𝟙_ C ⟶ P ⊗ H) (ei : H ⊗ P ⟶ 𝟙_ C)
    (hcl : (ρ_ H).inv ≫ H ◁ cl ≫ (α_ H P H).inv ≫ ei ▷ H ≫ (λ_ H).hom = 𝟙 H)
    (z : yd ⊗ P ≅ P ⊗ yd)
    (hz : (λ_ P).inv ≫ η_ b.1 yd ▷ P ≫ (α_ b.1 yd P).hom ≫ b.1 ◁ z.hom =
      (ρ_ P).inv ≫ P ◁ η_ b.1 yd ≫ (α_ P b.1 yd).inv ≫ (b.2.β P).inv ▷ yd ≫
        (α_ b.1 P yd).hom)
    (e : A ⊗ A' ⟶ 𝟙_ C) (ψ : b.1 ⟶ A') :
    (P ⊗ A) ◁ η_ H P ≫ (α_ (P ⊗ A) H P).inv ≫
        mateThrough (yd := yd) (nestPairing ei e (ε_ H P)) (loopLegVertex b cl ψ) ▷ P =
      (ρ_ (P ⊗ A)).hom ≫ P ◁ mateThrough e ψ ≫ z.inv := by
  have hz' : η_ b.1 yd ▷ P = (λ_ P).hom ≫ (ρ_ P).inv ≫ P ◁ η_ b.1 yd ≫ (α_ P b.1 yd).inv ≫
      (b.2.β P).inv ▷ yd ≫ (α_ b.1 P yd).hom ≫ b.1 ◁ z.inv ≫ (α_ b.1 yd P).inv := by
    rw [← cancel_mono ((α_ b.1 yd P).hom ≫ b.1 ◁ z.hom)]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom, Category.comp_id]
    rw [← hz, Iso.hom_inv_id_assoc]
  have hκ : η_ H P ▷ b.1 ≫ (α_ H P b.1).hom ≫ H ◁ (b.2.β P).inv ≫ (α_ H b.1 P).inv ≫
      (b.2.β H).inv ▷ P ≫ (α_ b.1 H P).hom =
      (λ_ b.1).hom ≫ (ρ_ b.1).inv ≫ b.1 ◁ η_ H P := by
    have n := b.2.naturality (η_ H P)
    rw [b.2.monoidal, HalfBraiding.β_tensorUnit_hom_eq] at n
    have n' := congrArg (fun m => (λ_ b.1).hom ≫ (ρ_ b.1).inv ≫ m ≫ (α_ H P b.1).hom ≫
      H ◁ (b.2.β P).inv ≫ (α_ H b.1 P).inv ≫ (b.2.β H).inv ▷ P ≫ (α_ b.1 H P).hom) n
    simp at n'
    simp [n']
  calc _ = 𝟙 _ ⊗≫ (P ⊗ A) ◁ η_ H P ⊗≫ (P ⊗ A) ◁ H ◁ η_ b.1 yd ▷ P ⊗≫
        (P ⊗ A) ◁ (H ⊗ b.1) ◁ cl ▷ (yd ⊗ P) ⊗≫
        (P ⊗ A) ◁ H ◁ (b.2.β P).hom ▷ (H ⊗ (yd ⊗ P)) ⊗≫
        (P ⊗ A) ◁ ((H ⊗ P) ◁ (ψ ▷ (H ⊗ (yd ⊗ P))) ≫ ei ▷ (A' ⊗ (H ⊗ (yd ⊗ P)))) ⊗≫
        P ◁ e ▷ (H ⊗ (yd ⊗ P)) ⊗≫ ε_ H P ▷ (yd ⊗ P) ⊗≫ 𝟙 _ := by
        dsimp only [mateThrough, loopLegVertex, nestPairing]
        monoidal
    _ = 𝟙 _ ⊗≫ (P ⊗ A) ◁ η_ H P ⊗≫ (P ⊗ A) ◁ H ◁ η_ b.1 yd ▷ P ⊗≫
        (P ⊗ A) ◁ ((𝟙 _ ⊗≫ (H ⊗ b.1) ◁ cl ⊗≫ H ◁ (b.2.β P).hom ▷ H ⊗≫ ei ▷ (b.1 ⊗ H) ⊗≫ 𝟙 _ :
          H ⊗ b.1 ⟶ b.1 ⊗ H)) ▷ (yd ⊗ P) ⊗≫
        (P ⊗ A) ◁ ψ ▷ (H ⊗ (yd ⊗ P)) ⊗≫
        P ◁ e ▷ (H ⊗ (yd ⊗ P)) ⊗≫ ε_ H P ▷ (yd ⊗ P) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ (P ⊗ A) ◁ ((η_ H P ▷ (𝟙_ C) ≫ (H ⊗ P) ◁ η_ b.1 yd)) ⊗≫
        (P ⊗ A) ◁ H ◁ (b.2.β P).inv ▷ yd ⊗≫
        (P ⊗ A) ◁ ((H ⊗ b.1) ◁ z.inv ≫ (b.2.β H).inv ▷ (yd ⊗ P)) ⊗≫
        (P ⊗ A) ◁ ψ ▷ (H ⊗ (yd ⊗ P)) ⊗≫
        P ◁ e ▷ (H ⊗ (yd ⊗ P)) ⊗≫ ε_ H P ▷ (yd ⊗ P) ⊗≫ 𝟙 _ := by
      rw [bent_halfBraiding b cl ei hcl, hz']
      monoidal
    _ = 𝟙 _ ⊗≫ (P ⊗ A) ◁ η_ b.1 yd ⊗≫
        (P ⊗ A) ◁ (η_ H P ▷ b.1 ≫ (α_ H P b.1).hom ≫ H ◁ (b.2.β P).inv ≫ (α_ H b.1 P).inv ≫
          (b.2.β H).inv ▷ P ≫ (α_ b.1 H P).hom) ▷ yd ⊗≫
        (P ⊗ A) ◁ (b.1 ⊗ H) ◁ z.inv ⊗≫ (P ⊗ A) ◁ ψ ▷ (H ⊗ (yd ⊗ P)) ⊗≫
        P ◁ e ▷ (H ⊗ (yd ⊗ P)) ⊗≫ ε_ H P ▷ (yd ⊗ P) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange (η_ H P) (η_ b.1 yd), whisker_exchange (b.2.β H).inv z.inv]
      monoidal
    _ = 𝟙 _ ⊗≫ (P ⊗ A) ◁ η_ b.1 yd ⊗≫
        (((P ⊗ A) ◁ (b.1 ◁ (η_ H P ▷ yd ≫ (α_ H P yd).hom ≫ H ◁ z.inv)) ≫
          (P ⊗ A) ◁ (ψ ▷ (H ⊗ (yd ⊗ P))))) ⊗≫
        P ◁ e ▷ (H ⊗ (yd ⊗ P)) ⊗≫ ε_ H P ▷ (yd ⊗ P) ⊗≫ 𝟙 _ := by
      rw [hκ]
      monoidal
    _ = 𝟙 _ ⊗≫ (P ⊗ A) ◁ η_ b.1 yd ⊗≫ (P ⊗ A) ◁ ψ ▷ yd ⊗≫
        P ◁ ((A ⊗ A') ◁ (η_ H P ▷ yd ≫ (α_ H P yd).hom ≫ H ◁ z.inv) ≫
          e ▷ (H ⊗ (yd ⊗ P))) ⊗≫ ε_ H P ▷ (yd ⊗ P) ⊗≫ 𝟙 _ := by
      rw [← MonoidalCategory.whiskerLeft_comp, whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ (P ⊗ A) ◁ η_ b.1 yd ⊗≫ (P ⊗ A) ◁ ψ ▷ yd ⊗≫ P ◁ e ▷ yd ⊗≫
        P ◁ η_ H P ▷ yd ⊗≫ ((P ⊗ H) ◁ z.inv ≫ ε_ H P ▷ (yd ⊗ P)) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ (P ⊗ A) ◁ η_ b.1 yd ⊗≫ (P ⊗ A) ◁ ψ ▷ yd ⊗≫ P ◁ e ▷ yd ⊗≫
        (P ◁ η_ H P ⊗≫ ε_ H P ▷ P) ▷ yd ⊗≫ z.inv := by
      rw [whisker_exchange]
      monoidal
    _ = _ := by
      rw [ExactPairing.coevaluation_evaluation'']
      dsimp only [mateThrough]
      monoidal

end ShortProofs.TuraevViroExtended
