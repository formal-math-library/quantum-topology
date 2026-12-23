/-
A strand laid around a vertex with a leg coloured in the Drinfeld centre, and the vertex glued
to a second one along a circle.
-/
import Canon.Lemmas.StringNet.ContractDress
import Canon.StringNet.ExtendedClosedSpace
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Two vertices glued along a circle

Two embedded discs whose colours are paired are traded for one 2-cell with a new edge between
the two marked points.  A vertex `v : 𝟙 ⟶ Z ⊗ B` of one disc, with a strand coloured `K` around
it that crosses the leg `Z`, and the mate `R : Z ⟶ A` of the vertex of the other disc give a
vertex `𝟙 ⟶ A ⊗ (K ⊗ (B ⊗ K'))` of the new 2-cell.

## Main definitions

* `crossCup`: this vertex, for any crossing of `K` with `Z` and any cup of the strand.
* `circleVertex`: this vertex for a leg coloured by an object of the Drinfeld centre, crossed by
  the inverse of its half-braiding.

## Main results

* `crossCup_comp`: a morphism of the strand that commutes with the crossings moves to the cup.
* `crossCup_natural_legs`: the vertex is natural in the legs.
* `contractLeg_close_cross`: the mate of a vertex inside a loop is the loop around the mate.
-/

universe w v u

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory StringNet

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The vertex `v` inside a strand `K`, `K'` created by `cup`, which crosses the leg `Z` by `c`,
with the morphism `R` applied to this leg. -/
def crossCup {Z A B K K' : C} (c : K ⊗ Z ⟶ Z ⊗ K) (R : Z ⟶ A) (cup : 𝟙_ C ⟶ K ⊗ K')
    (v : 𝟙_ C ⟶ Z ⊗ B) : 𝟙_ C ⟶ A ⊗ (K ⊗ (B ⊗ K')) :=
  cup ≫ K ◁ ((λ_ K').inv ≫ v ▷ K' ≫ (α_ Z B K').hom) ≫ (α_ K Z (B ⊗ K')).inv ≫
    c ▷ (B ⊗ K') ≫ (α_ Z K (B ⊗ K')).hom ≫ R ▷ (K ⊗ (B ⊗ K'))

/-- The vertex of the 2-cell made from two embedded discs: the vertex `v` of the second disc,
coloured by the object `y` of the Drinfeld centre, inside a strand coloured `K` that crosses
its leg by the inverse half-braiding, with the mate `R` of the vertex of the first disc on that
leg. -/
def circleVertex [RightRigidCategory C] (y : Center C) {A B : C} (R : y.1 ⟶ A)
    (v : 𝟙_ C ⟶ y.1 ⊗ B) (K : C) : 𝟙_ C ⟶ A ⊗ (K ⊗ (B ⊗ (Kᘁ : C))) :=
  crossCup (y.2.β K).inv R (η_ K (Kᘁ : C)) v

/-- Morphisms of the two halves of the strand that commute with the crossings may be applied
after the vertex or to the cup. -/
theorem crossCup_comp {Z A B K K' L L' : C} (cK : K ⊗ Z ⟶ Z ⊗ K) (cL : L ⊗ Z ⟶ Z ⊗ L)
    (g : K ⟶ L) (g' : K' ⟶ L') (hg : g ▷ Z ≫ cL = cK ≫ Z ◁ g) (R : Z ⟶ A)
    (cup : 𝟙_ C ⟶ K ⊗ K') (v : 𝟙_ C ⟶ Z ⊗ B) :
    crossCup cK R cup v ≫ A ◁ (g ⊗ₘ B ◁ g') = crossCup cL R (cup ≫ (g ⊗ₘ g')) v := by
  symm
  calc
    _ = 𝟙 _ ⊗≫ cup ⊗≫ (g ▷ K' ⊗≫ L ◁ ((𝟙_ C) ◁ g' ≫ v ▷ L')) ⊗≫
          cL ▷ (B ⊗ L') ⊗≫ R ▷ (L ⊗ (B ⊗ L')) ⊗≫ 𝟙 _ := by
      dsimp only [crossCup]
      rw [tensorHom_def]
      monoidal
    _ = 𝟙 _ ⊗≫ cup ⊗≫ ((g ▷ ((𝟙_ C) ⊗ K') ≫ L ◁ (v ▷ K'))) ⊗≫
          (L ◁ (Z ⊗ B) ◁ g') ⊗≫ cL ▷ (B ⊗ L') ⊗≫ R ▷ (L ⊗ (B ⊗ L')) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ cup ⊗≫ K ◁ (v ▷ K') ⊗≫ ((g ▷ Z) ▷ (B ⊗ K')) ⊗≫
          (((L ⊗ Z) ◁ (B ◁ g')) ≫ cL ▷ (B ⊗ L')) ⊗≫ R ▷ (L ⊗ (B ⊗ L')) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ cup ⊗≫ K ◁ (v ▷ K') ⊗≫ ((g ▷ Z ≫ cL) ▷ (B ⊗ K')) ⊗≫
          (((Z ⊗ L) ◁ (B ◁ g') ≫ R ▷ L ▷ (B ⊗ L'))) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ cup ⊗≫ K ◁ (v ▷ K') ⊗≫ cK ▷ (B ⊗ K') ⊗≫ ((Z ◁ g ≫ R ▷ L) ▷ (B ⊗ K')) ⊗≫
          ((A ⊗ L) ◁ (B ◁ g')) ⊗≫ 𝟙 _ := by
      rw [hg, whisker_exchange]
      monoidal
    _ = _ := by
      rw [whisker_exchange]
      dsimp only [crossCup]
      rw [tensorHom_def]
      monoidal

/-- The vertex is natural in the legs of both vertices. -/
theorem crossCup_natural_legs {Z A A₂ B B₂ K K' : C} (c : K ⊗ Z ⟶ Z ⊗ K) (R : Z ⟶ A)
    (a : A ⟶ A₂) (cup : 𝟙_ C ⟶ K ⊗ K') (v : 𝟙_ C ⟶ Z ⊗ B) (b : B ⟶ B₂) :
    crossCup c (R ≫ a) cup (v ≫ Z ◁ b) = crossCup c R cup v ≫ (a ⊗ₘ K ◁ (b ▷ K')) := by
  calc
    _ = 𝟙 _ ⊗≫ cup ⊗≫ K ◁ (v ▷ K') ⊗≫
          (((K ⊗ Z) ◁ (b ▷ K')) ≫ c ▷ (B₂ ⊗ K')) ⊗≫ (R ≫ a) ▷ (K ⊗ (B₂ ⊗ K')) ⊗≫ 𝟙 _ := by
      dsimp only [crossCup]
      monoidal
    _ = 𝟙 _ ⊗≫ cup ⊗≫ K ◁ (v ▷ K') ⊗≫ c ▷ (B ⊗ K') ⊗≫
          ((Z ◁ (K ◁ b ▷ K')) ≫ (R ≫ a) ▷ (K ⊗ (B₂ ⊗ K'))) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      monoidal
    _ = _ := by
      rw [whisker_exchange]
      dsimp only [crossCup]
      rw [tensorHom_def]
      monoidal

section Linear

variable [Preadditive C]

/-- The vertex is additive in the cup. -/
theorem crossCup_sum_cup {Z A B K K' : C} (c : K ⊗ Z ⟶ Z ⊗ K) (R : Z ⟶ A) (v : 𝟙_ C ⟶ Z ⊗ B)
    {ι : Type*} (s : Finset ι) (cup : ι → (𝟙_ C ⟶ K ⊗ K')) :
    crossCup c R (∑ i ∈ s, cup i) v = ∑ i ∈ s, crossCup c R (cup i) v := by
  simp only [crossCup, Preadditive.sum_comp]

/-- The vertex is homogeneous in the cup. -/
theorem crossCup_smul_cup {k : Type w} [Semiring k] [Linear k C] {Z A B K K' : C}
    (c : K ⊗ Z ⟶ Z ⊗ K) (R : Z ⟶ A) (v : 𝟙_ C ⟶ Z ⊗ B) (a : k) (cup : 𝟙_ C ⟶ K ⊗ K') :
    crossCup c R (a • cup) v = a • crossCup c R cup v := by
  simp only [crossCup, Linear.smul_comp]

end Linear

/-- The mate, under a pairing `π` of the legs, of a vertex inside a loop that crosses its leg by
`c₁` is the loop around the mate of the vertex, crossed by `c`, when `c` and `c₁` agree under
the pairing. -/
theorem contractLeg_close_cross {Z Z₁ P Q A A' P' : C} (π : Z ⊗ Z₁ ⟶ 𝟙_ C)
    (c₁ : P ⊗ Z₁ ⟶ Z₁ ⊗ P) (c : Z ⊗ P ⟶ P ⊗ Z)
    (hc : Z ◁ c₁ ≫ (α_ Z Z₁ P).inv ≫ π ▷ P ≫ (λ_ P).hom =
      (α_ Z P Z₁).inv ≫ c ▷ Z₁ ≫ (α_ P Z Z₁).hom ≫ P ◁ π ≫ (ρ_ P).hom)
    (cl : 𝟙_ C ⟶ P ⊗ Q) (ev : P' ⊗ Q ⟶ 𝟙_ C) (t : P ⊗ A ⟶ A' ⊗ P') (u : 𝟙_ C ⟶ Z₁ ⊗ A) :
    contractLeg π (close cl ev ((ρ_ P).inv ≫ P ◁ u ≫ (α_ P Z₁ A).inv ≫ c₁ ▷ A ≫
        (α_ Z₁ P A).hom ≫ Z₁ ◁ t ≫ (α_ Z₁ A' P').inv)) =
      crossClose c cl ev t (contractLeg π u) := by
  calc
    _ = 𝟙 _ ⊗≫ Z ◁ cl ⊗≫ (Z ◁ (P ◁ u)) ▷ Q ⊗≫ (Z ◁ c₁) ▷ (A ⊗ Q) ⊗≫
          ((Z ⊗ Z₁) ◁ ((t ▷ Q) ⊗≫ A' ◁ ev) ≫ π ▷ (A' ⊗ 𝟙_ C)) ⊗≫ 𝟙 _ := by
      dsimp only [close, contractLeg]
      monoidal
    _ = 𝟙 _ ⊗≫ Z ◁ cl ⊗≫ (Z ◁ (P ◁ u)) ▷ Q ⊗≫
          ((Z ◁ c₁ ≫ (α_ Z Z₁ P).inv ≫ π ▷ P ≫ (λ_ P).hom)) ▷ (A ⊗ Q) ⊗≫
          ((t ▷ Q) ⊗≫ A' ◁ ev) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ Z ◁ cl ⊗≫ (((Z ⊗ P) ◁ u ≫ c ▷ (Z₁ ⊗ A))) ▷ Q ⊗≫ (P ◁ π) ▷ (A ⊗ Q) ⊗≫
          ((t ▷ Q) ⊗≫ A' ◁ ev) ⊗≫ 𝟙 _ := by
      rw [hc]
      monoidal
    _ = _ := by
      rw [whisker_exchange]
      dsimp only [crossClose, contractLeg]
      monoidal

end ShortProofs.TuraevViroExtended
