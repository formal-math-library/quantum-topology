/-
The calculus of partial traces in a pivotal category.
-/
import Canon.Lemmas.Pivotal.Linear
import Canon.Lemmas.TensorCat.PivotalDim
import Canon.Lemmas.ModifiedTrace.RibbonSystem
import Canon.Lemmas.CategoryTheory.DualityFunctor
import Canon.TensorCat.PartialTrace

/-!
# Partial traces in a pivotal category

In a pivotal category the right dual `Xᘁ` is a two-sided dual of `X`, so that every object has
a right and a left partial trace, `PivotalCategoryB.ptrRight` and `PivotalCategoryB.ptrLeft`.
They are natural in the strand that is kept, cyclic in the strand that is closed, compatible
with tensor products, and they commute with each other.

The cap followed by the cup on `Vᘁ ⊗ V` (and on `V ⊗ Vᘁ`) turns a morphism `i : U ⟶ V ⊗ R` and a
morphism `p : V ⊗ R ⟶ U` into an endomorphism of `Vᘁ ⊗ U` (of `U ⊗ Vᘁ` for `R ⊗ V`): one of its
partial traces is `i ≫ p`, the other is the dual of the partial trace of `p ≫ i` over `R`.

## Main results

* `PivotalCategoryB.ptrLeft_capCup`, `PivotalCategoryB.ptrRight_capCup`,
  `PivotalCategoryB.ptrRight_capCup'`, `PivotalCategoryB.ptrLeft_capCup'`: the partial traces of
  these endomorphisms.
* `PivotalCategoryB.ptrLeft_ptrRight`: the two partial traces commute.
* `PivotalCategoryB.partialTracePlus_eq_ptrRight`: the link with `TensorCat.partialTracePlus`.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace CategoryTheory

namespace PivotalCategoryB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

attribute [local instance] leftDualPairing

/-- The right partial trace over `W` of `f : V ⊗ W ⟶ V' ⊗ W`. -/
def ptrRight (W : C) {V V' : C} (f : V ⊗ W ⟶ V' ⊗ W) : V ⟶ V' :=
  Pivotal.rightPartialTrace W (Wᘁ : C) f

/-- The left partial trace over `W` of `f : W ⊗ V ⟶ W ⊗ V'`. -/
def ptrLeft (W : C) {V V' : C} (f : W ⊗ V ⟶ W ⊗ V') : V ⟶ V' :=
  Pivotal.leftPartialTrace W (Wᘁ : C) f

/-- The pivotal isomorphisms, as a natural isomorphism to the double dual functor. -/
def pivotalNatIso : 𝟭 C ≅ doubleDualFunctor C :=
  NatIso.ofComponents (fun X => pivotalIso X) fun f => pivotalIso_naturality f

/-- The partial trace `id ⊗ Tr₊` of the pivotal isomorphisms is the right partial trace. -/
theorem partialTracePlus_eq_ptrRight {X Y : C} (f : X ⊗ Y ⟶ X ⊗ Y) :
    TensorCat.partialTracePlus pivotalNatIso f = ptrRight Y f := by
  dsimp only [TensorCat.partialTracePlus, ptrRight, Pivotal.rightPartialTrace, pivotalNatIso]
  simp [leftDualPairing_evaluation]
  rfl

/-- The partial trace `Tr₋ ⊗ id` of the pivotal isomorphisms is the left partial trace. -/
theorem partialTraceMinus_eq_ptrLeft {X Y : C} (f : X ⊗ Y ⟶ X ⊗ Y) :
    TensorCat.partialTraceMinus pivotalNatIso f = ptrLeft X f := by
  dsimp only [TensorCat.partialTraceMinus, ptrLeft, Pivotal.leftPartialTrace, pivotalNatIso]
  simp [leftDualPairing_coevaluation]
  rfl

section Natural

variable (W : C) {U V V' U' : C}

/-- The right partial trace is natural in the source of the strand that is kept. -/
theorem ptrRight_comp_left (g : U ⟶ V) (h : V ⊗ W ⟶ V' ⊗ W) :
    ptrRight W (g ▷ W ≫ h) = g ≫ ptrRight W h :=
  Pivotal.rightPartialTrace_comp_left W (Wᘁ : C) g h

/-- The right partial trace is natural in the target of the strand that is kept. -/
theorem ptrRight_comp_right (h : V ⊗ W ⟶ V' ⊗ W) (g : V' ⟶ U) :
    ptrRight W (h ≫ g ▷ W) = ptrRight W h ≫ g :=
  Pivotal.rightPartialTrace_comp_right W (Wᘁ : C) h g

/-- The right partial trace is natural in the strand that is kept. -/
theorem ptrRight_natural (g : U ⟶ V) (h : V ⊗ W ⟶ V' ⊗ W) (g' : V' ⟶ U') :
    ptrRight W (g ▷ W ≫ h ≫ g' ▷ W) = g ≫ ptrRight W h ≫ g' := by
  rw [ptrRight_comp_left, ptrRight_comp_right]

/-- The left partial trace is natural in the source of the strand that is kept. -/
theorem ptrLeft_comp_left (g : U ⟶ V) (h : W ⊗ V ⟶ W ⊗ V') :
    ptrLeft W (W ◁ g ≫ h) = g ≫ ptrLeft W h :=
  Pivotal.leftPartialTrace_comp_left W (Wᘁ : C) g h

/-- The left partial trace is natural in the target of the strand that is kept. -/
theorem ptrLeft_comp_right (h : W ⊗ V ⟶ W ⊗ V') (g : V' ⟶ U) :
    ptrLeft W (h ≫ W ◁ g) = ptrLeft W h ≫ g :=
  Pivotal.leftPartialTrace_comp_right W (Wᘁ : C) h g

/-- The left partial trace is natural in the strand that is kept. -/
theorem ptrLeft_natural (g : U ⟶ V) (h : W ⊗ V ⟶ W ⊗ V') (g' : V' ⟶ U') :
    ptrLeft W (W ◁ g ≫ h ≫ W ◁ g') = g ≫ ptrLeft W h ≫ g' := by
  rw [ptrLeft_comp_left, ptrLeft_comp_right]

/-- A morphism may be moved around the loop of the right partial trace. -/
theorem ptrRight_cyclic {W' : C} (p : W ⟶ W') (h : V ⊗ W' ⟶ V' ⊗ W) :
    ptrRight W (V ◁ p ≫ h) = ptrRight W' (h ≫ V' ◁ p) :=
  Pivotal.rightPartialTrace_cyclic W (Wᘁ : C) W' (W'ᘁ : C) p (matesAgree p) h

/-- A morphism may be moved around the loop of the left partial trace. -/
theorem ptrLeft_cyclic {W' : C} (p : W ⟶ W') (h : W' ⊗ V ⟶ W ⊗ V') :
    ptrLeft W (p ▷ V ≫ h) = ptrLeft W' (h ≫ p ▷ V') :=
  Pivotal.leftPartialTrace_cyclic W (Wᘁ : C) W' (W'ᘁ : C) p (matesAgree p) h

/-- The right partial trace commutes with whiskering on the left. -/
theorem ptrRight_whiskerLeft (Z : C) (a : V ⊗ W ⟶ V' ⊗ W) :
    ptrRight W ((α_ Z V W).hom ≫ Z ◁ a ≫ (α_ Z V' W).inv) = Z ◁ ptrRight W a :=
  Pivotal.rightPartialTrace_whiskerLeft W (Wᘁ : C) Z a

/-- The left partial trace commutes with whiskering on the right. -/
theorem ptrLeft_whiskerRight (a : W ⊗ V ⟶ W ⊗ V') (Z : C) :
    ptrLeft W ((α_ W V Z).inv ≫ a ▷ Z ≫ (α_ W V' Z).hom) = ptrLeft W a ▷ Z :=
  Pivotal.leftPartialTrace_whiskerRight W (Wᘁ : C) a Z

end Natural

/-- The right partial trace over a tensor product is the iterated partial trace. -/
theorem ptrRight_tensor (X Y : C) {V V' : C} (h : V ⊗ (X ⊗ Y) ⟶ V' ⊗ (X ⊗ Y)) :
    ptrRight (X ⊗ Y) h =
      ptrRight X (ptrRight Y ((α_ V X Y).hom ≫ h ≫ (α_ V' X Y).inv)) := by
  dsimp only [ptrRight]
  rw [← Pivotal.rightPartialTrace_eq_of_matesAgree (X ⊗ Y) ((Yᘁ : C) ⊗ (Xᘁ : C))
    ((X ⊗ Y)ᘁ : C) (matesAgree_id_tensor_rightDual X Y), Pivotal.rightPartialTrace_tensor]

/-- The left partial trace over a tensor product is the iterated partial trace. -/
theorem ptrLeft_tensor (X Y : C) {V V' : C} (h : (X ⊗ Y) ⊗ V ⟶ (X ⊗ Y) ⊗ V') :
    ptrLeft (X ⊗ Y) h =
      ptrLeft Y (ptrLeft X ((α_ X Y V).inv ≫ h ≫ (α_ X Y V').hom)) := by
  dsimp only [ptrLeft]
  rw [← Pivotal.leftPartialTrace_eq_of_matesAgree (X ⊗ Y) ((Yᘁ : C) ⊗ (Xᘁ : C))
    ((X ⊗ Y)ᘁ : C) (matesAgree_id_tensor_rightDual X Y), Pivotal.leftPartialTrace_tensor]

/-- The left and the right partial trace commute. -/
theorem ptrLeft_ptrRight (A W : C) {V V' : C} (m : A ⊗ (V ⊗ W) ⟶ A ⊗ (V' ⊗ W)) :
    ptrLeft A (ptrRight W ((α_ A V W).hom ≫ m ≫ (α_ A V' W).inv)) =
      ptrRight W (ptrLeft A m) :=
  ModifiedTrace.leftPartialTrace_rightPartialTrace A (Aᘁ : C) W (Wᘁ : C) m

/-- The cap of `V` followed by the cup of the pivotal left duality, on `Vᘁ ⊗ V`. -/
def capCupLeft (V : C) : (Vᘁ : C) ⊗ V ⟶ (Vᘁ : C) ⊗ V :=
  ε_ V (Vᘁ : C) ≫ η_ (Vᘁ : C) V

/-- The cap of the pivotal left duality of `V` followed by the cup, on `V ⊗ Vᘁ`. -/
def capCupRight (V : C) : V ⊗ (Vᘁ : C) ⟶ V ⊗ (Vᘁ : C) :=
  ε_ (Vᘁ : C) V ≫ η_ V (Vᘁ : C)

/-- The left partial trace over `Vᘁ` of cap and cup is the identity of `V`. -/
theorem ptrLeft_capCupLeft (V : C) : ptrLeft (Vᘁ : C) (capCupLeft V) = 𝟙 V := by
  dsimp only [ptrLeft]
  rw [← Pivotal.leftPartialTrace_eq_of_matesAgree (Vᘁ : C) V ((Vᘁ : C)ᘁ : C)
    (matesAgree_id_rightDual V)]
  dsimp only [Pivotal.leftPartialTrace, capCupLeft]
  calc
    _ = 𝟙 _ ⊗≫ (η_ V (Vᘁ : C) ▷ V ⊗≫ V ◁ ε_ V (Vᘁ : C)) ⊗≫
          (V ◁ η_ (Vᘁ : C) V ⊗≫ ε_ (Vᘁ : C) V ▷ V) ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation'', ExactPairing.coevaluation_evaluation'']
      monoidal

/-- The right partial trace over `Vᘁ` of cap and cup is the identity of `V`. -/
theorem ptrRight_capCupRight (V : C) : ptrRight (Vᘁ : C) (capCupRight V) = 𝟙 V := by
  dsimp only [ptrRight]
  rw [← Pivotal.rightPartialTrace_eq_of_matesAgree (Vᘁ : C) V ((Vᘁ : C)ᘁ : C)
    (matesAgree_id_rightDual V)]
  dsimp only [Pivotal.rightPartialTrace, capCupRight]
  calc
    _ = 𝟙 _ ⊗≫ (V ◁ η_ (Vᘁ : C) V ⊗≫ ε_ (Vᘁ : C) V ▷ V) ⊗≫
          (η_ V (Vᘁ : C) ▷ V ⊗≫ V ◁ ε_ V (Vᘁ : C)) ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation'', ExactPairing.coevaluation_evaluation'']
      monoidal

/-- The right partial trace over `V` of cap and cup, followed by `f` on `V`, is the dual of
`f`. -/
theorem ptrRight_capCupLeft_whiskerLeft {V : C} (f : V ⟶ V) :
    ptrRight V (capCupLeft V ≫ (Vᘁ : C) ◁ f) = fᘁ := by
  have hm : Pivotal.leftMate V (Vᘁ : C) V (Vᘁ : C) f = fᘁ := (matesAgree f).symm
  rw [← hm]
  dsimp only [ptrRight, Pivotal.rightPartialTrace, Pivotal.leftMate, capCupLeft]
  calc
    _ = 𝟙 _ ⊗≫ ((Vᘁ : C) ◁ η_ V (Vᘁ : C) ⊗≫ ε_ V (Vᘁ : C) ▷ (Vᘁ : C)) ⊗≫
          η_ (Vᘁ : C) V ▷ (Vᘁ : C) ⊗≫
          ((Vᘁ : C) ◁ f) ▷ (Vᘁ : C) ⊗≫ (Vᘁ : C) ◁ ε_ (Vᘁ : C) V ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [ExactPairing.coevaluation_evaluation'']; monoidal

/-- The left partial trace over `V` of cap and cup, followed by `f` on `V`, is the dual of
`f`. -/
theorem ptrLeft_capCupRight_whiskerRight {V : C} (f : V ⟶ V) :
    ptrLeft V (capCupRight V ≫ f ▷ (Vᘁ : C)) = fᘁ := by
  have hm : fᘁ = Pivotal.rightMate V (Vᘁ : C) V (Vᘁ : C) f := rfl
  rw [hm]
  dsimp only [ptrLeft, Pivotal.leftPartialTrace, Pivotal.rightMate, capCupRight]
  calc
    _ = 𝟙 _ ⊗≫ (η_ (Vᘁ : C) V ▷ (Vᘁ : C) ⊗≫ (Vᘁ : C) ◁ ε_ (Vᘁ : C) V) ⊗≫
          (Vᘁ : C) ◁ η_ V (Vᘁ : C) ⊗≫ (Vᘁ : C) ◁ (f ▷ (Vᘁ : C)) ⊗≫
          ε_ V (Vᘁ : C) ▷ (Vᘁ : C) ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation'']; monoidal

section CapCup

variable {U V R : C}

/-- The endomorphism of `Vᘁ ⊗ U` made from `i : U ⟶ V ⊗ R` and `p : V ⊗ R ⟶ U`. -/
def capCup (i : U ⟶ V ⊗ R) (p : V ⊗ R ⟶ U) : (Vᘁ : C) ⊗ U ⟶ (Vᘁ : C) ⊗ U :=
  (Vᘁ : C) ◁ i ≫ ((α_ (Vᘁ : C) V R).inv ≫ capCupLeft V ▷ R ≫ (α_ (Vᘁ : C) V R).hom) ≫
    (Vᘁ : C) ◁ p

/-- The endomorphism of `U ⊗ Vᘁ` made from `i : U ⟶ R ⊗ V` and `p : R ⊗ V ⟶ U`. -/
def capCup' (i : U ⟶ R ⊗ V) (p : R ⊗ V ⟶ U) : U ⊗ (Vᘁ : C) ⟶ U ⊗ (Vᘁ : C) :=
  i ▷ (Vᘁ : C) ≫ ((α_ R V (Vᘁ : C)).hom ≫ R ◁ capCupRight V ≫ (α_ R V (Vᘁ : C)).inv) ≫
    p ▷ (Vᘁ : C)

/-- The left partial trace over `Vᘁ` of `capCup i p` is `i ≫ p`. -/
theorem ptrLeft_capCup (i : U ⟶ V ⊗ R) (p : V ⊗ R ⟶ U) :
    ptrLeft (Vᘁ : C) (capCup i p) = i ≫ p := by
  rw [capCup, ptrLeft_natural, ptrLeft_whiskerRight, ptrLeft_capCupLeft, id_whiskerRight,
    Category.id_comp]

/-- The right partial trace over `Vᘁ` of `capCup' i p` is `i ≫ p`. -/
theorem ptrRight_capCup' (i : U ⟶ R ⊗ V) (p : R ⊗ V ⟶ U) :
    ptrRight (Vᘁ : C) (capCup' i p) = i ≫ p := by
  rw [capCup', ptrRight_natural, ptrRight_whiskerLeft, ptrRight_capCupRight,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- The right partial trace over `U` of `capCup i p` is the dual of the right partial trace of
`p ≫ i` over `R`. -/
theorem ptrRight_capCup (i : U ⟶ V ⊗ R) (p : V ⊗ R ⟶ U) :
    ptrRight U (capCup i p) = (ptrRight R (p ≫ i))ᘁ := by
  rw [capCup, ptrRight_cyclic, ptrRight_tensor]
  have h : (α_ (Vᘁ : C) V R).hom ≫
      ((((α_ (Vᘁ : C) V R).inv ≫ capCupLeft V ▷ R ≫ (α_ (Vᘁ : C) V R).hom) ≫
        (Vᘁ : C) ◁ p) ≫ (Vᘁ : C) ◁ i) ≫ (α_ (Vᘁ : C) V R).inv =
      capCupLeft V ▷ R ≫
        ((α_ (Vᘁ : C) V R).hom ≫ (Vᘁ : C) ◁ (p ≫ i) ≫ (α_ (Vᘁ : C) V R).inv) := by
    simp
  rw [h, ptrRight_comp_left, ptrRight_whiskerLeft]
  exact ptrRight_capCupLeft_whiskerLeft _

/-- The left partial trace over `U` of `capCup' i p` is the dual of the left partial trace of
`p ≫ i` over `R`. -/
theorem ptrLeft_capCup' (i : U ⟶ R ⊗ V) (p : R ⊗ V ⟶ U) :
    ptrLeft U (capCup' i p) = (ptrLeft R (p ≫ i))ᘁ := by
  rw [capCup', ptrLeft_cyclic, ptrLeft_tensor]
  have h : (α_ R V (Vᘁ : C)).inv ≫
      ((((α_ R V (Vᘁ : C)).hom ≫ R ◁ capCupRight V ≫ (α_ R V (Vᘁ : C)).inv) ≫
        p ▷ (Vᘁ : C)) ≫ i ▷ (Vᘁ : C)) ≫ (α_ R V (Vᘁ : C)).hom =
      R ◁ capCupRight V ≫
        ((α_ R V (Vᘁ : C)).inv ≫ (p ≫ i) ▷ (Vᘁ : C) ≫ (α_ R V (Vᘁ : C)).hom) := by
    simp
  rw [h, ptrLeft_comp_left, ptrLeft_whiskerRight]
  exact ptrLeft_capCupRight_whiskerRight _

end CapCup

section Linear

variable [Preadditive C] [MonoidalPreadditive C]

/-- The right partial trace commutes with finite sums. -/
theorem ptrRight_sum (W : C) {V V' : C} {J : Type*} (s : Finset J)
    (h : J → (V ⊗ W ⟶ V' ⊗ W)) : ptrRight W (∑ j ∈ s, h j) = ∑ j ∈ s, ptrRight W (h j) :=
  Pivotal.rightPartialTrace_sum W (Wᘁ : C) s h

/-- The left partial trace commutes with finite sums. -/
theorem ptrLeft_sum (W : C) {V V' : C} {J : Type*} (s : Finset J)
    (h : J → (W ⊗ V ⟶ W ⊗ V')) : ptrLeft W (∑ j ∈ s, h j) = ∑ j ∈ s, ptrLeft W (h j) :=
  Pivotal.leftPartialTrace_sum W (Wᘁ : C) s h

variable {k : Type w} [Semiring k] [Linear k C] [MonoidalLinear k C]

end Linear

end PivotalCategoryB

end CategoryTheory
