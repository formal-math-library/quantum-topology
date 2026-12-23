import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# The coend algebra of a braided monoidal category

In a braided category the coend of `Vᘁ ⊗ V` over the objects with right duals carries an algebra
structure: to multiply two of the pairs, the dual of the second crosses over the whole first pair,
which leaves the pair of the tensor product.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon

universe v u

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- A family of maps `Vᘁ ⊗ V ⟶ pt`, one for every object with a right dual, which gives for each
`f : V ⟶ W` the same map on `Wᘁ ⊗ V` through `f` as through its mate.


-/
structure CoendCowedge where
  /-- The target of the family. -/
  pt : C
  /-- The map out of a pair. -/
  ι : ∀ (V : C) [HasRightDual V], (Vᘁ : C) ⊗ V ⟶ pt
  /-- A map of objects and its mate are identified. -/
  dinatural : ∀ {V W : C} [HasRightDual V] [HasRightDual W] (f : V ⟶ W),
    (Wᘁ : C) ◁ f ≫ ι W = fᘁ ▷ V ≫ ι V

variable {C}

/-- A family is universal, its target being the coend, when every other family factors through it
by exactly one map.


-/
def CoendCowedge.IsUniversal (c : CoendCowedge C) : Prop :=
  ∀ d : CoendCowedge C, ∃! φ : c.pt ⟶ d.pt, ∀ (V : C) [HasRightDual V], c.ι V ≫ φ = d.ι V

variable [BraidedCategory C]

/-- The braiding which carries two pairs to the pair of the tensor product: the dual of the second
object crosses over the whole first pair. -/
def coendMulComponent (V W : C) [HasRightDual V] [HasRightDual W] :
    ((Vᘁ : C) ⊗ V) ⊗ ((Wᘁ : C) ⊗ W) ⟶ ((Wᘁ : C) ⊗ (Vᘁ : C)) ⊗ (V ⊗ W) :=
  (α_ ((Vᘁ : C) ⊗ V) (Wᘁ : C) W).inv ≫ (β_ ((Vᘁ : C) ⊗ V) (Wᘁ : C)).hom ▷ W ≫
    (α_ (Wᘁ : C) ((Vᘁ : C) ⊗ V) W).hom ≫ (Wᘁ : C) ◁ (α_ (Vᘁ : C) V W).hom ≫
      (α_ (Wᘁ : C) (Vᘁ : C) (V ⊗ W)).inv

variable (C) in
/-- The coend algebra `F_A` of a braided category: the coend of the pairs `Vᘁ ⊗ V`, with the
product which on two pairs is the braiding of the dual of the second past the first pair followed by
the map of the pair of `V ⊗ W`, and whose unit is the map of the pair of the unit object.


-/
structure CoendAlgebra extends CoendCowedge C where
  /-- The family is universal. -/
  isUniversal : toCoendCowedge.IsUniversal
  /-- Maps out of the square of the coend agree if they agree on pairs of components. -/
  tensor_hom_ext : ∀ {X : C} (f g : pt ⊗ pt ⟶ X),
    (∀ (V W : C) [HasRightDual V] [HasRightDual W],
      (ι V ⊗ₘ ι W) ≫ f = (ι V ⊗ₘ ι W) ≫ g) → f = g
  /-- The algebra structure. -/
  monObj : MonObj pt
  /-- The product of two components. -/
  mul_ι : ∀ (V W : C) [HasRightDual V] [HasRightDual W],
    (ι V ⊗ₘ ι W) ≫ monObj.mul = coendMulComponent V W ≫ @ι (V ⊗ W) hasRightDualTensor
  /-- The unit is the component of the unit object. -/
  one_ι : monObj.one = (λ_ (𝟙_ C)).inv ≫ ι (𝟙_ C)

/-- The coend algebra as an algebra object. -/
abbrev CoendAlgebra.toMon (F : CoendAlgebra C) : Mon C where
  X := F.pt
  mon := F.monObj

end Canon

end
