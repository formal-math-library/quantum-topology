import Canon.TensorCat.RightModule.LeftAction
import Canon.TensorCat.RightModule.Monoidal

/-!
# The action on right modules as the tensor product with free modules

Let `A` be a commutative algebra in a braided monoidal category `C` with coequalizers preserved by
the tensor product.  The category of right `A`-modules is a module category over `C`, an object
`X` acting on a module `N` by `X ⊗ N`, and a monoidal category, with the tensor product over `A`.
The two agree: `X ⊗ N` is `(X ⊗ A) ⊗_A N`, the tensor product over `A` of the free module on `X`
with `N`, naturally in both variables.

## Main definitions

* `TensorCat.RightMod.freeTensorActionIso X N`: the isomorphism of `(X ⊗ A) ⊗_A N` with `X ⊗ N`.
-/

universe v u

open CategoryTheory MonoidalCategory BraidedCategory MonoidalLeftAction Limits MonObj

namespace TensorCat.RightMod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {A : C} [MonObj A]

/-- The morphism `u ⊗ A` of free modules given by a morphism `u` of `C`. -/
def freeActionMap (A : C) [MonObj A] {X Y : C} (u : X ⟶ Y) : free A X ⟶ free A Y :=
  u ⊵ₗ unit A

/-- The morphism `(X ⊗ A) ⊗ N ⟶ X ⊗ N` by which `A` acts on `N` from the left, through the
braiding. -/
def freeAct (X : C) (N : RightMod A) : (free A X).X ⊗ N.X ⟶ X ⊗ N.X :=
  (α_ X A N.X).hom ≫ X ◁ ((β_ A N.X).hom ≫ N.act)

/-- The morphism `X ⟶ X ⊗ A` given by the unit of `A`. -/
def freeUnit (A : C) [MonObj A] (X : C) : X ⟶ (free A X).X :=
  (ρ_ X).inv ≫ X ◁ η[A]

/-- The unit of `A` acts on `N` as the identity. -/
theorem freeUnit_freeAct (X : C) (N : RightMod A) :
    freeUnit A X ▷ N.X ≫ freeAct X N = 𝟙 (X ⊗ N.X) := by
  have h := lact_one N
  calc ((ρ_ X).inv ≫ X ◁ η[A]) ▷ N.X ≫ (α_ X A N.X).hom ≫ X ◁ ((β_ A N.X).hom ≫ N.act)
      = (ρ_ X).inv ▷ N.X ≫ (α_ X (𝟙_ C) N.X).hom ≫
          X ◁ (η[A] ▷ N.X ≫ (β_ A N.X).hom ≫ N.act) := by monoidal
    _ = 𝟙 (X ⊗ N.X) := by
        rw [h]
        monoidal

/-- The morphism `X ⊗ A ⟶ (X ⊗ A) ⊗ A` given by the unit of `A` in the middle. -/
def freeInsert (A : C) [MonObj A] (X : C) : (free A X).X ⟶ (free A X).X ⊗ A :=
  freeUnit A X ▷ A

omit [BraidedCategory C] in
/-- Multiplication by the unit of `A` is the identity of the free module. -/
theorem freeInsert_act (X : C) : freeInsert A X ≫ (free A X).act = 𝟙 (free A X).X := by
  change ((ρ_ X).inv ≫ X ◁ η[A]) ▷ A ≫ (α_ X A A).hom ≫ X ◁ μ[A] = 𝟙 (X ⊗ A)
  rw [comp_whiskerRight, Category.assoc, associator_naturality_middle_assoc,
    ← MonoidalCategory.whiskerLeft_comp, MonObj.one_mul]
  monoidal

/-- Acting on `N` from the left and inserting the unit of `A` can be exchanged. -/
theorem freeAct_freeUnit (X : C) (N : RightMod A) :
    freeAct X N ≫ freeUnit A X ▷ N.X = freeInsert A X ▷ N.X ≫
      (α_ (free A X).X A N.X).hom ≫ (free A X).X ◁ ((β_ A N.X).hom ≫ N.act) := by
  refine Eq.trans ?_ (associator_naturality_left_assoc (freeUnit A X) A N.X _).symm
  rw [← whisker_exchange, ← Category.assoc]
  rfl

/-- The left action of `A` is natural in the module. -/
theorem freeAct_naturality_right (X : C) {N N' : RightMod A} (f : N ⟶ N') :
    (free A X).X ◁ f.1 ≫ freeAct X N' = freeAct X N ≫ X ◁ f.1 := by
  refine (associator_naturality_right_assoc X A f.1 _).trans ?_
  rw [← MonoidalCategory.whiskerLeft_comp, ← hom_lact, MonoidalCategory.whiskerLeft_comp]
  exact (Category.assoc _ _ _).symm

/-- The left action of `A` is natural in the object. -/
theorem freeAct_naturality_left {X Y : C} (u : X ⟶ Y) (N : RightMod A) :
    (freeActionMap A u).1 ▷ N.X ≫ freeAct Y N = freeAct X N ≫ u ▷ N.X := by
  refine (associator_naturality_left_assoc u A N.X _).trans ?_
  rw [← whisker_exchange]
  exact (Category.assoc _ _ _).symm

variable [IsCommMonObj A]

/-- The left action gives the same result whether `A` multiplies the free module or acts on `N`. -/
theorem freeAct_condition (X : C) (N : RightMod A) :
    (free A X).act ▷ N.X ≫ freeAct X N =
      (α_ (free A X).X A N.X).hom ≫ (free A X).X ◁ ((β_ A N.X).hom ≫ N.act) ≫ freeAct X N := by
  have key : ∀ l : A ⊗ N.X ⟶ N.X, μ[A] ▷ N.X ≫ l = (α_ A A N.X).hom ≫ A ◁ l ≫ l →
      ((α_ X A A).hom ≫ X ◁ μ[A]) ▷ N.X ≫ (α_ X A N.X).hom ≫ X ◁ l =
        (α_ (X ⊗ A) A N.X).hom ≫ (X ⊗ A) ◁ l ≫ (α_ X A N.X).hom ≫ X ◁ l := fun l hl => by
    calc ((α_ X A A).hom ≫ X ◁ μ[A]) ▷ N.X ≫ (α_ X A N.X).hom ≫ X ◁ l
        = (α_ X A A).hom ▷ N.X ≫ (α_ X (A ⊗ A) N.X).hom ≫ X ◁ (μ[A] ▷ N.X ≫ l) := by monoidal
      _ = (α_ (X ⊗ A) A N.X).hom ≫ (X ⊗ A) ◁ l ≫ (α_ X A N.X).hom ≫ X ◁ l := by
        rw [hl]
        monoidal
  exact key _ (lact_mul N)

/-- The left action of `A` on a module `N` commutes with the right one. -/
theorem freeAct_act (X : C) (N : RightMod A) :
    freeAct X N ▷ A ≫ (X ⊙ₗ N).act =
      (α_ (free A X).X N.X A).hom ≫ (free A X).X ◁ N.act ≫ freeAct X N := by
  have key : ∀ l : A ⊗ N.X ⟶ N.X, l ▷ A ≫ N.act = (α_ A N.X A).hom ≫ A ◁ N.act ≫ l →
      ((α_ X A N.X).hom ≫ X ◁ l) ▷ A ≫ (α_ X N.X A).hom ≫ X ◁ N.act =
        (α_ (X ⊗ A) N.X A).hom ≫ (X ⊗ A) ◁ N.act ≫ (α_ X A N.X).hom ≫ X ◁ l := fun l hl => by
    calc ((α_ X A N.X).hom ≫ X ◁ l) ▷ A ≫ (α_ X N.X A).hom ≫ X ◁ N.act
        = (α_ X A N.X).hom ▷ A ≫ (α_ X (A ⊗ N.X) A).hom ≫ X ◁ (l ▷ A ≫ N.act) := by monoidal
      _ = (α_ (X ⊗ A) N.X A).hom ≫ (X ⊗ A) ◁ N.act ≫ (α_ X A N.X).hom ≫ X ◁ l := by
        rw [hl]
        monoidal
  exact key _ (lact_act N)

variable [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The projection to `(X ⊗ A) ⊗_A N` factors through the left action. -/
theorem freeAct_freeUnit_tensorπ (X : C) (N : RightMod A) :
    freeAct X N ≫ freeUnit A X ▷ N.X ≫ tensorπ (free A X) N = tensorπ (free A X) N := by
  rw [← Category.assoc, freeAct_freeUnit, Category.assoc, Category.assoc, ← tensorπ_condition,
    ← comp_whiskerRight_assoc, freeInsert_act, id_whiskerRight, Category.id_comp]

/-- The isomorphism of the underlying objects of `(X ⊗ A) ⊗_A N` and `X ⊗ N`. -/
noncomputable def freeTensorObjIso (X : C) (N : RightMod A) : (free A X ⊗ N).X ≅ X ⊗ N.X where
  hom := tensorDesc (freeAct X N) (freeAct_condition X N)
  inv := freeUnit A X ▷ N.X ≫ tensorπ (free A X) N
  hom_inv_id := by
    rw [← cancel_epi (tensorπ (free A X) N), tensorπ_desc_assoc, freeAct_freeUnit_tensorπ,
      Category.comp_id]
  inv_hom_id := by
    rw [Category.assoc, tensorπ_desc, freeUnit_freeAct]

/-- The isomorphism of the underlying objects is induced by the left action. -/
@[reassoc]
theorem tensorπ_freeTensorObjIso (X : C) (N : RightMod A) :
    tensorπ (free A X) N ≫ (freeTensorObjIso X N).hom = freeAct X N :=
  tensorπ_desc (freeAct X N) (freeAct_condition X N)

/-- The isomorphism of the underlying objects commutes with the actions of `A`. -/
theorem freeTensorObjIso_intertwine (X : C) (N : RightMod A) :
    (free A X ⊗ N).act ≫ (freeTensorObjIso X N).hom =
      (freeTensorObjIso X N).hom ▷ A ≫ (X ⊙ₗ N).act := by
  have : Epi (tensorπ (free A X) N ▷ A) :=
    inferInstanceAs (Epi ((tensorRight A).map (tensorπ (free A X) N)))
  rw [← cancel_epi (tensorπ (free A X) N ▷ A), tensorπ_act_assoc, tensorπ_freeTensorObjIso,
    ← comp_whiskerRight_assoc, tensorπ_freeTensorObjIso, freeAct_act]

/-- The tensor product over `A` of the free module `X ⊗ A` with a right module `N` is `X ⊗ N`,
the object `X` acting on `N` in the module category of right modules. -/
noncomputable def freeTensorActionIso (X : C) (N : RightMod A) : free A X ⊗ N ≅ X ⊙ₗ N :=
  isoMk (freeTensorObjIso X N) (freeTensorObjIso_intertwine X N)

/-- The isomorphism is induced by the left action of `A` on `N` through the braiding. -/
@[reassoc]
theorem tensorπ_freeTensorActionIso (X : C) (N : RightMod A) :
    tensorπ (free A X) N ≫ (freeTensorActionIso X N).hom.1 =
      (α_ X A N.X).hom ≫ X ◁ ((β_ A N.X).hom ≫ N.act) :=
  tensorπ_freeTensorObjIso X N

/-- The isomorphism is natural in the module. -/
theorem freeTensorActionIso_naturality_right (X : C) {N N' : RightMod A} (f : N ⟶ N') :
    free A X ◁ f ≫ (freeTensorActionIso X N').hom = (freeTensorActionIso X N).hom ≫ X ⊴ₗ f := by
  refine hom_ext ((cancel_epi (tensorπ (free A X) N)).1 ?_)
  calc tensorπ (free A X) N ≫ (free A X ◁ f).1 ≫ (freeTensorObjIso X N').hom
      = (free A X).X ◁ f.1 ≫ freeAct X N' := by
        rw [← Category.assoc, tensorπ_whiskerLeft, Category.assoc, tensorπ_freeTensorObjIso]
    _ = tensorπ (free A X) N ≫ (freeTensorObjIso X N).hom ≫ X ◁ f.1 := by
        rw [freeAct_naturality_right, tensorπ_freeTensorObjIso_assoc]

/-- The isomorphism is natural in the object. -/
theorem freeTensorActionIso_naturality_left {X Y : C} (u : X ⟶ Y) (N : RightMod A) :
    freeActionMap A u ▷ N ≫ (freeTensorActionIso Y N).hom =
      (freeTensorActionIso X N).hom ≫ u ⊵ₗ N := by
  refine hom_ext ((cancel_epi (tensorπ (free A X) N)).1 ?_)
  calc tensorπ (free A X) N ≫ (freeActionMap A u ▷ N).1 ≫ (freeTensorObjIso Y N).hom
      = (freeActionMap A u).1 ▷ N.X ≫ freeAct Y N := by
        rw [← Category.assoc, tensorπ_whiskerRight, Category.assoc, tensorπ_freeTensorObjIso]
    _ = tensorπ (free A X) N ≫ (freeTensorObjIso X N).hom ≫ u ▷ N.X := by
        rw [freeAct_naturality_left, tensorπ_freeTensorObjIso_assoc]

end TensorCat.RightMod
