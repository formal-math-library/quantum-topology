/-
Free modules over a commutative algebra of the Drinfeld centre.
-/
import Canon.Lemmas.Published5.CentralModule
import Canon.Lemmas.Published5.FreeCentral

/-!
# Free modules over a commutative algebra of the Drinfeld centre

Let `A` be a commutative algebra of the Drinfeld centre of a monoidal category `D`.  An object `X`
of `D` gives the free module `X ⊗ F(A)` of `Published5.CentralMod A`.  For a module `M`, the tensor
products `(X ⊗ F(A)) ⊗_A M` and `M ⊗_A (X ⊗ F(A))` have the underlying objects `X ⊗ M` and
`M ⊗ X`.

## Main definitions

* `Published5.CentralMod.free A X`: the free module on `X`.
* `Published5.CentralMod.leftGen`, `Published5.CentralMod.rightGen`: the isomorphisms from `X ⊗ M`
  and `M ⊗ X` to the two tensor products.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj Limits TensorCat DrinfeldCenter
open scoped CategoryTheory.Obj

namespace Published5.CentralMod

variable {D : Type u} [Category.{v} D] [MonoidalCategory D]
variable {A : DrinfeldCenter D} [MonObj A]

/-- Acting from the left by a product is acting twice. -/
theorem lact_mul (M : CentralMod A) :
    μ[(forget D).obj A] ▷ M.X ≫ (halfBraiding A M.X).hom ≫ M.act =
      (α_ _ _ M.X).hom ≫ (forget D).obj A ◁ ((halfBraiding A M.X).hom ≫ M.act) ≫
        (halfBraiding A M.X).hom ≫ M.act := by
  rw [← actLeft_eq]
  exact M.toBimod.left_assoc

/-- The unit acts from the left as the identity. -/
theorem lact_one (M : CentralMod A) :
    η[(forget D).obj A] ▷ M.X ≫ (halfBraiding A M.X).hom ≫ M.act = (λ_ M.X).hom := by
  rw [← actLeft_eq]
  exact M.toBimod.one_actLeft

/-- Acting twice from the right is acting by a product. -/
theorem act_act (M : CentralMod A) :
    M.act ▷ (forget D).obj A ≫ M.act = (α_ _ _ _).hom ≫ M.X ◁ μ[(forget D).obj A] ≫ M.act :=
  (Iso.inv_comp_eq _).1 M.toBimod.right_assoc.symm

variable (A) [IsCommMonObj A]

/-- The free module `X ⊗ F(A)` on an object `X` of `D`. -/
noncomputable def free (X : D) : CentralMod A :=
  ofRightMod (RightMod.free ((forget D).obj A) X)

/-- The morphism from `X` to the free module on `X` given by the unit of `A`. -/
noncomputable def unitFree (X : D) : X ⟶ (free A X).X :=
  freeUnit ((forget D).obj A) X

/-- The free module on `X` has the underlying object `X ⊗ F(A)`. -/
noncomputable def isoFree (X : D) : X ⊗ (forget D).obj A ≅ (free A X).X :=
  freeIso ((forget D).obj A) X

/-- The unit of a free module followed by the action is the identity of `X ⊗ F(A)`. -/
theorem unitFree_act (X : D) :
    unitFree A X ▷ (forget D).obj A ≫ (free A X).act = (isoFree A X).hom :=
  freeUnit_act ((forget D).obj A) X

/-- The unit of a free module as a morphism to `X ⊗ F(A)`. -/
theorem unitFree_isoFree_inv (X : D) :
    unitFree A X ≫ (isoFree A X).inv = (ρ_ X).inv ≫ X ◁ η[(forget D).obj A] :=
  freeUnit_freeIso_inv ((forget D).obj A) X

variable {A}

/-- Moving `F(A)` from the right factor of a free module to `M` does not see which of two factors
`F(A)` acts first. -/
theorem leftInv_condition (X : D) (M : CentralMod A) :
    (free A X).act ▷ M.X ≫ (isoFree A X).inv ▷ M.X ≫ (α_ X _ M.X).hom ≫
        X ◁ ((halfBraiding A M.X).hom ≫ M.act) =
      (α_ (free A X).X _ M.X).hom ≫ (free A X).X ◁ ((halfBraiding A M.X).hom ≫ M.act) ≫
        (isoFree A X).inv ▷ M.X ≫ (α_ X _ M.X).hom ≫ X ◁ ((halfBraiding A M.X).hom ≫ M.act) := by
  let B := (forget D).obj A
  change ((α_ X B B).hom ≫ X ◁ μ) ▷ M.X ≫ 𝟙 (X ⊗ B) ▷ M.X ≫ (α_ X B M.X).hom ≫
      X ◁ ((halfBraiding A M.X).hom ≫ M.act) =
    (α_ (X ⊗ B) B M.X).hom ≫ (X ⊗ B) ◁ ((halfBraiding A M.X).hom ≫ M.act) ≫
      𝟙 (X ⊗ B) ▷ M.X ≫ (α_ X B M.X).hom ≫ X ◁ ((halfBraiding A M.X).hom ≫ M.act)
  rw [id_whiskerRight, Category.id_comp, comp_whiskerRight, Category.assoc,
    associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp, lact_mul]
  simp only [associator_naturality_right_assoc, MonoidalCategory.whiskerLeft_comp, pentagon_assoc,
    Category.assoc, B]

/-- Multiplication by `F(A)` in a free module, read on `F(A) ⊗ X`. -/
theorem halfBraiding_mul_inv (X : D) :
    (halfBraiding A (X ⊗ (forget D).obj A)).hom ≫ (α_ X _ _).hom ≫ X ◁ μ[(forget D).obj A] ≫
        (halfBraiding A X).inv =
      (forget D).obj A ◁ (halfBraiding A X).inv ≫ (α_ _ _ X).inv ≫ μ[(forget D).obj A] ▷ X := by
  rw [← cancel_mono (halfBraiding A X).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [TensorCat.CentralMod.mul_halfBraiding, halfBraiding_tensor]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← MonoidalCategory.whiskerLeft_comp, halfBraiding_mul]
  simp

/-- Moving `F(A)` from a free module on the right to `M` does not see which of two factors `F(A)`
acts first. -/
theorem rightInv_condition (M : CentralMod A) (X : D) :
    M.act ▷ (free A X).X ≫ M.X ◁ ((isoFree A X).inv ≫ (halfBraiding A X).inv) ≫
        (α_ M.X _ X).inv ≫ M.act ▷ X =
      (α_ M.X _ (free A X).X).hom ≫
        M.X ◁ ((halfBraiding A (free A X).X).hom ≫ (free A X).act) ≫
          M.X ◁ ((isoFree A X).inv ≫ (halfBraiding A X).inv) ≫ (α_ M.X _ X).inv ≫
            M.act ▷ X := by
  let B := (forget D).obj A
  change M.act ▷ (X ⊗ B) ≫ M.X ◁ (𝟙 (X ⊗ B) ≫ (halfBraiding A X).inv) ≫ (α_ M.X B X).inv ≫
      M.act ▷ X =
    (α_ M.X B (X ⊗ B)).hom ≫ M.X ◁ ((halfBraiding A (X ⊗ B)).hom ≫ (α_ X B B).hom ≫ X ◁ μ) ≫
      M.X ◁ (𝟙 (X ⊗ B) ≫ (halfBraiding A X).inv) ≫ (α_ M.X B X).inv ≫ M.act ▷ X
  rw [Category.id_comp, ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, Category.assoc,
    halfBraiding_mul_inv, ← whisker_exchange_assoc, associator_inv_naturality_left_assoc,
    ← comp_whiskerRight, act_act]
  monoidal

variable [HasCoequalizers D]
variable [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The morphism from `X ⊗ M` to the tensor product over `F(A)` of the free module on `X` and
`M`. -/
noncomputable def leftGen (X : D) (M : CentralMod A) : X ⊗ M.X ⟶ (free A X ⊗ M).X :=
  unitFree A X ▷ M.X ≫ tensorπ (free A X) M

/-- The morphism from `M ⊗ X` to the tensor product over `F(A)` of `M` and the free module on
`X`. -/
noncomputable def rightGen (M : CentralMod A) (X : D) : M.X ⊗ X ⟶ (M ⊗ free A X).X :=
  M.X ◁ unitFree A X ≫ tensorπ M (free A X)

/-- The projection onto the tensor product of a free module and `M` moves the factor `F(A)` to
`M`. -/
theorem isoFree_tensorπ_left (X : D) (M : CentralMod A) :
    (isoFree A X).hom ▷ M.X ≫ tensorπ (free A X) M =
      (α_ X _ M.X).hom ≫ X ◁ ((halfBraiding A M.X).hom ≫ M.act) ≫ leftGen X M := by
  rw [← unitFree_act, comp_whiskerRight, Category.assoc, tensorπ_condition, leftGen,
    associator_naturality_left_assoc, whisker_exchange_assoc]

/-- The projection onto the tensor product of `M` and a free module moves the factor `F(A)` to
`M`. -/
theorem isoFree_tensorπ_right (M : CentralMod A) (X : D) :
    M.X ◁ ((halfBraiding A X).hom ≫ (isoFree A X).hom) ≫ tensorπ M (free A X) =
      (α_ M.X _ X).inv ≫ M.act ▷ X ≫ rightGen M X := by
  rw [← unitFree_act, ← reassoc_of% halfBraiding_naturality A (unitFree A X),
    MonoidalCategory.whiskerLeft_comp, Category.assoc, rightGen, ← whisker_exchange_assoc,
    tensorπ_condition]
  simp

/-- The tensor product over `F(A)` of the free module on `X` and `M` has the underlying object
`X ⊗ M`. -/
instance isIso_leftGen (X : D) (M : CentralMod A) : IsIso (leftGen X M) := by
  refine ⟨tensorDesc ((isoFree A X).inv ▷ M.X ≫ (α_ X _ M.X).hom ≫
    X ◁ ((halfBraiding A M.X).hom ≫ M.act)) (leftInv_condition X M), ?_, ?_⟩
  · rw [leftGen, Category.assoc, tensorπ_desc, ← comp_whiskerRight_assoc, unitFree_isoFree_inv]
    have h := congrArg (X ◁ ·) (lact_one M)
    simp only [MonoidalCategory.whiskerLeft_comp] at h ⊢
    simp only [comp_whiskerRight, Category.assoc, associator_naturality_middle_assoc]
    rw [h]
    monoidal
  · rw [← cancel_epi (tensorπ (free A X) M), tensorπ_desc_assoc, Category.assoc, Category.assoc,
      ← isoFree_tensorπ_left, inv_hom_whiskerRight_assoc, Category.comp_id]

/-- The tensor product over `F(A)` of `M` and the free module on `X` has the underlying object
`M ⊗ X`. -/
instance isIso_rightGen (M : CentralMod A) (X : D) : IsIso (rightGen M X) := by
  have h₁ : η[(forget D).obj A] ▷ X ≫ (halfBraiding A X).hom =
      (λ_ X).hom ≫ (ρ_ X).inv ≫ X ◁ η[(forget D).obj A] :=
    TensorCat.CentralMod.one_halfBraiding A X
  have h : (ρ_ X).inv ≫ X ◁ η[(forget D).obj A] ≫ (halfBraiding A X).inv =
      (λ_ X).inv ≫ η[(forget D).obj A] ▷ X := by
    rw [← cancel_mono (halfBraiding A X).hom, Category.assoc, Category.assoc, Category.assoc, h₁,
      Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
  refine ⟨tensorDesc (M.X ◁ ((isoFree A X).inv ≫ (halfBraiding A X).inv) ≫ (α_ M.X _ X).inv ≫
    M.act ▷ X) (rightInv_condition M X), ?_, ?_⟩
  · rw [rightGen, Category.assoc, tensorπ_desc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      ← Category.assoc (unitFree A X), unitFree_isoFree_inv, Category.assoc, h,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, associator_inv_naturality_middle_assoc,
      ← comp_whiskerRight]
    have h₂ : M.X ◁ η[(forget D).obj A] ≫ M.act = (ρ_ M.X).hom := M.toBimod.actRight_one
    rw [h₂]
    monoidal
  · rw [← cancel_epi (tensorπ M (free A X)), tensorπ_desc_assoc, Category.assoc, Category.assoc,
      ← isoFree_tensorπ_right, Category.comp_id, ← MonoidalCategory.whiskerLeft_comp_assoc]
    simp

/-- On `X ⊗ M` the algebra acts through `M`. -/
theorem leftGen_act (X : D) (M : CentralMod A) :
    leftGen X M ▷ (forget D).obj A ≫ (free A X ⊗ M).act =
      (α_ X M.X _).hom ≫ X ◁ M.act ≫ leftGen X M := by
  rw [leftGen, comp_whiskerRight, Category.assoc, tensorπ_act, associator_naturality_left_assoc,
    whisker_exchange_assoc]

/-- On `M ⊗ X` the algebra moves past `X` by the inverse half-braiding and acts on `M`. -/
theorem rightGen_act (M : CentralMod A) (X : D) :
    rightGen M X ▷ (forget D).obj A ≫ (M ⊗ free A X).act =
      (α_ M.X X _).hom ≫ M.X ◁ (halfBraiding A X).inv ≫ (α_ M.X _ X).inv ≫ M.act ▷ X ≫
        rightGen M X := by
  rw [← isoFree_tensorπ_right, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id_assoc,
    ← unitFree_act, rightGen, comp_whiskerRight, Category.assoc, tensorπ_act,
    associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]

end Published5.CentralMod
