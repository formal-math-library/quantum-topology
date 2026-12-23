/-
The free right modules over a commutative algebra commute with all right modules.
-/
import Canon.Lemmas.TensorCat.RightModBridge.FreeNatural
import Mathlib.CategoryTheory.Monoidal.Center

/-!
# Free modules in the Drinfeld centre of the category of right modules

Let `A` be a commutative algebra of a braided monoidal category `C`, and let `M ⊗_A N` be the
tensor product of `TensorCat.RightMod A`, where `A` acts on `N` from the left through the braiding
`c_{A,N}`.  For an object `X` and a right module `M`, the modules `(X ⊗ A) ⊗_A M` and
`M ⊗_A (X ⊗ A)` have the underlying objects `X ⊗ M` and `M ⊗ X`, and the inverse braiding
`c_{M,X}⁻¹` between these is an isomorphism of modules (`Published5.freeBraiding`).  These
isomorphisms form a half-braiding of the free module `X ⊗ A`, and the free module functor becomes a
functor to the Drinfeld centre (`Published5.freeCenter`), braided for the reverse braiding of `C`
(`Published5.freeCenterBraided`).

## Main definitions

* `Published5.leftGen`, `Published5.rightGen`: the morphisms from `X ⊗ M` and `M ⊗ X` to the two
  tensor products over `A`; they are isomorphisms of the underlying objects.
* `Published5.freeBraiding`: the isomorphism between the two tensor products.
* `Published5.freeMul`: the tensor product of two free modules is free.
* `Published5.freeModule`: the free module functor, and `Published5.freeCenter`: its lift to the
  Drinfeld centre.
-/

universe v u

open CategoryTheory MonoidalCategory BraidedCategory Limits MonObj TensorCat TensorCat.RightMod

namespace Published5

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Free

variable (A : C) [MonObj A]

/-- The morphism from `X` to the free module `X ⊗ A` given by the unit of `A`. -/
def freeUnit (X : C) : X ⟶ (free A X).X :=
  (ρ_ X).inv ≫ X ◁ η[A]

/-- The free module on `X` has the underlying object `X ⊗ A`. -/
def freeIso (X : C) : X ⊗ A ≅ (free A X).X :=
  Iso.refl (X ⊗ A)

/-- The unit of a free module followed by the action is the identity of `X ⊗ A`. -/
theorem freeUnit_act (X : C) : freeUnit A X ▷ A ≫ (free A X).act = (freeIso A X).hom :=
  FreeMod.unit_whiskerRight_act (A := A) X

/-- The unit of a free module as a morphism to `X ⊗ A`. -/
theorem freeUnit_freeIso_inv (X : C) : freeUnit A X ≫ (freeIso A X).inv = (ρ_ X).inv ≫ X ◁ η[A] :=
  Category.comp_id ((ρ_ X).inv ≫ X ◁ η[A])

/-- The free module functor `X ↦ X ⊗ A`. -/
def freeModule : C ⥤ RightMod A where
  obj := free A
  map f := ⟨f ▷ A, (FreeMod.act_naturality f).symm⟩
  map_id X := RightMod.hom_ext (id_whiskerRight X A)
  map_comp f g := RightMod.hom_ext (comp_whiskerRight f g A)

/-- The free module on `X ⊗ Y` has the underlying object `X ⊗ (Y ⊗ A)`. -/
def freeAssoc (X Y : C) : (free A (X ⊗ Y)).X ≅ X ⊗ (free A Y).X :=
  α_ X Y A

/-- On `X ⊗ (Y ⊗ A)` the algebra acts through `Y ⊗ A`. -/
@[reassoc]
theorem act_freeAssoc (X Y : C) :
    (free A (X ⊗ Y)).act ≫ (freeAssoc A X Y).hom =
      (freeAssoc A X Y).hom ▷ A ≫ (α_ X (free A Y).X A).hom ≫ X ◁ (free A Y).act := by
  change ((α_ (X ⊗ Y) A A).hom ≫ (X ⊗ Y) ◁ μ) ≫ (α_ X Y A).hom =
    (α_ X Y A).hom ▷ A ≫ (α_ X (Y ⊗ A) A).hom ≫ X ◁ ((α_ Y A A).hom ≫ Y ◁ μ)
  monoidal

/-- The unit of the free module on `X ⊗ Y`, read on `X ⊗ (Y ⊗ A)`. -/
@[reassoc]
theorem freeUnit_freeAssoc (X Y : C) :
    freeUnit A (X ⊗ Y) ≫ (freeAssoc A X Y).hom = X ◁ freeUnit A Y := by
  change ((ρ_ (X ⊗ Y)).inv ≫ (X ⊗ Y) ◁ η) ≫ (α_ X Y A).hom = X ◁ ((ρ_ Y).inv ≫ Y ◁ η)
  monoidal

variable {A}

/-- The free module functor on morphisms, through the universal property of free modules. -/
theorem freeModule_map {X Y : C} (f : X ⟶ Y) :
    (freeModule A).map f = freeMap (f ≫ FreeMod.unit A Y) :=
  free_hom_ext ((FreeMod.unit_naturality f).symm.trans (unit_freeMap _).symm)

/-- The units of the free modules are natural. -/
theorem freeUnit_freeModule_map {X Y : C} (f : X ⟶ Y) :
    freeUnit A X ≫ ((freeModule A).map f).1 = f ≫ freeUnit A Y :=
  (FreeMod.unit_naturality f).symm

end Free

variable [BraidedCategory C] {A : C} [MonObj A] [IsCommMonObj A]

section Conditions

/-- Moving `A` from the right factor of a free module to `M` does not see which of two factors `A`
acts first. -/
theorem leftInv_condition (X : C) (M : RightMod A) :
    (free A X).act ▷ M.X ≫ (freeIso A X).inv ▷ M.X ≫ (α_ X A M.X).hom ≫
        X ◁ ((β_ A M.X).hom ≫ M.act) =
      (α_ (free A X).X A M.X).hom ≫ (free A X).X ◁ ((β_ A M.X).hom ≫ M.act) ≫
        (freeIso A X).inv ▷ M.X ≫ (α_ X A M.X).hom ≫ X ◁ ((β_ A M.X).hom ≫ M.act) := by
  change ((α_ X A A).hom ≫ X ◁ μ) ▷ M.X ≫ 𝟙 (X ⊗ A) ▷ M.X ≫ (α_ X A M.X).hom ≫
      X ◁ ((β_ A M.X).hom ≫ M.act) =
    (α_ (X ⊗ A) A M.X).hom ≫ (X ⊗ A) ◁ ((β_ A M.X).hom ≫ M.act) ≫
      𝟙 (X ⊗ A) ▷ M.X ≫ (α_ X A M.X).hom ≫ X ◁ ((β_ A M.X).hom ≫ M.act)
  rw [id_whiskerRight, Category.id_comp, comp_whiskerRight, Category.assoc,
    associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp, lact_mul]
  simp only [associator_naturality_right_assoc, MonoidalCategory.whiskerLeft_comp, pentagon_assoc,
    Category.assoc]

/-- Multiplication by `A` in a free module, read on `A ⊗ X`. -/
theorem braiding_mul_braiding_inv (X : C) :
    (β_ A (X ⊗ A)).hom ≫ (α_ X A A).hom ≫ X ◁ μ ≫ (β_ A X).inv =
      A ◁ (β_ A X).inv ≫ (α_ A A X).inv ≫ μ ▷ X := by
  have h : (β_ A A).hom ≫ μ = μ[A] := IsCommMonObj.mul_comm A
  rw [braiding_tensor_right_hom, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
    Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, h,
    braiding_inv_naturality_right, braiding_tensor_left_inv]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc,
    Iso.inv_hom_id_assoc]

/-- Moving `A` from a free module on the right to `M` does not see which of two factors `A` acts
first. -/
theorem rightInv_condition (M : RightMod A) (X : C) :
    M.act ▷ (free A X).X ≫ M.X ◁ ((freeIso A X).inv ≫ (β_ A X).inv) ≫ (α_ M.X A X).inv ≫
        M.act ▷ X =
      (α_ M.X A (free A X).X).hom ≫
        M.X ◁ ((β_ A (free A X).X).hom ≫ (free A X).act) ≫
          M.X ◁ ((freeIso A X).inv ≫ (β_ A X).inv) ≫ (α_ M.X A X).inv ≫ M.act ▷ X := by
  change M.act ▷ (X ⊗ A) ≫ M.X ◁ (𝟙 (X ⊗ A) ≫ (β_ A X).inv) ≫ (α_ M.X A X).inv ≫ M.act ▷ X =
    (α_ M.X A (X ⊗ A)).hom ≫ M.X ◁ ((β_ A (X ⊗ A)).hom ≫ (α_ X A A).hom ≫ X ◁ μ) ≫
      M.X ◁ (𝟙 (X ⊗ A) ≫ (β_ A X).inv) ≫ (α_ M.X A X).inv ≫ M.act ▷ X
  have h : M.act ▷ A ≫ M.act = (α_ M.X A A).hom ≫ M.X ◁ μ ≫ M.act := by
    rw [M.act_mul, Iso.hom_inv_id_assoc]
  rw [Category.id_comp, ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, Category.assoc,
    braiding_mul_braiding_inv, ← whisker_exchange_assoc, associator_inv_naturality_left_assoc,
    ← comp_whiskerRight, h]
  monoidal

end Conditions

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-! ### The two tensor products of a free module and a module -/

/-- The morphism from `X ⊗ M` to the tensor product over `A` of the free module on `X` and `M`. -/
noncomputable def leftGen (X : C) (M : RightMod A) : X ⊗ M.X ⟶ (free A X ⊗ M).X :=
  freeUnit A X ▷ M.X ≫ tensorπ (free A X) M

/-- The morphism from `M ⊗ X` to the tensor product over `A` of `M` and the free module on `X`. -/
noncomputable def rightGen (M : RightMod A) (X : C) : M.X ⊗ X ⟶ (M ⊗ free A X).X :=
  M.X ◁ freeUnit A X ≫ tensorπ M (free A X)

/-- The projection onto the tensor product of a free module and `M` moves the factor `A` to `M`. -/
theorem freeIso_tensorπ_left (X : C) (M : RightMod A) :
    (freeIso A X).hom ▷ M.X ≫ tensorπ (free A X) M =
      (α_ X A M.X).hom ≫ X ◁ ((β_ A M.X).hom ≫ M.act) ≫ leftGen X M := by
  rw [← freeUnit_act, comp_whiskerRight, Category.assoc, tensorπ_condition, leftGen,
    associator_naturality_left_assoc, whisker_exchange_assoc]

/-- The projection onto the tensor product of `M` and a free module moves the factor `A` to `M`. -/
theorem freeIso_tensorπ_right (M : RightMod A) (X : C) :
    M.X ◁ ((β_ A X).hom ≫ (freeIso A X).hom) ≫ tensorπ M (free A X) =
      (α_ M.X A X).inv ≫ M.act ▷ X ≫ rightGen M X := by
  rw [← freeUnit_act, ← braiding_naturality_right_assoc, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, rightGen, ← whisker_exchange_assoc, tensorπ_condition]
  simp

/-- The tensor product over `A` of the free module on `X` and `M` has the underlying object
`X ⊗ M`. -/
instance isIso_leftGen (X : C) (M : RightMod A) : IsIso (leftGen X M) := by
  refine ⟨tensorDesc ((freeIso A X).inv ▷ M.X ≫ (α_ X A M.X).hom ≫ X ◁ ((β_ A M.X).hom ≫ M.act))
    (leftInv_condition X M), ?_, ?_⟩
  · rw [leftGen, Category.assoc, tensorπ_desc, ← comp_whiskerRight_assoc, freeUnit_freeIso_inv]
    have h := congrArg (X ◁ ·) (lact_one M)
    simp only [MonoidalCategory.whiskerLeft_comp] at h ⊢
    simp only [comp_whiskerRight, Category.assoc, associator_naturality_middle_assoc]
    rw [h]
    monoidal
  · rw [← cancel_epi (tensorπ (free A X) M), tensorπ_desc_assoc, Category.assoc, Category.assoc,
      ← freeIso_tensorπ_left, inv_hom_whiskerRight_assoc, Category.comp_id]

/-- The tensor product over `A` of `M` and the free module on `X` has the underlying object
`M ⊗ X`. -/
instance isIso_rightGen (M : RightMod A) (X : C) : IsIso (rightGen M X) := by
  refine ⟨tensorDesc (M.X ◁ ((freeIso A X).inv ≫ (β_ A X).inv) ≫ (α_ M.X A X).inv ≫ M.act ▷ X)
    (rightInv_condition M X), ?_, ?_⟩
  · rw [rightGen, Category.assoc, tensorπ_desc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      ← Category.assoc (freeUnit A X), freeUnit_freeIso_inv, Category.assoc,
      braiding_inv_naturality_right, braiding_inv_tensorUnit_left, Category.assoc,
      Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      associator_inv_naturality_middle_assoc, ← comp_whiskerRight, M.act_one]
    monoidal
  · rw [← cancel_epi (tensorπ M (free A X)), tensorπ_desc_assoc, Category.assoc, Category.assoc,
      ← freeIso_tensorπ_right, Category.comp_id, ← MonoidalCategory.whiskerLeft_comp_assoc]
    simp

/-- On `X ⊗ M` the algebra acts through `M`. -/
theorem leftGen_act (X : C) (M : RightMod A) :
    leftGen X M ▷ A ≫ (free A X ⊗ M).act = (α_ X M.X A).hom ≫ X ◁ M.act ≫ leftGen X M := by
  rw [leftGen, comp_whiskerRight, Category.assoc, tensorπ_act, associator_naturality_left_assoc,
    whisker_exchange_assoc]

/-- On `M ⊗ X` the algebra moves past `X` by the inverse braiding and acts on `M`. -/
theorem rightGen_act (M : RightMod A) (X : C) :
    rightGen M X ▷ A ≫ (M ⊗ free A X).act =
      (α_ M.X X A).hom ≫ M.X ◁ (β_ A X).inv ≫ (α_ M.X A X).inv ≫ M.act ▷ X ≫ rightGen M X := by
  rw [← freeIso_tensorπ_right, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id_assoc,
    ← freeUnit_act, rightGen, comp_whiskerRight, Category.assoc, tensorπ_act,
    associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]

/-! ### The half-braiding of a free module -/

/-- The inverse braiding between `X ⊗ M` and `M ⊗ X` is a map of modules. -/
theorem freeBraiding_act (X : C) (M : RightMod A) :
    (free A X ⊗ M).act ≫ inv (leftGen X M) ≫ (β_ M.X X).inv ≫ rightGen M X =
      (inv (leftGen X M) ≫ (β_ M.X X).inv ≫ rightGen M X) ▷ A ≫ (M ⊗ free A X).act := by
  rw [← cancel_epi (leftGen X M ▷ A), ← Category.assoc, leftGen_act, ← comp_whiskerRight_assoc,
    IsIso.hom_inv_id_assoc, comp_whiskerRight, Category.assoc, Category.assoc, Category.assoc,
    IsIso.hom_inv_id_assoc, rightGen_act, braiding_inv_naturality_right_assoc,
    braiding_tensor_left_inv]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- The isomorphism of modules between the two tensor products of a free module and a module: on the
underlying objects `X ⊗ M` and `M ⊗ X` it is the inverse braiding. -/
noncomputable def freeBraiding (X : C) (M : RightMod A) : free A X ⊗ M ≅ M ⊗ free A X :=
  isoMk ((asIso (leftGen X M)).symm ≪≫ (β_ M.X X).symm ≪≫ asIso (rightGen M X))
    (freeBraiding_act X M)

/-- The isomorphism `freeBraiding` is induced by the inverse braiding. -/
@[reassoc]
theorem leftGen_freeBraiding (X : C) (M : RightMod A) :
    leftGen X M ≫ (freeBraiding X M).hom.1 = (β_ M.X X).inv ≫ rightGen M X :=
  IsIso.hom_inv_id_assoc (leftGen X M) _

/-- Two maps of modules out of the tensor product of a free module and `M` are equal when they agree
on `X ⊗ M`. -/
theorem leftGen_hom_ext {X : C} {M N : RightMod A} {f g : free A X ⊗ M ⟶ N}
    (h : leftGen X M ≫ f.1 = leftGen X M ≫ g.1) : f = g :=
  RightMod.hom_ext ((cancel_epi (leftGen X M)).1 h)

/-- The morphism `leftGen` is natural in the module. -/
@[reassoc]
theorem leftGen_whiskerLeft (X : C) {M N : RightMod A} (f : M ⟶ N) :
    leftGen X M ≫ (free A X ◁ f).1 = X ◁ f.1 ≫ leftGen X N := by
  rw [leftGen, Category.assoc, tensorπ_whiskerLeft, ← whisker_exchange_assoc, leftGen]

/-- The morphism `rightGen` is natural in the module. -/
theorem rightGen_whiskerRight {M N : RightMod A} (f : M ⟶ N) (X : C) :
    rightGen M X ≫ (f ▷ free A X).1 = f.1 ▷ X ≫ rightGen N X := by
  rw [rightGen, Category.assoc, tensorπ_whiskerRight, whisker_exchange_assoc, rightGen]

/-- The isomorphisms `freeBraiding` are natural in the module. -/
theorem freeBraiding_naturality (X : C) {M N : RightMod A} (f : M ⟶ N) :
    free A X ◁ f ≫ (freeBraiding X N).hom = (freeBraiding X M).hom ≫ f ▷ free A X := by
  refine leftGen_hom_ext ?_
  rw [comp_val, comp_val, ← Category.assoc, leftGen_whiskerLeft, Category.assoc,
    leftGen_freeBraiding, leftGen_freeBraiding_assoc, rightGen_whiskerRight,
    braiding_inv_naturality_right_assoc]

/-- The associator on `X ⊗ (M ⊗ N)`. -/
@[reassoc]
theorem leftGen_associator_inv (X : C) (M N : RightMod A) :
    X ◁ tensorπ M N ≫ leftGen X (M ⊗ N) ≫ (α_ (free A X) M N).inv.1 =
      (α_ X M.X N.X).inv ≫ leftGen X M ▷ N.X ≫ tensorπ (free A X ⊗ M) N := by
  rw [leftGen, Category.assoc, whisker_exchange_assoc, tensorπ_associator_inv,
    associator_inv_naturality_left_assoc, leftGen, comp_whiskerRight, Category.assoc]

/-- The associator on `(M ⊗ X) ⊗ N`. -/
@[reassoc]
theorem rightGen_associator (M : RightMod A) (X : C) (N : RightMod A) :
    rightGen M X ▷ N.X ≫ tensorπ (M ⊗ free A X) N ≫ (α_ M (free A X) N).hom.1 =
      (α_ M.X X N.X).hom ≫ M.X ◁ leftGen X N ≫ tensorπ M (free A X ⊗ N) := by
  rw [rightGen, comp_whiskerRight, Category.assoc, tensorπ_associator,
    associator_naturality_middle_assoc, leftGen, MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- The associator on `M ⊗ (N ⊗ X)`. -/
@[reassoc]
theorem rightGen_associator_inv (M N : RightMod A) (X : C) :
    M.X ◁ rightGen N X ≫ tensorπ M (N ⊗ free A X) ≫ (α_ M N (free A X)).inv.1 =
      (α_ M.X N.X X).inv ≫ tensorπ M N ▷ X ≫ rightGen (M ⊗ N) X := by
  rw [rightGen, MonoidalCategory.whiskerLeft_comp, Category.assoc, tensorπ_associator_inv,
    associator_inv_naturality_right_assoc, rightGen, whisker_exchange_assoc]

/-- The isomorphism `freeBraiding` for a tensor product of modules, by the hexagon identity. -/
theorem freeBraiding_tensor (X : C) (M N : RightMod A) :
    (freeBraiding X (M ⊗ N)).hom =
      (α_ (free A X) M N).inv ≫ (freeBraiding X M).hom ▷ N ≫ (α_ M (free A X) N).hom ≫
        M ◁ (freeBraiding X N).hom ≫ (α_ M N (free A X)).inv := by
  refine leftGen_hom_ext ?_
  have : Epi (X ◁ tensorπ M N) :=
    inferInstanceAs (Epi ((tensorLeft X).map (coequalizer.π _ _)))
  rw [← cancel_epi (X ◁ tensorπ M N), leftGen_freeBraiding, braiding_inv_naturality_right_assoc,
    braiding_tensor_left_inv]
  simp only [comp_val, Category.assoc]
  rw [leftGen_associator_inv_assoc, ← Category.assoc (tensorπ (free A X ⊗ M) N),
    tensorπ_whiskerRight, Category.assoc, ← comp_whiskerRight_assoc, leftGen_freeBraiding,
    comp_whiskerRight, Category.assoc, rightGen_associator_assoc,
    ← Category.assoc (tensorπ M (free A X ⊗ N)), tensorπ_whiskerLeft, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, leftGen_freeBraiding,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, rightGen_associator_inv]

/-- The half-braiding of the free module on `X`. -/
noncomputable def freeHalfBraiding (X : C) : HalfBraiding (free A X) where
  β := freeBraiding X
  monoidal := freeBraiding_tensor X
  naturality := freeBraiding_naturality X

/-! ### The free module functor -/

variable (A) in
/-- The tensor product over `A` of the free modules on `X` and `Y` is the free module on `X ⊗ Y`. -/
noncomputable def freeMul (X Y : C) : free A X ⊗ free A Y ≅ free A (X ⊗ Y) :=
  (isoMk (freeAssoc A X Y ≪≫ asIso (leftGen X (free A Y))) (by
    rw [Iso.trans_hom, asIso_hom, act_freeAssoc_assoc, comp_whiskerRight, Category.assoc,
      leftGen_act])).symm

/-- The inverse of `freeMul` on the generator. -/
@[reassoc]
theorem freeUnit_freeMul_inv (X Y : C) :
    freeUnit A (X ⊗ Y) ≫ (freeMul A X Y).inv.1 = X ◁ freeUnit A Y ≫ leftGen X (free A Y) :=
  freeUnit_freeAssoc_assoc A X Y _

/-- The isomorphism `freeMul` sends the generator to the generator. -/
@[reassoc]
theorem gen_freeMul (X Y : C) :
    X ◁ freeUnit A Y ≫ leftGen X (free A Y) ≫ (freeMul A X Y).hom.1 = freeUnit A (X ⊗ Y) := by
  have h : (freeMul A X Y).inv.1 ≫ (freeMul A X Y).hom.1 = 𝟙 _ :=
    congrArg Subtype.val (freeMul A X Y).inv_hom_id
  rw [← freeUnit_freeMul_inv_assoc, h, Category.comp_id]

/-- The isomorphism `freeMul` is the one that multiplies the two factors `A`. -/
theorem freeMul_eq (X Y : C) : freeMul A X Y = freeTensorIso A X Y := by
  have h : X ◁ freeUnit A Y ≫ leftGen X (free A Y) = freeGen A X Y := by
    rw [leftGen, ← tensorHom_def'_assoc]
    rfl
  exact Iso.ext_inv (free_hom_ext ((freeUnit_freeMul_inv X Y).trans
    (h.trans (unit_freeTensorIso_inv X Y).symm)))

variable (A) in
/-- The free module functor is monoidal: the tensor product over `A` of two free modules is free. -/
noncomputable def freeModuleCore : (freeModule A).CoreMonoidal where
  εIso := unitFreeIso A
  μIso := freeMul A
  μIso_hom_natural_left f W := by
    rw [freeModule_map, freeModule_map, freeMul_eq, freeMul_eq]
    refine (freeMap_whiskerRight_freeTensorIso (f ≫ FreeMod.unit A _) W).trans ?_
    rw [comp_whiskerRight, Category.assoc, unit_whiskerRight_rslide]
    rfl
  μIso_hom_natural_right V g := by
    rw [freeModule_map, freeModule_map, freeMul_eq, freeMul_eq]
    refine (whiskerLeft_freeMap_freeTensorIso V (g ≫ FreeMod.unit A _)).trans ?_
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, FreeMod.whiskerLeft_unit]
    rfl
  associativity V W U := by
    simp only [freeModule_map, freeMul_eq]
    exact freeTensorIso_associativity V W U
  left_unitality V := by
    simp only [freeModule_map, freeMul_eq]
    exact freeTensorIso_left_unitality V
  right_unitality V := by
    simp only [freeModule_map, freeMul_eq]
    exact freeTensorIso_right_unitality V

/-- The morphism `leftGen` is natural in the generating object. -/
theorem leftGen_map_whiskerRight {X Y : C} (f : X ⟶ Y) (M : RightMod A) :
    leftGen X M ≫ ((freeModule A).map f ▷ M).1 = f ▷ M.X ≫ leftGen Y M := by
  have h := tensorπ_whiskerRight ((freeModule A).map f) M
  have h' : freeUnit A X ▷ M.X ≫ ((freeModule A).map f).1 ▷ M.X =
      f ▷ M.X ≫ freeUnit A Y ▷ M.X :=
    (comp_whiskerRight _ _ _).symm.trans
      ((congrArg (· ▷ M.X) (freeUnit_freeModule_map (A := A) f)).trans (comp_whiskerRight _ _ _))
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) h').trans (Category.assoc _ _ _))))

/-- The morphism `rightGen` is natural in the generating object. -/
theorem rightGen_whiskerLeft_map {X Y : C} (f : X ⟶ Y) (M : RightMod A) :
    rightGen M X ≫ (M ◁ (freeModule A).map f).1 = M.X ◁ f ≫ rightGen M Y := by
  have h := tensorπ_whiskerLeft M ((freeModule A).map f)
  have h' : M.X ◁ freeUnit A X ≫ M.X ◁ ((freeModule A).map f).1 =
      M.X ◁ f ≫ M.X ◁ freeUnit A Y :=
    (MonoidalCategory.whiskerLeft_comp _ _ _).symm.trans
      ((congrArg (M.X ◁ ·) (freeUnit_freeModule_map (A := A) f)).trans
        (MonoidalCategory.whiskerLeft_comp _ _ _))
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) h').trans (Category.assoc _ _ _))))

/-- The half-braidings of the free modules are natural in the generating object. -/
theorem freeHalfBraiding_map {X Y : C} (f : X ⟶ Y) (M : RightMod A) :
    (freeModule A).map f ▷ M ≫ ((freeHalfBraiding Y).β M).hom =
      ((freeHalfBraiding X).β M).hom ≫ M ◁ (freeModule A).map f := by
  refine leftGen_hom_ext ?_
  have h1 : leftGen X M ≫ ((freeModule A).map f ▷ M ≫ (freeBraiding Y M).hom).1 =
      f ▷ M.X ≫ (β_ M.X Y).inv ≫ rightGen M Y :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (leftGen_map_whiskerRight f M)).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (leftGen_freeBraiding Y M))))
  have h2 : leftGen X M ≫ ((freeBraiding X M).hom ≫ M ◁ (freeModule A).map f).1 =
      (β_ M.X X).inv ≫ M.X ◁ f ≫ rightGen M Y :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (leftGen_freeBraiding X M)).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (rightGen_whiskerLeft_map f M))))
  exact h1.trans ((braiding_inv_naturality_left_assoc f M.X _).trans h2.symm)

/-! ### The half-braidings and the monoidal structure of the free module functor -/

variable (A) in
/-- The unit of `A`, as a morphism to the unit object of the category of right modules. -/
noncomputable def unitUnit : 𝟙_ C ⟶ (𝟙_ (RightMod A)).X :=
  η[A]

/-- The unit of `A` and the left unitor of right modules. -/
theorem unitUnit_leftUnitor (M : RightMod A) :
    unitUnit A ▷ M.X ≫ tensorπ (𝟙_ (RightMod A)) M ≫ (λ_ M).hom.1 = (λ_ M.X).hom :=
  (congrArg (_ ≫ ·) (tensorπ_leftUnitor M)).trans (lact_one M)

/-- The unit of `A` and the right unitor of right modules. -/
theorem unitUnit_rightUnitor (M : RightMod A) :
    M.X ◁ unitUnit A ≫ tensorπ M (𝟙_ (RightMod A)) ≫ (ρ_ M).hom.1 = (ρ_ M.X).hom :=
  (congrArg (_ ≫ ·) (tensorπ_rightUnitor M)).trans M.act_one

/-- The inverse of the left unitor of right modules. -/
theorem leftUnitor_inv_val (M : RightMod A) :
    (λ_ M).inv.1 = (λ_ M.X).inv ≫ unitUnit A ▷ M.X ≫ tensorπ (𝟙_ (RightMod A)) M := by
  have h : (λ_ M).hom.1 ≫ (λ_ M).inv.1 = 𝟙 _ := congrArg Subtype.val (λ_ M).hom_inv_id
  rw [Iso.eq_inv_comp, ← unitUnit_leftUnitor, Category.assoc, Category.assoc, h, Category.comp_id]

/-- The inverse of the right unitor of right modules. -/
theorem rightUnitor_inv_val (M : RightMod A) :
    (ρ_ M).inv.1 = (ρ_ M.X).inv ≫ M.X ◁ unitUnit A ≫ tensorπ M (𝟙_ (RightMod A)) := by
  have h : (ρ_ M).hom.1 ≫ (ρ_ M).inv.1 = 𝟙 _ := congrArg Subtype.val (ρ_ M).hom_inv_id
  rw [Iso.eq_inv_comp, ← unitUnit_rightUnitor, Category.assoc, Category.assoc, h, Category.comp_id]

/-- The isomorphism of `A` with the free module on the unit object sends the unit of `A` to the
generator. -/
theorem unitUnit_unitFreeIso : unitUnit A ≫ (unitFreeIso A).hom.1 = freeUnit A (𝟙_ C) := by
  change η[A] ≫ (λ_ A).inv = (ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ η[A]
  rw [leftUnitor_inv_naturality, unitors_inv_equal]

/-- The half-braiding of the free module on the unit object is that of the unit object. -/
theorem freeBraiding_unit (M : RightMod A) :
    (unitFreeIso A).hom ▷ M ≫ (freeBraiding (𝟙_ C) M).hom =
      ((λ_ M).hom ≫ (ρ_ M).inv) ≫ M ◁ (unitFreeIso A).hom := by
  rw [← cancel_epi (λ_ M).inv, Category.assoc, Iso.inv_hom_id_assoc]
  refine RightMod.hom_ext ?_
  rw [comp_val, comp_val, comp_val, leftUnitor_inv_val, rightUnitor_inv_val]
  simp only [Category.assoc]
  rw [← Category.assoc (tensorπ (𝟙_ (RightMod A)) M), tensorπ_whiskerRight, tensorπ_whiskerLeft,
    Category.assoc, ← comp_whiskerRight_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    unitUnit_unitFreeIso]
  have h1 := leftGen_freeBraiding (𝟙_ C) M
  rw [leftGen, rightGen, Category.assoc] at h1
  rw [h1, braiding_inv_tensorUnit_right]
  simp

/-- The associator on `(X ⊗ Y) ⊗ M`. -/
@[reassoc]
theorem gen_associator (X Y : C) (M : RightMod A) :
    (X ◁ freeUnit A Y ≫ leftGen X (free A Y)) ▷ M.X ≫ tensorπ (free A X ⊗ free A Y) M ≫
        (α_ (free A X) (free A Y) M).hom.1 =
      (α_ X Y M.X).hom ≫ X ◁ leftGen Y M ≫ leftGen X (free A Y ⊗ M) := by
  simp only [leftGen, comp_whiskerRight, Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rw [tensorπ_associator, associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_naturality_middle_assoc]

/-- The associator on `X ⊗ (M ⊗ Y)`. -/
@[reassoc]
theorem rightGen_leftGen_associator_inv (X : C) (M : RightMod A) (Y : C) :
    X ◁ rightGen M Y ≫ leftGen X (M ⊗ free A Y) ≫ (α_ (free A X) M (free A Y)).inv.1 =
      (α_ X M.X Y).inv ≫ (X ⊗ M.X) ◁ freeUnit A Y ≫ leftGen X M ▷ (free A Y).X ≫
        tensorπ (free A X ⊗ M) (free A Y) := by
  rw [rightGen, MonoidalCategory.whiskerLeft_comp, Category.assoc, leftGen_associator_inv,
    associator_inv_naturality_right_assoc]

/-- The half-braiding of the free module on a tensor product is that of the tensor product of the
free modules. -/
theorem freeBraiding_tensor_left (X Y : C) (M : RightMod A) :
    (freeMul A X Y).hom ▷ M ≫ (freeBraiding (X ⊗ Y) M).hom =
      ((α_ (free A X) (free A Y) M).hom ≫ free A X ◁ (freeBraiding Y M).hom ≫
        (α_ (free A X) M (free A Y)).inv ≫ (freeBraiding X M).hom ▷ free A Y ≫
          (α_ M (free A X) (free A Y)).hom) ≫ M ◁ (freeMul A X Y).hom := by
  rw [← cancel_epi ((freeMul A X Y).inv ▷ M), inv_hom_whiskerRight_assoc]
  refine leftGen_hom_ext ?_
  have h1 : leftGen (X ⊗ Y) M ≫ ((freeMul A X Y).inv ▷ M).1 =
      (X ◁ freeUnit A Y ≫ leftGen X (free A Y)) ▷ M.X ≫ tensorπ (free A X ⊗ free A Y) M := by
    rw [leftGen, Category.assoc, tensorπ_whiskerRight, ← comp_whiskerRight_assoc,
      freeUnit_freeMul_inv]
  rw [leftGen_freeBraiding, braiding_tensor_right_inv]
  simp only [comp_val, Category.assoc]
  rw [reassoc_of% h1, gen_associator_assoc, leftGen_whiskerLeft_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, leftGen_freeBraiding,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, rightGen_leftGen_associator_inv_assoc,
    ← Category.assoc (tensorπ (free A X ⊗ M) (free A Y)), tensorπ_whiskerRight, Category.assoc,
    ← comp_whiskerRight_assoc, leftGen_freeBraiding, comp_whiskerRight, Category.assoc,
    rightGen_associator_assoc, tensorπ_whiskerLeft, whisker_exchange_assoc,
    associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, gen_freeMul, rightGen]

/-- Between two free modules the half-braiding is the image of the inverse braiding. -/
theorem freeMul_map_braiding_inv (X Y : C) :
    (freeMul A X Y).hom ≫ (freeModule A).map (β_ Y X).inv =
      (freeBraiding X (free A Y)).hom ≫ (freeMul A Y X).hom := by
  refine (cancel_epi (freeMul A X Y).inv).1
    ((Iso.inv_hom_id_assoc (freeMul A X Y) _).trans (free_hom_ext ?_))
  have h1 : freeUnit A (X ⊗ Y) ≫ ((freeModule A).map (β_ Y X).inv).1 =
      (β_ Y X).inv ≫ freeUnit A (Y ⊗ X) := freeUnit_freeModule_map _
  have h2 : freeUnit A (X ⊗ Y) ≫ ((freeMul A X Y).inv ≫
      (freeBraiding X (free A Y)).hom ≫ (freeMul A Y X).hom).1 =
        (β_ Y X).inv ≫ freeUnit A (Y ⊗ X) := by
    rw [comp_val, comp_val, freeUnit_freeMul_inv_assoc, leftGen_freeBraiding_assoc,
      braiding_inv_naturality_right_assoc, rightGen, Category.assoc, ← whisker_exchange_assoc,
      ← gen_freeMul, leftGen, Category.assoc]
  exact h1.trans h2.symm

/-- The image of the inverse braiding, for the isomorphism that multiplies the two factors `A`. -/
theorem freeTensorIso_map_braiding_inv (X Y : C) :
    (freeTensorIso A X Y).hom ≫ (freeModule A).map (β_ Y X).inv =
      (freeBraiding X (free A Y)).hom ≫ (freeTensorIso A Y X).hom := by
  rw [← freeMul_eq, ← freeMul_eq, freeMul_map_braiding_inv]

/-! ### The functor to the Drinfeld centre -/

variable (A) in
/-- The free module functor as a functor to the Drinfeld centre of the category of right modules. -/
noncomputable def freeCenter : C ⥤ Center (RightMod A) where
  obj X := ⟨free A X, freeHalfBraiding X⟩
  map f := ⟨(freeModule A).map f, freeHalfBraiding_map f⟩
  map_id X := Center.ext _ _ ((freeModule A).map_id X)
  map_comp f g := Center.ext _ _ ((freeModule A).map_comp f g)

/-- The free module functor to the Drinfeld centre is monoidal. -/
noncomputable instance freeCenterMonoidal : (freeCenter A).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := @Center.isoMk _ _ _ (𝟙_ (Center (RightMod A))) ((freeCenter A).obj (𝟙_ C))
        ⟨(unitFreeIso A).hom, freeBraiding_unit⟩ (Iso.isIso_hom _)
      μIso X Y := @Center.isoMk _ _ _ ((freeCenter A).obj X ⊗ (freeCenter A).obj Y)
        ((freeCenter A).obj (X ⊗ Y)) ⟨(freeMul A X Y).hom, freeBraiding_tensor_left X Y⟩
        (Iso.isIso_hom _)
      μIso_hom_natural_left f Y := Center.ext _ _ ((freeModuleCore A).μIso_hom_natural_left f Y)
      μIso_hom_natural_right X g := Center.ext _ _ ((freeModuleCore A).μIso_hom_natural_right X g)
      associativity X Y Z := Center.ext _ _ ((freeModuleCore A).associativity X Y Z)
      left_unitality X := Center.ext _ _ ((freeModuleCore A).left_unitality X)
      right_unitality X := Center.ext _ _ ((freeModuleCore A).right_unitality X) }

variable (A) in
/-- The free module functor to the Drinfeld centre is braided for the reverse braiding of the
ambient category. -/
@[instance_reducible]
noncomputable def freeCenterBraided :
    @Functor.Braided C _ _ (reverseBraiding C) (Center (RightMod A)) _ _ _ (freeCenter A) :=
  @Functor.Braided.mk C _ _ (reverseBraiding C) (Center (RightMod A)) _ _ _ (freeCenter A)
    freeCenterMonoidal fun X Y => Center.ext _ _ (freeMul_map_braiding_inv X Y)

end Published5
