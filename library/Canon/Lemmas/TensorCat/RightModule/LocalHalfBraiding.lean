/-
The braiding of a local module with an arbitrary right module.
-/
import Canon.TensorCat.RightModule.Monoidal
import Mathlib.CategoryTheory.Monoidal.Center

/-!
# The half-braiding of a local module

Let `A` be a commutative algebra in a braided monoidal category `C` with coequalizers preserved by
the tensor product.  For a local right `A`-module `M` and an arbitrary right `A`-module `V` the
braiding `c_{M,V} : M ⊗ V ⟶ V ⊗ M` of `C` induces an isomorphism `M ⊗_A V ≅ V ⊗_A M` of right
modules: only `M` has to be local.  These isomorphisms are natural in `V` and compatible with the
tensor product over `A`, so that they form a half-braiding on `M`.

## Main definitions

* `Published5.RightMod.halfBraidingIso hM V`: the isomorphism `M ⊗_A V ≅ V ⊗_A M`.
* `Published5.RightMod.localHalfBraiding hM`: the half-braiding on the local module `M`.
-/

universe v u

open CategoryTheory MonoidalCategory BraidedCategory Limits TensorCat TensorCat.RightMod

namespace Published5.RightMod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {A : C} [MonObj A] [IsCommMonObj A]
variable [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
variable {M : RightMod A} (hM : isLocal A M) (V : RightMod A)

include hM

/-- The braiding of a local module with a right module, followed by the projection, does not see
on which factor the algebra acts. -/
theorem halfBraid_condition :
    M.act ▷ V.X ≫ (β_ M.X V.X).hom ≫ tensorπ V M =
      (α_ M.X A V.X).hom ≫ M.X ◁ ((β_ A V.X).hom ≫ V.act) ≫
        (β_ M.X V.X).hom ≫ tensorπ V M := by
  have hM' : V.X ◁ M.act ≫ tensorπ V M =
      V.X ◁ (β_ M.X A).hom ≫ (α_ V.X A M.X).inv ≫ V.act ▷ M.X ≫ tensorπ V M := by
    rw [tensorπ_condition V M, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc]
    exact congrArg (V.X ◁ · ≫ tensorπ V M) hM.symm
  rw [braiding_naturality_left_assoc, hM', whiskerLeft_comp, Category.assoc,
    braiding_naturality_right_assoc, braiding_tensor_left_hom, braiding_tensor_right_hom]
  simp only [Category.assoc]

/-- The inverse of the braiding of a local module with a right module, followed by the projection,
does not see on which factor the algebra acts. -/
theorem halfBraid_inv_condition :
    V.act ▷ M.X ≫ (β_ M.X V.X).inv ≫ tensorπ M V =
      (α_ V.X A M.X).hom ≫ V.X ◁ ((β_ A M.X).hom ≫ M.act) ≫
        (β_ M.X V.X).inv ≫ tensorπ M V := by
  have hV : M.X ◁ V.act ≫ tensorπ M V =
      M.X ◁ (β_ A V.X).inv ≫ (α_ M.X A V.X).inv ≫ M.act ▷ V.X ≫ tensorπ M V := by
    rw [tensorπ_condition M V, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc,
      Iso.inv_hom_id_assoc]
  have hl : (β_ A M.X).hom ≫ M.act = (β_ M.X A).inv ≫ M.act := by
    rw [← cancel_epi (β_ M.X A).hom, Iso.hom_inv_id_assoc]
    exact hM
  rw [braiding_inv_naturality_left_assoc, hV, hl, whiskerLeft_comp, Category.assoc,
    braiding_inv_naturality_right_assoc, braiding_tensor_left_inv, braiding_tensor_right_inv]
  simp only [Category.assoc]

/-- A morphism `M ⊗_A V ⟶ V ⊗_A M` induced by the braiding of a local module `M` with a right
module `V` commutes with the actions. -/
theorem halfBraid_act {g : (M ⊗ V).X ⟶ (V ⊗ M).X}
    (hg : tensorπ M V ≫ g = (β_ M.X V.X).hom ≫ tensorπ V M) :
    (M ⊗ V).act ≫ g = g ▷ A ≫ (V ⊗ M).act := by
  have : Epi (tensorπ M V ▷ A) :=
    inferInstanceAs (Epi ((tensorRight A).map (coequalizer.π _ _)))
  have hM' : (β_ M.X A).hom ≫ (β_ A M.X).hom ≫ M.act = M.act := hM
  rw [← cancel_epi (tensorπ M V ▷ A), tensorπ_act_assoc, hg, ← comp_whiskerRight_assoc, hg,
    comp_whiskerRight, Category.assoc, tensorπ_act, braiding_naturality_right_assoc,
    tensorπ_condition V M, braiding_tensor_right_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
  rw [← whiskerLeft_comp_assoc, hM']

/-- The isomorphism `M ⊗_A V ≅ V ⊗_A M` of right modules, for a local module `M` and an arbitrary
right module `V`, that the braiding `c_{M,V} : M ⊗ V ≅ V ⊗ M` of the ambient category induces. -/
noncomputable def halfBraidingIso : M ⊗ V ≅ V ⊗ M :=
  isoMk
    { hom := tensorDesc ((β_ M.X V.X).hom ≫ tensorπ V M) (halfBraid_condition hM V)
      inv := tensorDesc ((β_ M.X V.X).inv ≫ tensorπ M V) (halfBraid_inv_condition hM V)
      hom_inv_id := by
        rw [← cancel_epi (tensorπ M V), tensorπ_desc_assoc, Category.assoc, tensorπ_desc,
          Iso.hom_inv_id_assoc, Category.comp_id]
      inv_hom_id := by
        rw [← cancel_epi (tensorπ V M), tensorπ_desc_assoc, Category.assoc, tensorπ_desc,
          Iso.inv_hom_id_assoc, Category.comp_id] }
    (halfBraid_act hM V (tensorπ_desc _ (halfBraid_condition hM V)))

/-- The isomorphism `M ⊗_A V ≅ V ⊗_A M` is induced by the braiding of the ambient category. -/
@[reassoc]
theorem tensorπ_halfBraidingIso :
    tensorπ M V ≫ (halfBraidingIso hM V).hom.1 = (β_ M.X V.X).hom ≫ tensorπ V M :=
  tensorπ_desc _ (halfBraid_condition hM V)

/-- The inverse `V ⊗_A M ⟶ M ⊗_A V` is induced by the inverse braiding of the ambient category. -/
@[reassoc]
theorem tensorπ_halfBraidingIso_inv :
    tensorπ V M ≫ (halfBraidingIso hM V).inv.1 = (β_ M.X V.X).inv ≫ tensorπ M V :=
  tensorπ_desc _ (halfBraid_inv_condition hM V)

/-- The half-braiding on a local module `M`: the isomorphisms `M ⊗_A V ≅ V ⊗_A M` that the braiding
of the ambient category induces. -/
noncomputable def localHalfBraiding : HalfBraiding M where
  β := halfBraidingIso hM
  monoidal V W := by
    have : Epi (M.X ◁ tensorπ V W) :=
      inferInstanceAs (Epi ((tensorLeft M.X).map (coequalizer.π _ _)))
    refine hom_ext ((cancel_epi (tensorπ M (V ⊗ W))).1 ((cancel_epi (M.X ◁ tensorπ V W)).1 ?_))
    simp only [comp_val]
    rw [tensorπ_halfBraidingIso, braiding_naturality_right_assoc, tensorπ_associator_inv_assoc,
      reassoc_of% (tensorπ_whiskerRight (halfBraidingIso hM V).hom W), ← comp_whiskerRight_assoc,
      tensorπ_halfBraidingIso, comp_whiskerRight, Category.assoc, tensorπ_associator_assoc,
      reassoc_of% (tensorπ_whiskerLeft V (halfBraidingIso hM W).hom), ← whiskerLeft_comp_assoc,
      tensorπ_halfBraidingIso, whiskerLeft_comp, Category.assoc, tensorπ_associator_inv,
      braiding_tensor_right_hom]
    simp only [Category.assoc]
  naturality {V W} f := by
    refine hom_ext ((cancel_epi (tensorπ M V)).1 ?_)
    simp only [comp_val]
    rw [reassoc_of% (tensorπ_whiskerLeft M f), tensorπ_halfBraidingIso,
      braiding_naturality_right_assoc, tensorπ_halfBraidingIso_assoc, tensorπ_whiskerRight]

end Published5.RightMod
