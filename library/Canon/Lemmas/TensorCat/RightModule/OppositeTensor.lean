/-
The two tensor products of right modules over a commutative algebra are opposite to each other.
-/
import Canon.Published5.FreeModuleCentre

/-!
# The two tensor products of right modules

A right module over a commutative algebra `A` of a braided monoidal category is a bimodule in two
ways, through the braiding `c_{A,M}` and through the inverse braiding `c_{M,A}⁻¹`.  The two tensor
products of right modules that this gives are opposite to each other: the braiding `N ⊗ M ⟶ M ⊗ N`
induces isomorphisms from the one product of `N` and `M` to the other product of `M` and `N`, and
these make the identity functor monoidal.

## Main results

* `TensorCat.RightMod.exists_monoidal_mopFunctor`: the statement.
-/

universe v u

open CategoryTheory MonoidalCategory Limits BraidedCategory Published5

namespace TensorCat.RightMod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
variable {A : C} [MonObj A] [IsCommMonObj A]

/-- The product of two right modules through the inverse braiding. -/
noncomputable abbrev minusTensor (M N : RightMod A) : RightMod A :=
  @tensorObj (RightMod A) _ (minusMonoidal A).toMonoidalCategoryStruct M N

/-- In the product through the inverse braiding the algebra passes the second factor by it. -/
theorem minusTensor_condition (M N : RightMod A) : M.act ▷ N.X ≫ minusπ M N =
    (α_ M.X A N.X).hom ≫ M.X ◁ ((β_ N.X A).inv ≫ N.act) ≫ minusπ M N :=
  @tensorπ_condition C _ _ (reverseBraiding C) A _ (isCommMonObj_reverseBraiding A) _ _ _ M N

/-- The braiding carries the relations of `N ⊗_A M` to those of the product of `M` and `N` through
the inverse braiding. -/
theorem braiding_minusπ_condition (M N : RightMod A) :
    N.act ▷ M.X ≫ (β_ N.X M.X).hom ≫ minusπ M N =
      (α_ N.X A M.X).hom ≫ N.X ◁ ((β_ A M.X).hom ≫ M.act) ≫ (β_ N.X M.X).hom ≫ minusπ M N := by
  rw [braiding_naturality_left_assoc, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    braiding_naturality_right_assoc, minusTensor_condition, braiding_tensor_right_hom,
    braiding_tensor_left_hom]
  simp

/-- The morphism from `N ⊗_A M` to the other product of `M` and `N` that the braiding induces. -/
noncomputable def swapHom (M N : RightMod A) : (N ⊗ M).X ⟶ (minusTensor M N).X :=
  tensorDesc ((β_ N.X M.X).hom ≫ minusπ M N) (braiding_minusπ_condition M N)

/-- The morphism `swapHom` is induced by the braiding. -/
@[reassoc]
theorem tensorπ_swapHom (M N : RightMod A) :
    tensorπ N M ≫ swapHom M N = (β_ N.X M.X).hom ≫ minusπ M N :=
  tensorπ_desc _ _

/-- The morphism in the other direction, which the inverse braiding induces. -/
noncomputable def swapInv (M N : RightMod A) : (minusTensor M N).X ⟶ (N ⊗ M).X :=
  @swapHom C _ _ (reverseBraiding C) _ _ _ A _ (isCommMonObj_reverseBraiding A) N M

/-- The morphism `swapInv` is induced by the inverse braiding. -/
@[reassoc]
theorem minusπ_swapInv (M N : RightMod A) :
    minusπ M N ≫ swapInv M N = (β_ N.X M.X).inv ≫ tensorπ N M :=
  @tensorπ_swapHom C _ _ (reverseBraiding C) _ _ _ A _ (isCommMonObj_reverseBraiding A) N M

/-- The morphism `swapHom` is a map of modules. -/
theorem swapHom_act (M N : RightMod A) :
    (N ⊗ M).act ≫ swapHom M N = swapHom M N ▷ A ≫ (minusTensor M N).act := by
  have : Epi (tensorπ N M ▷ A) := inferInstanceAs (Epi ((tensorRight A).map (coequalizer.π _ _)))
  have h : minusπ M N ▷ A ≫ (minusTensor M N).act =
      (α_ M.X N.X A).hom ≫ M.X ◁ N.act ≫ minusπ M N :=
    @tensorπ_act C _ _ (reverseBraiding C) A _ (isCommMonObj_reverseBraiding A) _ _ _ M N
  rw [← cancel_epi (tensorπ N M ▷ A), tensorπ_act_assoc, tensorπ_swapHom,
    ← comp_whiskerRight_assoc, tensorπ_swapHom, comp_whiskerRight, Category.assoc, h,
    braiding_naturality_right_assoc, minusTensor_condition, braiding_tensor_right_hom]
  simp

/-- The isomorphism from `N ⊗_A M` to the other product of `M` and `N`. -/
noncomputable def swapIso (M N : RightMod A) : N ⊗ M ≅ minusTensor M N :=
  have : Epi (minusπ M N) :=
    @epi_tensorπ C _ _ (reverseBraiding C) A _ (isCommMonObj_reverseBraiding A) _ _ _ M N
  isoMk ⟨swapHom M N, swapInv M N, by
      rw [← cancel_epi (tensorπ N M), tensorπ_swapHom_assoc, minusπ_swapInv, Iso.hom_inv_id_assoc]
      exact (Category.comp_id _).symm, by
      rw [← cancel_epi (minusπ M N), minusπ_swapInv_assoc, tensorπ_swapHom, Iso.inv_hom_id_assoc]
      exact (Category.comp_id _).symm⟩ (swapHom_act M N)

/-- The isomorphisms are natural in the first factor of the product through the inverse braiding. -/
theorem whiskerLeft_swapHom {M N : RightMod A} (f : M ⟶ N) (K : RightMod A) :
    (K ◁ f).1 ≫ swapHom N K = swapHom M K ≫
      (@whiskerRight (RightMod A) _ (minusMonoidal A).toMonoidalCategoryStruct _ _ f K).1 := by
  have h : minusπ M K ≫
      (@whiskerRight (RightMod A) _ (minusMonoidal A).toMonoidalCategoryStruct _ _ f K).1 =
        f.1 ▷ K.X ≫ minusπ N K :=
    @tensorπ_whiskerRight C _ _ (reverseBraiding C) A _ (isCommMonObj_reverseBraiding A)
      _ _ _ _ _ f K
  rw [← cancel_epi (tensorπ K M), ← Category.assoc, tensorπ_whiskerLeft, Category.assoc,
    tensorπ_swapHom, tensorπ_swapHom_assoc, h, braiding_naturality_right_assoc]

/-- The isomorphisms are natural in the second factor. -/
theorem whiskerRight_swapHom (K : RightMod A) {M N : RightMod A} (f : M ⟶ N) :
    (f ▷ K).1 ≫ swapHom K N = swapHom K M ≫
      (@whiskerLeft (RightMod A) _ (minusMonoidal A).toMonoidalCategoryStruct K _ _ f).1 := by
  have h : minusπ K M ≫
      (@whiskerLeft (RightMod A) _ (minusMonoidal A).toMonoidalCategoryStruct K _ _ f).1 =
        K.X ◁ f.1 ≫ minusπ K N :=
    @tensorπ_whiskerLeft C _ _ (reverseBraiding C) A _ (isCommMonObj_reverseBraiding A)
      _ _ _ K _ _ f
  rw [← cancel_epi (tensorπ M K), ← Category.assoc, tensorπ_whiskerRight, Category.assoc,
    tensorπ_swapHom, tensorπ_swapHom_assoc, h, braiding_naturality_left_assoc]

/-- The isomorphisms are compatible with the associators. -/
theorem swapHom_associator (M N K : RightMod A) :
    (K ◁ (swapIso M N).hom).1 ≫ swapHom (minusTensor M N) K ≫
        (@associator (RightMod A) _ (minusMonoidal A).toMonoidalCategoryStruct M N K).hom.1 =
      (α_ K N M).inv.1 ≫ ((swapIso N K).hom ▷ M).1 ≫ swapHom M (minusTensor N K) := by
  have h : minusπ M N ▷ K.X ≫ minusπ (minusTensor M N) K ≫
        (@associator (RightMod A) _ (minusMonoidal A).toMonoidalCategoryStruct M N K).hom.1 =
      (α_ M.X N.X K.X).hom ≫ M.X ◁ minusπ N K ≫ minusπ M (minusTensor N K) :=
    @tensorπ_associator C _ _ (reverseBraiding C) A _ (isCommMonObj_reverseBraiding A) _ _ _ M N K
  have : Epi (K.X ◁ tensorπ N M) := inferInstanceAs (Epi ((tensorLeft K.X).map (coequalizer.π _ _)))
  have hl : tensorπ K (N ⊗ M) ≫ (K ◁ (swapIso M N).hom).1 =
      K.X ◁ swapHom M N ≫ tensorπ K (minusTensor M N) := tensorπ_whiskerLeft K (swapIso M N).hom
  have hr : tensorπ (K ⊗ N) M ≫ ((swapIso N K).hom ▷ M).1 =
      swapHom N K ▷ M.X ≫ tensorπ (minusTensor N K) M := tensorπ_whiskerRight (swapIso N K).hom M
  rw [← cancel_epi (tensorπ K (N ⊗ M)), ← cancel_epi (K.X ◁ tensorπ N M), reassoc_of% hl,
    tensorπ_swapHom_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, tensorπ_swapHom,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, braiding_naturality_right_assoc, h,
    tensorπ_associator_inv_assoc, reassoc_of% hr, tensorπ_swapHom, ← comp_whiskerRight_assoc,
    tensorπ_swapHom, comp_whiskerRight, Category.assoc, braiding_naturality_left_assoc]
  simp only [braiding_tensor_right_hom, braiding_tensor_left_hom, Category.assoc,
    Iso.inv_hom_id_assoc]
  exact (yang_baxter_assoc K.X N.X M.X _).symm

/-- The isomorphisms carry the right unitor to the left one. -/
theorem swapHom_leftUnitor (M : RightMod A) : swapHom (unit A) M ≫
    (@leftUnitor (RightMod A) _ (minusMonoidal A).toMonoidalCategoryStruct M).hom.1 =
      (ρ_ M).hom.1 := by
  have h : minusπ (unit A) M ≫
      (@leftUnitor (RightMod A) _ (minusMonoidal A).toMonoidalCategoryStruct M).hom.1 =
        (β_ M.X A).inv ≫ M.act :=
    @tensorπ_leftUnitor C _ _ (reverseBraiding C) A _ (isCommMonObj_reverseBraiding A) _ _ _ M
  rw [← cancel_epi (tensorπ M (𝟙_ (RightMod A))), tensorπ_rightUnitor]
  refine (tensorπ_swapHom_assoc (unit A) M _).trans ?_
  rw [h]
  exact Iso.hom_inv_id_assoc (β_ M.X A) M.act

/-- The isomorphisms carry the left unitor to the right one. -/
theorem swapHom_rightUnitor (M : RightMod A) : swapHom M (unit A) ≫
    (@rightUnitor (RightMod A) _ (minusMonoidal A).toMonoidalCategoryStruct M).hom.1 =
      (λ_ M).hom.1 := by
  have h : minusπ M (unit A) ≫
      (@rightUnitor (RightMod A) _ (minusMonoidal A).toMonoidalCategoryStruct M).hom.1 = M.act :=
    @tensorπ_rightUnitor C _ _ (reverseBraiding C) A _ (isCommMonObj_reverseBraiding A) _ _ _ M
  rw [← cancel_epi (tensorπ (𝟙_ (RightMod A)) M), tensorπ_leftUnitor]
  exact (tensorπ_swapHom_assoc M (unit A) _).trans (congrArg _ h)

/-- The identity functor from the right modules with the product through the inverse braiding to
the opposite of the right modules with the product through the braiding is monoidal. -/
noncomputable def mopCore :
    @Functor.CoreMonoidal (RightMod A) _ (minusMonoidal A) (RightMod A)ᴹᵒᵖ _ _
      (mopFunctor (RightMod A)) :=
  @Functor.CoreMonoidal.mk (RightMod A) _ (minusMonoidal A) (RightMod A)ᴹᵒᵖ _ _
    (mopFunctor (RightMod A)) (Iso.refl _) (fun M N => (swapIso M N).mop)
    (fun f K => Quiver.Hom.unmop_inj (RightMod.hom_ext (whiskerLeft_swapHom f K)))
    (fun K f => Quiver.Hom.unmop_inj (RightMod.hom_ext (whiskerRight_swapHom K f)))
    (fun M N K => Quiver.Hom.unmop_inj (RightMod.hom_ext (swapHom_associator M N K)))
    (fun M => Quiver.Hom.unmop_inj (RightMod.hom_ext (.symm
      (((congrArg (fun t : M ⊗ unit A ⟶ M ⊗ unit A => t.1 ≫ _) (whiskerLeft_id M (unit A))).trans
        (Category.id_comp _)).trans (swapHom_leftUnitor M)))))
    (fun M => Quiver.Hom.unmop_inj (RightMod.hom_ext (.symm
      (((congrArg (fun t : unit A ⊗ M ⟶ unit A ⊗ M => t.1 ≫ _) (id_whiskerRight (unit A) M)).trans
        (Category.id_comp _)).trans (swapHom_rightUnitor M)))))

variable (A) in
/-- **The two tensor products of right modules are opposite to each other.**  The identity functor
is monoidal from the right modules with the product through the inverse braiding to the monoidal
opposite of `TensorCat.RightMod.monoidal`, and its tensorators are induced by the braidings. -/
theorem exists_monoidal_mopFunctor :
    ∃ h : @Functor.Monoidal (RightMod A) _ (minusMonoidal A) (RightMod A)ᴹᵒᵖ _
        (@monoidalCategoryMop (RightMod A) _ (monoidal A)) (mopFunctor (RightMod A)),
      ∀ M N : RightMod A, tensorπ N M ≫ (@Functor.LaxMonoidal.μ (RightMod A) _ (minusMonoidal A)
        (RightMod A)ᴹᵒᵖ _ _ (mopFunctor (RightMod A)) h.toLaxMonoidal M N).unmop.1 =
          (β_ N.X M.X).hom ≫ minusπ M N :=
  ⟨@Functor.CoreMonoidal.toMonoidal (RightMod A) _ (minusMonoidal A) (RightMod A)ᴹᵒᵖ _ _ _ mopCore,
    tensorπ_swapHom⟩

end TensorCat.RightMod
