/-
The free right modules and their tensor products: naturality and coherence.
-/
import Canon.Lemmas.TensorCat.RightModBridge.Free

/-!
# Coherence of the tensor products of free right modules

The isomorphisms `TensorCat.RightMod.freeTensorIso A V W : free V ⊗_A free W ≅ free (V ⊗ W)`
are natural in maps of modules between free modules, given by morphisms `V ⟶ W ⊗ A` of the
ambient category, and compatible with the associators and with the isomorphism
`A ≅ free (𝟙_ C)` (`TensorCat.RightMod.unitFreeIso`).
-/

universe v u

open CategoryTheory MonoidalCategory BraidedCategory Limits MonObj

namespace TensorCat

namespace RightMod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {A : C} [MonObj A] [IsCommMonObj A] [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The generator followed by a map of the first factor. -/
theorem freeGen_whiskerRight {V W : C} {M : RightMod A} (f : free A V ⟶ M) :
    freeGen A V W ≫ (f ▷ free A W).1 =
      ((FreeMod.unit A V ≫ f.1) ⊗ₘ FreeMod.unit A W) ≫ tensorπ M (free A W) := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (tensorπ_whiskerRight f (free A W))).trans ?_)
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    (tensorHom_comp_whiskerRight (FreeMod.unit A V) f.1 (FreeMod.unit A W))))

/-- The generator followed by a map of the second factor. -/
theorem freeGen_whiskerLeft {V W : C} {N : RightMod A} (g : free A W ⟶ N) :
    freeGen A V W ≫ (free A V ◁ g).1 =
      (FreeMod.unit A V ⊗ₘ (FreeMod.unit A W ≫ g.1)) ≫ tensorπ (free A V) N := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (tensorπ_whiskerLeft (free A V) g)).trans ?_)
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    (tensorHom_comp_whiskerLeft (FreeMod.unit A V) (FreeMod.unit A W) g.1)))

omit [IsCommMonObj A] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- A morphism into the first free module, moved past the second object. -/
theorem tensor_unit_freeTensorMap {X V W : C} (a : X ⟶ V ⊗ A) :
    (a ⊗ₘ FreeMod.unit A W) ≫ freeTensorMap A V W = a ▷ W ≫ rslide A V W := by
  rw [freeTensorMap, MonoidalCategory.tensorHom_def, Category.assoc,
    ← Category.assoc ((V ⊗ A) ◁ FreeMod.unit A W), FreeMod.whiskerLeft_unit,
    ← Category.assoc (a ▷ W), FreeMod.unit_naturality, Category.assoc,
    ← comp_whiskerRight_assoc, ← FreeMod.unit_naturality_assoc, FreeMod.unit_act,
    Category.comp_id]

omit [IsCommMonObj A] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- A morphism into the second free module. -/
theorem unit_tensor_freeTensorMap' {X V W : C} (b : X ⟶ W ⊗ A) :
    (FreeMod.unit A V ⊗ₘ b) ≫ freeTensorMap A V W = V ◁ b ≫ (α_ V W A).inv := by
  rw [freeTensorMap, tensorHom_def', Category.assoc, associator_inv_naturality_left_assoc,
    ← comp_whiskerRight_assoc, unit_whiskerRight_rslide, FreeMod.unit_whiskerRight_act,
    Category.comp_id]

/-- A morphism `f : V ⟶ W ⊗ A` as a map of free modules. -/
def freeMap {V W : C} (f : V ⟶ W ⊗ A) : free A V ⟶ free A W :=
  freeDesc (free A W) f

omit [BraidedCategory C] [IsCommMonObj A] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- The restriction to the generating object of the map of free modules given by `f` is `f`. -/
theorem unit_freeMap {V W : C} (f : V ⟶ W ⊗ A) : FreeMod.unit A V ≫ (freeMap f).1 = f :=
  unit_whiskerRight_act (free A W) f

/-- The tensor product isomorphism of free modules is natural in the first factor. -/
theorem freeMap_whiskerRight_freeTensorIso {V V' : C} (f : V ⟶ V' ⊗ A) (W : C) :
    freeMap f ▷ free A W ≫ (freeTensorIso A V' W).hom =
      (freeTensorIso A V W).hom ≫ freeMap (f ▷ W ≫ rslide A V' W) := by
  refine freeTensor_hom_ext ?_
  have hL : freeGen A V W ≫ (freeMap f ▷ free A W ≫ (freeTensorIso A V' W).hom).1 =
      (f ⊗ₘ FreeMod.unit A W) ≫ freeTensorMap A V' W :=
    ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (freeTensorIso A V' W).hom.1) ((freeGen_whiskerRight (freeMap f)).trans
        (congrArg (fun t : V ⟶ V' ⊗ A =>
          (t ⊗ₘ FreeMod.unit A W) ≫ tensorπ (free A V') (free A W)) (unit_freeMap f))))).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (tensorπ_freeTensorHom V' W)))
  have hR : freeGen A V W ≫ ((freeTensorIso A V W).hom ≫ freeMap (f ▷ W ≫ rslide A V' W)).1 =
      f ▷ W ≫ rslide A V' W :=
    ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (freeMap (f ▷ W ≫ rslide A V' W)).1) (freeGen_freeTensorIso V W))).trans
      (unit_freeMap _)
  exact hL.trans ((tensor_unit_freeTensorMap f).trans hR.symm)

/-- The tensor product isomorphism of free modules is natural in the second factor. -/
theorem whiskerLeft_freeMap_freeTensorIso (V : C) {W W' : C} (g : W ⟶ W' ⊗ A) :
    free A V ◁ freeMap g ≫ (freeTensorIso A V W').hom =
      (freeTensorIso A V W).hom ≫ freeMap (V ◁ g ≫ (α_ V W' A).inv) := by
  refine freeTensor_hom_ext ?_
  have hL : freeGen A V W ≫ (free A V ◁ freeMap g ≫ (freeTensorIso A V W').hom).1 =
      (FreeMod.unit A V ⊗ₘ g) ≫ freeTensorMap A V W' :=
    ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (freeTensorIso A V W').hom.1) ((freeGen_whiskerLeft (freeMap g)).trans
        (congrArg (fun t : W ⟶ W' ⊗ A =>
          (FreeMod.unit A V ⊗ₘ t) ≫ tensorπ (free A V) (free A W')) (unit_freeMap g))))).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (tensorπ_freeTensorHom V W')))
  have hR : freeGen A V W ≫ ((freeTensorIso A V W).hom ≫ freeMap (V ◁ g ≫ (α_ V W' A).inv)).1 =
      V ◁ g ≫ (α_ V W' A).inv :=
    ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (freeMap (V ◁ g ≫ (α_ V W' A).inv)).1) (freeGen_freeTensorIso V W))).trans
      (unit_freeMap _)
  exact hL.trans ((unit_tensor_freeTensorMap' g).trans hR.symm)

/-- The unit followed by the inverse of the isomorphism is the generator. -/
theorem unit_freeTensorIso_inv (V W : C) :
    FreeMod.unit A (V ⊗ W) ≫ (freeTensorIso A V W).inv.1 = freeGen A V W :=
  unit_whiskerRight_act (free A V ⊗ free A W) (freeGen A V W)

/-- The associator on the projections, restricted along three morphisms. -/
@[reassoc]
theorem tensor_tensorπ_associator (M N K : RightMod A) {X Y Z : C} (a : X ⟶ M.X) (b : Y ⟶ N.X)
    (c : Z ⟶ K.X) :
    (((a ⊗ₘ b) ≫ tensorπ M N) ⊗ₘ c) ≫ tensorπ (M ⊗ N) K ≫ (α_ M N K).hom.1 =
      (α_ X Y Z).hom ≫ (a ⊗ₘ ((b ⊗ₘ c) ≫ tensorπ N K)) ≫ tensorπ M (N ⊗ K) := by
  rw [← tensorHom_comp_whiskerRight, Category.assoc, tensorπ_associator,
    associator_naturality_assoc, tensorHom_comp_whiskerLeft_assoc]

/-- The left unitor on the projection, restricted along the unit of `A` and a morphism. -/
theorem one_tensorπ_leftUnitor (M : RightMod A) {X : C} (b : X ⟶ M.X) :
    ((η[A] ⊗ₘ b) ≫ tensorπ (unit A) M) ≫ (λ_ M).hom.1 = (λ_ X).hom ≫ b := by
  refine (Category.assoc _ _ _).trans ((congrArg ((η[A] ⊗ₘ b) ≫ ·) (tensorπ_leftUnitor M)).trans ?_)
  rw [tensorHom_def', Category.assoc, lact_one, leftUnitor_naturality]

/-- The right unitor on the projection, restricted along a morphism and the unit of `A`. -/
theorem tensorπ_one_rightUnitor (M : RightMod A) {X : C} (b : X ⟶ M.X) :
    ((b ⊗ₘ η[A]) ≫ tensorπ M (unit A)) ≫ (ρ_ M).hom.1 = (ρ_ X).hom ≫ b := by
  refine (Category.assoc _ _ _).trans ((congrArg ((b ⊗ₘ η[A]) ≫ ·) (tensorπ_rightUnitor M)).trans ?_)
  rw [MonoidalCategory.tensorHom_def, Category.assoc, M.act_one, rightUnitor_naturality]

/-- The tensor product isomorphisms of free modules are compatible with the associators. -/
theorem freeTensorIso_associativity (V W U : C) :
    (freeTensorIso A V W).hom ▷ free A U ≫ (freeTensorIso A (V ⊗ W) U).hom ≫
        freeMap ((α_ V W U).hom ≫ FreeMod.unit A (V ⊗ W ⊗ U)) =
      (α_ (free A V) (free A W) (free A U)).hom ≫ free A V ◁ (freeTensorIso A W U).hom ≫
        (freeTensorIso A V (W ⊗ U)).hom := by
  rw [← cancel_epi ((freeTensorIso A V W).inv ▷ free A U), inv_hom_whiskerRight_assoc]
  refine freeTensor_hom_ext ?_
  have hL : freeGen A (V ⊗ W) U ≫ ((freeTensorIso A (V ⊗ W) U).hom ≫
        freeMap ((α_ V W U).hom ≫ FreeMod.unit A (V ⊗ W ⊗ U))).1 =
      (α_ V W U).hom ≫ FreeMod.unit A (V ⊗ W ⊗ U) :=
    ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (freeMap ((α_ V W U).hom ≫ FreeMod.unit A (V ⊗ W ⊗ U))).1)
        (freeGen_freeTensorIso (V ⊗ W) U))).trans (unit_freeMap _)
  have h1 : freeGen A (V ⊗ W) U ≫ ((freeTensorIso A V W).inv ▷ free A U).1 =
      (freeGen A V W ⊗ₘ FreeMod.unit A U) ≫ tensorπ (free A V ⊗ free A W) (free A U) :=
    (freeGen_whiskerRight (freeTensorIso A V W).inv).trans
      (congrArg (fun t => (t ⊗ₘ FreeMod.unit A U) ≫ tensorπ (free A V ⊗ free A W) (free A U))
        (unit_freeTensorIso_inv V W))
  have h2 : ((freeGen A V W ⊗ₘ FreeMod.unit A U) ≫
        tensorπ (free A V ⊗ free A W) (free A U)) ≫ (α_ (free A V) (free A W) (free A U)).hom.1 =
      (α_ V W U).hom ≫ (FreeMod.unit A V ⊗ₘ freeGen A W U) ≫
        tensorπ (free A V) (free A W ⊗ free A U) :=
    (Category.assoc _ _ _).trans (tensor_tensorπ_associator (free A V) (free A W) (free A U)
      (FreeMod.unit A V) (FreeMod.unit A W) (FreeMod.unit A U))
  have h3 : ((FreeMod.unit A V ⊗ₘ freeGen A W U) ≫
        tensorπ (free A V) (free A W ⊗ free A U)) ≫
        (free A V ◁ (freeTensorIso A W U).hom).1 =
      freeGen A V (W ⊗ U) :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (tensorπ_whiskerLeft (free A V) (freeTensorIso A W U).hom)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
          ((tensorHom_comp_whiskerLeft (FreeMod.unit A V) (freeGen A W U) _).trans
            (congrArg (FreeMod.unit A V ⊗ₘ ·) (freeGen_freeTensorIso W U))))))
  refine hL.trans (Eq.symm ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h2).trans ?_)
  refine (Category.assoc _ _ _).trans (congrArg ((α_ V W U).hom ≫ ·) ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h3).trans ?_)
  exact freeGen_freeTensorIso V (W ⊗ U)

omit [BraidedCategory C] [IsCommMonObj A] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- The inverse of the left unitor of `A` commutes with multiplication. -/
theorem mul_comp_leftUnitor_inv :
    μ[A] ≫ (λ_ A).inv = (λ_ A).inv ▷ A ≫ (free A (𝟙_ C)).act := by
  simp [free]

variable (A) in
/-- The algebra as a right module over itself is free on the unit object. -/
noncomputable def unitFreeIso : 𝟙_ (RightMod A) ≅ free A (𝟙_ C) :=
  isoMk (M := unit A) (N := free A (𝟙_ C)) (λ_ A).symm (mul_comp_leftUnitor_inv (A := A))

omit [BraidedCategory C] [IsCommMonObj A] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- The unit of the free module on the unit object is the unit of `A`. -/
theorem unit_comp_leftUnitor :
    FreeMod.unit A (𝟙_ C) ≫ (λ_ A).hom = η[A] := by
  simp [FreeMod.unit, unitors_equal]

/-- The tensor product isomorphisms are compatible with the left unitors. -/
theorem freeTensorIso_left_unitality (V : C) :
    (λ_ (free A V)).hom =
      (unitFreeIso A).hom ▷ free A V ≫ (freeTensorIso A (𝟙_ C) V).hom ≫
        freeMap ((λ_ V).hom ≫ FreeMod.unit A V) := by
  rw [← cancel_epi ((unitFreeIso A).inv ▷ free A V), inv_hom_whiskerRight_assoc]
  refine freeTensor_hom_ext ?_
  have hR : freeGen A (𝟙_ C) V ≫ ((freeTensorIso A (𝟙_ C) V).hom ≫
        freeMap ((λ_ V).hom ≫ FreeMod.unit A V)).1 = (λ_ V).hom ≫ FreeMod.unit A V :=
    ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (freeMap ((λ_ V).hom ≫ FreeMod.unit A V)).1)
        (freeGen_freeTensorIso (𝟙_ C) V))).trans (unit_freeMap _)
  have h1 : freeGen A (𝟙_ C) V ≫ ((unitFreeIso A).inv ▷ free A V).1 =
      (η[A] ⊗ₘ FreeMod.unit A V) ≫ tensorπ (unit A) (free A V) :=
    (freeGen_whiskerRight (unitFreeIso A).inv).trans
      (congrArg (fun t : 𝟙_ C ⟶ A => (t ⊗ₘ FreeMod.unit A V) ≫
        tensorπ (unit A) (free A V)) (unit_comp_leftUnitor (A := A)))
  refine Eq.trans ?_ hR.symm
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (λ_ (free A V)).hom.1) h1).trans
    (one_tensorπ_leftUnitor (free A V) (FreeMod.unit A V)))

/-- The tensor product isomorphisms are compatible with the right unitors. -/
theorem freeTensorIso_right_unitality (V : C) :
    (ρ_ (free A V)).hom =
      free A V ◁ (unitFreeIso A).hom ≫ (freeTensorIso A V (𝟙_ C)).hom ≫
        freeMap ((ρ_ V).hom ≫ FreeMod.unit A V) := by
  rw [← cancel_epi (free A V ◁ (unitFreeIso A).inv), whiskerLeft_inv_hom_assoc]
  refine freeTensor_hom_ext ?_
  have hR : freeGen A V (𝟙_ C) ≫ ((freeTensorIso A V (𝟙_ C)).hom ≫
        freeMap ((ρ_ V).hom ≫ FreeMod.unit A V)).1 = (ρ_ V).hom ≫ FreeMod.unit A V :=
    ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (freeMap ((ρ_ V).hom ≫ FreeMod.unit A V)).1)
        (freeGen_freeTensorIso V (𝟙_ C)))).trans (unit_freeMap _)
  have h1 : freeGen A V (𝟙_ C) ≫ (free A V ◁ (unitFreeIso A).inv).1 =
      (FreeMod.unit A V ⊗ₘ η[A]) ≫ tensorπ (free A V) (unit A) :=
    (freeGen_whiskerLeft (unitFreeIso A).inv).trans
      (congrArg (fun t : 𝟙_ C ⟶ A => (FreeMod.unit A V ⊗ₘ t) ≫
        tensorπ (free A V) (unit A)) (unit_comp_leftUnitor (A := A)))
  refine Eq.trans ?_ hR.symm
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (ρ_ (free A V)).hom.1) h1).trans
    (tensorπ_one_rightUnitor (free A V) (FreeMod.unit A V)))

end RightMod

end TensorCat
