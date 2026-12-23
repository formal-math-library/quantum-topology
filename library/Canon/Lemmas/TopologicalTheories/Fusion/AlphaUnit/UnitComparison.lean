/-
The section of the unit as a module transformation into alpha induction at the unit.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaUnit.Descend
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaUnit.Join
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.AugmentedHom
import Canon.Lemmas.Bicategory.WhiskerEquivalence
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.LambdaUnique
import Canon.Lemmas.HigherFusion.FusionTwo.Module.ModuleTwoFunctorEquivalence
import Canon.HigherFusion.FusionTwo.ModuleUnitor

/-!
# The unit comparison of alpha induction

The sections `m ⟶ I ⊗ m` of the unit form a module transformation from the identity to alpha
induction at the unit: after alpha induction at the unit they are inverse to the join followed by
the right unitor, by the middle triangle, and that module 2-functor is locally fully faithful.

* `FarTopology.Fusion.unitComparison`: the module transformation.
* `FarTopology.Fusion.unitComparisonCancel`: the middle triangle as a module modification.
* `FarTopology.Fusion.isEquivalence_unitComparison`: it is an equivalence.
-/

universe w v u w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory HigherFusion HigherFusion.Reduction
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

section Cancel

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {A : ModuleTwoCategory MC M} {D : ModuleTwoCategory MC N} {F G K : ModuleTwoFunctor A D}
  {p : F ⟶ G} {q : G ⟶ K} {l : F ⟶ K} {n : K ⟶ G} (i : l ≫ n ≅ p) (ε : n ≫ q ≅ 𝟙 K)

/-- A cancellation against a counit. -/
def cancelCounit : p ≫ q ≅ l :=
  whiskerRightIso i.symm q ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso l ε ≪≫ ρ_ l

/-- Its underlying modification, when the first factor is given after whiskering. -/
theorem cancelCounit_val (j : l.trans ≫ n.trans ≅ p.trans) (hj : j.inv = i.inv.1)
    (c : n.trans ≫ q.trans ≅ 𝟙 K.toPseudofunctor) (hc : c.hom = ε.hom.1)
    (r : p.trans ≫ q.trans ≅ l.trans)
    (h : j.hom ▷ q.trans = (α_ l.trans n.trans q.trans).hom ≫ l.trans ◁ c.hom ≫
      (ρ_ l.trans).hom ≫ r.inv) :
    (cancelCounit i ε).hom.1 = r.hom := by
  have e : j.inv ▷ q.trans ≫ (α_ l.trans n.trans q.trans).hom ≫ l.trans ◁ c.hom ≫
      (ρ_ l.trans).hom = r.hom := by
    calc
      _ = j.inv ▷ q.trans ≫ j.hom ▷ q.trans ≫ r.hom := by rw [h]; simp
      _ = _ := inv_hom_whiskerRight_assoc _ _ _
  rw [hj, hc] at e
  exact e

end Cancel

variable {B : Type u} [Bicategory.{w, v} B] {MB : MonoidalBicategory B} {e : B} {a : e ⟶ e}
  {μ : a ≫ a ⟶ a} {η : 𝟙 e ⟶ a} {β : Braiding MB.toTensorAssociator} (H : Hexagonators β)

/-- Alpha induction at the unit is locally full. -/
instance algActFunctor_unit_full (n n' : (endMonad MB.toTensorAssociator μ η).Alg) :
    ((algActFunctor (μ := μ) (η := η) H MB.tensorUnit.unit).toPseudofunctor.mapFunctor n n').Full :=
  (ActionData.isEquivalence_mapFunctor_unit (algModule MB μ η).toActionData n n').full

/-- Alpha induction at the unit is locally faithful. -/
instance algActFunctor_unit_faithful (n n' : (endMonad MB.toTensorAssociator μ η).Alg) :
    ((algActFunctor (μ := μ) (η := η) H
      MB.tensorUnit.unit).toPseudofunctor.mapFunctor n n').Faithful :=
  (ActionData.isEquivalence_mapFunctor_unit (algModule MB μ η).toActionData n n').faithful

variable
  (χ : (algActFunctor (μ := μ) (η := η) H MB.tensorUnit.unit).comp
      (algActFunctor H MB.tensorUnit.unit) ⟶
    algActFunctor H (MB.tensorObj MB.tensorUnit.unit MB.tensorUnit.unit))
  (hχ : χ.trans = pairTrans (algModule MB μ η) MB.tensorUnit.unit MB.tensorUnit.unit)

/-- The join followed by the right unitor, as a module transformation. -/
abbrev unitJoinHom : (algActFunctor (μ := μ) (η := η) H MB.tensorUnit.unit).comp
      (algActFunctor H MB.tensorUnit.unit) ⟶ algActFunctor H MB.tensorUnit.unit :=
  χ ≫ algActHom H (MB.tensorUnit.rApp MB.tensorUnit.unit)

include hχ in
/-- Its underlying transformation. -/
theorem unitJoinHom_trans :
    (unitJoinHom H χ).trans = unitJoin (algModule MB μ η) := by
  change χ.trans ≫ _ = _
  rw [hχ]
  rfl

include hχ in
/-- It is an equivalence. -/
theorem isEquivalence_unitJoinHom : Bicategory.IsEquivalence (unitJoinHom H χ) := by
  let I := MB.tensorUnit.unit
  let A := algModule MB μ η
  refine ModuleTwoFunctor.isEquivalence_of_app _ fun m => ?_
  rw [unitJoinHom_trans H χ hχ]
  refine IsEquivalence.comp ?_ ?_
  · exact ⟨A.assocApp I I m, ⟨(modAppIso A.assoc.counit ((I, I), m)).symm⟩,
      ⟨(A.assocUnit I I m).symm⟩⟩
  · exact SymBicatGeneral.isEquivalence_pseudofunctor_map (A.freePseudofunctor m)
      (Bicategory.isEquivalence_app MB.tensorUnit.rightUnitor I)

/-- An inverse of the join followed by the right unitor. -/
def unitJoinInv : algActFunctor (μ := μ) (η := η) H MB.tensorUnit.unit ⟶
    (algActFunctor (μ := μ) (η := η) H MB.tensorUnit.unit).comp
      (algActFunctor H MB.tensorUnit.unit) :=
  (isEquivalence_unitJoinHom H χ hχ).choose

/-- Its unit. -/
def unitJoinUnit : 𝟙 _ ≅ unitJoinHom H χ ≫ unitJoinInv H χ hχ :=
  (isEquivalence_unitJoinHom H χ hχ).choose_spec.1.some

/-- Its counit. -/
def unitJoinCounit : unitJoinInv H χ hχ ≫ unitJoinHom H χ ≅ 𝟙 _ :=
  (isEquivalence_unitJoinHom H χ hχ).choose_spec.2.some

/-- The unit constraint, on underlying transformations. -/
def unitJoinUnitTrans : 𝟙 _ ≅ (unitJoinHom H χ).trans ≫ (unitJoinInv H χ hχ).trans :=
  ⟨(unitJoinUnit H χ hχ).hom.1, (unitJoinUnit H χ hχ).inv.1,
    congrArg Subtype.val (unitJoinUnit H χ hχ).hom_inv_id,
    congrArg Subtype.val (unitJoinUnit H χ hχ).inv_hom_id⟩

/-- The counit constraint, on underlying transformations. -/
def unitJoinCounitTrans : (unitJoinInv H χ hχ).trans ≫ (unitJoinHom H χ).trans ≅ 𝟙 _ :=
  ⟨(unitJoinCounit H χ hχ).hom.1, (unitJoinCounit H χ hχ).inv.1,
    congrArg Subtype.val (unitJoinCounit H χ hχ).hom_inv_id,
    congrArg Subtype.val (unitJoinCounit H χ hχ).inv_hom_id⟩

/-- The inverse before the section, with the unitor. -/
abbrev unitSectionLift :
    (ModuleTwoFunctor.id (algModule MB μ η)).comp (algActFunctor H MB.tensorUnit.unit) ⟶
      (algActFunctor (μ := μ) (η := η) H MB.tensorUnit.unit).comp
        (algActFunctor H MB.tensorUnit.unit) :=
  (ModuleTwoFunctor.leftUnitTransformation _ :
    (ModuleTwoFunctor.id (algModule MB μ η)).comp (algActFunctor H MB.tensorUnit.unit) ⟶
      algActFunctor (μ := μ) (η := η) H MB.tensorUnit.unit) ≫ unitJoinInv H χ hχ

/-- The middle triangle, on the inverse followed by the join. -/
def unitLiftCancel :
    (unitSectionLift H χ hχ).trans ≫ (unitJoinHom H χ).trans ≅
      unitSectionImage (algModule MB μ η) ≫ (unitJoinHom H χ).trans :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ (unitJoinCounitTrans H χ hχ) ≪≫ ρ_ _ ≪≫
    (unitJoinIso (algModule MB μ η)).symm ≪≫
    whiskerLeftIso _ (eqToIso (unitJoinHom_trans H χ hχ).symm)

/-- The inverse before the section lies over the image of the section. -/
def unitLiftIso :
    (unitSectionLift H χ hχ).trans ≅ unitSectionImage (algModule MB μ η) :=
  (whiskerRightIsoEquiv (unitJoinUnitTrans H χ hχ) (unitJoinCounitTrans H χ hχ) _ _).symm
    (unitLiftCancel H χ hχ)

/-- **The unit comparison of alpha induction.** -/
def unitComparison :
    ModuleTwoFunctor.id (algModule MB μ η) ⟶
      algActFunctor (μ := μ) (η := η) H MB.tensorUnit.unit :=
  descend (algActFunctor H MB.tensorUnit.unit) (algModule MB μ η).unit.inv
    (unitSectionLift H χ hχ) (unitLiftIso H χ hχ)

/-- It is an equivalence. -/
theorem isEquivalence_unitComparison : Bicategory.IsEquivalence (unitComparison H χ hχ) :=
  ModuleTwoFunctor.isEquivalence_of_app _ fun m =>
    ⟨(algModule MB μ η).unitApp m, ⟨(modAppIso (algModule MB μ η).unit.counit m).symm⟩,
      ⟨(modAppIso (algModule MB μ η).unit.unit m).symm⟩⟩

/-- The unit comparison under alpha induction at the unit. -/
abbrev unitComparisonImage :
    (ModuleTwoFunctor.id (algModule MB μ η)).comp (algActFunctor H MB.tensorUnit.unit) ⟶
      (algActFunctor (μ := μ) (η := η) H MB.tensorUnit.unit).comp
        (algActFunctor H MB.tensorUnit.unit) :=
  ModuleTwoFunctor.Transformation.postWhisker (unitComparison H χ hχ)
    (algActFunctor H MB.tensorUnit.unit)

/-- **The middle triangle as a module modification.** -/
def unitComparisonCancel :
    unitComparisonImage H χ hχ ≫ unitJoinHom H χ ≅
      (ModuleTwoFunctor.leftUnitTransformation _ :
        (ModuleTwoFunctor.id (algModule MB μ η)).comp (algActFunctor H MB.tensorUnit.unit) ⟶
          algActFunctor (μ := μ) (η := η) H MB.tensorUnit.unit) :=
  cancelCounit (descendIso _ _ _ (unitLiftIso H χ hχ)) (unitJoinCounit H χ hχ)

/-- Its components are those of the middle triangle. -/
theorem unitComparisonCancel_val :
    (unitComparisonCancel H χ hχ).hom.1 =
      (whiskerLeftIso (unitSectionImage (algModule MB μ η))
          (eqToIso (unitJoinHom_trans H χ hχ)) ≪≫
        unitJoinIso (algModule MB μ η)).hom := by
  have h : (unitLiftIso H χ hχ).hom ▷ (unitJoinHom H χ).trans = (unitLiftCancel H χ hχ).hom :=
    congrArg Iso.hom ((whiskerRightIsoEquiv (unitJoinUnitTrans H χ hχ)
      (unitJoinCounitTrans H χ hχ) _ _).apply_symm_apply (unitLiftCancel H χ hχ))
  refine cancelCounit_val (descendIso _ _ _ (unitLiftIso H χ hχ)) (unitJoinCounit H χ hχ)
    (unitLiftIso H χ hχ) rfl (unitJoinCounitTrans H χ hχ) rfl
    (whiskerLeftIso _ (eqToIso (unitJoinHom_trans H χ hχ)) ≪≫
      unitJoinIso (algModule MB μ η)) ?_
  refine h.trans ?_
  simp [unitLiftCancel]
  rfl

end FarTopology.Fusion

end
