/-
The Drinfeld centre of a C*-fusion category is a unitary modular category.
-/
import Canon.Lemmas.DrinfeldCenter.Forget
import Canon.Lemmas.DrinfeldCenter.FusionPivotal
import Canon.Lemmas.DrinfeldCenter.Regular
import Canon.Lemmas.TensorCat.CentralizerFunctor
import Canon.Lemmas.TensorCat.Equivalence.Tensor
import Canon.Lemmas.TensorCat.ModuleCategoryInstances
import Canon.Lemmas.TensorCat.Unitarise.CStarOfPositive
import Canon.Lemmas.TensorCat.Unitarise.PositiveAverage

/-!
# The unitary Drinfeld centre of a C*-fusion category

Let `C` be a C*-fusion category.  The objects of the Drinfeld centre with unitary half-braidings
form a full braided subcategory with the dagger of `C`.

* `TensorCat.DrinfeldCenter.exists_unitary_halfBraiding_iso`: every object of the centre is
  isomorphic to one with unitary half-braidings.  The average `u` over positive averaging data of
  the endomorphisms `β⁻¹ ≫ β⁻¹†` of `U ⊗ X` satisfies `β⁻¹ ≫ u ▷ U ≫ β⁻¹† = U ◁ u`, and its square
  root conjugates the half-braiding to a unitary one.
* `TensorCat.DrinfeldCenter.exists_isUnitaryModular_unitaryHalfBraiding`: the full subcategory on
  unitary half-braidings is a unitary modular category with a C*-positive dagger, braided
  equivalent to the Drinfeld centre.
-/

universe v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction
open scoped ComplexOrder

namespace TensorCat

open DaggerCategory

section Average

attribute [local instance] Ocneanu.AveragingData.fintype Ocneanu.AveragingData.pairing
  Ocneanu.AveragingData.pairing'

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The weighted partial trace over the left factor commutes with tensoring on the right. -/
theorem Ocneanu.AveragingData.actionAvg_whiskerRight (d : Ocneanu.AveragingData k C) {m n : C}
    (t : ∀ U : C, U ⊗ m ⟶ U ⊗ n) (Z : C) :
    d.actionAvg (M := C)
        (fun U => (α_ U m Z).inv ≫ t U ▷ Z ≫ (α_ U n Z).hom : ∀ U : C, U ⊗ m ⊗ Z ⟶ U ⊗ n ⊗ Z) =
      d.actionAvg (M := C) t ▷ Z := by
  unfold Ocneanu.AveragingData.actionAvg
  rw [sum_whiskerRight]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MonoidalLinear.smul_whiskerRight]
  congr 1
  unfold ActionTrace.ptrace
  simp only [MonoidalLeftAction.actionHomLeft,
    MonoidalLeftAction.actionHomRight, MonoidalLeftAction.actionUnitIso,
    MonoidalLeftAction.actionAssocIso]
  monoidal

end Average

namespace DrinfeldCenter

variable (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]

/-- The objects of the Drinfeld centre all of whose half-braidings are unitary. -/
def unitaryHalfBraiding : ObjectProperty (DrinfeldCenter C) := fun X =>
  ∀ U : C, dagger (halfBraiding X U).hom = (halfBraiding X U).inv

variable {C}

/-- Every object of the Drinfeld centre of a C*-fusion category is isomorphic to one with unitary
half-braidings. -/
theorem exists_unitary_halfBraiding_iso (X : DrinfeldCenter C) :
    ∃ Y : DrinfeldCenter C, unitaryHalfBraiding C Y ∧ Nonempty (Y ≅ X) := by
  have : IsCStarModuleCategory C C :=
    { toIsModuleCategory := (isExactModuleCategory_self ℂ C).toIsModuleCategory
      finite_semisimple := ⟨inferInstance, inferInstance⟩
      eq_zero_of_dagger_comp_self := IsUnitaryFusion.eq_zero_of_dagger_comp_self
      dagger_actionHom := fun f g => IsUnitaryFusion.dagger_tensorHom f g
      dagger_actionAssocIso := fun X Y Z => IsUnitaryFusion.dagger_associator X Y Z
      dagger_actionUnitIso := fun X => IsUnitaryFusion.dagger_leftUnitor X
      cstarPositive := IsCStarFusion.cstarPositive }
  have : IsCStarCat C :=
    ⟨IsUnitaryFusion.eq_zero_of_dagger_comp_self, IsCStarFusion.cstarPositive⟩
  obtain ⟨d, hd⟩ := exists_positive_averagingData C
  let x : C := (forget C).obj X
  let β : ∀ U : C, x ⊗ U ≅ U ⊗ x := halfBraiding X
  let g : ∀ U : C, U ⊗ x ⟶ x ⊗ U := fun U => (β U).inv
  let u : x ⟶ x := d.actionAvg (M := C) fun U => g U ≫ dagger (g U)
  -- the family that is averaged is natural
  have hnat : ∀ {U U' : C} (f : U ⟶ U'),
      f ▷ x ≫ g U' ≫ dagger (g U') = (g U ≫ dagger (g U)) ≫ f ▷ x := by
    intro U U' f
    have h1 : ∀ {V V' : C} (e : V ⟶ V'), e ▷ x ≫ g V' = g V ≫ x ◁ e := by
      intro V V' e
      rw [← cancel_epi (β V).hom, ← cancel_mono (β V').hom]
      simp only [g, Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_assoc]
      exact (halfBraiding_naturality X e).symm
    have h2 := congrArg (fun e => dagger e) (h1 (dagger f))
    simp only [dagger_comp, IsUnitaryFusion.dagger_whiskerRight,
      IsUnitaryFusion.dagger_whiskerLeft, dagger_dagger] at h2
    rw [reassoc_of% (h1 f), ← h2, Category.assoc]
  -- `u` is carried to itself by the half-braidings
  have hfix : ∀ U : C, U ◁ u = g U ≫ u ▷ U ≫ dagger (g U) := by
    intro U
    calc U ◁ u = d.actionAvg (M := C)
          (fun V => (α_ V U x).inv ≫ (g (V ⊗ U) ≫ dagger (g (V ⊗ U))) ≫ (α_ V U x).hom) :=
        (d.actionAvg_slide (M := C) U (fun V => g V ≫ dagger (g V)) hnat).symm
      _ = d.actionAvg (M := C) (fun V => V ◁ g U ≫
            ((α_ V x U).inv ≫ (g V ≫ dagger (g V)) ▷ U ≫ (α_ V x U).hom) ≫ V ◁ dagger (g U)) := by
        congr 1
        funext V
        have hg : g (V ⊗ U) = (α_ V U x).hom ≫ V ◁ g U ≫ (α_ V x U).inv ≫ g V ▷ U ≫
            (α_ x V U).hom := by
          change (β (V ⊗ U)).inv = _
          apply Iso.inv_ext
          rw [halfBraiding_tensor]
          simp [g, β, x]
        rw [hg]
        simp only [dagger_comp, IsUnitaryFusion.dagger_whiskerLeft,
          IsUnitaryFusion.dagger_whiskerRight, IsUnitaryFusion.dagger_associator,
          IsUnitaryFusion.dagger_associator_inv, comp_whiskerRight, Category.assoc,
          Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]
      _ = g U ≫ d.actionAvg (M := C)
            (fun V => (α_ V x U).inv ≫ (g V ≫ dagger (g V)) ▷ U ≫ (α_ V x U).hom) ≫
              dagger (g U) := by
        rw [← d.actionAvg_comp_right, ← d.actionAvg_comp_left]
        rfl
      _ = _ := by rw [d.actionAvg_whiskerRight]
  -- a square root
  have hsa : dagger u = u := dagger_actionAvg_comp_dagger (N := C) hd g
  have hiso : IsIso u := isIso_of_forall_simple_pos u hsa fun S _ w hw =>
    actionAvg_comp_dagger_pos (N := C) hd g S w hw
  obtain ⟨s, hs₁, hs⟩ : ∃ s : x ⟶ x, IsIso s ∧ u = s ≫ dagger s := by
    refine exists_isIso_eq_comp_dagger_of_forall_simple u hsa fun S _ w => ?_
    rcases eq_or_ne w 0 with rfl | hw
    · exact ⟨0, le_rfl, by simp⟩
    · obtain ⟨r, hr, hr'⟩ := actionAvg_comp_dagger_pos (N := C) hd g S w hw
      exact ⟨r, hr.le, hr'⟩
  let w : x ≅ x := asIso s
  let Y : DrinfeldCenter C := mk x
    { β := fun U => (whiskerRightIso w.symm U) ≪≫ β U ≪≫ whiskerLeftIso U w
      monoidal := fun U U' => by
        have h := halfBraiding_tensor X U U'
        change (β (U ⊗ U')).hom = (α_ x U U').inv ≫ (β U).hom ▷ U' ≫ (α_ U x U').hom ≫
          U ◁ (β U').hom ≫ (α_ U U' x).inv at h
        simp [h]
      naturality := fun {U U'} f => by
        have h : x ◁ f ≫ (β U').hom = (β U).hom ≫ f ▷ x := halfBraiding_naturality X f
        simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
        rw [whisker_exchange_assoc, reassoc_of% h, ← whisker_exchange] }
  refine ⟨Y, fun U => ?_, ⟨(
    { hom := homMk (X := Y) (Y := X) w.inv fun U => ?_
      inv := homMk (X := X) (Y := Y) w.hom fun U => ?_
      hom_inv_id := hom_ext w.inv_hom_id
      inv_hom_id := hom_ext w.hom_inv_id } : Y ≅ X)⟩⟩
  · have key : (halfBraiding Y U).inv ≫ dagger (halfBraiding Y U).inv = 𝟙 _ := by
      change ((U ◁ w.inv ≫ (β U).inv) ≫ w.hom ▷ U) ≫
        dagger ((U ◁ w.inv ≫ (β U).inv) ≫ w.hom ▷ U) = 𝟙 (U ⊗ x)
      simp only [dagger_comp, IsUnitaryFusion.dagger_whiskerLeft,
        IsUnitaryFusion.dagger_whiskerRight, Category.assoc]
      rw [← comp_whiskerRight_assoc, show w.hom ≫ dagger w.hom = u from hs.symm,
        ← reassoc_of% (hfix U), ← MonoidalCategory.whiskerLeft_comp,
        ← MonoidalCategory.whiskerLeft_comp, hs, Category.assoc,
        show dagger s = dagger w.hom from rfl, dagger_hom_comp_dagger_inv, Category.comp_id,
        show w.inv ≫ s = 𝟙 x from w.inv_hom_id, MonoidalCategory.whiskerLeft_id]
    have h : dagger (halfBraiding Y U).inv = (halfBraiding Y U).hom := by
      rw [← cancel_epi (halfBraiding Y U).inv, key, Iso.inv_hom_id]
    rw [← h, dagger_dagger]
  · change w.inv ▷ U ≫ (β U).hom = (w.inv ▷ U ≫ (β U).hom ≫ U ◁ w.hom) ≫ U ◁ w.inv
    simp
  · change w.hom ▷ U ≫ w.inv ▷ U ≫ (β U).hom ≫ U ◁ w.hom = (β U).hom ≫ U ◁ w.hom
    simp

variable (C)

/-- Unitary half-braidings are closed under tensor products and contain the unit. -/
instance isMonoidal_unitaryHalfBraiding : (unitaryHalfBraiding C).IsMonoidal where
  prop_unit U := by
    change dagger ((λ_ U).hom ≫ (ρ_ U).inv) = (ρ_ U).hom ≫ (λ_ U).inv
    rw [dagger_comp, IsUnitaryFusion.dagger_rightUnitor_inv, IsUnitaryFusion.dagger_leftUnitor]
  prop_tensor {X Y} hX hY U := by
    let x := (forget C).obj X
    let y := (forget C).obj Y
    let e : (x ⊗ y) ⊗ U ≅ U ⊗ x ⊗ y := α_ x y U ≪≫ whiskerLeftIso x (halfBraiding Y U) ≪≫
      (α_ x U y).symm ≪≫ whiskerRightIso (halfBraiding X U) y ≪≫ α_ U x y
    change dagger e.hom = e.inv
    simp [e, x, y, dagger_comp, IsUnitaryFusion.dagger_whiskerLeft,
      IsUnitaryFusion.dagger_whiskerRight, IsUnitaryFusion.dagger_associator,
      IsUnitaryFusion.dagger_associator_inv, hX U, hY U]

variable {C}

/-- The dagger of a morphism of the centre between objects with unitary half-braidings. -/
noncomputable def unitaryDaggerHom {X Y : DrinfeldCenter C} (hX : unitaryHalfBraiding C X)
    (hY : unitaryHalfBraiding C Y) (f : X ⟶ Y) : Y ⟶ X :=
  homMk (dagger ((forget C).map f)) fun U => by
    have h := congrArg (fun e => dagger e) (halfBraiding_comm f U)
    simp only [dagger_comp, IsUnitaryFusion.dagger_whiskerLeft,
      IsUnitaryFusion.dagger_whiskerRight, hX U, hY U] at h
    rw [← cancel_epi (halfBraiding Y U).inv, reassoc_of% h, Iso.inv_hom_id, Category.comp_id,
      Iso.inv_hom_id_assoc]

variable (C)

/-- The dagger of the full subcategory of the centre on unitary half-braidings. -/
@[reducible]
noncomputable def unitaryHalfBraidingDagger :
    DaggerCategory (unitaryHalfBraiding C).FullSubcategory where
  dagger {X Y} :=
    { toFun := fun f => ObjectProperty.homMk (unitaryDaggerHom X.property Y.property f.hom)
      map_add' := fun f g => ObjectProperty.hom_ext _ <| hom_ext <|
        map_add (dagger (C := C)) ((forget C).map f.hom) ((forget C).map g.hom)
      map_smul' := fun a f => ObjectProperty.hom_ext _ <| hom_ext <|
        map_smulₛₗ (dagger (C := C)) a ((forget C).map f.hom) }
  dagger_comp f g := ObjectProperty.hom_ext _ <| hom_ext <|
    dagger_comp ((forget C).map f.hom) ((forget C).map g.hom)
  dagger_dagger f := ObjectProperty.hom_ext _ <| hom_ext <|
    dagger_dagger ((forget C).map f.hom)

attribute [local instance] unitaryHalfBraidingDagger

/-- The inclusion of the unitary half-braidings in the Drinfeld centre is an equivalence. -/
theorem isBraidedEquivalent_unitaryHalfBraiding :
    IsBraidedEquivalent ℂ (unitaryHalfBraiding C).FullSubcategory (DrinfeldCenter C) := by
  have : (unitaryHalfBraiding C).ι.EssSurj := ⟨fun X => by
    obtain ⟨Y, hY, ⟨e⟩⟩ := exists_unitary_halfBraiding_iso X
    exact ⟨⟨Y, hY⟩, ⟨e⟩⟩⟩
  have : (unitaryHalfBraiding C).ι.IsEquivalence := { }
  exact ⟨_, inferInstance, IsTensorFunctor.of_instances (unitaryHalfBraiding C).ι, inferInstance⟩

/-- **The Drinfeld centre of a C*-fusion category is a unitary modular category**: its full
subcategory on unitary half-braidings is one for the dagger of `C`, with a C*-positive dagger, and
the inclusion is a braided equivalence. -/
theorem exists_isUnitaryModular_unitaryHalfBraiding :
    ∃ _ : IsFusion ℂ (unitaryHalfBraiding C).FullSubcategory,
      IsUnitaryModular (unitaryHalfBraiding C).FullSubcategory ∧
        IsCStarFusion (unitaryHalfBraiding C).FullSubcategory ∧
        IsBraidedEquivalent ℂ (unitaryHalfBraiding C).FullSubcategory (DrinfeldCenter C) := by
  have hCf : IsFusion ℂ C := inferInstance
  have : IsLocallyFinite ℂ C := hCf.toIsLocallyFinite
  have : IsSemisimple C := hCf.toIsSemisimple
  have hZ : IsFusion ℂ (DrinfeldCenter C) := isFusion_of_isFusion_of_charZero ℂ
  obtain ⟨F, _, hF, hFe⟩ := isBraidedEquivalent_unitaryHalfBraiding C
  have ht : IsTensorEquivalent ℂ (unitaryHalfBraiding C).FullSubcategory (DrinfeldCenter C) :=
    ⟨F, inferInstance, hF, hFe⟩
  have hD : IsFusion ℂ (unitaryHalfBraiding C).FullSubcategory := ht.symm.isFusion
  have he := isBraidedEquivalent_unitaryHalfBraiding C
  have hU : FurtherNotions.IsProperMonoidalDagger (unitaryHalfBraiding C).FullSubcategory :=
    { eq_zero_of_dagger_comp_self := fun {X Y} f h => ObjectProperty.hom_ext _ <| hom_ext <|
        IsUnitaryFusion.eq_zero_of_dagger_comp_self ((forget C).map f.hom)
          (congrArg (fun e : Y ⟶ Y => (forget C).map e.hom) h)
      dagger_tensorHom := fun f g => ObjectProperty.hom_ext _ <| hom_ext <|
        IsUnitaryFusion.dagger_tensorHom ((forget C).map f.hom) ((forget C).map g.hom)
      dagger_associator := fun X Y Z => by
        refine ObjectProperty.hom_ext _ (hom_ext ?_)
        change dagger ((forget C).map (α_ X.obj Y.obj Z.obj).hom) =
          (forget C).map (α_ X.obj Y.obj Z.obj).inv
        rw [forget_map_associator_hom, forget_map_associator_inv]
        exact IsUnitaryFusion.dagger_associator _ _ _
      dagger_leftUnitor := fun X => by
        refine ObjectProperty.hom_ext _ (hom_ext ?_)
        change dagger ((forget C).map (λ_ X.obj).hom) = (forget C).map (λ_ X.obj).inv
        rw [forget_map_leftUnitor_hom, forget_map_leftUnitor_inv]
        exact IsUnitaryFusion.dagger_leftUnitor _
      dagger_rightUnitor := fun X => by
        refine ObjectProperty.hom_ext _ (hom_ext ?_)
        change dagger ((forget C).map (ρ_ X.obj).hom) = (forget C).map (ρ_ X.obj).inv
        rw [forget_map_rightUnitor_hom, forget_map_rightUnitor_inv]
        exact IsUnitaryFusion.dagger_rightUnitor _ }
  have hP : IsCStarFusion (unitaryHalfBraiding C).FullSubcategory :=
    isCStarFusion_of_isPositiveDagger fun X Y f c hf hc =>
      isPositiveDagger_of_isCStarCat C ((forget C).map f.hom) c
        (fun h => hf (ObjectProperty.hom_ext _ (hom_ext h)))
        (congrArg (fun e : X ⟶ X => (forget C).map e.hom) hc)
  have hM : HasTrivialMugerCenter (unitaryHalfBraiding C).FullSubcategory :=
    let _ := IsMultitensor.rigidCategory ℂ C
    he.hasTrivialMugerCenter_iff.2 (hasTrivialMugerCenter_of_isFusion (k := ℂ) inferInstance)
  refine ⟨hD, { hP with dagger_braiding := fun X Y => ?_, hasTrivialMugerCenter := hM }, hP, he⟩
  refine ObjectProperty.hom_ext _ (hom_ext ?_)
  change dagger ((forget C).map (β_ X.obj Y.obj).hom) = (forget C).map (β_ X.obj Y.obj).inv
  rw [forget_map_braiding_inv]
  exact X.property ((forget C).obj Y.obj)

end DrinfeldCenter

end TensorCat
