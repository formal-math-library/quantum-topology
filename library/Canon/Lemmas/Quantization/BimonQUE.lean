/-
Bimonoids of series on `U(g)` and quantized universal enveloping algebras.
-/
import Canon.Algebra.Lie.Bialgebra.Quantization.Hom
import Canon.Algebra.Lie.UniversalEnveloping.HopfAlgebra
import Canon.Lemmas.Quantization.SeriesAntipode
import Canon.Lemmas.Quantization.SeriesModule
import Mathlib.CategoryTheory.Monoidal.Bimon_

/-!
# From bimonoids of series to QUE algebras

A bimonoid in the symmetric monoidal category of modules and series, on the module `U(g)`, whose
structure maps reduce to those of `U(g)` modulo `ħ`, is a quantized universal enveloping algebra:
the laws are read off the coefficients, and the antipode exists since it does modulo `ħ`.  A
morphism of monoids and comonoids between two of them is a morphism of QUE algebras.

## Main definitions

* `FormalHom.SeriesModule.envObj k g`: the object `U(g)`.
* `FormalHom.SeriesModule.scalarUnit`, `FormalHom.SeriesModule.scalarCounit`: series out of and
  into the unit object, read over `k`.

## Main statements

* `FormalHom.SeriesModule.exists_queAlgebra_of_bimonObj`: the QUE algebra of a bimonoid.
* `FormalHom.SeriesModule.isHom_of_isMonHom_of_isComonHom`: morphisms.
-/

open CategoryTheory MonoidalCategory
open scoped TensorProduct MonObj ComonObj
open FormalLinearMap (seriesComp seriesTensor seriesConst)

universe u v w

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace CategoryTheory.BimonObj

variable {D : Type*} [Category D] [MonoidalCategory D] [BraidedCategory D] {Y X : D}

/-- The structure of bimonoid carried along an isomorphism. -/
@[instance_reducible]
def ofIso [BimonObj Y] (e : Y ≅ X) : BimonObj X where
  toMonObj := MonObj.ofIso e
  counit := e.inv ≫ ε[Y]
  comul := e.inv ≫ Δ[Y] ≫ (e.hom ⊗ₘ e.hom)
  counit_comul := by
    have h : (e.hom ⊗ₘ e.hom) ≫ (e.inv ≫ ε[Y]) ▷ X = ε[Y] ▷ Y ≫ 𝟙_ D ◁ e.hom := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Iso.hom_inv_id_assoc, Category.comp_id,
        tensorHom_def]
    rw [Category.assoc, Category.assoc, h, ComonObj.counit_comul_assoc,
      ← leftUnitor_inv_naturality, Iso.inv_hom_id_assoc]
  comul_counit := by
    have h : (e.hom ⊗ₘ e.hom) ≫ X ◁ (e.inv ≫ ε[Y]) = Y ◁ ε[Y] ≫ e.hom ▷ 𝟙_ D := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Iso.hom_inv_id_assoc, Category.comp_id,
        tensorHom_def']
    rw [Category.assoc, Category.assoc, h, ComonObj.comul_counit_assoc,
      ← rightUnitor_inv_naturality, Iso.inv_hom_id_assoc]
  comul_assoc := by
    have h₁ : (e.hom ⊗ₘ e.hom) ≫ X ◁ (e.inv ≫ Δ[Y] ≫ (e.hom ⊗ₘ e.hom)) =
        Y ◁ Δ[Y] ≫ (e.hom ⊗ₘ e.hom ⊗ₘ e.hom) := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Iso.hom_inv_id_assoc, Category.comp_id,
        ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
    have h₂ : (e.hom ⊗ₘ e.hom) ≫ (e.inv ≫ Δ[Y] ≫ (e.hom ⊗ₘ e.hom)) ▷ X =
        Δ[Y] ▷ Y ≫ ((e.hom ⊗ₘ e.hom) ⊗ₘ e.hom) := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Iso.hom_inv_id_assoc, Category.comp_id,
        ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
    simp only [Category.assoc]
    rw [h₁, reassoc_of% h₂, associator_naturality, ← ComonObj.comul_assoc_assoc]
  mul_comul := by
    change ((e.inv ⊗ₘ e.inv) ≫ μ[Y] ≫ e.hom) ≫ e.inv ≫ Δ[Y] ≫ (e.hom ⊗ₘ e.hom) =
      ((e.inv ≫ Δ[Y] ≫ (e.hom ⊗ₘ e.hom)) ⊗ₘ (e.inv ≫ Δ[Y] ≫ (e.hom ⊗ₘ e.hom))) ≫
        tensorμ X X X X ≫ (((e.inv ⊗ₘ e.inv) ≫ μ[Y] ≫ e.hom) ⊗ₘ
          ((e.inv ⊗ₘ e.inv) ≫ μ[Y] ≫ e.hom))
    have h : ((e.hom ⊗ₘ e.hom) ⊗ₘ (e.hom ⊗ₘ e.hom)) ≫ tensorμ X X X X ≫
        (((e.inv ⊗ₘ e.inv) ≫ μ[Y] ≫ e.hom) ⊗ₘ ((e.inv ⊗ₘ e.inv) ≫ μ[Y] ≫ e.hom)) =
          tensorμ Y Y Y Y ≫ (μ[Y] ⊗ₘ μ[Y]) ≫ (e.hom ⊗ₘ e.hom) := by
      rw [tensorμ_natural_assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
      simp
    simp only [← tensorHom_comp_tensorHom, Category.assoc] at h ⊢
    rw [h, Iso.hom_inv_id_assoc, BimonObj.mul_comul_assoc]
  one_comul := by
    change (η[Y] ≫ e.hom) ≫ e.inv ≫ Δ[Y] ≫ (e.hom ⊗ₘ e.hom) =
      (λ_ (𝟙_ D)).inv ≫ ((η[Y] ≫ e.hom) ⊗ₘ (η[Y] ≫ e.hom))
    rw [Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc, Bimon.one_comul,
      Category.assoc, tensorHom_comp_tensorHom]
  mul_counit := by
    simp [tensorHom_comp_tensorHom_assoc]
  one_counit := by
    simp

end CategoryTheory.BimonObj

namespace FormalHom.SeriesModule

variable {k : Type u} [CommRing k]

/-- A series out of the unit object, as a series out of `k`. -/
def scalarUnit {X : SeriesModule.{u, w} k} (f : 𝟙_ (SeriesModule.{u, w} k) ⟶ X) :
    ℕ → k →ₗ[k] X.carrier :=
  comp f.series (const (ULift.moduleEquiv.symm : k ≃ₗ[k] ULift.{w} k).toLinearMap)

/-- A series into the unit object, as a series into `k`. -/
def scalarCounit {X : SeriesModule.{u, w} k} (f : X ⟶ 𝟙_ (SeriesModule.{u, w} k)) :
    ℕ → X.carrier →ₗ[k] k :=
  comp (const (ULift.moduleEquiv : ULift.{w} k ≃ₗ[k] k).toLinearMap) f.series

/-- The tensor product of morphisms is the tensor product of sequences. -/
theorem series_tensorHom {X X' Y Y' : SeriesModule.{u, w} k} (f : X ⟶ Y) (g : X' ⟶ Y') :
    (f ⊗ₘ g).series = seriesTensor f.series g.series := by
  rw [MonoidalCategory.tensorHom_def, FormalLinearMap.seriesTensor_eq_comp, series_comp,
    series_whiskerLeft, series_whiskerRight, rTensor_comp_lTensor]

/-- The exchange of the middle factors is constant. -/
theorem series_tensorμ (W X Y Z : SeriesModule.{u, w} k) :
    Hom.series (tensorμ W X Y Z) =
      const (TensorProduct.tensorTensorTensorComm k W.carrier X.carrier Y.carrier
        Z.carrier).toLinearMap := by
  change comp (comp (comp (comp
      (const (TensorProduct.assoc k W.carrier Y.carrier (X.carrier ⊗[k] Z.carrier)).symm.toLinearMap)
      (lTensor W.carrier (const (TensorProduct.assoc k Y.carrier X.carrier Z.carrier).toLinearMap)))
      (lTensor W.carrier (rTensor Z.carrier
        (const (TensorProduct.comm k X.carrier Y.carrier).toLinearMap))))
      (lTensor W.carrier
        (const (TensorProduct.assoc k X.carrier Y.carrier Z.carrier).symm.toLinearMap)))
      (const (TensorProduct.assoc k W.carrier X.carrier (Y.carrier ⊗[k] Z.carrier)).toLinearMap) = _
  simp only [rTensor_const, lTensor_const, const_comp_const]
  refine congrArg const (TensorProduct.ext ?_)
  ext a b c d
  simp

section Laws

variable (X : SeriesModule.{u, w} k) [BimonObj X]

/-- The product as a series. -/
theorem series_mul_assoc :
    seriesComp (MonObj.mul (X := X)).series
        (seriesTensor (MonObj.mul (X := X)).series (seriesConst LinearMap.id)) =
      seriesComp (MonObj.mul (X := X)).series
        (seriesComp (seriesTensor (seriesConst LinearMap.id) (MonObj.mul (X := X)).series)
          (seriesConst (TensorProduct.assoc k X.carrier X.carrier X.carrier).toLinearMap)) := by
  have h := congrArg Hom.series (MonObj.mul_assoc (X := X))
  rw [FormalLinearMap.seriesTensor_id, FormalLinearMap.id_seriesTensor]
  simp only [FormalLinearMap.seriesComp_eq_comp, FormalLinearMap.seriesConst_eq_const]
  rw [← FormalHom.comp_assoc]
  exact h

/-- The unit is a left unit. -/
theorem series_unit_mul :
    seriesComp (MonObj.mul (X := X)).series
        (seriesTensor (scalarUnit (MonObj.one (X := X))) (seriesConst LinearMap.id)) =
      seriesConst (TensorProduct.lid k X.carrier).toLinearMap := by
  have h : comp (MonObj.mul (X := X)).series (rTensor X.carrier (MonObj.one (X := X)).series) =
      const (lidEquiv X.carrier).toLinearMap := congrArg Hom.series (MonObj.one_mul X)
  rw [FormalLinearMap.seriesTensor_id]
  simp only [FormalLinearMap.seriesComp_eq_comp, FormalLinearMap.seriesConst_eq_const, scalarUnit,
    FormalHom.rTensor_comp]
  rw [← FormalHom.comp_assoc, h, rTensor_const, const_comp_const]
  exact congrArg const (TensorProduct.ext' fun c x => by simp [lidEquiv])

/-- The unit is a right unit. -/
theorem series_mul_unit :
    seriesComp (MonObj.mul (X := X)).series
        (seriesTensor (seriesConst LinearMap.id) (scalarUnit (MonObj.one (X := X)))) =
      seriesConst (TensorProduct.rid k X.carrier).toLinearMap := by
  have h : comp (MonObj.mul (X := X)).series (lTensor X.carrier (MonObj.one (X := X)).series) =
      const (ridEquiv X.carrier).toLinearMap := congrArg Hom.series (MonObj.mul_one X)
  rw [FormalLinearMap.id_seriesTensor]
  simp only [FormalLinearMap.seriesComp_eq_comp, FormalLinearMap.seriesConst_eq_const, scalarUnit,
    FormalHom.lTensor_comp]
  rw [← FormalHom.comp_assoc, h, lTensor_const, const_comp_const]
  exact congrArg const (TensorProduct.ext' fun x c => by simp [ridEquiv])

/-- The comultiplication is multiplicative. -/
theorem series_comul_mul :
    seriesComp (ComonObj.comul (X := X)).series (MonObj.mul (X := X)).series =
      seriesComp (seriesTensor (MonObj.mul (X := X)).series (MonObj.mul (X := X)).series)
        (seriesComp (seriesConst (TensorProduct.tensorTensorTensorComm k X.carrier X.carrier
            X.carrier X.carrier).toLinearMap)
          (seriesTensor (ComonObj.comul (X := X)).series (ComonObj.comul (X := X)).series)) := by
  have h := congrArg Hom.series (BimonObj.mul_comul X)
  rw [series_comp, series_comp, series_comp, series_tensorHom, series_tensorHom,
    series_tensorμ] at h
  simp only [FormalLinearMap.seriesComp_eq_comp, FormalLinearMap.seriesConst_eq_const]
  rw [← FormalHom.comp_assoc]
  exact h

/-- The comultiplication is unital. -/
theorem series_comul_unit :
    seriesComp (ComonObj.comul (X := X)).series (scalarUnit (MonObj.one (X := X))) =
      seriesComp (seriesTensor (scalarUnit (MonObj.one (X := X)))
        (scalarUnit (MonObj.one (X := X))))
        (seriesConst (TensorProduct.lid k k).symm.toLinearMap) := by
  have h : comp (ComonObj.comul (X := X)).series (MonObj.one (X := X)).series =
      comp (seriesTensor (MonObj.one (X := X)).series (MonObj.one (X := X)).series)
        (const (lidEquiv.{u, w} (k := k) (ULift.{w} k)).symm.toLinearMap) := by
    have e := congrArg Hom.series (Bimon.one_comul X)
    rw [series_comp, series_comp, series_tensorHom] at e
    exact e
  rw [scalarUnit, FormalLinearMap.seriesComp_eq_comp, ← FormalHom.comp_assoc, h]
  simp only [← FormalLinearMap.seriesConst_eq_const, ← FormalLinearMap.seriesComp_eq_comp]
  rw [← FormalLinearMap.seriesTensor_comp_seriesTensor,
    FormalLinearMap.seriesTensor_seriesConst, FormalLinearMap.seriesComp_assoc,
    FormalLinearMap.seriesComp_assoc, FormalLinearMap.seriesConst_seriesComp_seriesConst,
    FormalLinearMap.seriesConst_seriesComp_seriesConst]
  refine congrArg (seriesComp _) (congrArg seriesConst (LinearMap.ext_ring ?_))
  simp [LinearEquiv.symm_apply_eq, lidEquiv, ULift.moduleEquiv]

/-- The counit is multiplicative. -/
theorem series_counit_mul :
    seriesComp (scalarCounit (ComonObj.counit (X := X))) (MonObj.mul (X := X)).series =
      seriesComp (seriesConst (TensorProduct.lid k k).toLinearMap)
        (seriesTensor (scalarCounit (ComonObj.counit (X := X)))
          (scalarCounit (ComonObj.counit (X := X)))) := by
  have h : comp (ComonObj.counit (X := X)).series (MonObj.mul (X := X)).series =
      comp (const (lidEquiv.{u, w} (k := k) (ULift.{w} k)).toLinearMap)
        (seriesTensor (ComonObj.counit (X := X)).series (ComonObj.counit (X := X)).series) := by
    have e := congrArg Hom.series (Bimon.mul_counit X)
    rw [series_comp, series_comp, series_tensorHom] at e
    exact e
  rw [scalarCounit, FormalLinearMap.seriesComp_eq_comp, FormalHom.comp_assoc, h]
  simp only [← FormalLinearMap.seriesConst_eq_const, ← FormalLinearMap.seriesComp_eq_comp]
  rw [← FormalLinearMap.seriesTensor_comp_seriesTensor,
    FormalLinearMap.seriesTensor_seriesConst, ← FormalLinearMap.seriesComp_assoc,
    ← FormalLinearMap.seriesComp_assoc, FormalLinearMap.seriesConst_seriesComp_seriesConst,
    FormalLinearMap.seriesConst_seriesComp_seriesConst]
  refine congrArg (seriesComp · _) (congrArg seriesConst (TensorProduct.ext' fun a b => ?_))
  simp

/-- The counit is unital. -/
theorem series_counit_unit :
    seriesComp (scalarCounit (ComonObj.counit (X := X))) (scalarUnit (MonObj.one (X := X))) =
      seriesConst LinearMap.id := by
  have h : comp (ComonObj.counit (X := X)).series (MonObj.one (X := X)).series =
      const LinearMap.id := congrArg Hom.series (BimonObj.one_counit X)
  simp only [scalarUnit, scalarCounit, FormalLinearMap.seriesComp_eq_comp,
    FormalLinearMap.seriesConst_eq_const]
  rw [FormalHom.comp_assoc, ← FormalHom.comp_assoc (ComonObj.counit (X := X)).series, h,
    const_id_comp, const_comp_const]
  exact congrArg const (LinearMap.ext_ring (by simp))

/-- The counit is a left counit. -/
theorem series_counit_comul :
    seriesComp (seriesTensor (scalarCounit (ComonObj.counit (X := X))) (seriesConst LinearMap.id))
        (ComonObj.comul (X := X)).series =
      seriesConst (TensorProduct.lid k X.carrier).symm.toLinearMap := by
  have h : comp (rTensor X.carrier (ComonObj.counit (X := X)).series)
      (ComonObj.comul (X := X)).series = const (lidEquiv X.carrier).symm.toLinearMap :=
    congrArg Hom.series (ComonObj.counit_comul X)
  rw [FormalLinearMap.seriesTensor_id]
  simp only [FormalLinearMap.seriesComp_eq_comp, FormalLinearMap.seriesConst_eq_const, scalarCounit,
    FormalHom.rTensor_comp]
  rw [FormalHom.comp_assoc, h, rTensor_const, const_comp_const]
  refine congrArg const (LinearMap.ext fun x => ?_)
  have e : (lidEquiv X.carrier).symm x = (ULift.up 1 : ULift.{w} k) ⊗ₜ[k] x := by
    rw [LinearEquiv.symm_apply_eq, lidEquiv_tmul, one_smul]
  simp [e]

/-- The counit is a right counit. -/
theorem series_comul_counit :
    seriesComp (seriesTensor (seriesConst LinearMap.id) (scalarCounit (ComonObj.counit (X := X))))
        (ComonObj.comul (X := X)).series =
      seriesConst (TensorProduct.rid k X.carrier).symm.toLinearMap := by
  have h : comp (lTensor X.carrier (ComonObj.counit (X := X)).series)
      (ComonObj.comul (X := X)).series = const (ridEquiv X.carrier).symm.toLinearMap :=
    congrArg Hom.series (ComonObj.comul_counit X)
  rw [FormalLinearMap.id_seriesTensor]
  simp only [FormalLinearMap.seriesComp_eq_comp, FormalLinearMap.seriesConst_eq_const, scalarCounit,
    FormalHom.lTensor_comp]
  rw [FormalHom.comp_assoc, h, lTensor_const, const_comp_const]
  refine congrArg const (LinearMap.ext fun x => ?_)
  have e : (ridEquiv X.carrier).symm x = x ⊗ₜ[k] (ULift.up 1 : ULift.{w} k) := by
    rw [LinearEquiv.symm_apply_eq, ridEquiv_tmul, one_smul]
  simp [e]

/-- The comultiplication is coassociative. -/
theorem series_coassoc :
    seriesComp (seriesConst (TensorProduct.assoc k X.carrier X.carrier X.carrier).toLinearMap)
        (seriesComp (seriesTensor (ComonObj.comul (X := X)).series (seriesConst LinearMap.id))
          (ComonObj.comul (X := X)).series) =
      seriesComp (seriesTensor (seriesConst LinearMap.id) (ComonObj.comul (X := X)).series)
        (ComonObj.comul (X := X)).series := by
  have h := congrArg Hom.series (ComonObj.comul_assoc X)
  rw [FormalLinearMap.id_seriesTensor, FormalLinearMap.seriesTensor_id]
  simp only [FormalLinearMap.seriesComp_eq_comp, FormalLinearMap.seriesConst_eq_const]
  exact ((FormalHom.comp_assoc _ _ _).symm.trans h.symm)

end Laws

variable (k) (g : Type v) [LieRing g] [LieAlgebra k g]

/-- The module `U(g)`, as an object of the category of modules and series. -/
abbrev envObj : SeriesModule.{u, v} k :=
  ⟨UniversalEnvelopingAlgebra k g⟩

open UniversalEnvelopingAlgebra in
/-- A bimonoid of series on `U(g)` with the structure maps of `U(g)` modulo `ħ` is a QUE
algebra. -/
theorem exists_queAlgebra_of_bimonObj [BimonObj (envObj k g)]
    (hmul : (MonObj.mul (X := envObj k g)).series 0 =
      LinearMap.mul' k (UniversalEnvelopingAlgebra k g))
    (hone : (MonObj.one (X := envObj k g)).series 0 (ULift.up 1) =
      (1 : UniversalEnvelopingAlgebra k g))
    (hcomul : (ComonObj.comul (X := envObj k g)).series 0 =
      (hopfAlgebra.comul k g).toLinearMap)
    (hcounit : ∀ a, ((ComonObj.counit (X := envObj k g)).series 0 a).down =
      hopfAlgebra.counit k g a) :
    ∃ A : QUEAlgebra k g, A.mul = (MonObj.mul (X := envObj k g)).series ∧
      A.unit = scalarUnit (MonObj.one (X := envObj k g)) ∧
      A.comul = (ComonObj.comul (X := envObj k g)).series ∧
      A.counit = scalarCounit (ComonObj.counit (X := envObj k g)) := by
  have hu : scalarUnit (MonObj.one (X := envObj k g)) 0 =
      Algebra.linearMap k (UniversalEnvelopingAlgebra k g) := by
    rw [scalarUnit, comp_const]
    refine LinearMap.ext_ring ?_
    rw [LinearMap.comp_apply]
    exact hone.trans (map_one (algebraMap k (UniversalEnvelopingAlgebra k g))).symm
  have hd : (ComonObj.comul (X := envObj k g)).series 0 =
      (UniversalEnvelopingAlgebra.lift k (primitiveLieHom k g)).toLinearMap := by
    rw [hcomul]
    refine congrArg AlgHom.toLinearMap (hopfAlgebra.algHom_ext k g fun x => ?_)
    rw [hopfAlgebra.comul_ι, lift_ι_apply]
    rfl
  have he : scalarCounit (ComonObj.counit (X := envObj k g)) 0 =
      (UniversalEnvelopingAlgebra.lift k (0 : g →ₗ⁅k⁆ k)).toLinearMap := by
    rw [scalarCounit, const_comp]
    exact LinearMap.ext fun a => hcounit a
  obtain ⟨S, hS₁, hS₂⟩ := FormalLinearMap.exists_seriesAntipode (series_mul_assoc (envObj k g))
    (series_coassoc (envObj k g)) (series_unit_mul (envObj k g)) (series_mul_unit (envObj k g))
    (series_counit_comul (envObj k g)) (series_comul_counit (envObj k g))
    (hopfAlgebra.antipode k g)
    (by
      rw [hmul, hcomul, hu, he]
      exact hopfAlgebra.mul_antipode_rTensor_comul k g)
    (by
      rw [hmul, hcomul, hu, he]
      exact hopfAlgebra.mul_antipode_lTensor_comul k g)
  exact ⟨{ mul := (MonObj.mul (X := envObj k g)).series
           unit := scalarUnit (MonObj.one (X := envObj k g))
           comul := (ComonObj.comul (X := envObj k g)).series
           counit := scalarCounit (ComonObj.counit (X := envObj k g))
           mul_zero := hmul
           unit_zero := hu
           comul_zero := hd
           counit_zero := he
           mul_assoc := series_mul_assoc (envObj k g)
           unit_mul := series_unit_mul (envObj k g)
           mul_unit := series_mul_unit (envObj k g)
           comul_mul := series_comul_mul (envObj k g)
           comul_unit := series_comul_unit (envObj k g)
           counit_mul := series_counit_mul (envObj k g)
           counit_unit := series_counit_unit (envObj k g)
           counit_comul := series_counit_comul (envObj k g)
           comul_counit := series_comul_counit (envObj k g)
           antipode := S
           coassoc := series_coassoc (envObj k g)
           antipode_left := hS₁
           antipode_right := hS₂ }, rfl, rfl, rfl, rfl⟩

variable {k g}

/-- A morphism of monoids and comonoids between bimonoids of series gives a morphism of the QUE
algebras with these series. -/
theorem isHom_of_isMonHom_of_isComonHom {g' : Type v} [LieRing g'] [LieAlgebra k g']
    [BimonObj (envObj k g)] [BimonObj (envObj k g')] {A : QUEAlgebra k g} {A' : QUEAlgebra k g'}
    (hA : A.mul = (MonObj.mul (X := envObj k g)).series ∧
      A.unit = scalarUnit (MonObj.one (X := envObj k g)) ∧
      A.comul = (ComonObj.comul (X := envObj k g)).series ∧
      A.counit = scalarCounit (ComonObj.counit (X := envObj k g)))
    (hA' : A'.mul = (MonObj.mul (X := envObj k g')).series ∧
      A'.unit = scalarUnit (MonObj.one (X := envObj k g')) ∧
      A'.comul = (ComonObj.comul (X := envObj k g')).series ∧
      A'.counit = scalarCounit (ComonObj.counit (X := envObj k g')))
    (f : envObj k g ⟶ envObj k g') [IsMonHom f] [IsComonHom f] : A.IsHom A' f.series where
  map_mul := by
    have h := congrArg Hom.series (IsMonHom.mul_hom f)
    rw [series_comp, series_comp, series_tensorHom] at h
    rw [hA.1, hA'.1]
    exact h
  map_unit := by
    rw [hA.2.1, hA'.2.1, scalarUnit, scalarUnit, FormalLinearMap.seriesComp_eq_comp,
      ← FormalHom.comp_assoc]
    exact congrArg (comp · _) (congrArg Hom.series (IsMonHom.one_hom f))
  map_comul := by
    have h := congrArg Hom.series (IsComonHom.hom_comul f)
    rw [series_comp, series_comp, series_tensorHom] at h
    rw [hA.2.2.1, hA'.2.2.1]
    exact h.symm
  map_counit := by
    rw [hA.2.2.2, hA'.2.2.2, scalarCounit, scalarCounit, FormalLinearMap.seriesComp_eq_comp,
      FormalHom.comp_assoc]
    exact congrArg (comp _) (congrArg Hom.series (IsComonHom.hom_counit f))

end FormalHom.SeriesModule

end
