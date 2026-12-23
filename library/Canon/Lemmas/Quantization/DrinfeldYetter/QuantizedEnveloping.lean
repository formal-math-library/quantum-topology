/-
The bimonoid of coinvariants on `U(g)`.
-/
import Canon.Lemmas.Quantization.DrinfeldYetter.Comonoid
import Canon.Lemmas.Quantization.BimonQUE

/-!
# The quantized enveloping bimonoid

The bimonoid of coinvariants of `U(g) ⊗ U(g)` is carried to `U(g)` by `u ⊗ v ↦ S(u) v`.  Modulo
`ħ` it is the bialgebra `U(g)`, and in order one the coproduct of `x` in `g` is half the
cobracket, since the associator has no term of degree one and the braiding has half the
infinitesimal one.

## Main definitions

* `LieBialgebra.FormalDimod.envIso`, `LieBialgebra.FormalDimod.quantBimon`.

## Main results

* `LieBialgebra.FormalDimod.quantBimon_mul_zero`, `LieBialgebra.FormalDimod.quantBimon_one_zero`,
  `LieBialgebra.FormalDimod.quantBimon_comul_zero`,
  `LieBialgebra.FormalDimod.quantBimon_counit_zero`,
  `LieBialgebra.FormalDimod.quantBimon_comul_one_ι`.
-/

open CategoryTheory MonoidalCategory FormalHom TensorProduct
open UniversalEnvelopingAlgebra (ι)
open UniversalEnvelopingAlgebra.hopfAlgebra (comul counit antipode)
open scoped ComonObj

universe u v

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace LieBialgebra

variable {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g]

/-- The term of index one of a composite of series. -/
theorem comp_one_index {A B C : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B]
    [Module k B] [AddCommGroup C] [Module k C] (g' : ℕ → B →ₗ[k] C) (f : ℕ → A →ₗ[k] B) :
    FormalHom.comp g' f 1 = g' 0 ∘ₗ f 1 + g' 1 ∘ₗ f 0 := by
  rw [FormalHom.comp_apply, Finset.Nat.sum_antidiagonal_succ]
  simp

/-- The infinitesimal braiding kills `1 ⊗ 1`. -/
theorem casimir_one_tmul_one (L : LieBialgebra k g) :
    Dimodule.casimir ((envDimod L).rTensor (UniversalEnvelopingAlgebra k g))
      ((envDimod L).lTensor (UniversalEnvelopingAlgebra k g)) (1 ⊗ₜ[k] 1) = 0 := by
  simp [Dimodule.casimir, Dimodule.contract, Dimodule.rTensor_coact, Dimodule.lTensor_coact,
    envCoact_one]

/-- The infinitesimal braiding at `1 ⊗ x` is the cobracket of `x`. -/
theorem casimir_one_tmul_ι (L : LieBialgebra k g) (x : g) :
    Dimodule.casimir ((envDimod L).rTensor (UniversalEnvelopingAlgebra k g))
      ((envDimod L).lTensor (UniversalEnvelopingAlgebra k g)) (1 ⊗ₜ[k] ι k x) =
      TensorProduct.map (ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g).toLinearMap
        (ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g).toLinearMap (L.cobracket x) := by
  simp only [Dimodule.casimir, Dimodule.contract, LinearMap.add_apply, LinearMap.comp_apply,
    Dimodule.rTensor_coact, Dimodule.lTensor_coact, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
    envDimod_coact, envCoact_one, envCoact_ι, zero_tmul, map_zero, add_zero]
  induction L.cobracket x using TensorProduct.induction_on with
  | zero => simp
  | tmul p q => simp [-UniversalEnvelopingAlgebra.ι_apply]
  | add s t hs ht => simp only [map_add, tmul_add, hs, ht]

section Transport

set_option maxSynthPendingDepth 3

variable {X Y : SeriesModule.{u, v} k} (e : Y.carrier ≃ₗ[k] X.carrier)

/-- The constant term of a product carried along a constant isomorphism. -/
theorem conj_mul_zero (m : Y ⊗ Y ⟶ Y) (a b : X.carrier) :
    (((SeriesModule.constIso e).inv ⊗ₘ (SeriesModule.constIso e).inv) ≫
        m ≫ (SeriesModule.constIso e).hom).series 0 (a ⊗ₜ[k] b) =
      e (m.series 0 (e.symm a ⊗ₜ[k] e.symm b)) := by
  rw [SeriesModule.series_comp, SeriesModule.series_comp, SeriesModule.series_tensorHom,
    comp_zero_index, comp_zero_index]
  simp [FormalLinearMap.seriesTensor, SeriesModule.constIso, const_zero]
  rfl

/-- The constant term of a unit carried along a constant isomorphism. -/
theorem conj_one_zero (m : 𝟙_ (SeriesModule.{u, v} k) ⟶ Y) (c : ULift.{v} k) :
    (m ≫ (SeriesModule.constIso e).hom).series 0 c = e (m.series 0 c) := by
  rw [SeriesModule.series_comp, comp_zero_index]
  rfl

/-- A counit carried along a constant isomorphism. -/
theorem conj_counit (m : Y ⟶ 𝟙_ (SeriesModule.{u, v} k)) (n : ℕ) (a : X.carrier) :
    ((SeriesModule.constIso e).inv ≫ m).series n a = m.series n (e.symm a) := by
  rw [SeriesModule.series_comp,
    show (SeriesModule.constIso e).inv.series = const e.symm.toLinearMap from rfl, comp_const]
  rfl

/-- A coproduct carried along a constant isomorphism. -/
theorem conj_comul (m : Y ⟶ Y ⊗ Y) (n : ℕ) (a : X.carrier) :
    ((SeriesModule.constIso e).inv ≫ m ≫
        ((SeriesModule.constIso e).hom ⊗ₘ (SeriesModule.constIso e).hom)).series n a =
      TensorProduct.map e.toLinearMap e.toLinearMap (m.series n (e.symm a)) := by
  rw [SeriesModule.series_comp, SeriesModule.series_comp, SeriesModule.series_tensorHom,
    show (SeriesModule.constIso e).inv.series = const e.symm.toLinearMap from rfl,
    show (SeriesModule.constIso e).hom.series = const e.toLinearMap from rfl,
    ← FormalLinearMap.seriesConst_eq_const e.toLinearMap, FormalLinearMap.seriesTensor_seriesConst,
    FormalLinearMap.seriesConst_eq_const, comp_const, const_comp]
  rfl

end Transport

section Bimonoid

open Functor.OplaxMonoidal

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory.{v₂} D] [BraidedCategory D]
  (F : C ⥤ D) [F.OplaxMonoidal] (M : C) [ComonObj M]

attribute [local instance] Functor.obj.instComonObj

variable (hF : Quantization.IsBraidedOplax F) [IsCommComonObj M]
  [IsIso (Quantization.split F M M M)] [IsIso (Quantization.split F M (M ⊗ M) M)]
  [IsIso ε[F.obj M]]

/-- The product of the bimonoid of coinvariants is `Quantization.mul`. -/
theorem coinvariantBimon_mul :
    (Quantization.coinvariantBimon F M hF).toMonObj.mul = Quantization.mul F M :=
  rfl

/-- The unit of the bimonoid of coinvariants is `Quantization.one`. -/
theorem coinvariantBimon_one :
    (Quantization.coinvariantBimon F M hF).toMonObj.one = Quantization.one F M :=
  rfl

/-- The counit of the bimonoid of coinvariants comes from the counit of `M` on both factors. -/
theorem coinvariantBimon_counit :
    (Quantization.coinvariantBimon F M hF).toComonObj.counit =
      F.map ((ε[M] ⊗ₘ ε[M]) ≫ (λ_ (𝟙_ C)).hom) ≫ η F :=
  rfl

/-- The coproduct of the bimonoid of coinvariants comes from the coproduct of `M ⊗ M` and the oplax
structure map. -/
theorem coinvariantBimon_comul :
    (Quantization.coinvariantBimon F M hF).toComonObj.comul =
      F.map ((Δ[M] ⊗ₘ Δ[M]) ≫ tensorμ M M M M) ≫ δ F (M ⊗ M) (M ⊗ M) := by
  rw [← Comon.tensorObj_comul]
  rfl

end Bimonoid

/-- Left whiskering of a series is taken coefficientwise. -/
theorem lTensor_apply' {A B C : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    [AddCommGroup C] [Module k C] (f : ℕ → A →ₗ[k] B) (n : ℕ) :
    FormalHom.lTensor C f n = (f n).lTensor C :=
  rfl

/-- Right whiskering of a series is taken coefficientwise. -/
theorem rTensor_apply' {A B C : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    [AddCommGroup C] [Module k C] (f : ℕ → A →ₗ[k] B) (n : ℕ) :
    FormalHom.rTensor C f n = (f n).rTensor C :=
  rfl

namespace FormalDimod

set_option maxSynthPendingDepth 3

variable [Algebra ℚ k] {L : LieBialgebra k g} {Φ : UnitAssociator k}

section Coefficients

variable {A B C : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
  [AddCommGroup C] [Module k C] (a : Dimodule L A) (b : Dimodule L B) (c : Dimodule L C)

/-- The series of the associator of three dimodules has no term of degree one. -/
theorem assocSeries_one : Dimodule.assocSeries Φ.1 a b c 1 = 0 := by
  rw [Dimodule.assocSeries, const_comp]
  dsimp only
  rw [ofSeries_apply, Dimodule.assocEval, Associator.coeff_eval,
    Φ.2.component_one, map_zero, LinearMap.comp_zero]

/-- The series of the inverse associator of three dimodules has no term of degree one. -/
theorem assocInvSeries_one : Dimodule.assocInvSeries Φ.1 a b c 1 = 0 := by
  rw [Dimodule.assocInvSeries, comp_const]
  dsimp only
  rw [ofSeries_apply, Associator.coeff_eval,
    Φ.2.component_one, map_zero, LinearMap.zero_comp]

/-- The braiding series of two dimodules starts with the flip. -/
theorem braidSeries_zero :
    Dimodule.braidSeries a b 0 = (TensorProduct.comm k A B).toLinearMap := by
  rw [Dimodule.braidSeries, const_comp]
  dsimp only
  rw [ofSeries_apply, PowerSeries.coeff_halfExp]
  simp [Module.End.one_eq_id]

/-- In degree one the braiding series is half the infinitesimal braiding, followed by the flip. -/
theorem braidSeries_one :
    Dimodule.braidSeries a b 1 = algebraMap ℚ k (2 : ℚ)⁻¹ •
      ((TensorProduct.comm k A B).toLinearMap ∘ₗ Dimodule.casimir (a.rTensor B) (b.lTensor A)) := by
  rw [Dimodule.braidSeries, const_comp]
  dsimp only
  rw [ofSeries_apply, PowerSeries.coeff_halfExp]
  simp [LinearMap.comp_smul]

end Coefficients

attribute [local instance] Functor.obj.instComonObj

/-- The identification of the coinvariants of `U(g) ⊗ U(g)` with `U(g)`. -/
noncomputable def envIso (L : LieBialgebra k g) (Φ : UnitAssociator k) :
    (coinvariants L Φ).obj (envObj L Φ ⊗ envObj L Φ) ≅ SeriesModule.envObj k g :=
  SeriesModule.constIso (coinvEnvLeft (envDimod L))

/-- The quantized bimonoid structure on `U(g)`. -/
@[instance_reducible]
noncomputable def quantBimon (L : LieBialgebra k g) (Φ : UnitAssociator k) :
    BimonObj (SeriesModule.envObj k g) :=
  letI := Quantization.coinvariantBimon (coinvariants L Φ) (envObj L Φ)
    isBraidedOplax_coinvariants
  BimonObj.ofIso (envIso L Φ)

/-- In order zero, forgetting the middle factor applies the counit to it. -/
theorem forgetMiddle_zero (p q r : UniversalEnvelopingAlgebra k g) :
    (Quantization.forgetMiddle (envObj L Φ)).hom.series 0 ((p ⊗ₜ[k] q) ⊗ₜ[k] r) =
      (counit k g q • p) ⊗ₜ[k] r := by
  have h : (Quantization.forgetMiddle (envObj L Φ)).hom.series 0 =
      (FormalHom.comp (const (SeriesModule.ridEquiv.{u, v} (k := k)
          (UniversalEnvelopingAlgebra k g)).toLinearMap)
        (FormalHom.lTensor (UniversalEnvelopingAlgebra k g) (const
          ((ULift.moduleEquiv.{u, u, v} (R := k) (M := k)).symm.toLinearMap ∘ₗ
            (counit k g).toLinearMap))) 0).rTensor (UniversalEnvelopingAlgebra k g) := rfl
  rw [h, comp_zero_index, lTensor_const, const_zero, const_zero]
  change LinearMap.rTensor (UniversalEnvelopingAlgebra k g)
    ((SeriesModule.ridEquiv.{u, v} (k := k) (UniversalEnvelopingAlgebra k g)).toLinearMap ∘ₗ
      LinearMap.lTensor (UniversalEnvelopingAlgebra k g)
        ((ULift.moduleEquiv.{u, u, v} (R := k) (M := k)).symm.toLinearMap ∘ₗ
          (counit k g).toLinearMap)) ((p ⊗ₜ[k] q) ⊗ₜ[k] r) = _
  simp

/-- The product of the quantized bimonoid is that of the coinvariants, carried to `U(g)`. -/
theorem quantBimon_mul :
    (quantBimon L Φ).toMonObj.mul = ((envIso L Φ).inv ⊗ₘ (envIso L Φ).inv) ≫
      Quantization.mul (coinvariants L Φ) (envObj L Φ) ≫ (envIso L Φ).hom :=
  congrArg (fun m => ((envIso L Φ).inv ⊗ₘ (envIso L Φ).inv) ≫ m ≫ (envIso L Φ).hom)
    (coinvariantBimon_mul _ _ isBraidedOplax_coinvariants)

/-- In order zero the product of the coinvariants, after the splitting map, forgets the middle
factor. -/
theorem mul_zero_split (z : ((coinvariants L Φ).obj
      ((envObj L Φ ⊗ envObj L Φ) ⊗ envObj L Φ)).carrier) :
    (Quantization.mul (coinvariants L Φ) (envObj L Φ)).series 0
        ((Quantization.split (coinvariants L Φ) (envObj L Φ) (envObj L Φ) (envObj L Φ)).series 0 z) =
      ((coinvariants L Φ).map (Quantization.forgetMiddle (envObj L Φ))).series 0 z := by
  have hs := congrArg (fun m => SeriesModule.Hom.series m 0)
    (Quantization.split_mul (coinvariants L Φ) (envObj L Φ))
  simp only [SeriesModule.series_comp, comp_zero_index] at hs
  exact LinearMap.congr_fun hs z

/-- In order zero the product is that of `U(g)`. -/
theorem quantBimon_mul_zero :
    (quantBimon L Φ).toMonObj.mul.series 0 =
      LinearMap.mul' k (UniversalEnvelopingAlgebra k g) := by
  refine TensorProduct.ext' fun a b => ?_
  rw [quantBimon_mul]
  refine (conj_mul_zero (X := SeriesModule.envObj k g)
    (Y := (coinvariants L Φ).obj (envObj L Φ ⊗ envObj L Φ)) (coinvEnvLeft (envDimod L))
    (Quantization.mul (coinvariants L Φ) (envObj L Φ)) a b).trans ?_
  change coinvEnvLeft (envDimod L)
    ((Quantization.mul (coinvariants L Φ) (envObj L Φ)).series 0
      ((coinvEnvLeft (envDimod L)).symm a ⊗ₜ[k] (coinvEnvLeft (envDimod L)).symm b)) = _
  have e := mul_zero_split (L := L) (Φ := Φ)
    (Submodule.Quotient.mk (p := (((envDimod L).tensor (envDimod L)).tensor (envDimod L)).coinvSub)
      ((antipode k g a ⊗ₜ[k] (1 : UniversalEnvelopingAlgebra k g)) ⊗ₜ[k] b))
  have e₁ : (Submodule.Quotient.mk (antipode k g a ⊗ₜ[k] (1 : UniversalEnvelopingAlgebra k g)) :
      _ ⧸ ((envDimod L).tensor (envDimod L)).coinvSub) = (coinvEnvLeft (envDimod L)).symm a := by
    rw [LinearEquiv.eq_symm_apply, coinvEnvLeft_mk, actLift_envDimod, antipode_antipode, mul_one]
  have e₂ : (Quantization.split (coinvariants L Φ) (envObj L Φ) (envObj L Φ) (envObj L Φ)).series 0
      (Submodule.Quotient.mk (p := (((envDimod L).tensor (envDimod L)).tensor (envDimod L)).coinvSub)
        ((antipode k g a ⊗ₜ[k] (1 : UniversalEnvelopingAlgebra k g)) ⊗ₜ[k] b)) =
      (coinvEnvLeft (envDimod L)).symm a ⊗ₜ[k] (coinvEnvLeft (envDimod L)).symm b := by
    rw [← e₁, coinvEnvLeft_symm_apply]
    exact (split_zero_env_mk (envObj L Φ) (envObj L Φ) _).trans (splitEnv_tmul_one _ _ _ _)
  refine (congrArg (coinvEnvLeft (envDimod L)) ((congrArg _ e₂.symm).trans e)).trans ?_
  refine (congrArg (fun z => coinvEnvLeft (envDimod L) (Submodule.Quotient.mk z))
    (forgetMiddle_zero (L := L) (Φ := Φ) (antipode k g a) 1 b)).trans ?_
  rw [map_one, one_smul, coinvEnvLeft_mk, actLift_envDimod, antipode_antipode,
    LinearMap.mul'_apply]

/-- The unit of the quantized bimonoid is that of the coinvariants, carried to `U(g)`. -/
theorem quantBimon_one :
    (quantBimon L Φ).toMonObj.one =
      Quantization.one (coinvariants L Φ) (envObj L Φ) ≫ (envIso L Φ).hom :=
  congrArg (fun m => m ≫ (envIso L Φ).hom)
    (coinvariantBimon_one _ _ isBraidedOplax_coinvariants)

/-- The counit of the quantized bimonoid is that of the coinvariants, carried to `U(g)`. -/
theorem quantBimon_counit :
    (quantBimon L Φ).toComonObj.counit = (envIso L Φ).inv ≫
      (coinvariants L Φ).map ((ε[envObj L Φ] ⊗ₘ ε[envObj L Φ]) ≫ (λ_ _).hom) ≫
        Functor.OplaxMonoidal.η (coinvariants L Φ) :=
  congrArg (fun m => (envIso L Φ).inv ≫ m)
    (coinvariantBimon_counit _ _ isBraidedOplax_coinvariants)

/-- The coproduct of the quantized bimonoid is that of the coinvariants, carried to `U(g)`. -/
theorem quantBimon_comul :
    (quantBimon L Φ).toComonObj.comul = (envIso L Φ).inv ≫
      ((coinvariants L Φ).map ((Δ[envObj L Φ] ⊗ₘ Δ[envObj L Φ]) ≫
          tensorμ (envObj L Φ) (envObj L Φ) (envObj L Φ) (envObj L Φ)) ≫
        Functor.OplaxMonoidal.δ (coinvariants L Φ) (envObj L Φ ⊗ envObj L Φ)
          (envObj L Φ ⊗ envObj L Φ)) ≫ ((envIso L Φ).hom ⊗ₘ (envIso L Φ).hom) :=
  congrArg (fun m => (envIso L Φ).inv ≫ m ≫ ((envIso L Φ).hom ⊗ₘ (envIso L Φ).hom))
    (coinvariantBimon_comul _ _ isBraidedOplax_coinvariants)

/-- In order zero the counit of the coinvariants of `U(g)` sends the class of `1` to `1`. -/
theorem counit_zero_mk_one :
    (ε[(coinvariants L Φ).obj (envObj L Φ)]).series 0
      (Submodule.Quotient.mk (p := (envDimod L).coinvSub) (1 : UniversalEnvelopingAlgebra k g)) =
      ULift.up.{v} (1 : k) := by
  change ((coinvariants L Φ).map ε[envObj L Φ] ≫
    Functor.OplaxMonoidal.η (coinvariants L Φ)).series 0 _ = _
  rw [SeriesModule.series_comp, comp_zero_index]
  exact congrArg ULift.up (map_one (counit k g))

/-- In order zero the unit is that of `U(g)`. -/
theorem quantBimon_one_zero :
    (quantBimon L Φ).toMonObj.one.series 0 (ULift.up 1) = (1 : UniversalEnvelopingAlgebra k g) := by
  rw [quantBimon_one]
  refine (conj_one_zero (X := SeriesModule.envObj k g)
    (Y := (coinvariants L Φ).obj (envObj L Φ ⊗ envObj L Φ)) (coinvEnvLeft (envDimod L))
    (Quantization.one (coinvariants L Φ) (envObj L Φ)) (ULift.up 1)).trans ?_
  have hs := congrArg (fun m => SeriesModule.Hom.series m 0)
    (IsIso.hom_inv_id ε[(coinvariants L Φ).obj (envObj L Φ)])
  simp only [SeriesModule.series_comp, SeriesModule.series_id, comp_zero_index, const_zero] at hs
  have e : (inv ε[(coinvariants L Φ).obj (envObj L Φ)]).series 0 (ULift.up 1) =
      Submodule.Quotient.mk (p := (envDimod L).coinvSub) (1 : UniversalEnvelopingAlgebra k g) :=
    (congrArg _ (counit_zero_mk_one (L := L) (Φ := Φ)).symm).trans (LinearMap.congr_fun hs _)
  rw [Quantization.one, SeriesModule.series_comp, comp_zero_index]
  refine (congrArg (fun z => coinvEnvLeft (envDimod L)
    (((coinvariants L Φ).map Δ[envObj L Φ]).series 0 z)) e).trans ?_
  change coinvEnvLeft (envDimod L) (Submodule.Quotient.mk (comul k g 1)) = _
  rw [map_one, Algebra.TensorProduct.one_def, coinvEnvLeft_mk, actLift_envDimod,
    UniversalEnvelopingAlgebra.hopfAlgebra.antipode_one, mul_one]

/-- The coinvariants of a map to the unit object, followed by the counit map, send a class to the
value of the map. -/
theorem map_comp_η_mk {A : FormalDimod.{u, v, v} L Φ} (f : A ⟶ 𝟙_ (FormalDimod.{u, v, v} L Φ))
    (n : ℕ) (z : A.obj.carrier) :
    ((coinvariants L Φ).map f ≫ Functor.OplaxMonoidal.η (coinvariants L Φ)).series n
        (Submodule.Quotient.mk z) = f.hom.series n z := by
  exact LinearMap.congr_fun
    (congrFun (const_comp (unitCoinv L) ((coinvariants L Φ).map f).series) n) _

/-- The coinvariants of a map to a tensor product, followed by the oplax structure map, send a class
to the projection of the value of the map. -/
theorem map_comp_δ_mk {A B C : FormalDimod.{u, v, v} L Φ} (f : A ⟶ B ⊗ C) (n : ℕ)
    (z : A.obj.carrier) :
    ((coinvariants L Φ).map f ≫ Functor.OplaxMonoidal.δ (coinvariants L Φ) B C).series n
        (Submodule.Quotient.mk z) =
      Dimodule.projPair B.dimod C.dimod (f.hom.series n z) := by
  exact LinearMap.congr_fun
    (congrFun (const_comp (Dimodule.coinvSplit B.dimod C.dimod)
      ((coinvariants L Φ).map f).series) n) _

/-- In order zero the counit is that of `U(g)`. -/
theorem quantBimon_counit_zero (a : UniversalEnvelopingAlgebra k g) :
    ((quantBimon L Φ).toComonObj.counit.series 0 a).down = counit k g a := by
  rw [quantBimon_counit]
  refine (congrArg ULift.down (conj_counit (X := SeriesModule.envObj k g)
    (Y := (coinvariants L Φ).obj (envObj L Φ ⊗ envObj L Φ)) (coinvEnvLeft (envDimod L))
    _ 0 a)).trans ?_
  refine (congrArg ULift.down (map_comp_η_mk (L := L) (Φ := Φ)
    ((ε[envObj L Φ] ⊗ₘ ε[envObj L Φ]) ≫ (λ_ _).hom) 0
    ((1 : UniversalEnvelopingAlgebra k g) ⊗ₜ[k] a))).trans ?_
  change ((FormalHom.comp (const (SeriesModule.lidEquiv.{u, v} (k := k)
      (ULift.{v} k)).toLinearMap)
    (FormalHom.comp (FormalHom.lTensor (ULift.{v} k)
        (const ((ULift.moduleEquiv.{u, u, v} (R := k) (M := k)).symm.toLinearMap ∘ₗ
          (counit k g).toLinearMap)))
      (FormalHom.rTensor (UniversalEnvelopingAlgebra k g)
        (const ((ULift.moduleEquiv.{u, u, v} (R := k) (M := k)).symm.toLinearMap ∘ₗ
          (counit k g).toLinearMap)))) 0) ((1 : UniversalEnvelopingAlgebra k g) ⊗ₜ[k] a)).down = _
  simp only [rTensor_const, lTensor_const, const_comp_const, const_zero]
  simp

/-- The coproduct, in the coordinates of `U(g)`. -/
theorem quantBimon_comul_apply (n : ℕ) (a : UniversalEnvelopingAlgebra k g) :
    (quantBimon L Φ).toComonObj.comul.series n a =
      TensorProduct.map (envTheta (envDimod L)) (envTheta (envDimod L))
        ((tensorμ (envObj L Φ) (envObj L Φ) (envObj L Φ) (envObj L Φ)).hom.series n
          (((1 : UniversalEnvelopingAlgebra k g) ⊗ₜ[k] (1 : UniversalEnvelopingAlgebra k g))
            ⊗ₜ[k] comul k g a)) := by
  rw [quantBimon_comul]
  refine (conj_comul (X := SeriesModule.envObj k g)
    (Y := (coinvariants L Φ).obj (envObj L Φ ⊗ envObj L Φ)) (coinvEnvLeft (envDimod L))
    _ n a).trans ?_
  refine (congrArg (TensorProduct.map (coinvEnvLeft (envDimod L)).toLinearMap
      (coinvEnvLeft (envDimod L)).toLinearMap)
    (map_comp_δ_mk (L := L) (Φ := Φ) ((Δ[envObj L Φ] ⊗ₘ Δ[envObj L Φ]) ≫
      tensorμ (envObj L Φ) (envObj L Φ) (envObj L Φ) (envObj L Φ)) n
      ((1 : UniversalEnvelopingAlgebra k g) ⊗ₜ[k] a))).trans ?_
  have h : ∀ z, TensorProduct.map (coinvEnvLeft (envDimod L)).toLinearMap
      (coinvEnvLeft (envDimod L)).toLinearMap
      (Dimodule.projPair ((envDimod L).tensor (envDimod L)) ((envDimod L).tensor (envDimod L)) z) =
      TensorProduct.map (envTheta (envDimod L)) (envTheta (envDimod L)) z :=
    fun z => LinearMap.congr_fun (TensorProduct.map_comp (coinvEnvLeft (envDimod L)).toLinearMap
      (coinvEnvLeft (envDimod L)).toLinearMap ((envDimod L).tensor (envDimod L)).coinvSub.mkQ
      ((envDimod L).tensor (envDimod L)).coinvSub.mkQ).symm z
  refine (h _).trans (congrArg _ ?_)
  have hc : (Δ[envObj L Φ] ⊗ₘ Δ[envObj L Φ]).hom.series =
      const (TensorProduct.map (comul k g).toLinearMap (comul k g).toLinearMap) := by
    change FormalHom.comp (FormalHom.lTensor _ (const (comul k g).toLinearMap))
      (FormalHom.rTensor _ (const (comul k g).toLinearMap)) = _
    rw [lTensor_const, rTensor_const, const_comp_const, LinearMap.lTensor_comp_rTensor]
  rw [hom_comp, SeriesModule.series_comp, hc]
  refine (LinearMap.congr_fun (congrFun (comp_const _ _) n) _).trans ?_
  change (tensorμ (envObj L Φ) (envObj L Φ) (envObj L Φ) (envObj L Φ)).hom.series n
    (comul k g 1 ⊗ₜ[k] comul k g a) = _
  rw [map_one, Algebra.TensorProduct.one_def]
  rfl

/-- The interchange of the middle factors is the plain exchange in order zero. -/
theorem series_tensorμ_zero (A B C D : FormalDimod.{u, v, v} L Φ) :
    (tensorμ A B C D).hom.series 0 =
      (TensorProduct.tensorTensorTensorComm k A.obj.carrier B.obj.carrier C.obj.carrier
        D.obj.carrier).toLinearMap := by
  change FormalHom.comp (FormalHom.comp (FormalHom.comp (FormalHom.comp
      (Dimodule.assocInvSeries Φ.1 A.dimod C.dimod (B.dimod.tensor D.dimod))
      (FormalHom.lTensor A.obj.carrier (Dimodule.assocSeries Φ.1 C.dimod B.dimod D.dimod)))
      (FormalHom.lTensor A.obj.carrier
        (FormalHom.rTensor D.obj.carrier (Dimodule.braidSeries B.dimod C.dimod))))
      (FormalHom.lTensor A.obj.carrier (Dimodule.assocInvSeries Φ.1 B.dimod C.dimod D.dimod)))
      (Dimodule.assocSeries Φ.1 A.dimod B.dimod (C.dimod.tensor D.dimod)) 0 = _
  simp only [comp_zero_index, lTensor_apply', rTensor_apply', assocSeries_zero, assocInvSeries_zero,
    braidSeries_zero]
  refine TensorProduct.ext_fourfold' fun a b c d => ?_
  simp

/-- In order one the interchange of the middle factors is half the infinitesimal braiding of the two
middle factors, followed by their flip. -/
theorem series_tensorμ_one (A B C D : FormalDimod.{u, v, v} L Φ) :
    (tensorμ A B C D).hom.series 1 = algebraMap ℚ k (2 : ℚ)⁻¹ •
      ((TensorProduct.assoc k A.obj.carrier C.obj.carrier
          (B.obj.carrier ⊗[k] D.obj.carrier)).symm.toLinearMap ∘ₗ
        (((TensorProduct.assoc k C.obj.carrier B.obj.carrier D.obj.carrier).toLinearMap ∘ₗ
          ((TensorProduct.comm k B.obj.carrier C.obj.carrier).toLinearMap ∘ₗ
            Dimodule.casimir (B.dimod.rTensor C.obj.carrier)
              (C.dimod.lTensor B.obj.carrier)).rTensor D.obj.carrier ∘ₗ
          (TensorProduct.assoc k B.obj.carrier C.obj.carrier D.obj.carrier).symm.toLinearMap
          ).lTensor A.obj.carrier) ∘ₗ
        (TensorProduct.assoc k A.obj.carrier B.obj.carrier
          (C.obj.carrier ⊗[k] D.obj.carrier)).toLinearMap) := by
  change FormalHom.comp (FormalHom.comp (FormalHom.comp (FormalHom.comp
      (Dimodule.assocInvSeries Φ.1 A.dimod C.dimod (B.dimod.tensor D.dimod))
      (FormalHom.lTensor A.obj.carrier (Dimodule.assocSeries Φ.1 C.dimod B.dimod D.dimod)))
      (FormalHom.lTensor A.obj.carrier
        (FormalHom.rTensor D.obj.carrier (Dimodule.braidSeries B.dimod C.dimod))))
      (FormalHom.lTensor A.obj.carrier (Dimodule.assocInvSeries Φ.1 B.dimod C.dimod D.dimod)))
      (Dimodule.assocSeries Φ.1 A.dimod B.dimod (C.dimod.tensor D.dimod)) 1 = _
  simp only [comp_one_index, comp_zero_index, lTensor_apply', rTensor_apply', assocSeries_zero,
    assocInvSeries_zero, assocSeries_one, assocInvSeries_one, braidSeries_zero, braidSeries_one,
    LinearMap.lTensor_zero, LinearMap.comp_zero, LinearMap.zero_comp, add_zero, zero_add,
    LinearMap.rTensor_smul, LinearMap.lTensor_smul, LinearMap.comp_smul, LinearMap.smul_comp,
    LinearMap.lTensor_comp, LinearMap.comp_assoc]

/-- In order zero the coproduct is that of `U(g)`. -/
theorem quantBimon_comul_zero :
    (quantBimon L Φ).toComonObj.comul.series 0 = (comul k g).toLinearMap := by
  refine LinearMap.ext fun a => ?_
  rw [quantBimon_comul_apply, series_tensorμ_zero]
  change TensorProduct.map _ _ (TensorProduct.tensorTensorTensorComm k _ _ _ _
    ((1 ⊗ₜ[k] 1) ⊗ₜ[k] comul k g a)) = comul k g a
  induction comul k g a using TensorProduct.induction_on with
  | zero => simp
  | tmul p q =>
    simp [UniversalEnvelopingAlgebra.hopfAlgebra.antipode_one]
  | add s t hs ht => simp only [map_add, tmul_add, hs, ht]

omit [Algebra ℚ k] in
/-- The infinitesimal braiding of the two middle factors, evaluated at `1 ⊗ 1 ⊗ Δ(x)` and carried to
`U(g) ⊗ U(g)`, gives the cobracket of `x`. -/
theorem envTheta_middle_casimir (x : g) :
    TensorProduct.map (envTheta (envDimod L)) (envTheta (envDimod L))
        (((TensorProduct.assoc k _ _ _).symm.toLinearMap ∘ₗ
          (((TensorProduct.assoc k _ _ _).toLinearMap ∘ₗ
            ((TensorProduct.comm k _ _).toLinearMap ∘ₗ
              Dimodule.casimir ((envDimod L).rTensor (UniversalEnvelopingAlgebra k g))
                ((envDimod L).lTensor (UniversalEnvelopingAlgebra k g))).rTensor
                  (UniversalEnvelopingAlgebra k g) ∘ₗ
            (TensorProduct.assoc k _ _ _).symm.toLinearMap).lTensor
              (UniversalEnvelopingAlgebra k g)) ∘ₗ
          (TensorProduct.assoc k _ _ _).toLinearMap)
          (((1 : UniversalEnvelopingAlgebra k g) ⊗ₜ[k] (1 : UniversalEnvelopingAlgebra k g))
            ⊗ₜ[k] comul k g (ι k x))) =
      TensorProduct.map (ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g).toLinearMap
        (ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g).toLinearMap (L.cobracket x) := by
  rw [UniversalEnvelopingAlgebra.hopfAlgebra.comul_ι, tmul_add, map_add, map_add]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.assoc_tmul,
    LinearMap.lTensor_tmul, TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul,
    casimir_one_tmul_ι, casimir_one_tmul_one, map_zero, zero_tmul, tmul_zero, add_zero]
  have h : L.cobracket x = -TensorProduct.comm k g g (L.cobracket x) := by
    rw [L.comm_cobracket, neg_neg]
  conv_rhs => rw [h]
  induction L.cobracket x using TensorProduct.induction_on with
  | zero => simp
  | tmul p q =>
    simp [UniversalEnvelopingAlgebra.hopfAlgebra.antipode_one,
      UniversalEnvelopingAlgebra.hopfAlgebra.antipode_ι, tmul_neg,
      -UniversalEnvelopingAlgebra.ι_apply]
  | add s t hs ht => simp only [map_add, tmul_add, add_tmul, neg_add, hs, ht]

/-- In order one the coproduct of `x` in `g` is half the cobracket. -/
theorem quantBimon_comul_one_ι (x : g) :
    (quantBimon L Φ).toComonObj.comul.series 1 (ι k x) = algebraMap ℚ k (2 : ℚ)⁻¹ •
      TensorProduct.map (ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g).toLinearMap
        (ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g).toLinearMap (L.cobracket x) := by
  rw [quantBimon_comul_apply, series_tensorμ_one]
  exact (LinearMap.map_smul _ _ _).trans (congrArg _ (envTheta_middle_casimir x))

/-- A QUE algebra has the structure series of the quantized bimonoid. -/
theorem exists_queAlgebra (L : LieBialgebra k g) (Φ : UnitAssociator k) :
    ∃ A : QUEAlgebra k g,
      A.mul = (quantBimon L Φ).toMonObj.mul.series ∧
      A.unit = SeriesModule.scalarUnit (quantBimon L Φ).toMonObj.one ∧
      A.comul = (quantBimon L Φ).toComonObj.comul.series ∧
      A.counit = SeriesModule.scalarCounit (quantBimon L Φ).toComonObj.counit :=
  letI := quantBimon L Φ
  SeriesModule.exists_queAlgebra_of_bimonObj k g quantBimon_mul_zero quantBimon_one_zero
    quantBimon_comul_zero quantBimon_counit_zero

/-- The quantization of a Lie bialgebra by an associator. -/
noncomputable def quantQUE (L : LieBialgebra k g) (Φ : UnitAssociator k) : QUEAlgebra k g :=
  (exists_queAlgebra L Φ).choose

/-- The structure series of `quantQUE L Φ` are those of the quantized bimonoid. -/
theorem quantQUE_spec (L : LieBialgebra k g) (Φ : UnitAssociator k) :
    (quantQUE L Φ).mul = (quantBimon L Φ).toMonObj.mul.series ∧
      (quantQUE L Φ).unit = SeriesModule.scalarUnit (quantBimon L Φ).toMonObj.one ∧
      (quantQUE L Φ).comul = (quantBimon L Φ).toComonObj.comul.series ∧
      (quantQUE L Φ).counit = SeriesModule.scalarCounit (quantBimon L Φ).toComonObj.counit :=
  (exists_queAlgebra L Φ).choose_spec

/-- The quantization by an associator quantizes the cobracket. -/
theorem isQuantization_quantQUE (L : LieBialgebra k g) (Φ : UnitAssociator k) :
    (quantQUE L Φ).IsQuantization L.cobracket := by
  refine LinearMap.ext fun x => ?_
  simp only [QUEAlgebra.cobracket, (quantQUE_spec L Φ).2.2.1, LinearMap.comp_apply,
    LinearMap.sub_apply, LinearEquiv.coe_coe]
  erw [quantBimon_comul_one_ι]
  rw [map_smul, ← smul_sub]
  have h : TensorProduct.comm k (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g)
      (TensorProduct.map (ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g).toLinearMap
        (ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g).toLinearMap (L.cobracket x)) =
      -TensorProduct.map (ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g).toLinearMap
        (ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g).toLinearMap (L.cobracket x) := by
    rw [← map_neg, ← L.comm_cobracket x, TensorProduct.map_comm]
  rw [h, sub_neg_eq_add, ← two_smul k, smul_smul]
  have h2 : algebraMap ℚ k (2 : ℚ)⁻¹ * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℚ k) 2, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
  rw [h2, one_smul]

end FormalDimod

end LieBialgebra
