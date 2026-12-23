/-
The cocommutative comonoid `U(g)` in the deformed category of dimodules.
-/
import Canon.Lemmas.Quantization.DrinfeldYetter.Adapted
import Canon.Lemmas.Quantization.CoinvariantBimonoid
import Canon.Lemmas.StrandChord.DrinfeldSeries

/-!
# The comonoid `U(g)` and its coinvariants

`U(g)` with its coproduct and counit is a cocommutative comonoid in the deformed category of
dimodules, since the infinitesimal braidings kill the iterated coproducts.  The functor of
coinvariants is adapted to it: the counit of its image and the maps that double it between two
objects are isomorphisms.

## Main definitions

* `LieBialgebra.envObj`: the object `U(g)`.

## Main results

* `LieBialgebra.FormalDimod.isIso_split`, `LieBialgebra.FormalDimod.isIso_counit`.
-/

open CategoryTheory MonoidalCategory FormalHom TensorProduct
open UniversalEnvelopingAlgebra (ι)
open UniversalEnvelopingAlgebra.hopfAlgebra (comul counit)
open scoped ComonObj

universe u v

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace LieBialgebra

variable {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g]


/-- The constant term of a composite of series. -/
theorem comp_zero_index {A B C : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B]
    [Module k B] [AddCommGroup C] [Module k C] (g' : ℕ → B →ₗ[k] C) (f : ℕ → A →ₗ[k] B) :
    FormalHom.comp g' f 0 = g' 0 ∘ₗ f 0 := by
  simp [FormalHom.comp_apply]

/-- The coproduct of `U(g)` is coassociative. -/
theorem comul_coassoc :
    (TensorProduct.assoc k (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g)
        (UniversalEnvelopingAlgebra k g)).toLinearMap ∘ₗ (comul k g).toLinearMap.rTensor
        (UniversalEnvelopingAlgebra k g) ∘ₗ (comul k g).toLinearMap = (comul k
        g).toLinearMap.lTensor (UniversalEnvelopingAlgebra k g) ∘ₗ (comul k g).toLinearMap :=
  LinearMap.ext fun m => DFunLike.congr_fun (UniversalEnvelopingAlgebra.hopfAlgebra.coassoc k g) m

/-- The counit into a copy of the ground ring is a counit for the coproduct on the left. -/
theorem lidEquiv_symm_eq :
    (SeriesModule.lidEquiv.{u, v} (k := k) (UniversalEnvelopingAlgebra k g)).symm.toLinearMap =
      ((ULift.moduleEquiv.{u, u, v} (R := k) (M := k)).symm.toLinearMap ∘ₗ (counit k
          g).toLinearMap).rTensor (UniversalEnvelopingAlgebra k g) ∘ₗ (comul k g).toLinearMap := by
  refine LinearMap.ext fun m => (LinearEquiv.symm_apply_eq _).2 ?_
  have e : ∀ z, SeriesModule.lidEquiv.{u, v} (k := k) (UniversalEnvelopingAlgebra k g)
      (((ULift.moduleEquiv.{u, u, v} (R := k) (M := k)).symm.toLinearMap ∘ₗ (counit k
          g).toLinearMap).rTensor (UniversalEnvelopingAlgebra k g) z) =
      TensorProduct.lid k (UniversalEnvelopingAlgebra k g) ((counit k g).toLinearMap.rTensor
          (UniversalEnvelopingAlgebra k g) z) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add s t hs ht => simp only [map_add, hs, ht]
  rw [LinearMap.comp_apply, e]
  have h : (counit k g).toLinearMap.rTensor (UniversalEnvelopingAlgebra k g) ((comul k
      g).toLinearMap m) = (TensorProduct.lid k (UniversalEnvelopingAlgebra k g)).symm m :=
    DFunLike.congr_fun (UniversalEnvelopingAlgebra.hopfAlgebra.rTensor_counit_comul k g) m
  rw [h, LinearEquiv.apply_symm_apply]

/-- The counit into a copy of the ground ring is a counit for the coproduct on the right. -/
theorem ridEquiv_symm_eq :
    (SeriesModule.ridEquiv.{u, v} (k := k) (UniversalEnvelopingAlgebra k g)).symm.toLinearMap =
      ((ULift.moduleEquiv.{u, u, v} (R := k) (M := k)).symm.toLinearMap ∘ₗ (counit k
          g).toLinearMap).lTensor (UniversalEnvelopingAlgebra k g) ∘ₗ (comul k g).toLinearMap := by
  refine LinearMap.ext fun m => (LinearEquiv.symm_apply_eq _).2 ?_
  have e : ∀ z, SeriesModule.ridEquiv.{u, v} (k := k) (UniversalEnvelopingAlgebra k g)
      (((ULift.moduleEquiv.{u, u, v} (R := k) (M := k)).symm.toLinearMap ∘ₗ (counit k
          g).toLinearMap).lTensor (UniversalEnvelopingAlgebra k g) z) =
      TensorProduct.rid k (UniversalEnvelopingAlgebra k g) ((counit k g).toLinearMap.lTensor
          (UniversalEnvelopingAlgebra k g) z) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add s t hs ht => simp only [map_add, hs, ht]
  rw [LinearMap.comp_apply, e]
  have h : (counit k g).toLinearMap.lTensor (UniversalEnvelopingAlgebra k g) ((comul k
      g).toLinearMap m) = (TensorProduct.rid k (UniversalEnvelopingAlgebra k g)).symm m :=
    DFunLike.congr_fun (UniversalEnvelopingAlgebra.hopfAlgebra.lTensor_counit_comul k g) m
  rw [h, LinearEquiv.apply_symm_apply]

/-- The infinitesimal braiding of the first two factors kills the iterated coproduct. -/
theorem casimir_fst_snd_comul₂ (L : LieBialgebra k g) :
    Dimodule.casimir (Dimodule.fst₃ (envDimod L) (UniversalEnvelopingAlgebra k g)
        (UniversalEnvelopingAlgebra k g)) (Dimodule.snd₃ (envDimod L) (UniversalEnvelopingAlgebra k
        g) (UniversalEnvelopingAlgebra k g)) ∘ₗ
      ((comul k g).toLinearMap.rTensor (UniversalEnvelopingAlgebra k g) ∘ₗ (comul k g).toLinearMap)
          = 0 := by
  rw [Dimodule.casimir_rTensor, ← LinearMap.comp_assoc, ← LinearMap.rTensor_comp, casimir_comul,
    LinearMap.rTensor_zero, LinearMap.zero_comp]

/-- The infinitesimal braiding of the last two factors kills the iterated coproduct. -/
theorem casimir_snd_trd_comul₂ (L : LieBialgebra k g) :
    Dimodule.casimir (Dimodule.snd₃ (envDimod L) (UniversalEnvelopingAlgebra k g)
        (UniversalEnvelopingAlgebra k g)) (Dimodule.trd₃ (envDimod L) (UniversalEnvelopingAlgebra k
        g) (UniversalEnvelopingAlgebra k g)) ∘ₗ
      ((comul k g).toLinearMap.rTensor (UniversalEnvelopingAlgebra k g) ∘ₗ (comul k g).toLinearMap)
          = 0 := by
  have hA := (Dimodule.isHom_assoc_snd (V := (UniversalEnvelopingAlgebra k g)) (Z :=
      (UniversalEnvelopingAlgebra k g)) (envDimod L)).casimir
    (Dimodule.isHom_assoc_trd (V := (UniversalEnvelopingAlgebra k g)) (W :=
        (UniversalEnvelopingAlgebra k g)) (envDimod L))
  rw [Dimodule.casimir_lTensor] at hA
  refine LinearMap.ext fun m => (TensorProduct.assoc k (UniversalEnvelopingAlgebra k g)
      (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g)).injective ?_
  have e := LinearMap.congr_fun hA (((comul k g).toLinearMap.rTensor (UniversalEnvelopingAlgebra k
      g) ∘ₗ (comul k g).toLinearMap) m)
  have e' := LinearMap.congr_fun (comul_coassoc (k := k) (g := g)) m
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at e e' ⊢
  rw [e, e', LinearMap.zero_apply, map_zero, ← LinearMap.lTensor_comp_apply, casimir_comul,
    LinearMap.lTensor_zero, LinearMap.zero_apply]

set_option maxSynthPendingDepth 3

variable [Algebra ℚ k]

/-- The braiding fixes the coproduct of `U(g)`. -/
theorem comp_comul_braidSeries (L : LieBialgebra k g) :
    FormalHom.comp (Dimodule.braidSeries (envDimod L) (envDimod L)) (const (comul k g).toLinearMap)
        = const (comul k g).toLinearMap := by
  rw [Dimodule.braidSeries, FormalHom.comp_assoc,
    ← const_comp_ofSeries_halfExp (a := 0)
      (by rw [casimir_comul, LinearMap.comp_zero]),
    PowerSeries.halfExp_zero, ofSeries_one, comp_const_id, const_comp_const, comm_comp_comul]

/-- The coproduct of `U(g)` is coassociative for the deformed associativity constraint. -/
theorem comp_comul_assocSeries (L : LieBialgebra k g) (Φ : UnitAssociator k) :
    FormalHom.comp (Dimodule.assocSeries Φ.1 (envDimod L) (envDimod L) (envDimod L))
        (FormalHom.comp (FormalHom.rTensor (UniversalEnvelopingAlgebra k g) (const (comul k
            g).toLinearMap)) (const (comul k g).toLinearMap)) =
      FormalHom.comp (FormalHom.lTensor (UniversalEnvelopingAlgebra k g) (const (comul k
          g).toLinearMap)) (const (comul k g).toLinearMap) := by
  rw [rTensor_const, lTensor_const, const_comp_const, const_comp_const, Dimodule.assocSeries,
    FormalHom.comp_assoc, Dimodule.assocEval,
    ← const_comp_ofSeries_eval (a := 0) (b := 0)
      (by rw [casimir_fst_snd_comul₂, LinearMap.comp_zero])
      (by rw [casimir_snd_trd_comul₂, LinearMap.comp_zero]),
    Associator.eval_zero_zero Φ.2.groupLike.component_zero, ofSeries_one, comp_const_id,
    const_comp_const, comul_coassoc]

/-- The object `U(g)`. -/
noncomputable def envObj (L : LieBialgebra k g) (Φ : UnitAssociator k) :
    FormalDimod.{u, v, v} L Φ :=
  ⟨⟨(UniversalEnvelopingAlgebra k g)⟩, envDimod L⟩

namespace FormalDimod

variable {L : LieBialgebra k g} {Φ : UnitAssociator k}

noncomputable instance comonObj : ComonObj (envObj L Φ) where
  counit := constHom _ (isHom_counit L (ULift.moduleEquiv.{u, u, v} (R := k) (M :=
      k)).symm.toLinearMap)
  comul := constHom _ (isHom_comul L)
  counit_comul := hom_ext <| SeriesModule.hom_ext <| by
    change FormalHom.comp (FormalHom.rTensor (UniversalEnvelopingAlgebra k g) (const _)) (const
        (comul k g).toLinearMap) = const _
    rw [rTensor_const, const_comp_const, ← lidEquiv_symm_eq]
    rfl
  comul_counit := hom_ext <| SeriesModule.hom_ext <| by
    change FormalHom.comp (FormalHom.lTensor (UniversalEnvelopingAlgebra k g) (const _)) (const
        (comul k g).toLinearMap) = const _
    rw [lTensor_const, const_comp_const, ← ridEquiv_symm_eq]
    rfl
  comul_assoc := hom_ext <| SeriesModule.hom_ext <| by
    change FormalHom.comp (FormalHom.lTensor (UniversalEnvelopingAlgebra k g) (const (comul k
        g).toLinearMap)) (const (comul k g).toLinearMap) =
      FormalHom.comp (FormalHom.comp (Dimodule.assocSeries Φ.1 (envDimod L) (envDimod L)
        (envDimod L)) (FormalHom.rTensor (UniversalEnvelopingAlgebra k g) (const (comul k
            g).toLinearMap))) (const (comul k g).toLinearMap)
    rw [FormalHom.comp_assoc, comp_comul_assocSeries]

instance isCommComonObj : IsCommComonObj (envObj L Φ) where
  comul_comm := hom_ext <| SeriesModule.hom_ext <| comp_comul_braidSeries L

/-- The counit of the comonoid is the constant series of the counit of `U(g)`. -/
theorem series_counit :
    (ε[envObj L Φ]).hom.series =
      const ((ULift.moduleEquiv.{u, u, v} (R := k) (M := k)).symm.toLinearMap ∘ₗ (counit k
          g).toLinearMap) :=
  rfl

/-- The coproduct of the comonoid is the constant series of the coproduct of `U(g)`. -/
theorem series_comul : (Δ[envObj L Φ]).hom.series = const (comul k g).toLinearMap :=
  rfl

/-- In degree zero the deformed associativity constraint is the usual one. -/
theorem assocSeries_zero {A B C : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B]
    [Module k B] [AddCommGroup C] [Module k C] (a : Dimodule L A) (b : Dimodule L B)
    (c : Dimodule L C) :
    Dimodule.assocSeries Φ.1 a b c 0 = (TensorProduct.assoc k A B C).toLinearMap := by
  rw [Dimodule.assocSeries, Dimodule.assocEval, comp_zero_index, ofSeries_apply,
    Φ.2.coeff_zero_eval, const_zero, Module.End.one_eq_id, LinearMap.comp_id]

/-- In degree zero the inverse constraint is the usual inverse reassociation. -/
theorem assocInvSeries_zero {A B C : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B]
    [Module k B] [AddCommGroup C] [Module k C] (a : Dimodule L A) (b : Dimodule L B)
    (c : Dimodule L C) :
    Dimodule.assocInvSeries Φ.1 a b c 0 = (TensorProduct.assoc k A B C).symm.toLinearMap := by
  rw [Dimodule.assocInvSeries, comp_zero_index, ofSeries_apply, Φ.2.coeff_zero_eval, const_zero,
    Module.End.one_eq_id, LinearMap.id_comp]

/-- In degree zero the splitting map is doubling, reassociation and projection to the coinvariants.
-/
theorem split_zero_mk (M X Y : FormalDimod.{u, v, v} L Φ) [ComonObj M]
    (z : ((X ⊗ M) ⊗ Y).obj.carrier) :
    (Quantization.split (coinvariants L Φ) M X Y).series 0 (Submodule.Quotient.mk z) =
      Dimodule.projPair (X ⊗ M).dimod (M ⊗ Y).dimod
        (((X ◁ Δ[M]) ▷ Y ≫ (α_ X M M).inv ▷ Y ≫ (α_ (X ⊗ M) M Y).hom).hom.series 0 z) := by
  rw [Quantization.split, SeriesModule.series_comp, comp_zero_index]
  rfl

/-- Doubling `U(g)` between two objects is, in order zero, the doubling of plain modules. -/
theorem split_zero_env_mk (X Y : FormalDimod.{u, v, v} L Φ)
    (z : (X.obj.carrier ⊗[k] UniversalEnvelopingAlgebra k g) ⊗[k] Y.obj.carrier) :
    (Quantization.split (coinvariants L Φ) (envObj L Φ) X Y).series 0 (Submodule.Quotient.mk z) =
      splitEnv X.dimod Y.dimod z := by
  have h : (((X ◁ Δ[envObj L Φ]) ▷ Y) ≫ (α_ X (envObj L Φ) (envObj L Φ)).inv ▷ Y ≫
      (α_ (X ⊗ envObj L Φ) (envObj L Φ) Y).hom).hom.series 0 =
      (TensorProduct.assoc k (X.obj.carrier ⊗[k] (UniversalEnvelopingAlgebra k g))
          (UniversalEnvelopingAlgebra k g) Y.obj.carrier).toLinearMap ∘ₗ
        (TensorProduct.assoc k X.obj.carrier (UniversalEnvelopingAlgebra k g)
            (UniversalEnvelopingAlgebra k g)).symm.toLinearMap.rTensor Y.obj.carrier ∘ₗ
          ((comul k g).toLinearMap.lTensor X.obj.carrier).rTensor Y.obj.carrier := by
    have h₁ : ((X ◁ Δ[envObj L Φ]) ▷ Y).hom.series 0 =
        ((comul k g).toLinearMap.lTensor X.obj.carrier).rTensor Y.obj.carrier := rfl
    have h₂ : ((α_ X (envObj L Φ) (envObj L Φ)).inv ▷ Y).hom.series 0 =
        (Dimodule.assocInvSeries Φ.1 X.dimod (envDimod L) (envDimod L) 0).rTensor
          Y.obj.carrier := rfl
    have h₃ : (α_ (X ⊗ envObj L Φ) (envObj L Φ) Y).hom.hom.series 0 =
        Dimodule.assocSeries Φ.1 (X.dimod.tensor (envDimod L)) (envDimod L) Y.dimod 0 := rfl
    rw [hom_comp, hom_comp, SeriesModule.series_comp, SeriesModule.series_comp]
    erw [comp_zero_index, comp_zero_index, h₁, h₂, h₃, assocSeries_zero, assocInvSeries_zero]
    exact LinearMap.comp_assoc _ _ _
  refine Eq.trans (split_zero_mk (envObj L Φ) X Y z) ?_
  rw [h]
  rfl

/-- Doubling `U(g)` between two objects is an isomorphism on coinvariants. -/
instance isIso_split (X Y : FormalDimod.{u, v, v} L Φ) :
    IsIso (Quantization.split (coinvariants L Φ) (envObj L Φ) X Y) := by
  let s : ((X.obj.carrier ⊗[k] UniversalEnvelopingAlgebra k g) ⊗[k] Y.obj.carrier) ⧸
      ((X.dimod.tensor (envDimod L)).tensor Y.dimod).coinvSub →ₗ[k]
      ((X.obj.carrier ⊗[k] UniversalEnvelopingAlgebra k g) ⧸
          (X.dimod.tensor (envDimod L)).coinvSub) ⊗[k]
        ((UniversalEnvelopingAlgebra k g ⊗[k] Y.obj.carrier) ⧸
          ((envDimod L).tensor Y.dimod).coinvSub) :=
    (Quantization.split (coinvariants L Φ) (envObj L Φ) X Y).series 0
  refine SeriesModule.isIso_of_bijective _
    (bijective_of_comp_mkQ_eq_splitEnv X.dimod Y.dimod (s := s) (LinearMap.ext fun z => ?_))
  rw [LinearMap.comp_apply, Submodule.mkQ_apply]
  exact split_zero_env_mk X Y z

attribute [local instance] Functor.obj.instComonObj

/-- The coinvariants of `U(g)` are the ground ring. -/
noncomputable def coinvEnv (L : LieBialgebra k g) : ((UniversalEnvelopingAlgebra k g) ⧸ (envDimod
    L).coinvSub) ≃ₗ[k] k :=
  LinearEquiv.ofLinearMap
    ((envDimod L).coinvSub.liftQ (counit k g).toLinearMap (Dimodule.coinvSub_le fun x m => by
      simp [-UniversalEnvelopingAlgebra.ι_apply, UniversalEnvelopingAlgebra.hopfAlgebra.counit_ι]))
    ((envDimod L).coinvSub.mkQ ∘ₗ Algebra.linearMap k (UniversalEnvelopingAlgebra k g))
    (LinearMap.ext_ring (by simp))
    (Submodule.linearMap_qext _ <| LinearMap.ext fun m => by
      let q := (envDimod L).coinvSub.mkQ
      have key : ∀ a w : (UniversalEnvelopingAlgebra k g), q (a * w) =
          UniversalEnvelopingAlgebra.hopfAlgebra.counit k g a • q w :=
        fun a => by
          induction a using UniversalEnvelopingAlgebra.hopfAlgebra.induction k g with
          | hr r => intro w; rw [← Algebra.smul_def, map_smul, AlgHom.commutes,
              Algebra.algebraMap_self,
              RingHom.id_apply]
          | hι x =>
            intro w
            rw [UniversalEnvelopingAlgebra.hopfAlgebra.counit_ι, zero_smul]
            exact Dimodule.mk_act (envDimod L) x w
          | hmul a c ha hc =>
            intro w
            rw [mul_assoc, ha, hc, map_mul, smul_smul]
          | hadd a c ha hc => intro w; rw [add_mul, map_add, ha, hc, map_add, add_smul]
      change q (algebraMap k (UniversalEnvelopingAlgebra k g)
          (UniversalEnvelopingAlgebra.hopfAlgebra.counit k g m)) = q m
      rw [Algebra.algebraMap_eq_smul_one, map_smul, ← key, mul_one])

/-- The counit of the coinvariants of `U(g)` is invertible. -/
instance isIso_counit : IsIso ε[(coinvariants L Φ).obj (envObj L Φ)] := by
  refine SeriesModule.isIso_of_bijective _ ?_
  let s : ((UniversalEnvelopingAlgebra k g) ⧸ (envDimod L).coinvSub) →ₗ[k] ULift.{v} k :=
    (ε[(coinvariants L Φ).obj (envObj L Φ)]).series 0
  suffices h : s = (ULift.moduleEquiv.{u, u, v} (R := k) (M := k)).symm.toLinearMap ∘ₗ
      (coinvEnv L).toLinearMap by
    change Function.Bijective s
    rw [h]
    exact ((coinvEnv L).trans (ULift.moduleEquiv.{u, u, v} (R := k) (M := k)).symm).bijective
  refine Submodule.linearMap_qext _ (LinearMap.ext fun m => ?_)
  change ((coinvariants L Φ).map ε[envObj L Φ] ≫
    Functor.OplaxMonoidal.η (coinvariants L Φ)).series 0 (Submodule.Quotient.mk m) = _
  rw [SeriesModule.series_comp, comp_zero_index]
  rfl

end FormalDimod

end LieBialgebra
