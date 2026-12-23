/-
Coinvariants of a tensor product with the enveloping algebra.
-/
import Canon.Lemmas.Quantization.DrinfeldYetter.Coinvariants
import Canon.Lemmas.Quantization.DrinfeldYetter.Enveloping

/-!
# Adaptedness of coinvariants to the enveloping algebra

For a dimodule `V` the coinvariants of `U(g) ⊗ V` and of `V ⊗ U(g)` are `V`, by `u ⊗ v ↦ S(u) v`.
Hence doubling the middle factor of `(X ⊗ U(g)) ⊗ Y` identifies its coinvariants with the tensor
product of those of `X ⊗ U(g)` and `U(g) ⊗ Y`.

## Main definitions

* `LieBialgebra.coinvEnvLeft`, `LieBialgebra.coinvEnvRight`: the two identifications.
* `LieBialgebra.splitEnv`: doubling the middle factor.

## Main results

* `LieBialgebra.bijective_of_comp_mkQ_eq_splitEnv`: doubling is bijective on coinvariants.
-/

open TensorProduct
open UniversalEnvelopingAlgebra (ι)
open UniversalEnvelopingAlgebra.hopfAlgebra (antipode comul counit)

universe u v v'

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace LieBialgebra

variable {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g]
  {L : LieBialgebra k g} {V : Type*} [AddCommGroup V] [Module k V]
  {W : Type*} [AddCommGroup W] [Module k W]


/-- The action of `U(g)` on a dimodule. -/
noncomputable def actLift (b : Dimodule L V) : (UniversalEnvelopingAlgebra k g) →ₐ[k] Module.End k
    V :=
  UniversalEnvelopingAlgebra.lift k
    { b.act with map_lie' := fun {x y} => by simp [Ring.lie_def, b.act_lie] }

/-- On a generator the extended action of the enveloping algebra is the action. -/
@[simp]
theorem actLift_ι (b : Dimodule L V) (x : g) : actLift b (ι k x) = b.act x :=
  UniversalEnvelopingAlgebra.lift_ι_apply _ _ _

/-- The action of `U(g)` on itself is left multiplication. -/
theorem actLift_envDimod (L : LieBialgebra k g) (m v : (UniversalEnvelopingAlgebra k g)) : actLift
    (envDimod L) m v = m * v := by
  induction m using UniversalEnvelopingAlgebra.hopfAlgebra.induction k g generalizing v with
  | hr r => simp [Module.algebraMap_end_apply, Algebra.smul_def]
  | hι x => rw [actLift_ι, envDimod_act, envAct_apply]
  | hmul a b ha hb => rw [map_mul, Module.End.mul_apply, ha, hb, mul_assoc]
  | hadd a b ha hb => rw [map_add, LinearMap.add_apply, ha, hb, add_mul]

/-- The map `u ⊗ v ↦ S(u) v`. -/
noncomputable def envTheta (b : Dimodule L V) : (UniversalEnvelopingAlgebra k g) ⊗[k] V →ₗ[k] V :=
  TensorProduct.lift ((actLift b).toLinearMap ∘ₗ antipode k g)

/-- On a pure tensor `envTheta` is the antipode of the first factor acting on the second. -/
@[simp]
theorem envTheta_tmul (b : Dimodule L V) (m : (UniversalEnvelopingAlgebra k g)) (v : V) :
    envTheta b (m ⊗ₜ[k] v) = actLift b (antipode k g m) v := rfl

/-- The map `u ⊗ v ↦ S(u) v` kills the coinvariant submodule of `U(g) ⊗ V`. -/
theorem coinvSub_le_ker_envTheta (b : Dimodule L V) :
    ((envDimod L).tensor b).coinvSub ≤ LinearMap.ker (envTheta b) :=
  Dimodule.coinvSub_le fun x z => by
    rw [LinearMap.mem_ker]
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul m v =>
      simp [Dimodule.tensor, UniversalEnvelopingAlgebra.hopfAlgebra.antipode_mul,
        UniversalEnvelopingAlgebra.hopfAlgebra.antipode_ι, -UniversalEnvelopingAlgebra.ι_apply]
    | add s t hs ht => rw [map_add, map_add, hs, ht, add_zero]

/-- In the coinvariants of `U(g) ⊗ V` a factor moves to the other side through the antipode. -/
theorem mk_mul_tmul (b : Dimodule L V) (m w : (UniversalEnvelopingAlgebra k g)) (v : V) :
    (Submodule.Quotient.mk ((m * w) ⊗ₜ[k] v) :
        ((UniversalEnvelopingAlgebra k g) ⊗[k] V) ⧸ ((envDimod L).tensor b).coinvSub) =
      Submodule.Quotient.mk (w ⊗ₜ[k] actLift b (antipode k g m) v) := by
  induction m using UniversalEnvelopingAlgebra.hopfAlgebra.induction k g generalizing w v with
  | hr r =>
    rw [← Algebra.smul_def, Algebra.algebraMap_eq_smul_one r, map_smul,
      UniversalEnvelopingAlgebra.hopfAlgebra.antipode_one, map_smul, map_one, LinearMap.smul_apply,
      Module.End.one_apply, ← TensorProduct.smul_tmul' r w v, tmul_smul]
  | hι x =>
    have h := Dimodule.mk_act ((envDimod L).tensor b) x (w ⊗ₜ[k] v)
    simp only [Dimodule.tensor, Dimodule.add_act, LinearMap.add_apply, Dimodule.rTensor_act,
      Dimodule.lTensor_act, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, envDimod_act,
      envAct_apply, Submodule.Quotient.mk_add] at h
    rw [UniversalEnvelopingAlgebra.hopfAlgebra.antipode_ι, map_neg, actLift_ι, LinearMap.neg_apply,
      tmul_neg, Submodule.Quotient.mk_neg]
    exact eq_neg_of_add_eq_zero_left h
  | hmul a c ha hc =>
    rw [mul_assoc, ha, hc, UniversalEnvelopingAlgebra.hopfAlgebra.antipode_mul, map_mul,
      Module.End.mul_apply]
  | hadd a c ha hc =>
    rw [add_mul, add_tmul, Submodule.Quotient.mk_add, ha, hc, map_add, map_add, LinearMap.add_apply,
      tmul_add, Submodule.Quotient.mk_add]

/-- The coinvariants of `U(g) ⊗ V` are `V`. -/
noncomputable def coinvEnvLeft (b : Dimodule L V) :
    (((UniversalEnvelopingAlgebra k g) ⊗[k] V) ⧸ ((envDimod L).tensor b).coinvSub) ≃ₗ[k] V :=
  LinearEquiv.ofLinearMap
    (((envDimod L).tensor b).coinvSub.liftQ (envTheta b) (coinvSub_le_ker_envTheta b))
    (((envDimod L).tensor b).coinvSub.mkQ ∘ₗ TensorProduct.mk k (UniversalEnvelopingAlgebra k g) V
        1)
    (LinearMap.ext fun v => by
      simp [UniversalEnvelopingAlgebra.hopfAlgebra.antipode_one])
    (Submodule.linearMap_qext _ (TensorProduct.ext' fun m v => by
      have h := mk_mul_tmul b m 1 v
      rw [mul_one] at h
      exact h.symm))

/-- The identification of the coinvariants of `U(g) ⊗ V` sends the class of `u ⊗ v` to `S(u) v`. -/
@[simp]
theorem coinvEnvLeft_mk (b : Dimodule L V) (m : (UniversalEnvelopingAlgebra k g)) (v : V) :
    coinvEnvLeft b (Submodule.Quotient.mk (m ⊗ₜ[k] v)) = actLift b (antipode k g m) v := rfl

/-- The inverse identification sends `v` to the class of `1 ⊗ v`. -/
@[simp]
theorem coinvEnvLeft_symm_apply (b : Dimodule L V) (v : V) :
    (coinvEnvLeft b).symm v = Submodule.Quotient.mk ((1 : (UniversalEnvelopingAlgebra k g)) ⊗ₜ[k]
        v) := rfl

/-- The coinvariants of `V ⊗ U(g)` are `V`. -/
noncomputable def coinvEnvRight (a : Dimodule L V) :
    ((V ⊗[k] (UniversalEnvelopingAlgebra k g)) ⧸ (a.tensor (envDimod L)).coinvSub) ≃ₗ[k] V :=
  LinearEquiv.ofLinearMap (Dimodule.isHom_comm_tensor a (envDimod L)).coinvMap
      (Dimodule.isHom_comm_tensor (envDimod L) a).coinvMap
      (Submodule.linearMap_qext _ (TensorProduct.ext' fun _ _ => rfl))
      (Submodule.linearMap_qext _ (TensorProduct.ext' fun _ _ => rfl)) ≪≫ₗ
    coinvEnvLeft a

/-- The identification of the coinvariants of `V ⊗ U(g)` sends the class of `v ⊗ u` to `S(u) v`. -/
@[simp]
theorem coinvEnvRight_mk (a : Dimodule L V) (v : V) (m : (UniversalEnvelopingAlgebra k g)) :
    coinvEnvRight a (Submodule.Quotient.mk (v ⊗ₜ[k] m)) = actLift a (antipode k g m) v := rfl

/-- The inverse identification sends `v` to the class of `v ⊗ 1`. -/
@[simp]
theorem coinvEnvRight_symm_apply (a : Dimodule L V) (v : V) :
    (coinvEnvRight a).symm v = Submodule.Quotient.mk (v ⊗ₜ[k] (1 : (UniversalEnvelopingAlgebra k
        g))) := rfl

/-- In the coinvariants of `(X ⊗ U(g)) ⊗ Y` every element comes from the middle factor `1`. -/
theorem exists_tmul_one_tmul (a : Dimodule L V) (b : Dimodule L W)
    (z : ((V ⊗[k] (UniversalEnvelopingAlgebra k g)) ⊗[k] W) ⧸ ((a.tensor (envDimod L)).tensor
        b).coinvSub) :
    ∃ t : V ⊗[k] W, Submodule.Quotient.mk
      (((TensorProduct.mk k V (UniversalEnvelopingAlgebra k g)).flip 1).rTensor W t) = z := by
  let q := ((a.tensor (envDimod L)).tensor b).coinvSub.mkQ
  let r := q ∘ₗ ((TensorProduct.mk k V (UniversalEnvelopingAlgebra k g)).flip 1).rTensor W
  suffices h : ∀ (v : V) (m : (UniversalEnvelopingAlgebra k g)) (y : W),
      q ((v ⊗ₜ[k] m) ⊗ₜ[k] y) ∈ LinearMap.range r by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    change Submodule.Quotient.mk z ∈ LinearMap.range r
    induction z using TensorProduct.induction_on with
    | zero => exact Submodule.zero_mem _
    | tmul p y =>
      induction p using TensorProduct.induction_on with
      | zero => rw [zero_tmul]; exact Submodule.zero_mem _
      | tmul v m => exact h v m y
      | add s t hs ht => rw [add_tmul, Submodule.Quotient.mk_add]; exact Submodule.add_mem _ hs ht
    | add s t hs ht => rw [Submodule.Quotient.mk_add]; exact Submodule.add_mem _ hs ht
  suffices key : ∀ m w : (UniversalEnvelopingAlgebra k g),
      (∀ v y, q ((v ⊗ₜ[k] w) ⊗ₜ[k] y) ∈ LinearMap.range r) →
        ∀ v y, q ((v ⊗ₜ[k] (m * w)) ⊗ₜ[k] y) ∈ LinearMap.range r by
    intro v m y
    have hm := key m 1 (fun v y => ⟨v ⊗ₜ[k] y, rfl⟩) v y
    rwa [mul_one] at hm
  intro m
  induction m using UniversalEnvelopingAlgebra.hopfAlgebra.induction k g with
  | hr c =>
    intro w hw v y
    rw [← Algebra.smul_def, tmul_smul, ← TensorProduct.smul_tmul', map_smul]
    exact Submodule.smul_mem _ _ (hw v y)
  | hι x =>
    intro w hw v y
    have hz : ((a.tensor (envDimod L)).tensor b).act x ((v ⊗ₜ[k] w) ⊗ₜ[k] y) =
        (a.act x v ⊗ₜ[k] w) ⊗ₜ[k] y + (v ⊗ₜ[k] (ι k x * w)) ⊗ₜ[k] y +
          (v ⊗ₜ[k] w) ⊗ₜ[k] b.act x y := by
      simp [Dimodule.tensor, -UniversalEnvelopingAlgebra.ι_apply]
    have h : q (((a.tensor (envDimod L)).tensor b).act x ((v ⊗ₜ[k] w) ⊗ₜ[k] y)) = 0 :=
      Dimodule.mk_act _ x _
    rw [hz, map_add, map_add] at h
    have e := eq_neg_of_add_eq_zero_left h
    rw [add_comm] at e
    rw [eq_sub_of_add_eq e]
    exact Submodule.sub_mem _ (Submodule.neg_mem _ (hw v _)) (hw _ y)
  | hmul p p' hp hp' =>
    intro w hw v y
    rw [mul_assoc]
    exact hp _ (hp' w hw) v y
  | hadd p p' hp hp' =>
    intro w hw v y
    rw [add_mul, tmul_add, add_tmul, map_add]
    exact Submodule.add_mem _ (hp w hw v y) (hp' w hw v y)

/-- Doubling the middle factor, followed by the projections to the coinvariants. -/
noncomputable def splitEnv (a : Dimodule L V) (b : Dimodule L W) :
    (V ⊗[k] (UniversalEnvelopingAlgebra k g)) ⊗[k] W →ₗ[k]
      ((V ⊗[k] (UniversalEnvelopingAlgebra k g)) ⧸ (a.tensor (envDimod L)).coinvSub) ⊗[k]
        (((UniversalEnvelopingAlgebra k g) ⊗[k] W) ⧸ ((envDimod L).tensor b).coinvSub) :=
  Dimodule.projPair (a.tensor (envDimod L)) ((envDimod L).tensor b) ∘ₗ
    (TensorProduct.assoc k (V ⊗[k] (UniversalEnvelopingAlgebra k g)) (UniversalEnvelopingAlgebra k
        g) W).toLinearMap ∘ₗ
      (TensorProduct.assoc k V (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k
          g)).symm.toLinearMap.rTensor W ∘ₗ
        ((comul k g).toLinearMap.lTensor V).rTensor W

/-- Doubling `1` in the middle factor gives the tensor product of the two classes with `1`. -/
@[simp]
theorem splitEnv_tmul_one (a : Dimodule L V) (b : Dimodule L W) (v : V) (y : W) :
    splitEnv a b ((v ⊗ₜ[k] (1 : (UniversalEnvelopingAlgebra k g))) ⊗ₜ[k] y) =
      Submodule.Quotient.mk (v ⊗ₜ[k] (1 : (UniversalEnvelopingAlgebra k g))) ⊗ₜ[k]
        Submodule.Quotient.mk ((1 : (UniversalEnvelopingAlgebra k g)) ⊗ₜ[k] y) := by
  simp [splitEnv, Dimodule.projPair, Algebra.TensorProduct.one_def]

/-- A map of coinvariants given by doubling the middle factor is bijective. -/
theorem bijective_of_comp_mkQ_eq_splitEnv (a : Dimodule L V) (b : Dimodule L W)
    {s : ((V ⊗[k] (UniversalEnvelopingAlgebra k g)) ⊗[k] W) ⧸ ((a.tensor (envDimod L)).tensor
        b).coinvSub →ₗ[k]
      ((V ⊗[k] (UniversalEnvelopingAlgebra k g)) ⧸ (a.tensor (envDimod L)).coinvSub) ⊗[k]
        (((UniversalEnvelopingAlgebra k g) ⊗[k] W) ⧸ ((envDimod L).tensor b).coinvSub)}
    (hs : s ∘ₗ ((a.tensor (envDimod L)).tensor b).coinvSub.mkQ = splitEnv a b) :
    Function.Bijective s := by
  let r := ((a.tensor (envDimod L)).tensor b).coinvSub.mkQ ∘ₗ
    ((TensorProduct.mk k V (UniversalEnvelopingAlgebra k g)).flip 1).rTensor W
  have hr : s ∘ₗ r =
      (TensorProduct.congr (coinvEnvRight a).symm (coinvEnvLeft b).symm).toLinearMap := by
    rw [← LinearMap.comp_assoc, hs]
    exact TensorProduct.ext' fun v y => by simp
  have hb : Function.Bijective (s ∘ₗ r) := by
    rw [hr]
    exact LinearEquiv.bijective _
  rw [LinearMap.coe_comp] at hb
  exact ⟨hb.injective.of_comp_right (fun z => exists_tmul_one_tmul a b z),
    hb.surjective.of_comp⟩

/-- The antipode of `U(g)` is involutive. -/
theorem antipode_antipode (m : (UniversalEnvelopingAlgebra k g)) : antipode k g (antipode k g m) =
    m := by
  induction m using UniversalEnvelopingAlgebra.hopfAlgebra.induction k g with
  | hr r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul,
      UniversalEnvelopingAlgebra.hopfAlgebra.antipode_one,
      UniversalEnvelopingAlgebra.hopfAlgebra.antipode_one]
  | hι x => simp [UniversalEnvelopingAlgebra.hopfAlgebra.antipode_ι,
      -UniversalEnvelopingAlgebra.ι_apply]
  | hmul a b ha hb =>
    rw [UniversalEnvelopingAlgebra.hopfAlgebra.antipode_mul,
      UniversalEnvelopingAlgebra.hopfAlgebra.antipode_mul, ha, hb]
  | hadd a b ha hb => rw [map_add, map_add, ha, hb]

/-- The map of enveloping algebras of a morphism of Lie algebras commutes with the antipodes. -/
theorem antipode_envMap {g' : Type v'} [LieRing g'] [LieAlgebra k g'] (f : g →ₗ⁅k⁆ g') (m :
    (UniversalEnvelopingAlgebra k g)) :
    antipode k g' (envMap f m) = envMap f (antipode k g m) := by
  induction m using UniversalEnvelopingAlgebra.hopfAlgebra.induction k g with
  | hr r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, map_smul, map_one,
      UniversalEnvelopingAlgebra.hopfAlgebra.antipode_one,
      UniversalEnvelopingAlgebra.hopfAlgebra.antipode_one, map_smul, map_one]
  | hι x => simp [UniversalEnvelopingAlgebra.hopfAlgebra.antipode_ι,
      -UniversalEnvelopingAlgebra.ι_apply]
  | hmul a b ha hb =>
    rw [map_mul, UniversalEnvelopingAlgebra.hopfAlgebra.antipode_mul, ha, hb,
      UniversalEnvelopingAlgebra.hopfAlgebra.antipode_mul, map_mul]
  | hadd a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]

/-- The coproduct of `U(g)` is cocommutative. -/
theorem comm_comp_comul :
    (TensorProduct.comm k (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k
        g)).toLinearMap ∘ₗ (comul k g).toLinearMap =
      (comul k g).toLinearMap := by
  have h : (Algebra.TensorProduct.comm k (UniversalEnvelopingAlgebra k g)
      (UniversalEnvelopingAlgebra k g)).toAlgHom.comp (comul k g) = comul k g :=
    UniversalEnvelopingAlgebra.hopfAlgebra.algHom_ext k g fun x => by
      simp [UniversalEnvelopingAlgebra.hopfAlgebra.comul_ι, add_comm,
        -UniversalEnvelopingAlgebra.ι_apply]
  exact LinearMap.ext fun m => DFunLike.congr_fun h m

end LieBialgebra
