/-
The enveloping algebra of a Lie bialgebra as a cocommutative comonoid of dimodules.
-/
import Canon.Algebra.Lie.UniversalEnveloping.HopfAlgebra
import Canon.Lemmas.Quantization.DrinfeldYetter.Tensor

/-!
# The enveloping algebra as a dimodule

For a Lie bialgebra `(g, δ)` the enveloping algebra is a dimodule with `g` acting by left
multiplication and with the coaction that kills `1`.  The coproduct and the counit of `U(g)` are
morphisms of dimodules, and the infinitesimal braiding kills the image of the coproduct.  A
morphism of Lie bialgebras induces a morphism of these dimodules.

## Main definitions

* `LieBialgebra.envDimod`: the dimodule `U(g)`.

## Main results

* `LieBialgebra.isHom_comul`, `LieBialgebra.isHom_counit`, `LieBialgebra.casimir_comul`,
  `LieBialgebra.isHom_envMap`.
-/

open TensorProduct
open UniversalEnvelopingAlgebra (ι)

universe u v v'

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace LieBialgebra

variable {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g]


/-- The cobracket is a cocycle for the adjoint action. -/
theorem cobracket_lie (L : LieBialgebra k g) (x y : g) :
    L.cobracket ⁅x, y⁆ = ⁅x, L.cobracket y⁆ - ⁅y, L.cobracket x⁆ := by
  have h := LinearMap.congr_fun (LinearMap.congr_fun (congrArg Subtype.val L.cocycle) x) y
  simp only [LieModule.Cohomology.d₁₂_apply_coe_apply_apply, ZeroMemClass.coe_zero,
    LinearMap.zero_apply] at h
  exact (sub_eq_zero.1 h).symm

/-- The action of `g` on `g ⊗ V` for an action on `V`. -/
noncomputable def tensorAct {V : Type*} [AddCommGroup V] [Module k V]
    (act : g →ₗ[k] Module.End k V) : g →ₗ[k] Module.End k (g ⊗[k] V) :=
  (LinearMap.rTensorHom V).comp (LieModule.toEnd k g g : g →ₗ⁅k⁆ Module.End k g).toLinearMap +
    (LinearMap.lTensorHom g).comp act

/-- On a pure tensor the action on `g ⊗ V` acts on each factor in turn. -/
@[simp]
theorem tensorAct_tmul {V : Type*} [AddCommGroup V] [Module k V]
    (act : g →ₗ[k] Module.End k V) (x a : g) (m : V) :
    tensorAct act x (a ⊗ₜ[k] m) = ⁅x, a⁆ ⊗ₜ[k] m + a ⊗ₜ[k] act x m := by
  simp [tensorAct]

variable (k g) in
/-- Left multiplication by `g` on `U(g)`. -/
noncomputable def envAct : g →ₗ[k] Module.End k (UniversalEnvelopingAlgebra k g) :=
  (LinearMap.mul k (UniversalEnvelopingAlgebra k g)).comp (ι k : g →ₗ⁅k⁆
      (UniversalEnvelopingAlgebra k g)).toLinearMap

/-- The action of `g` on `U(g)` is left multiplication. -/
@[simp]
theorem envAct_apply (x : g) (m : (UniversalEnvelopingAlgebra k g)) : envAct k g x m = ι k x * m :=
    rfl

/-- Left multiplication takes brackets to commutators. -/
theorem envAct_lie (x y : g) (m : (UniversalEnvelopingAlgebra k g)) :
    envAct k g ⁅x, y⁆ m = envAct k g x (envAct k g y m) - envAct k g y (envAct k g x m) := by
  simp [LieHom.map_lie, Ring.lie_def, sub_mul, mul_assoc]

/-- The action on `g ⊗ U(g)` differentiates the insertion of a tensor. -/
theorem tensorAct_insertAct (x : g) (t : g ⊗[k] g) (m : (UniversalEnvelopingAlgebra k g)) :
    tensorAct (envAct k g) x (insertAct (envAct k g) t m) =
      insertAct (envAct k g) ⁅x, t⁆ m + insertAct (envAct k g) t (envAct k g x m) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul p q =>
    rw [TensorProduct.LieModule.lie_tmul_right, map_add, LinearMap.add_apply, insertAct_tmul,
      insertAct_tmul, insertAct_tmul, insertAct_tmul, tensorAct_tmul, add_assoc, ← tmul_add,
      envAct_lie, sub_add_cancel]
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, lie_add, hs, ht]; abel

/-- The action of `x` on pairs of an element of `U(g)` and its coaction. -/
noncomputable def pairAct (L : LieBialgebra k g) (x : g) : Module.End k
    ((UniversalEnvelopingAlgebra k g) × (g ⊗[k] (UniversalEnvelopingAlgebra k g))) :=
  LinearMap.prod ((envAct k g x).comp (LinearMap.fst k (UniversalEnvelopingAlgebra k g) (g ⊗[k]
      (UniversalEnvelopingAlgebra k g))))
    ((tensorAct (envAct k g) x).comp (LinearMap.snd k (UniversalEnvelopingAlgebra k g) (g ⊗[k]
        (UniversalEnvelopingAlgebra k g))) +
      (insertAct (envAct k g) (L.cobracket x)).comp (LinearMap.fst k (UniversalEnvelopingAlgebra k
          g) (g ⊗[k] (UniversalEnvelopingAlgebra k g))))

/-- The action on pairs moves the first entry and feeds the cobracket into the second. -/
@[simp]
theorem pairAct_apply (L : LieBialgebra k g) (x : g) (m : (UniversalEnvelopingAlgebra k g)) (w : g
    ⊗[k] (UniversalEnvelopingAlgebra k g)) :
    pairAct L x (m, w) = (envAct k g x m,
      tensorAct (envAct k g) x w + insertAct (envAct k g) (L.cobracket x) m) := rfl

/-- The action on `g ⊗ U(g)` takes brackets to commutators. -/
theorem tensorAct_lie (x y : g) (z : g ⊗[k] (UniversalEnvelopingAlgebra k g)) :
    tensorAct (envAct k g) ⁅x, y⁆ z =
      tensorAct (envAct k g) x (tensorAct (envAct k g) y z) -
        tensorAct (envAct k g) y (tensorAct (envAct k g) x z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [tensorAct_tmul, map_add, lie_lie, sub_tmul, envAct_lie, tmul_sub]
    abel
  | add s t hs ht => simp only [map_add, hs, ht]; abel

/-- The pair of `u` and its coaction, as an action of `g`. -/
noncomputable def pairLieHom (L : LieBialgebra k g) :
    g →ₗ⁅k⁆ Module.End k ((UniversalEnvelopingAlgebra k g) × (g ⊗[k] (UniversalEnvelopingAlgebra k
        g))) where
  toFun := pairAct L
  map_add' x y := LinearMap.ext fun ⟨m, w⟩ => by
    simp only [LinearMap.add_apply, pairAct_apply, map_add, Prod.mk_add_mk]
    exact Prod.ext rfl (by dsimp only; abel)
  map_smul' c x := LinearMap.ext fun ⟨m, w⟩ => by
    simp only [LinearMap.smul_apply, RingHom.id_apply, pairAct_apply, map_smul, Prod.smul_mk,
      smul_add]
  map_lie' {x y} := LinearMap.ext fun ⟨m, w⟩ => by
    simp only [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, pairAct_apply,
      Prod.mk_sub_mk, tensorAct_lie, envAct_lie, map_add, tensorAct_insertAct, cobracket_lie,
      map_sub]
    exact Prod.ext rfl (by dsimp only; abel)

/-- The coaction on `U(g)`. -/
noncomputable def envCoact (L : LieBialgebra k g) : (UniversalEnvelopingAlgebra k g) →ₗ[k] g ⊗[k]
    (UniversalEnvelopingAlgebra k g) :=
  (LinearMap.snd k (UniversalEnvelopingAlgebra k g) (g ⊗[k] (UniversalEnvelopingAlgebra k g))).comp
    ((LinearMap.applyₗ ((1 : (UniversalEnvelopingAlgebra k g)), (0 : g ⊗[k]
        (UniversalEnvelopingAlgebra k g)))).comp
      (UniversalEnvelopingAlgebra.lift k (pairLieHom L)).toLinearMap)

/-- On pairs the enveloping algebra acts on first entries by multiplication. -/
theorem lift_pairLieHom_fst (L : LieBialgebra k g) (m : (UniversalEnvelopingAlgebra k g)) (z :
    (UniversalEnvelopingAlgebra k g) × (g ⊗[k] (UniversalEnvelopingAlgebra k g))) :
    (UniversalEnvelopingAlgebra.lift k (pairLieHom L) m z).1 = m * z.1 := by
  induction m using UniversalEnvelopingAlgebra.hopfAlgebra.induction k g generalizing z with
  | hr r => simp [Module.algebraMap_end_apply, Algebra.smul_def]
  | hι x => obtain ⟨a, b⟩ := z; simp [pairLieHom]
  | hmul a b ha hb => rw [map_mul, Module.End.mul_apply, ha, hb, mul_assoc]
  | hadd a b ha hb => rw [map_add, LinearMap.add_apply, Prod.fst_add, ha, hb, add_mul]

/-- The coaction on `U(g)` kills `1`. -/
theorem envCoact_one (L : LieBialgebra k g) : envCoact L 1 = 0 := by
  simp [envCoact]

/-- The coaction of `x m` is `x` acting on the coaction of `m` plus the cobracket of `x` inserted at
`m`. -/
theorem envCoact_ι_mul (L : LieBialgebra k g) (x : g) (m : (UniversalEnvelopingAlgebra k g)) :
    envCoact L (ι k x * m) = tensorAct (envAct k g) x (envCoact L m) +
      insertAct (envAct k g) (L.cobracket x) m := by
  have h := lift_pairLieHom_fst L m (1, 0)
  rw [mul_one] at h
  simp only [envCoact, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply, AlgHom.toLinearMap_apply,
    map_mul, Module.End.mul_apply, UniversalEnvelopingAlgebra.lift_ι_apply]
  obtain ⟨w, hw⟩ : ∃ w, UniversalEnvelopingAlgebra.lift k (pairLieHom L) m (1, 0) = (m, w) :=
    ⟨_, Prod.ext h rfl⟩
  change (pairAct L x (UniversalEnvelopingAlgebra.lift k (pairLieHom L) m (1, 0))).2 =
    tensorAct (envAct k g) x (UniversalEnvelopingAlgebra.lift k (pairLieHom L) m (1, 0)).2 + _
  rw [hw, pairAct_apply]

/-- On generators the coaction is the cobracket. -/
theorem envCoact_ι (L : LieBialgebra k g) (x : g) :
    envCoact L (ι k x) = (ι k : g →ₗ⁅k⁆ (UniversalEnvelopingAlgebra k g)).toLinearMap.lTensor g
        (L.cobracket x) := by
  rw [← mul_one (ι k x : (UniversalEnvelopingAlgebra k g)), envCoact_ι_mul, envCoact_one, map_zero,
      zero_add]
  induction L.cobracket x using TensorProduct.induction_on with
  | zero => simp
  | tmul p q => simp
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]

/-- The correction of the cobracket of `⁅x, a⁆` by `x ↦ t`. -/
noncomputable def adTo (t : g ⊗[k] g) : g →ₗ[k] g ⊗[k] g :=
  -(LinearMap.applyₗ t).comp (LieModule.toEnd k g (g ⊗[k] g) : g →ₗ⁅k⁆ _).toLinearMap

/-- The map `adTo t` sends `a` to the negative of `a` acting on `t`. -/
@[simp]
theorem adTo_apply (t : g ⊗[k] g) (a : g) : adTo t a = -⁅a, t⁆ := by
  simp [adTo]

/-- The terms of the coassociativity defect that are linear in the coaction. -/
noncomputable def defectMap (t : g ⊗[k] g) : g ⊗[k] (UniversalEnvelopingAlgebra k g) →ₗ[k] g ⊗[k]
    (g ⊗[k] (UniversalEnvelopingAlgebra k g)) :=
  (insertAct (envAct k g) t).lTensor g + insertAct (tensorAct (envAct k g)) t

/-- On a pure tensor the linear defect of coassociativity only sees the symmetric part of `t`. -/
theorem defectMap_tmul (t : g ⊗[k] g) (a : g) (m : (UniversalEnvelopingAlgebra k g)) :
    defectMap t (a ⊗ₜ[k] m) - TensorProduct.assoc k g g (UniversalEnvelopingAlgebra k g) ((-⁅a, t⁆)
        ⊗ₜ[k] m) -
        TensorProduct.leftComm k g g (UniversalEnvelopingAlgebra k g) (defectMap t (a ⊗ₜ[k] m)) =
      TensorProduct.assoc k g g (UniversalEnvelopingAlgebra k g)
        ((LieModule.toEnd k g g a).rTensor g (t + TensorProduct.comm k g g t) ⊗ₜ[k] m) := by
  induction t using TensorProduct.induction_on with
  | zero => simp [defectMap]
  | tmul p q =>
    have e : ⁅q, a⁆ = -⁅a, q⁆ := (lie_skew q a).symm
    simp only [defectMap, LinearMap.add_apply, LinearMap.lTensor_tmul, insertAct_tmul,
      tensorAct_tmul, TensorProduct.LieModule.lie_tmul_right, neg_add, add_tmul, map_add, neg_tmul,
      map_neg, tmul_add, TensorProduct.assoc_tmul, TensorProduct.leftComm_tmul,
      TensorProduct.comm_tmul, LinearMap.rTensor_tmul, LieModule.toEnd_apply_apply, e, tmul_neg]
    abel
  | add s t hs ht =>
    simp only [defectMap, map_add, LinearMap.lTensor_add, LinearMap.add_apply, lie_add, neg_add,
      add_tmul] at hs ht ⊢
    linear_combination (norm := abel) hs + ht

/-- For antisymmetric `t` the linear defect of coassociativity vanishes. -/
theorem defectMap_eq {t : g ⊗[k] g} (ht : TensorProduct.comm k g g t = -t) (z : g ⊗[k]
    (UniversalEnvelopingAlgebra k g)) :
    defectMap t z - TensorProduct.assoc k g g (UniversalEnvelopingAlgebra k g) ((adTo t).rTensor
        (UniversalEnvelopingAlgebra k g) z) -
      TensorProduct.leftComm k g g (UniversalEnvelopingAlgebra k g) (defectMap t z) = 0 := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a m =>
    rw [LinearMap.rTensor_tmul, adTo_apply, defectMap_tmul, ht, add_neg_cancel, map_zero, zero_tmul,
      map_zero]
  | add s t hs ht =>
    simp only [map_add] at hs ht ⊢
    linear_combination (norm := abel) hs + ht

/-- The action of a third tensor on `U(g)`, through its last factor. -/
noncomputable def insertAct₂ : g ⊗[k] (g ⊗[k] g) →ₗ[k] (UniversalEnvelopingAlgebra k g) →ₗ[k] g
    ⊗[k] (g ⊗[k] (UniversalEnvelopingAlgebra k g)) :=
  TensorProduct.lift (((LinearMap.llcomp k (UniversalEnvelopingAlgebra k g) (g ⊗[k]
      (UniversalEnvelopingAlgebra k g)) (g ⊗[k] (g ⊗[k] (UniversalEnvelopingAlgebra k g)))).comp
    (TensorProduct.mk k g (g ⊗[k] (UniversalEnvelopingAlgebra k g)))).compl₂ (insertAct (envAct k
        g)))

/-- On a pure tensor `insertAct₂` keeps the first factor and inserts the rest. -/
@[simp]
theorem insertAct₂_tmul (p : g) (t : g ⊗[k] g) (m : (UniversalEnvelopingAlgebra k g)) :
    insertAct₂ (p ⊗ₜ[k] t) m = p ⊗ₜ[k] insertAct (envAct k g) t m := by
  simp [insertAct₂]

/-- The coaction in the second factor commutes with the action up to an inserted cobracket. -/
theorem lTensor_envCoact_tensorAct (L : LieBialgebra k g) (x : g) (z : g ⊗[k]
    (UniversalEnvelopingAlgebra k g)) :
    (envCoact L).lTensor g (tensorAct (envAct k g) x z) =
      tensorAct (tensorAct (envAct k g)) x ((envCoact L).lTensor g z) +
        (insertAct (envAct k g) (L.cobracket x)).lTensor g z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a m =>
    simp only [tensorAct_tmul, map_add, LinearMap.lTensor_tmul, envAct_apply, envCoact_ι_mul,
      tmul_add]
    abel
  | add s t hs ht => simp only [map_add, hs, ht]; abel

/-- The coaction of an inserted tensor splits into the action and the iterated cobracket. -/
theorem lTensor_envCoact_insertAct (L : LieBialgebra k g) (t : g ⊗[k] g) (m :
    (UniversalEnvelopingAlgebra k g)) :
    (envCoact L).lTensor g (insertAct (envAct k g) t m) =
      insertAct (tensorAct (envAct k g)) t (envCoact L m) +
        insertAct₂ (L.cobracket.lTensor g t) m := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul p q =>
    simp only [insertAct_tmul, LinearMap.lTensor_tmul, envAct_apply, envCoact_ι_mul, tmul_add,
      insertAct₂_tmul]
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]; abel

/-- The cobracket in the first factor commutes with the action up to `adTo` of the cobracket. -/
theorem assoc_cobracket_tensorAct (L : LieBialgebra k g) (x : g) (z : g ⊗[k]
    (UniversalEnvelopingAlgebra k g)) :
    TensorProduct.assoc k g g (UniversalEnvelopingAlgebra k g) (L.cobracket.rTensor
        (UniversalEnvelopingAlgebra k g) (tensorAct (envAct k g) x z)) =
      tensorAct (tensorAct (envAct k g)) x
          (TensorProduct.assoc k g g (UniversalEnvelopingAlgebra k g) (L.cobracket.rTensor
              (UniversalEnvelopingAlgebra k g) z)) +
        TensorProduct.assoc k g g (UniversalEnvelopingAlgebra k g) ((adTo (L.cobracket x)).rTensor
            (UniversalEnvelopingAlgebra k g) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a m =>
    simp only [tensorAct_tmul, map_add, LinearMap.rTensor_tmul, cobracket_lie, adTo_apply]
    induction L.cobracket a using TensorProduct.induction_on with
    | zero => simp [neg_tmul]
    | tmul p q =>
      simp only [TensorProduct.LieModule.lie_tmul_right, sub_tmul, add_tmul, neg_tmul, map_add,
        map_sub, map_neg, TensorProduct.assoc_tmul, tensorAct_tmul, tmul_add]
      abel
    | add s t hs ht =>
      simp only [sub_tmul, add_tmul, neg_tmul, map_add, map_sub, map_neg, lie_add] at hs ht ⊢
      linear_combination (norm := abel) hs + ht
  | add s t hs ht => simp only [map_add, hs, ht]; abel

/-- The cobracket of the first factor of an inserted tensor is an insertion. -/
theorem assoc_cobracket_insertAct (L : LieBialgebra k g) (t : g ⊗[k] g) (m :
    (UniversalEnvelopingAlgebra k g)) :
    TensorProduct.assoc k g g (UniversalEnvelopingAlgebra k g) (L.cobracket.rTensor
        (UniversalEnvelopingAlgebra k g) (insertAct (envAct k g) t m)) =
      insertAct₂ (TensorProduct.assoc k g g g (L.cobracket.rTensor g t)) m := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul p q =>
    simp only [insertAct_tmul, LinearMap.rTensor_tmul]
    induction L.cobracket p using TensorProduct.induction_on with
    | zero => simp
    | tmul r s => simp
    | add s t hs ht => simp only [map_add, add_tmul, LinearMap.add_apply, hs, ht]
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]

/-- Exchanging the first two factors commutes with the action. -/
theorem leftComm_tensorAct (x : g) (y : g ⊗[k] (g ⊗[k] (UniversalEnvelopingAlgebra k g))) :
    TensorProduct.leftComm k g g (UniversalEnvelopingAlgebra k g) (tensorAct (tensorAct (envAct k
        g)) x y) =
      tensorAct (tensorAct (envAct k g)) x (TensorProduct.leftComm k g g
          (UniversalEnvelopingAlgebra k g) y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul a z =>
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul b m =>
      simp only [tensorAct_tmul, map_add, tmul_add, TensorProduct.leftComm_tmul]
      abel
    | add s t hs ht => simp only [tmul_add, map_add, hs, ht]
  | add s t hs ht => simp only [map_add, hs, ht]

/-- Exchanging the first two factors commutes with insertion. -/
theorem leftComm_insertAct₂ (T : g ⊗[k] (g ⊗[k] g)) (m : (UniversalEnvelopingAlgebra k g)) :
    TensorProduct.leftComm k g g (UniversalEnvelopingAlgebra k g) (insertAct₂ T m) =
      insertAct₂ (TensorProduct.leftComm k g g g T) m := by
  induction T using TensorProduct.induction_on with
  | zero => simp
  | tmul a z =>
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul b c => simp
    | add s t hs ht => simp only [tmul_add, map_add, LinearMap.add_apply, hs, ht]
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]

/-- Exchanging the first two of three factors is reassociation around an exchange. -/
theorem leftComm_eq_assoc (T : g ⊗[k] (g ⊗[k] g)) :
    TensorProduct.leftComm k g g g T = TensorProduct.assoc k g g g
      ((TensorProduct.comm k g g).toLinearMap.rTensor g
        ((TensorProduct.assoc k g g g).symm T)) := by
  induction T using TensorProduct.induction_on with
  | zero => simp
  | tmul a z =>
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul b c => simp
    | add s t hs ht => simp only [tmul_add, map_add, hs, ht]
  | add s t hs ht => simp only [map_add, hs, ht]

/-- The coaction on `U(g)` is coassociative up to the cobracket. -/
theorem envCoact_coassoc (L : LieBialgebra k g) (m : (UniversalEnvelopingAlgebra k g)) :
    (envCoact L).lTensor g (envCoact L m) =
      TensorProduct.assoc k g g (UniversalEnvelopingAlgebra k g) (L.cobracket.rTensor
          (UniversalEnvelopingAlgebra k g) (envCoact L m)) +
        TensorProduct.leftComm k g g (UniversalEnvelopingAlgebra k g) ((envCoact L).lTensor g
            (envCoact L m)) := by
  let E : (UniversalEnvelopingAlgebra k g) →ₗ[k] g ⊗[k] (g ⊗[k] (UniversalEnvelopingAlgebra k g)) :=
    (envCoact L).lTensor g ∘ₗ envCoact L -
      (TensorProduct.assoc k g g (UniversalEnvelopingAlgebra k g)).toLinearMap ∘ₗ
          L.cobracket.rTensor (UniversalEnvelopingAlgebra k g) ∘ₗ envCoact L -
      (TensorProduct.leftComm k g g (UniversalEnvelopingAlgebra k g)).toLinearMap ∘ₗ (envCoact
          L).lTensor g ∘ₗ envCoact L
  have hE : ∀ u, E u = (envCoact L).lTensor g (envCoact L u) -
      TensorProduct.assoc k g g (UniversalEnvelopingAlgebra k g) (L.cobracket.rTensor
          (UniversalEnvelopingAlgebra k g) (envCoact L u)) -
      TensorProduct.leftComm k g g (UniversalEnvelopingAlgebra k g) ((envCoact L).lTensor g
          (envCoact L u)) := fun _ => rfl
  have step : ∀ x u, E (ι k x * u) = tensorAct (tensorAct (envAct k g)) x (E u) := fun x u => by
    have h₁ := defectMap_eq (L.comm_cobracket x) (envCoact L u)
    have h₂ := congrArg (fun f => insertAct₂ (f x) u) L.coJacobi
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearEquiv.coe_coe, map_add,
      ← leftComm_eq_assoc] at h₂
    simp only [defectMap, LinearMap.add_apply, map_add] at h₁
    simp only [hE, envCoact_ι_mul, map_add, lTensor_envCoact_tensorAct, lTensor_envCoact_insertAct,
      assoc_cobracket_tensorAct, assoc_cobracket_insertAct, leftComm_tensorAct,
      leftComm_insertAct₂, map_sub]
    linear_combination (norm := abel) h₁ + h₂
  have key : ∀ a u : (UniversalEnvelopingAlgebra k g), E u = 0 → E (a * u) = 0 := fun a => by
    induction a using UniversalEnvelopingAlgebra.hopfAlgebra.induction k g with
    | hr r => intro u hu; rw [← Algebra.smul_def, map_smul, hu, smul_zero]
    | hι x => intro u hu; rw [step, hu, map_zero]
    | hmul a b ha hb => intro u hu; rw [mul_assoc]; exact ha _ (hb u hu)
    | hadd a b ha hb => intro u hu; rw [add_mul, map_add, ha u hu, hb u hu, add_zero]
  have h := key m 1 (by simp [hE, envCoact_one])
  rw [mul_one, hE, sub_sub, sub_eq_zero] at h
  exact h

/-- The dimodule `U(g)`. -/
noncomputable def envDimod (L : LieBialgebra k g) : Dimodule L (UniversalEnvelopingAlgebra k g)
    where
  act := envAct k g
  coact := envCoact L
  act_lie x y := LinearMap.ext fun m => envAct_lie x y m
  coact_act x := LinearMap.ext fun m => envCoact_ι_mul L x m
  coassoc := LinearMap.ext fun m => envCoact_coassoc L m

/-- The dimodule `U(g)` acts by left multiplication. -/
@[simp]
theorem envDimod_act (L : LieBialgebra k g) : (envDimod L).act = envAct k g := rfl

/-- The coaction of the dimodule `U(g)` is `envCoact`. -/
@[simp]
theorem envDimod_coact (L : LieBialgebra k g) : (envDimod L).coact = envCoact L := rfl

/-- A map out of `U(g)` that respects the actions and sends `1` to a vector killed by the
coaction is a morphism of dimodules. -/
theorem isHom_envDimod {V : Type*} [AddCommGroup V] [Module k V] {g' : Type v'} [LieRing g']
    [LieAlgebra k g'] {L : LieBialgebra k g} {L' : LieBialgebra k g'} {φ : g →ₗ[k] g'}
    {b : Dimodule L' V} (hφ : ∀ x y, φ ⁅x, y⁆ = ⁅φ x, φ y⁆)
    (hδ : TensorProduct.map φ φ ∘ₗ L.cobracket = L'.cobracket ∘ₗ φ)
    {h : (UniversalEnvelopingAlgebra k g) →ₗ[k] V} (hact : ∀ x u, h (ι k x * u) = b.act (φ x) (h u))
    (h1 : b.coact (h 1) = 0) : Dimodule.IsHom φ (envDimod L) b h where
  map_act x := LinearMap.ext fun u => hact x u
  map_coact := LinearMap.ext fun m => by
    let E : (UniversalEnvelopingAlgebra k g) →ₗ[k] g' ⊗[k] V := TensorProduct.map φ h ∘ₗ envCoact L
        - b.coact ∘ₗ h
    have hE : ∀ u, E u = TensorProduct.map φ h (envCoact L u) - b.coact (h u) := fun _ => rfl
    have hins : ∀ (t : g ⊗[k] g) (u : (UniversalEnvelopingAlgebra k g)), TensorProduct.map φ h
        (insertAct (envAct k g) t u) =
        insertAct b.act (TensorProduct.map φ φ t) (h u) := fun t u => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul p q => simp [hact, -UniversalEnvelopingAlgebra.ι_apply]
      | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
    have step : ∀ x u, E u = 0 → E (ι k x * u) = 0 := fun x u hu => by
      rw [hE, sub_eq_zero] at hu ⊢
      have hc := LinearMap.congr_fun (b.coact_act (φ x)) (h u)
      simp only [LinearMap.comp_apply, LinearMap.add_apply] at hc
      have hd : L'.cobracket (φ x) = TensorProduct.map φ φ (L.cobracket x) :=
        (LinearMap.congr_fun hδ x).symm
      rw [envCoact_ι_mul, map_add, hins, hact, hc, hd, ← hu]
      congr 1
      induction envCoact L u using TensorProduct.induction_on with
      | zero => simp
      | tmul a v =>
        simp only [tensorAct_tmul, map_add, TensorProduct.map_tmul, envAct_apply, hact, hφ,
          LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LieModule.toEnd_apply_apply]
      | add s t hs ht => simp only [map_add, hs, ht]; abel
    have key : ∀ a u : (UniversalEnvelopingAlgebra k g), E u = 0 → E (a * u) = 0 := fun a => by
      induction a using UniversalEnvelopingAlgebra.hopfAlgebra.induction k g with
      | hr r => intro u hu; rw [← Algebra.smul_def, map_smul, hu, smul_zero]
      | hι x => intro u hu; exact step x u hu
      | hmul a b ha hb => intro u hu; rw [mul_assoc]; exact ha _ (hb u hu)
      | hadd a b ha hb => intro u hu; rw [add_mul, map_add, ha u hu, hb u hu, add_zero]
    have h' := key m 1 (by simp [hE, envCoact_one, h1])
    rw [mul_one, hE, sub_eq_zero] at h'
    exact h'

/-- The coproduct of `U(g)` is a morphism of dimodules. -/
theorem isHom_comul (L : LieBialgebra k g) :
    Dimodule.IsHom LinearMap.id (envDimod L) ((envDimod L).tensor (envDimod L))
      (UniversalEnvelopingAlgebra.hopfAlgebra.comul k g).toLinearMap := by
  refine isHom_envDimod (fun _ _ => rfl) (by simp) (fun x u => ?_) ?_
  · rw [AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, map_mul,
      UniversalEnvelopingAlgebra.hopfAlgebra.comul_ι]
    induction UniversalEnvelopingAlgebra.hopfAlgebra.comul k g u using TensorProduct.induction_on
        with
    | zero => simp
    | tmul a b =>
      simp only [Dimodule.tensor, Dimodule.add_act, Dimodule.rTensor_act, Dimodule.lTensor_act,
        LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, envDimod_act,
        envAct_apply, LinearMap.id_apply, add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    | add s t hs ht => simp only [mul_add, map_add, hs, ht]
  · simp [Dimodule.tensor, Algebra.TensorProduct.one_def, Dimodule.rTensor_coact,
      Dimodule.lTensor_coact, envCoact_one]

/-- The counit of `U(g)`, into any copy of the ground ring with the zero structure, is a morphism
of dimodules. -/
theorem isHom_counit {V : Type*} [AddCommGroup V] [Module k V] (L : LieBialgebra k g)
    (e : k →ₗ[k] V) :
    Dimodule.IsHom LinearMap.id (envDimod L) (Dimodule.trivial L V)
      (e ∘ₗ (UniversalEnvelopingAlgebra.hopfAlgebra.counit k g).toLinearMap) := by
  refine isHom_envDimod (fun _ _ => rfl) (by simp) (fun x u => ?_) (by simp)
  rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul,
    UniversalEnvelopingAlgebra.hopfAlgebra.counit_ι]
  simp

/-- The infinitesimal braiding kills the image of the coproduct. -/
theorem casimir_comul (L : LieBialgebra k g) :
    Dimodule.casimir ((envDimod L).rTensor (UniversalEnvelopingAlgebra k g)) ((envDimod L).lTensor
        (UniversalEnvelopingAlgebra k g)) ∘ₗ
      (UniversalEnvelopingAlgebra.hopfAlgebra.comul k g).toLinearMap = 0 := by
  have hc := Dimodule.IsHom.comp (φ := LinearMap.id) (ψ := LinearMap.id)
    (Dimodule.isHom_casimir_add (Dimodule.commutes_rTensor_lTensor (envDimod L) (envDimod L)))
    (isHom_comul L)
  set T := Dimodule.casimir ((envDimod L).rTensor (UniversalEnvelopingAlgebra k g)) ((envDimod
      L).lTensor (UniversalEnvelopingAlgebra k g)) ∘ₗ
    (UniversalEnvelopingAlgebra.hopfAlgebra.comul k g).toLinearMap with hT
  have h1 : T 1 = 0 := by
    simp [hT, Dimodule.casimir, Dimodule.contract, Algebra.TensorProduct.one_def,
      Dimodule.rTensor_coact, Dimodule.lTensor_coact, envCoact_one]
  have key : ∀ a u : (UniversalEnvelopingAlgebra k g), T u = 0 → T (a * u) = 0 := fun a => by
    induction a using UniversalEnvelopingAlgebra.hopfAlgebra.induction k g with
    | hr r => intro u hu; rw [← Algebra.smul_def, map_smul, hu, smul_zero]
    | hι x =>
      intro u hu
      have e := LinearMap.congr_fun (hc.map_act x) u
      simp only [LinearMap.comp_apply, envDimod_act, envAct_apply] at e
      rw [e, hu, map_zero]
    | hmul a b ha hb => intro u hu; rw [mul_assoc]; exact ha _ (hb u hu)
    | hadd a b ha hb => intro u hu; rw [add_mul, map_add, ha u hu, hb u hu, add_zero]
  ext m
  simpa using key m 1 h1

/-- The map of enveloping algebras of a morphism of Lie algebras. -/
noncomputable def envMap {g' : Type v'} [LieRing g'] [LieAlgebra k g'] (f : g →ₗ⁅k⁆ g') :
    (UniversalEnvelopingAlgebra k g) →ₐ[k] UniversalEnvelopingAlgebra k g' :=
  UniversalEnvelopingAlgebra.lift k ((ι k).comp f)

/-- The induced map of enveloping algebras extends the map of Lie algebras. -/
@[simp]
theorem envMap_ι {g' : Type v'} [LieRing g'] [LieAlgebra k g'] (f : g →ₗ⁅k⁆ g') (x : g) :
    envMap f (ι k x) = ι k (f x) := by
  simp [envMap]

/-- A morphism of Lie bialgebras gives a morphism of the dimodules `U(g)`. -/
theorem isHom_envMap {g' : Type v'} [LieRing g'] [LieAlgebra k g'] {L : LieBialgebra k g}
    {L' : LieBialgebra k g'} (f : g →ₗ⁅k⁆ g')
    (hf : TensorProduct.map f.toLinearMap f.toLinearMap ∘ₗ L.cobracket =
      L'.cobracket ∘ₗ f.toLinearMap) :
    Dimodule.IsHom f.toLinearMap (envDimod L) (envDimod L') (envMap f).toLinearMap := by
  refine isHom_envDimod (fun x y => f.map_lie x y) hf (fun x u => ?_) (by simp [envCoact_one])
  simp [-UniversalEnvelopingAlgebra.ι_apply]

end LieBialgebra
