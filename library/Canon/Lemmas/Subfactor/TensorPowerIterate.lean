import Canon.Lemmas.Subfactor.BimoduleTensorPower
import Canon.Lemmas.Subfactor.BimoduleClasses
import Canon.Subfactor.BimodCat
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Tensor powers over a subalgebra as iterated tensor products of bimodules

For a subalgebra `N` of a complex algebra `M` there are two ways to form `M ⊗_N ⋯ ⊗_N M`: the
tensor power `Subfactor.TensorPowerSucc N k`, a quotient of the tensor product over `ℂ` of
`k + 1` copies of `M`, and the iterated tensor product of bimodules `M ⊗ (M ⊗ (⋯ ⊗ M))` in the
monoidal category `Subfactor.BimodCatB ℂ N`. This file shows that they are isomorphic bimodules
over `N`, by adding a factor on the left; `Subfactor.bimodTensor.powerSuccEquiv` adds one on the
right.

## Main definitions

* `Subfactor.powerBimod N k`: the tensor power with `k + 1` factors as an object of the category
  of bimodules over `N`.
* `Subfactor.TensorPowerSucc.cons N k x`: the map `[t] ↦ [x ⊗ t]` that adds a factor.
* `Subfactor.powerBimod.consIso N k`: the isomorphism `M ⊗_N M_{k+1} ≅ M_{k+2}`.

## Main statements

* `Subfactor.powerBimod.nonempty_iterate_iso`: the iterated tensor product of `a + 1` copies of
  the bimodule `M` is isomorphic to the tensor power with `a + 1` factors.
* `Subfactor.powerBimod.exists_mono_iterate`: every iterated tensor product, the unit bimodule
  `N` included, embeds in a tensor power.
-/

open CategoryTheory TensorProduct MulOpposite ModuleCat.Algebra MonoidalCategory

universe u

namespace Subfactor

variable {M : Type u} [Ring M] [Algebra ℂ M] (N : Subalgebra ℂ M)

/-- The tensor power `M ⊗_N ⋯ ⊗_N M` with `k + 1` factors as a bimodule over `N`. -/
noncomputable def powerBimod (k : ℕ) : BimodCatB ℂ N :=
  ModuleCat.of (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N k)

namespace powerBimod

/-- The identification of the tensor power with the underlying additive group of the
bimodule. -/
noncomputable def equiv (k : ℕ) : TensorPowerSucc N k ≃+ (powerBimod N k).toModuleCat :=
  AddEquiv.refl _

/-- The identification respects the action of the enveloping algebra of `N`. -/
theorem smul_equiv (k : ℕ) (e : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (t : TensorPowerSucc N k) :
    e • equiv N k t = equiv N k (e • t) := rfl

/-- The identification respects the action of the complex numbers. -/
theorem equiv_base_smul (k : ℕ) (c : ℂ) (t : TensorPowerSucc N k) :
    equiv N k (c • t) = c • equiv N k t := by
  rw [bimodTensor.base_smul_def, smul_equiv, algebraMap_smul]

end powerBimod

namespace TensorPowerSucc

/-- The multilinear map `m ↦ [m 0 ⊗ ⋯ ⊗ m k]` onto the classes of pure tensors. -/
noncomputable def mkMulti (k : ℕ) :
    MultilinearMap ℂ (fun _ : Fin (k + 1) => M) (TensorPowerSucc N k) :=
  ((TensorPowerSucc.mk N k).restrictScalars ℂ).compMultilinearMap
    (show MultilinearMap ℂ (fun _ : Fin (k + 1) => M) (FreePower M k) from PiTensorProduct.tprod ℂ)

/-- The value of `mkMulti` is the class of the pure tensor. -/
theorem mkMulti_apply (k : ℕ) (m : Fin (k + 1) → M) :
    mkMulti N k m = TensorPowerSucc.mk N k (FreePower.tprod k m) := rfl

/-- With a new first factor `x` the classes of pure tensors still satisfy the relations over
`N`. -/
theorem cons_balanced (k : ℕ) (x : M) (m : Fin (k + 1) → M) (i : Fin k) (n : N) :
    (mkMulti N (k + 1)).curryLeft x (Function.update m i.castSucc (m i.castSucc * n)) =
      (mkMulti N (k + 1)).curryLeft x (Function.update m i.succ (n * m i.succ)) := by
  rw [MultilinearMap.curryLeft_apply, MultilinearMap.curryLeft_apply, Fin.cons_update,
    Fin.cons_update, mkMulti_apply, mkMulti_apply]
  have key := mk_tprod_update_mul N (k + 1) (Fin.cons x m : Fin (k + 2) → M) i.succ n
  rw [Fin.castSucc_succ] at *
  simpa using key

/-- The map `[t] ↦ [x ⊗ t]` from the tensor power with `k + 1` factors to the one with `k + 2`
factors. -/
noncomputable def cons (k : ℕ) (x : M) : TensorPowerSucc N k →ₗ[ℂ] TensorPowerSucc N (k + 1) :=
  lift N k ((mkMulti N (k + 1)).curryLeft x) (cons_balanced N k x)

/-- The map `cons` on the class of a pure tensor. -/
theorem cons_mk_tprod (k : ℕ) (x : M) (m : Fin (k + 1) → M) :
    cons N k x (TensorPowerSucc.mk N k (FreePower.tprod k m)) =
      TensorPowerSucc.mk N (k + 1) (FreePower.tprod (k + 1) (Fin.cons x m)) :=
  lift_mk_tprod N k _ _ m

/-- The map `cons` is additive in the new factor. -/
theorem cons_add (k : ℕ) (x x' : M) (t : TensorPowerSucc N k) :
    cons N k (x + x') t = cons N k x t + cons N k x' t := by
  induction t using TensorPowerSucc.induction_on with
  | tprod m =>
    rw [cons_mk_tprod, cons_mk_tprod, cons_mk_tprod, ← mkMulti_apply, ← mkMulti_apply,
      ← mkMulti_apply]
    have h := (mkMulti N (k + 1)).map_update_add (Fin.cons x m : Fin (k + 2) → M) 0 x x'
    simpa using h
  | add s t hs ht => rw [map_add, map_add, map_add, hs, ht]; abel

/-- The map `cons` is homogeneous in the new factor. -/
theorem cons_smul (k : ℕ) (c : ℂ) (x : M) (t : TensorPowerSucc N k) :
    cons N k (c • x) t = c • cons N k x t := by
  induction t using TensorPowerSucc.induction_on with
  | tprod m =>
    rw [cons_mk_tprod, cons_mk_tprod, ← mkMulti_apply, ← mkMulti_apply]
    have h := (mkMulti N (k + 1)).map_update_smul (Fin.cons x m : Fin (k + 2) → M) 0 c x
    simpa using h
  | add s t hs ht => rw [map_add, map_add, hs, ht, smul_add]

/-- The relation over `N` between the new factor and the old ones. -/
theorem cons_mul (k : ℕ) (x : M) (n : N) (t : TensorPowerSucc N k) :
    cons N k (x * n) t = cons N k x (((n : M) ⊗ₜ[ℂ] op (1 : M)) • t) := by
  induction t using TensorPowerSucc.induction_on with
  | tprod m =>
    rw [tmul_one_smul_mk_tprod, cons_mk_tprod, cons_mk_tprod]
    have key := mk_tprod_update_mul N (k + 1) (Fin.cons x m : Fin (k + 2) → M) 0 n
    rw [Fin.cons_update]
    simpa using key
  | add s t hs ht => rw [map_add, smul_add, map_add, hs, ht]

end TensorPowerSucc

namespace bimodTensor

/-- The bilinear map `(x, [t]) ↦ [x ⊗ t]`. -/
noncomputable def consAux (k : ℕ) :
    algBimod N.val N.val →ₗ[ℂ] (powerBimod N k).toModuleCat →ₗ[ℂ] TensorPowerSucc N (k + 1) :=
  LinearMap.mk₂ ℂ
    (fun x t => TensorPowerSucc.cons N k ((algBimod.equiv N.val N.val).symm x)
      ((powerBimod.equiv N k).symm t))
    (fun x x' t => by rw [map_add, TensorPowerSucc.cons_add])
    (fun c x t => by rw [algBimod.equiv_symm_base_smul, TensorPowerSucc.cons_smul])
    (fun x t t' => by rw [map_add, map_add])
    (fun c x t => by
      obtain ⟨t, rfl⟩ := (powerBimod.equiv N k).surjective t
      rw [← powerBimod.equiv_base_smul, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply,
        map_smul])

/-- The value of `consAux`. -/
theorem consAux_apply (k : ℕ) (x : M) (t : TensorPowerSucc N k) :
    consAux N k (algBimod.equiv N.val N.val x) (powerBimod.equiv N k t) =
      TensorPowerSucc.cons N k x t := rfl

/-- The map `consAux` is balanced over `N`. -/
theorem consAux_balanced (k : ℕ) (x : algBimod N.val N.val) (n : N)
    (t : (powerBimod N k).toModuleCat) :
    consAux N k (((1 : N) ⊗ₜ[ℂ] op n) • x) t =
      consAux N k x ((n ⊗ₜ[ℂ] (1 : (↥N)ᵐᵒᵖ)) • t) := by
  obtain ⟨x, rfl⟩ := (algBimod.equiv N.val N.val).surjective x
  obtain ⟨t, rfl⟩ := (powerBimod.equiv N k).surjective t
  rw [algBimod.smul_equiv, powerBimod.smul_equiv, consAux_apply, consAux_apply, map_one, one_mul]
  exact TensorPowerSucc.cons_mul N k x n t

/-- The multilinear map `m ↦ [m 0 ⊗ [m 1 ⊗ ⋯ ⊗ m (k + 1)]]`. -/
noncomputable def unconsAux (k : ℕ) : MultilinearMap ℂ (fun _ : Fin (k + 2) => M)
    (bimodTensor (algBimod N.val N.val) (powerBimod N k).toModuleCat) where
  toFun m := tmul (algBimod.equiv N.val N.val (m 0))
    (powerBimod.equiv N k (TensorPowerSucc.mkMulti N k (Fin.tail m)))
  map_update_add' := by
    intro inst m i x y
    obtain rfl : inst = instDecidableEqFin _ := Subsingleton.elim _ _
    induction i using Fin.cases with
    | zero => simp [add_tmul]
    | succ j =>
      have h0 : ∀ v, Function.update m j.succ v 0 = m 0 := fun v =>
        Function.update_of_ne (Fin.succ_ne_zero j).symm v m
      simp [Fin.tail_update_succ, tmul_add, h0]
  map_update_smul' := by
    intro inst m i c x
    obtain rfl : inst = instDecidableEqFin _ := Subsingleton.elim _ _
    induction i using Fin.cases with
    | zero => simp [algBimod.equiv_base_smul, base_smul_tmul]
    | succ j =>
      have h0 : ∀ v, Function.update m j.succ v 0 = m 0 := fun v =>
        Function.update_of_ne (Fin.succ_ne_zero j).symm v m
      simp [Fin.tail_update_succ, powerBimod.equiv_base_smul, tmul_base_smul, h0]

/-- The value of `unconsAux`. -/
theorem unconsAux_apply (k : ℕ) (m : Fin (k + 2) → M) :
    unconsAux N k m = tmul (algBimod.equiv N.val N.val (m 0))
      (powerBimod.equiv N k (TensorPowerSucc.mk N k (FreePower.tprod k (Fin.tail m)))) := rfl

/-- The map `unconsAux` takes the same value on the two sides of every relation over `N`. -/
theorem unconsAux_balanced (k : ℕ) (m : Fin (k + 2) → M) (i : Fin (k + 1)) (n : N) :
    unconsAux N k (Function.update m i.castSucc (m i.castSucc * n)) =
      unconsAux N k (Function.update m i.succ (n * m i.succ)) := by
  induction i using Fin.cases with
  | zero =>
    rw [unconsAux_apply, unconsAux_apply]
    have key := tmul_balanced (A := N) (C := N) (algBimod.equiv N.val N.val (m 0)) n
      (powerBimod.equiv N k (TensorPowerSucc.mk N k (FreePower.tprod k (Fin.tail m))))
    rw [algBimod.smul_equiv, powerBimod.smul_equiv] at key
    have h2 := TensorPowerSucc.tmul_one_smul_mk_tprod N k (n : M) (Fin.tail m)
    rw [map_one, one_mul] at key
    have h3 : ((n ⊗ₜ[ℂ] (1 : (↥N)ᵐᵒᵖ) : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) •
        TensorPowerSucc.mk N k (FreePower.tprod k (Fin.tail m))) =
        TensorPowerSucc.mk N k (FreePower.tprod k
          (Function.update (Fin.tail m) 0 ((n : M) * Fin.tail m 0))) := h2
    rw [h3] at key
    have e1 : Function.update m (Fin.castSucc (0 : Fin (k + 1))) (m (Fin.castSucc 0) * (n : M)) 0 =
        m 0 * (n : M) := by simp
    have e2 : Fin.tail (Function.update m (Fin.castSucc (0 : Fin (k + 1)))
        (m (Fin.castSucc 0) * (n : M))) = Fin.tail m := by simp
    have e3 : Function.update m (Fin.succ (0 : Fin (k + 1))) ((n : M) * m (Fin.succ 0)) 0 =
        m 0 := Function.update_of_ne (Fin.succ_ne_zero 0).symm _ m
    have e4 : Fin.tail (Function.update m (Fin.succ (0 : Fin (k + 1))) ((n : M) * m (Fin.succ 0))) =
        Function.update (Fin.tail m) 0 ((n : M) * Fin.tail m 0) := by
      rw [Fin.tail_update_succ]
      rfl
    rw [e1, e2, e3, e4]
    exact key
  | succ j =>
    rw [unconsAux_apply, unconsAux_apply]
    have e1 : Function.update m j.succ.castSucc (m j.succ.castSucc * (n : M)) 0 = m 0 := by
      rw [← Fin.succ_castSucc]
      exact Function.update_of_ne (Fin.succ_ne_zero _).symm _ m
    have e2 : Fin.tail (Function.update m j.succ.castSucc (m j.succ.castSucc * (n : M))) =
        Function.update (Fin.tail m) j.castSucc (Fin.tail m j.castSucc * (n : M)) := by
      rw [← Fin.succ_castSucc, Fin.tail_update_succ]
      rfl
    have e3 : Function.update m j.succ.succ ((n : M) * m j.succ.succ) 0 = m 0 :=
      Function.update_of_ne (Fin.succ_ne_zero _).symm _ m
    have e4 : Fin.tail (Function.update m j.succ.succ ((n : M) * m j.succ.succ)) =
        Function.update (Fin.tail m) j.succ ((n : M) * Fin.tail m j.succ) := by
      rw [Fin.tail_update_succ]
      rfl
    rw [e1, e2, e3, e4, TensorPowerSucc.mk_tprod_update_mul N k (Fin.tail m) j n]

/-- The map `[x ⊗ [t]] ↦ [x ⊗ t]`. -/
noncomputable def consK (k : ℕ) :
    bimodTensor (algBimod N.val N.val) (powerBimod N k).toModuleCat →ₗ[ℂ]
      TensorPowerSucc N (k + 1) :=
  liftK (consAux N k) (consAux_balanced N k)

/-- The map `consK` on the class of a pure tensor. -/
theorem consK_tmul (k : ℕ) (x : M) (t : TensorPowerSucc N k) :
    consK N k (tmul (algBimod.equiv N.val N.val x) (powerBimod.equiv N k t)) =
      TensorPowerSucc.cons N k x t :=
  liftK_tmul _ _ _ _

/-- The tensor product over `N` of `M` with the tensor power with `k + 1` factors is the tensor
power with `k + 2` factors. -/
noncomputable def consEquiv (k : ℕ) :
    bimodTensor (algBimod N.val N.val) (powerBimod N k).toModuleCat ≃ₗ[ℂ]
      TensorPowerSucc N (k + 1) :=
  LinearEquiv.ofLinearMap (consK N k)
    (TensorPowerSucc.lift N (k + 1) (unconsAux N k) (unconsAux_balanced N k))
    (by
      ext t
      induction t using TensorPowerSucc.induction_on with
      | tprod m =>
        rw [LinearMap.comp_apply, TensorPowerSucc.lift_mk_tprod, LinearMap.id_apply,
          unconsAux_apply, consK_tmul, TensorPowerSucc.cons_mk_tprod, Fin.cons_self_tail]
      | add x y hx hy => rw [map_add, hx, hy, map_add])
    (ext_k fun x t => by
      obtain ⟨x, rfl⟩ := (algBimod.equiv N.val N.val).surjective x
      obtain ⟨t, rfl⟩ := (powerBimod.equiv N k).surjective t
      rw [LinearMap.comp_apply, LinearMap.id_apply, consK_tmul]
      induction t using TensorPowerSucc.induction_on with
      | tprod m =>
        rw [TensorPowerSucc.cons_mk_tprod, TensorPowerSucc.lift_mk_tprod, unconsAux_apply,
          Fin.cons_zero, Fin.tail_cons]
      | add s t hs ht => rw [map_add, map_add, hs, ht, map_add, tmul_add])

/-- The isomorphism `consEquiv` on classes of pure tensors: `[x ⊗ [m 0 ⊗ ⋯ ⊗ m k]]` goes to
`[x ⊗ m 0 ⊗ ⋯ ⊗ m k]`. -/
theorem consEquiv_tmul (k : ℕ) (x : M) (m : Fin (k + 1) → M) :
    consEquiv N k (tmul (algBimod.equiv N.val N.val x)
        (powerBimod.equiv N k (TensorPowerSucc.mk N k (FreePower.tprod k m)))) =
      TensorPowerSucc.mk N (k + 1) (FreePower.tprod (k + 1) (Fin.cons x m)) :=
  (consK_tmul N k x _).trans (TensorPowerSucc.cons_mk_tprod N k x m)

/-- The isomorphism respects the two actions of `N`. -/
theorem consEquiv_smul (k : ℕ) (a b : N)
    (t : bimodTensor (algBimod N.val N.val) (powerBimod N k).toModuleCat) :
    consEquiv N k ((a ⊗ₜ[ℂ] op b) • t) = ((a : M) ⊗ₜ[ℂ] op (b : M)) • consEquiv N k t := by
  induction t using induction with
  | h x y =>
    obtain ⟨x, rfl⟩ := (algBimod.equiv N.val N.val).surjective x
    obtain ⟨y, rfl⟩ := (powerBimod.equiv N k).surjective y
    induction y using TensorPowerSucc.induction_on with
    | tprod m =>
      rw [smul_tmul, algBimod.smul_equiv, powerBimod.smul_equiv, consEquiv_tmul]
      have h1 : (((1 : N) ⊗ₜ[ℂ] op b : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) •
          TensorPowerSucc.mk N k (FreePower.tprod k m)) =
          TensorPowerSucc.mk N k (FreePower.tprod k
            (Function.update m (Fin.last k) (m (Fin.last k) * (b : M)))) :=
        TensorPowerSucc.one_tmul_smul_mk_tprod N k (b : M) m
      rw [h1, consEquiv_tmul, TensorPowerSucc.tmul_smul_mk_tprod]
      congr 2
      rw [Fin.update_cons_zero, Fin.cons_zero, ← Fin.succ_last, Fin.cons_succ, ← Fin.cons_update,
        unop_one, map_one, mul_one]
      rfl
    | add s t hs ht =>
      rw [map_add, tmul_add, smul_add, map_add, hs, ht, map_add, smul_add]
  | hadd s t hs ht => rw [smul_add, map_add, hs, ht, map_add, smul_add]

end bimodTensor

namespace powerBimod

/-- The algebra `M` as a bimodule over `N`, as an object of the category of bimodules over
`N`. -/
noncomputable abbrev gen : BimodCatB ℂ N :=
  algBimod N.val N.val

/-- The tensor product over `N` of the bimodule `M` with the tensor power with `k + 1` factors
is the tensor power with `k + 2` factors, as bimodules over `N`: `[x ⊗ [t]] ↦ [x ⊗ t]`. -/
noncomputable def consLinearEquiv (k : ℕ) :
    bimodTensor (algBimod N.val N.val) (powerBimod N k).toModuleCat ≃ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ]
      (powerBimod N (k + 1)).toModuleCat :=
  { toFun := fun t => equiv N (k + 1) (bimodTensor.consEquiv N k t)
    map_add' := fun s t => by rw [map_add, map_add]
    map_smul' := fun r t => by
      induction r using TensorProduct.induction_on with
      | zero =>
        have h0 := zero_smul (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) t
        have h1 := zero_smul (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (equiv N (k + 1) (bimodTensor.consEquiv N k t))
        rw [h0, RingHom.id_apply, h1, map_zero, map_zero]
      | tmul a c =>
        have h := bimodTensor.consEquiv_smul N k a (unop c) t
        rw [op_unop] at h
        rw [h]
        rfl
      | add r s hr hs =>
        rw [RingHom.id_apply] at hr hs ⊢
        have h0 := add_smul r s t
        have h1 := add_smul r s (equiv N (k + 1) (bimodTensor.consEquiv N k t))
        rw [h0, h1, map_add, map_add, hr, hs]
    invFun := fun t => (bimodTensor.consEquiv N k).symm ((equiv N (k + 1)).symm t)
    left_inv := fun t => by
      dsimp only
      rw [AddEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    right_inv := fun t => by
      dsimp only
      rw [LinearEquiv.apply_symm_apply, AddEquiv.apply_symm_apply] }

/-- The bimodule `M` over `N` is the tensor power with one factor. -/
noncomputable def zeroLinearEquiv :
    algBimod N.val N.val ≃ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] (powerBimod N 0).toModuleCat :=
  { toFun := fun x => equiv N 0 ((TensorPowerSucc.zeroEquiv N).symm
        ((algBimod.equiv N.val N.val).symm x))
    map_add' := fun s t => by rw [map_add, map_add, map_add]
    map_smul' := fun r t => by
      induction r using TensorProduct.induction_on with
      | zero =>
        have h0 := zero_smul (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) t
        have h1 := zero_smul (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (equiv N 0 ((TensorPowerSucc.zeroEquiv N).symm
          ((algBimod.equiv N.val N.val).symm t)))
        rw [h0, RingHom.id_apply, h1, map_zero, map_zero, map_zero]
      | tmul a c =>
        rw [algBimod.equiv_symm_smul, RingHom.id_apply, smul_equiv]
        congr 1
        apply (TensorPowerSucc.zeroEquiv N).injective
        rw [LinearEquiv.apply_symm_apply]
        exact ((TensorPowerSucc.zeroEquiv_tmul_smul N (a : M) ((unop c : N) : M) _).trans
          (by rw [LinearEquiv.apply_symm_apply]; rfl)).symm
      | add r s hr hs =>
        rw [RingHom.id_apply] at hr hs ⊢
        have h0 := add_smul r s t
        have h1 := add_smul r s (equiv N 0 ((TensorPowerSucc.zeroEquiv N).symm
          ((algBimod.equiv N.val N.val).symm t)))
        rw [h0, h1, map_add, map_add, map_add, hr, hs]
    invFun := fun t => algBimod.equiv N.val N.val
      (TensorPowerSucc.zeroEquiv N ((equiv N 0).symm t))
    left_inv := fun t => by
      dsimp only
      rw [AddEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    right_inv := fun t => by
      dsimp only
      rw [AddEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, AddEquiv.apply_symm_apply] }

/-- The bimodule `M` over `N` is the tensor power with one factor, as an isomorphism of
bimodules. -/
noncomputable def zeroIso : gen N ≅ powerBimod N 0 :=
  (zeroLinearEquiv N).toModuleIso

/-- The tensor product over `N` of the bimodule `M` with the tensor power with `k + 1` factors
is the tensor power with `k + 2` factors, as an isomorphism of bimodules. -/
noncomputable def consIso (k : ℕ) :
    MonoidalCategory.tensorObj (gen N) (powerBimod N k) ≅ powerBimod N (k + 1) :=
  (consLinearEquiv N k).toModuleIso

/-- The iterated tensor product over `N` of `a + 1` copies of the bimodule `M` is the tensor
power with `a + 1` factors. -/
theorem nonempty_iterate_iso (a : ℕ) :
    Nonempty ((fun Y : BimodCatB ℂ N => gen N ⊗ Y)^[a + 1] (𝟙_ (BimodCatB ℂ N)) ≅
      powerBimod N a) := by
  induction a with
  | zero => exact ⟨ρ_ _ ≪≫ zeroIso N⟩
  | succ a ih =>
    obtain ⟨e⟩ := ih
    rw [Function.iterate_succ_apply']
    exact ⟨whiskerLeftIso _ e ≪≫ consIso N a⟩

/-- The inclusion of `N` in `M` is an injective map of bimodules from the unit bimodule `N` to
the bimodule `M`. -/
theorem exists_mono_unit :
    ∃ f : 𝟙_ (BimodCatB ℂ N) ⟶ gen N, Mono f := by
  have hx : ∀ a : N, (a ⊗ₜ[ℂ] (1 : (↥N)ᵐᵒᵖ)) • algBimod.equiv N.val N.val (1 : M) =
      ((1 : N) ⊗ₜ[ℂ] op a) • algBimod.equiv N.val N.val (1 : M) := fun a => by
    rw [algBimod.smul_equiv, algBimod.smul_equiv]
    simp
  refine ⟨centralHom (algBimod.equiv N.val N.val (1 : M)) hx, ?_⟩
  refine (ModuleCat.mono_iff_injective
    (centralHom (algBimod.equiv N.val N.val (1 : M)) hx)).2 ?_
  intro c d hcd
  have key : ∀ c : regularBimod ℂ N,
      (centralHom (algBimod.equiv N.val N.val (1 : M)) hx).hom c =
        algBimod.equiv N.val N.val (((regularBimod.equiv ℂ N).symm c : N) : M) := fun c => by
    show ((regularBimod.equiv ℂ N).symm c ⊗ₜ[ℂ] (1 : (↥N)ᵐᵒᵖ)) •
      algBimod.equiv N.val N.val (1 : M) = _
    rw [algBimod.smul_equiv]
    simp
  have h2 := hcd
  rw [key, key] at h2
  exact (regularBimod.equiv ℂ N).symm.injective
    (Subtype.ext ((algBimod.equiv N.val N.val).injective h2))

/-- Every iterated tensor product over `N` of copies of the bimodule `M`, the unit bimodule `N`
included, embeds in one of the tensor powers. -/
theorem exists_mono_iterate (a : ℕ) :
    ∃ (j : ℕ) (g : (fun Y : BimodCatB ℂ N => gen N ⊗ Y)^[a] (𝟙_ (BimodCatB ℂ N)) ⟶
      powerBimod N j), Mono g := by
  cases a with
  | zero =>
    obtain ⟨f, hf⟩ := exists_mono_unit N
    have : Mono f := hf
    show ∃ (j : ℕ) (g : 𝟙_ (BimodCatB ℂ N) ⟶ powerBimod N j), Mono g
    exact ⟨0, f ≫ (zeroIso N).hom, mono_comp _ _⟩
  | succ a =>
    obtain ⟨e⟩ := nonempty_iterate_iso N a
    exact ⟨a, e.hom, inferInstance⟩

/-- If the tensor powers are semisimple bimodules over `N`, then so are all the iterated tensor
products over `N` of copies of the bimodule `M`. -/
theorem isSemisimpleModule_iterate
    (h : ∀ j : ℕ, IsSemisimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N j)) (a : ℕ) :
    IsSemisimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ)
      ((fun Y : BimodCatB ℂ N => gen N ⊗ Y)^[a] (𝟙_ (BimodCatB ℂ N))).toModuleCat := by
  obtain ⟨j, g, hg⟩ := exists_mono_iterate N a
  exact @IsSemisimpleModule.of_injective (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) _ _ _ _ _ _ _ (h j)
    (ModuleCat.Hom.hom g) ((ModuleCat.mono_iff_injective g).1 hg)

end powerBimod

end Subfactor
