import Canon.Lemmas.Subfactor.TensorPower

/-!
# Adding a factor to a tensor power over a subalgebra

For a subalgebra `N` of a complex algebra `M`, the tensor power `M ⊗_N ⋯ ⊗_N M` with `k + 2`
factors is the tensor product over `N` of the tensor power with `k + 1` factors and `M`. This
file gives the bilinear map `(y, x) ↦ y ⊗ x` (`Subfactor.TensorPowerSucc.snoc`), its behaviour
under the two actions, the relation `(y n) ⊗ x = y ⊗ (n x)` for `n` in `N`, an induction
principle, and the universal property (`Subfactor.TensorPowerSucc.snocLift`).
-/

namespace Subfactor

open scoped TensorProduct
open MulOpposite

universe u v

variable {M : Type u} [Ring M] [Algebra ℂ M]

namespace TensorPowerSucc

variable (N : Subalgebra ℂ M)

/-- The class of a pure tensor, as a multilinear map of its factors. -/
noncomputable def mkTprod (k : ℕ) :
    MultilinearMap ℂ (fun _ : Fin (k + 1) => M) (TensorPowerSucc N k) :=
  ((TensorPowerSucc.mk N k).restrictScalars ℂ).compMultilinearMap (PiTensorProduct.tprod ℂ)

/-- The value of `mkTprod` is the class of the pure tensor. -/
theorem mkTprod_apply (k : ℕ) (m : Fin (k + 1) → M) :
    mkTprod N k m = TensorPowerSucc.mk N k (FreePower.tprod k m) :=
  rfl

/-- Adding one factor on the right: the bilinear map `(y, x) ↦ y ⊗ x` from `M ⊗_N ⋯ ⊗_N M` with
`k + 1` factors and `M` to the tensor power with `k + 2` factors. -/
noncomputable def snoc (k : ℕ) :
    TensorPowerSucc N k →ₗ[ℂ] M →ₗ[ℂ] TensorPowerSucc N (k + 1) :=
  lift N k (mkTprod N (k + 1)).curryRight (fun m i n => by
    ext x
    rw [MultilinearMap.curryRight_apply, MultilinearMap.curryRight_apply, Fin.snoc_update,
      Fin.snoc_update, mkTprod_apply, mkTprod_apply]
    have h := mk_tprod_update_mul N (k + 1) (Fin.snoc m x : Fin (k + 2) → M) i.castSucc n
    rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc] at h
    exact h)

/-- Adding a factor to the class of a pure tensor. -/
theorem snoc_mk_tprod (k : ℕ) (m : Fin (k + 1) → M) (x : M) :
    snoc N k (TensorPowerSucc.mk N k (FreePower.tprod k m)) x =
      TensorPowerSucc.mk N (k + 1)
        (FreePower.tprod (k + 1) (Fin.snoc m x : Fin (k + 2) → M)) := by
  unfold snoc
  rw [lift_mk_tprod, MultilinearMap.curryRight_apply, mkTprod_apply]

/-- Left multiplication on a pure tensor. -/
theorem tmul_one_smul_mk_tprod (k : ℕ) (a : M) (m : Fin (k + 1) → M) :
    (a ⊗ₜ[ℂ] op (1 : M)) • TensorPowerSucc.mk N k (FreePower.tprod k m) =
      TensorPowerSucc.mk N k (FreePower.tprod k (Function.update m 0 (a * m 0))) := by
  rw [tmul_smul_mk_tprod, mul_one, Function.update_eq_self]

/-- Right multiplication on a pure tensor. -/
theorem one_tmul_smul_mk_tprod (k : ℕ) (b : M) (m : Fin (k + 1) → M) :
    ((1 : M) ⊗ₜ[ℂ] op b) • TensorPowerSucc.mk N k (FreePower.tprod k m) =
      TensorPowerSucc.mk N k
        (FreePower.tprod k (Function.update m (Fin.last k) (m (Fin.last k) * b))) := by
  rw [tmul_smul_mk_tprod, one_mul, Function.update_eq_self]

/-- Left multiplication passes through `snoc`. -/
theorem snoc_tmul_one_smul (k : ℕ) (a : M) (y : TensorPowerSucc N k) (x : M) :
    snoc N k ((a ⊗ₜ[ℂ] op (1 : M)) • y) x = (a ⊗ₜ[ℂ] op (1 : M)) • snoc N k y x := by
  induction y using induction_on with
  | tprod m =>
    rw [tmul_one_smul_mk_tprod, snoc_mk_tprod, snoc_mk_tprod, tmul_one_smul_mk_tprod]
    have h : (Fin.snoc (Function.update m 0 (a * m 0)) x : Fin (k + 2) → M) =
        Function.update (Fin.snoc m x : Fin (k + 2) → M) 0
          (a * (Fin.snoc m x : Fin (k + 2) → M) 0) := by
      have h0 : (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc := rfl
      rw [h0, Fin.snoc_castSucc, ← Fin.snoc_update]
    rw [h]
  | add y z hy hz => rw [smul_add, map_add, LinearMap.add_apply, hy, hz, map_add,
      LinearMap.add_apply, smul_add]

/-- Right multiplication on the new factor. -/
theorem snoc_mul (k : ℕ) (y : TensorPowerSucc N k) (x b : M) :
    snoc N k y (x * b) = ((1 : M) ⊗ₜ[ℂ] op b) • snoc N k y x := by
  induction y using induction_on with
  | tprod m =>
    rw [snoc_mk_tprod, snoc_mk_tprod, one_tmul_smul_mk_tprod, Fin.snoc_last, Fin.update_snoc_last]
  | add y z hy hz => rw [map_add, LinearMap.add_apply, LinearMap.add_apply, hy, hz, smul_add]

/-- The relation over `N` at the new factor: `(y n) ⊗ x = y ⊗ (n x)`. -/
theorem snoc_one_tmul_smul (k : ℕ) (n : N) (y : TensorPowerSucc N k) (x : M) :
    snoc N k (((1 : M) ⊗ₜ[ℂ] op (n : M)) • y) x = snoc N k y (n * x) := by
  induction y using induction_on with
  | tprod m =>
    rw [one_tmul_smul_mk_tprod, snoc_mk_tprod, snoc_mk_tprod, Fin.snoc_update]
    have h := mk_tprod_update_mul N (k + 1) (Fin.snoc m x : Fin (k + 2) → M) (Fin.last k) n
    rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, Fin.update_snoc_last] at h
    exact h
  | add y z hy hz => rw [smul_add, map_add, LinearMap.add_apply, hy, hz, map_add,
      LinearMap.add_apply]

/-- The action of the enveloping algebra on `y ⊗ x`. -/
theorem tmul_smul_snoc (k : ℕ) (a b : M) (y : TensorPowerSucc N k) (x : M) :
    (a ⊗ₜ[ℂ] op b) • snoc N k y x = snoc N k ((a ⊗ₜ[ℂ] op (1 : M)) • y) (x * b) := by
  rw [snoc_mul, snoc_tmul_one_smul, smul_smul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    ← op_mul, one_mul]

/-- A property of the elements of the tensor power with `k + 2` factors holds for all of them when
it holds for the elements `y ⊗ x` and is kept by sums. -/
theorem snoc_induction {k : ℕ} {C : TensorPowerSucc N (k + 1) → Prop}
    (t : TensorPowerSucc N (k + 1)) (snoc : ∀ y x, C (snoc N k y x))
    (add : ∀ s t, C s → C t → C (s + t)) : C t := by
  induction t using induction_on with
  | tprod m =>
    have h := snoc_mk_tprod N k (Fin.init m) (m (Fin.last (k + 1)))
    rw [Fin.snoc_init_self] at h
    rw [← h]
    exact snoc _ _
  | add s t hs ht => exact add s t hs ht

/-- The universal property of adding a factor: a bilinear map `f` on `M ⊗_N ⋯ ⊗_N M` and `M` with
`f (y n) x = f y (n x)` for `n` in `N` induces a linear map on the tensor power with one more
factor. -/
noncomputable def snocLift {X : Type v} [AddCommGroup X] [Module ℂ X] (k : ℕ)
    (f : TensorPowerSucc N k →ₗ[ℂ] M →ₗ[ℂ] X)
    (hf : ∀ (n : N) (y : TensorPowerSucc N k) (x : M),
      f (((1 : M) ⊗ₜ[ℂ] op (n : M)) • y) x = f y (n * x)) :
    TensorPowerSucc N (k + 1) →ₗ[ℂ] X :=
  lift N (k + 1) (MultilinearMap.uncurryRight (f.compMultilinearMap (mkTprod N k)))
    (fun m i n => by
    rw [MultilinearMap.uncurryRight_apply, MultilinearMap.uncurryRight_apply,
      LinearMap.compMultilinearMap_apply, LinearMap.compMultilinearMap_apply, mkTprod_apply,
      mkTprod_apply]
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, Fin.init_update_last, Function.update_self, Fin.init_update_castSucc,
        Function.update_of_ne (Fin.castSucc_lt_last _).ne']
      have h := one_tmul_smul_mk_tprod N k (n : M) (Fin.init m)
      rw [show Fin.init m (Fin.last k) = m (Fin.last k).castSucc from rfl] at h
      rw [← h, hf]
    | cast j =>
      rw [Fin.init_update_castSucc, Fin.succ_castSucc, Fin.init_update_castSucc,
        Function.update_of_ne (Fin.castSucc_lt_last _).ne',
        Function.update_of_ne (Fin.castSucc_lt_last _).ne']
      have h := mk_tprod_update_mul N k (Fin.init m) j n
      rw [show Fin.init m j.castSucc = m j.castSucc.castSucc from rfl,
        show Fin.init m j.succ = m j.succ.castSucc from rfl] at h
      rw [h])

/-- The induced map on `y ⊗ x`. -/
theorem snocLift_snoc {X : Type v} [AddCommGroup X] [Module ℂ X] (k : ℕ)
    (f : TensorPowerSucc N k →ₗ[ℂ] M →ₗ[ℂ] X)
    (hf : ∀ (n : N) (y : TensorPowerSucc N k) (x : M),
      f (((1 : M) ⊗ₜ[ℂ] op (n : M)) • y) x = f y (n * x))
    (y : TensorPowerSucc N k) (x : M) :
    snocLift N k f hf (snoc N k y x) = f y x := by
  induction y using induction_on with
  | tprod m =>
    unfold snocLift
    rw [snoc_mk_tprod, lift_mk_tprod, MultilinearMap.uncurryRight_apply,
      LinearMap.compMultilinearMap_apply, mkTprod_apply, Fin.init_snoc, Fin.snoc_last]
  | add y z hy hz => rw [map_add, LinearMap.add_apply, map_add, hy, hz, map_add,
      LinearMap.add_apply]

end TensorPowerSucc

end Subfactor
