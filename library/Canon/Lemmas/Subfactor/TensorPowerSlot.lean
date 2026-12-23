import Canon.Lemmas.Subfactor.TensorPowerFrobenius
import Canon.Lemmas.Subfactor.TensorPowerIterate
import Canon.Subfactor.CentralVectors

/-!
# Maps of tensor powers that act on some of the factors

For a subalgebra `N` of a complex algebra `M`, a map of bimodules over `N` between two tensor
powers `M ⊗_N ⋯ ⊗_N M` extends to one more factor on the right, `y ⊗ x ↦ φ y ⊗ x`, and to one
more factor on the left, `x ⊗ t ↦ x ⊗ φ t`. These extensions make a map act at a chosen place of
a tensor power.

## Main definitions

* `Subfactor.TensorPowerSucc.bimodHom N a b`: the linear maps between two tensor powers that
  commute with the left and the right multiplications by the elements of `N`.
* `Subfactor.TensorPowerSucc.snocMap`, `Subfactor.TensorPowerSucc.consMap`: a map of bimodules
  extended by the identity of one more factor on the right, respectively on the left.
* `Subfactor.TensorPowerSucc.consLift`: the universal property of adding a factor on the left.
-/

namespace Subfactor

open scoped TensorProduct
open MulOpposite

universe u v

variable {M : Type u} [Ring M] [Algebra ℂ M]

namespace TensorPowerSucc

variable (N : Subalgebra ℂ M)

/-! ### A new factor on the left -/

/-- Left multiplication on the new first factor. -/
theorem cons_lmul (k : ℕ) (a x : M) (t : TensorPowerSucc N k) :
    cons N k (a * x) t = lmul N (k + 1) a (cons N k x t) := by
  induction t using induction_on with
  | tprod m =>
    rw [cons_mk_tprod, cons_mk_tprod, lmul_apply, tmul_one_smul_mk_tprod, Fin.update_cons_zero,
      Fin.cons_zero]
  | add s t hs ht => rw [map_add, map_add, map_add, hs, ht]

/-- Right multiplication passes through a new first factor. -/
theorem cons_rmul (k : ℕ) (x b : M) (t : TensorPowerSucc N k) :
    cons N k x (rmul N k b t) = rmul N (k + 1) b (cons N k x t) := by
  induction t using induction_on with
  | tprod m =>
    rw [rmul_apply, one_tmul_smul_mk_tprod, cons_mk_tprod, cons_mk_tprod, rmul_apply,
      one_tmul_smul_mk_tprod, ← Fin.succ_last, Fin.cons_succ, ← Fin.cons_update]
  | add s t hs ht => rw [map_add, map_add, map_add, map_add, hs, ht]

/-- The relation over `N` at the new first factor: `(x n) ⊗ t = x ⊗ (n t)`. -/
theorem cons_mul_mem (k : ℕ) (x : M) {n : M} (hn : n ∈ N) (t : TensorPowerSucc N k) :
    cons N k (x * n) t = cons N k x (lmul N k n t) :=
  cons_mul N k x ⟨n, hn⟩ t

/-- Adding one factor on the left: the bilinear map `(x, t) ↦ x ⊗ t`. -/
noncomputable def consₗ (k : ℕ) :
    M →ₗ[ℂ] TensorPowerSucc N k →ₗ[ℂ] TensorPowerSucc N (k + 1) :=
  LinearMap.mk₂ ℂ (fun x t => cons N k x t) (cons_add N k) (cons_smul N k)
    (fun x s t => map_add (cons N k x) s t) (fun c x t => map_smul (cons N k x) c t)

/-- The value of `consₗ`. -/
theorem consₗ_apply (k : ℕ) (x : M) (t : TensorPowerSucc N k) :
    consₗ N k x t = cons N k x t :=
  rfl

/-- A property of the elements of the tensor power with `k + 2` factors holds for all of them
when it holds for the elements `x ⊗ t` and is kept by sums. -/
theorem cons_induction {k : ℕ} {C : TensorPowerSucc N (k + 1) → Prop}
    (t : TensorPowerSucc N (k + 1)) (cons : ∀ x y, C (cons N k x y))
    (add : ∀ s t, C s → C t → C (s + t)) : C t := by
  induction t using induction_on with
  | tprod m =>
    have h := cons_mk_tprod N k (m 0) (Fin.tail m)
    rw [Fin.cons_self_tail] at h
    rw [← h]
    exact cons _ _
  | add s t hs ht => exact add s t hs ht

/-- The multilinear map `m ↦ f (m 0) [m 1 ⊗ ⋯ ⊗ m (k + 1)]` of a bilinear map `f` on `M` and the
tensor power with `k + 1` factors. -/
noncomputable def consMulti {X : Type v} [AddCommGroup X] [Module ℂ X] (k : ℕ)
    (f : M →ₗ[ℂ] TensorPowerSucc N k →ₗ[ℂ] X) :
    MultilinearMap ℂ (fun _ : Fin (k + 2) => M) X :=
  LinearMap.uncurryLeft
    { toFun := fun x => (f x).compMultilinearMap (mkTprod N k)
      map_add' := fun x y => by rw [map_add]; rfl
      map_smul' := fun c x => by rw [map_smul]; rfl }

/-- The value of `consMulti`. -/
theorem consMulti_apply {X : Type v} [AddCommGroup X] [Module ℂ X] (k : ℕ)
    (f : M →ₗ[ℂ] TensorPowerSucc N k →ₗ[ℂ] X) (m : Fin (k + 2) → M) :
    consMulti N k f m = f (m 0) (mkTprod N k (Fin.tail m)) :=
  rfl

/-- When `f (x n) t = f x (n t)` for `n` in `N`, the multilinear map `consMulti` takes the same
value on the two sides of every relation over `N`. -/
theorem consMulti_balanced {X : Type v} [AddCommGroup X] [Module ℂ X] (k : ℕ)
    (f : M →ₗ[ℂ] TensorPowerSucc N k →ₗ[ℂ] X)
    (hf : ∀ (n : N) (x : M) (t : TensorPowerSucc N k), f (x * n) t = f x (lmul N k n t))
    (m : Fin (k + 2) → M) (i : Fin (k + 1)) (n : N) :
    consMulti N k f (Function.update m i.castSucc (m i.castSucc * n)) =
      consMulti N k f (Function.update m i.succ (n * m i.succ)) := by
  rw [consMulti_apply, consMulti_apply]
  induction i using Fin.cases with
  | zero =>
    rw [Fin.castSucc_zero, Function.update_self, Fin.tail_update_zero,
      Function.update_of_ne (Fin.succ_ne_zero _).symm, Fin.tail_update_succ, hf, lmul_apply,
      mkTprod_apply, mkTprod_apply, tmul_one_smul_mk_tprod]
    rfl
  | succ j =>
    rw [← Fin.succ_castSucc, Function.update_of_ne (Fin.succ_ne_zero _).symm,
      Function.update_of_ne (Fin.succ_ne_zero _).symm, Fin.tail_update_succ,
      Fin.tail_update_succ, mkTprod_apply, mkTprod_apply]
    have h := mk_tprod_update_mul N k (Fin.tail m) j n
    rw [show Fin.tail m j.castSucc = m j.castSucc.succ from rfl,
      show Fin.tail m j.succ = m j.succ.succ from rfl] at h
    rw [h]

/-- The universal property of adding a factor on the left: a bilinear map `f` on `M` and
`M ⊗_N ⋯ ⊗_N M` with `f (x n) t = f x (n t)` for `n` in `N` induces a linear map on the tensor
power with one more factor. -/
noncomputable def consLift {X : Type v} [AddCommGroup X] [Module ℂ X] (k : ℕ)
    (f : M →ₗ[ℂ] TensorPowerSucc N k →ₗ[ℂ] X)
    (hf : ∀ (n : N) (x : M) (t : TensorPowerSucc N k), f (x * n) t = f x (lmul N k n t)) :
    TensorPowerSucc N (k + 1) →ₗ[ℂ] X :=
  lift N (k + 1) (consMulti N k f) (consMulti_balanced N k f hf)

/-- The induced map on `x ⊗ t`. -/
theorem consLift_cons {X : Type v} [AddCommGroup X] [Module ℂ X] (k : ℕ)
    (f : M →ₗ[ℂ] TensorPowerSucc N k →ₗ[ℂ] X)
    (hf : ∀ (n : N) (x : M) (t : TensorPowerSucc N k), f (x * n) t = f x (lmul N k n t))
    (x : M) (t : TensorPowerSucc N k) :
    consLift N k f hf (cons N k x t) = f x t := by
  induction t using induction_on with
  | tprod m =>
    unfold consLift
    rw [cons_mk_tprod, lift_mk_tprod, consMulti_apply, Fin.cons_zero, Fin.tail_cons,
      mkTprod_apply]
  | add s t hs ht => rw [map_add, map_add, hs, ht, map_add]

/-! ### Maps of bimodules over `N` -/

/-- Sums of maps that commute with the multiplications by `N` do so. -/
theorem bimodHom_add {a b : ℕ} {φ ψ : TensorPowerSucc N a →ₗ[ℂ] TensorPowerSucc N b}
    (hφ : ∀ n ∈ N, ∀ t, φ (lmul N a n t) = lmul N b n (φ t) ∧ φ (rmul N a n t) = rmul N b n (φ t))
    (hψ : ∀ n ∈ N, ∀ t, ψ (lmul N a n t) = lmul N b n (ψ t) ∧ ψ (rmul N a n t) = rmul N b n (ψ t))
    (n : M) (hn : n ∈ N) (t : TensorPowerSucc N a) :
    (φ + ψ) (lmul N a n t) = lmul N b n ((φ + ψ) t) ∧
      (φ + ψ) (rmul N a n t) = rmul N b n ((φ + ψ) t) := by
  rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply, (hφ n hn t).1,
    (hψ n hn t).1, (hφ n hn t).2, (hψ n hn t).2, map_add, map_add]
  exact ⟨rfl, rfl⟩

/-- Multiples of maps that commute with the multiplications by `N` do so. -/
theorem bimodHom_smul {a b : ℕ} (c : ℂ) {φ : TensorPowerSucc N a →ₗ[ℂ] TensorPowerSucc N b}
    (hφ : ∀ n ∈ N, ∀ t, φ (lmul N a n t) = lmul N b n (φ t) ∧ φ (rmul N a n t) = rmul N b n (φ t))
    (n : M) (hn : n ∈ N) (t : TensorPowerSucc N a) :
    (c • φ) (lmul N a n t) = lmul N b n ((c • φ) t) ∧
      (c • φ) (rmul N a n t) = rmul N b n ((c • φ) t) := by
  rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, (hφ n hn t).1,
    (hφ n hn t).2, map_smul, map_smul]
  exact ⟨rfl, rfl⟩

/-- The maps of bimodules over `N` between two tensor powers: the linear maps that commute with
the left and with the right multiplications by the elements of `N`. -/
def bimodHom (a b : ℕ) : Submodule ℂ (TensorPowerSucc N a →ₗ[ℂ] TensorPowerSucc N b) where
  carrier := {φ | ∀ n ∈ N, ∀ t,
    φ (lmul N a n t) = lmul N b n (φ t) ∧ φ (rmul N a n t) = rmul N b n (φ t)}
  add_mem' := bimodHom_add N
  zero_mem' := fun n _ t => by
    rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero, map_zero]
    exact ⟨rfl, rfl⟩
  smul_mem' := fun c _ hφ => bimodHom_smul N c hφ

variable {N}

/-- A map of bimodules commutes with the left multiplications by `N`. -/
theorem bimodHom_map_lmul {a b : ℕ} (φ : bimodHom N a b) {n : M} (hn : n ∈ N)
    (t : TensorPowerSucc N a) : φ.1 (lmul N a n t) = lmul N b n (φ.1 t) :=
  (φ.2 n hn t).1

/-- A map of bimodules commutes with the right multiplications by `N`. -/
theorem bimodHom_map_rmul {a b : ℕ} (φ : bimodHom N a b) {n : M} (hn : n ∈ N)
    (t : TensorPowerSucc N a) : φ.1 (rmul N a n t) = rmul N b n (φ.1 t) :=
  (φ.2 n hn t).2

/-- A map of bimodules sends central vectors to central vectors. -/
theorem bimodHom_map_central {a b : ℕ} (φ : bimodHom N a b) {t : TensorPowerSucc N a}
    (ht : ∀ n ∈ N, lmul N a n t = rmul N a n t) (n : M) (hn : n ∈ N) :
    lmul N b n (φ.1 t) = rmul N b n (φ.1 t) := by
  rw [← bimodHom_map_lmul φ hn, ← bimodHom_map_rmul φ hn, ht n hn]

/-- The relation over `N` that `y ⊗ x ↦ φ y ⊗ x` needs. -/
theorem snoc_comp_balanced {a b : ℕ} (φ : bimodHom N a b) (n : N) (y : TensorPowerSucc N a)
    (x : M) :
    (snoc N b).comp φ.1 (((1 : M) ⊗ₜ[ℂ] op (n : M)) • y) x = (snoc N b).comp φ.1 y (n * x) := by
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← rmul_apply, bimodHom_map_rmul φ n.2,
    snoc_rmul N b n.2]

/-- The map `y ⊗ x ↦ φ y ⊗ x` commutes with the multiplications by `N`. -/
theorem snocLift_comp_mem {a b : ℕ} (φ : bimodHom N a b) :
    snocLift N a ((snoc N b).comp φ.1) (snoc_comp_balanced φ) ∈ bimodHom N (a + 1) (b + 1) := by
  intro n hn t
  induction t using snoc_induction with
  | snoc y x =>
    refine ⟨?_, ?_⟩
    · rw [← snoc_lmul, snocLift_snoc, snocLift_snoc, LinearMap.comp_apply, LinearMap.comp_apply,
        bimodHom_map_lmul φ hn, snoc_lmul]
    · rw [← snoc_mul_right, snocLift_snoc, snocLift_snoc]
      exact snoc_mul_right N b (φ.1 y) x n
  | add s t hs ht =>
    refine ⟨?_, ?_⟩
    · rw [map_add, map_add, map_add, map_add, hs.1, ht.1]
    · rw [map_add, map_add, map_add, map_add, hs.2, ht.2]

/-- A map of bimodules extended by the identity of one more factor on the right:
`y ⊗ x ↦ φ y ⊗ x`. -/
noncomputable def snocMap {a b : ℕ} (φ : bimodHom N a b) : bimodHom N (a + 1) (b + 1) :=
  ⟨snocLift N a ((snoc N b).comp φ.1) (snoc_comp_balanced φ), snocLift_comp_mem φ⟩

/-- The extension by one factor on the right on `y ⊗ x`. -/
theorem snocMap_snoc {a b : ℕ} (φ : bimodHom N a b) (y : TensorPowerSucc N a) (x : M) :
    (snocMap φ).1 (snoc N a y x) = snoc N b (φ.1 y) x :=
  snocLift_snoc N a _ (snoc_comp_balanced φ) y x

/-- The extension by one factor on the right commutes with the right multiplications by all
elements of `M`. -/
theorem snocMap_rmul {a b : ℕ} (φ : bimodHom N a b) (c : M) (t : TensorPowerSucc N (a + 1)) :
    (snocMap φ).1 (rmul N (a + 1) c t) = rmul N (b + 1) c ((snocMap φ).1 t) := by
  induction t using snoc_induction with
  | snoc y x => rw [← snoc_mul_right, snocMap_snoc, snocMap_snoc, snoc_mul_right]
  | add s t hs ht => rw [map_add, map_add, hs, ht, map_add, map_add]

/-- The extension by one factor on the right commutes with the left multiplication by `c` when
the map does. -/
theorem snocMap_lmul {a b : ℕ} (φ : bimodHom N a b) {c : M}
    (hc : ∀ t, φ.1 (lmul N a c t) = lmul N b c (φ.1 t)) (t : TensorPowerSucc N (a + 1)) :
    (snocMap φ).1 (lmul N (a + 1) c t) = lmul N (b + 1) c ((snocMap φ).1 t) := by
  induction t using snoc_induction with
  | snoc y x => rw [← snoc_lmul, snocMap_snoc, snocMap_snoc, hc, snoc_lmul]
  | add s t hs ht => rw [map_add, map_add, hs, ht, map_add, map_add]

/-- The relation over `N` that `x ⊗ t ↦ x ⊗ φ t` needs. -/
theorem cons_comp_balanced {a b : ℕ} (φ : bimodHom N a b) (n : N) (x : M)
    (t : TensorPowerSucc N a) :
    (consₗ N b).compl₂ φ.1 (x * n) t = (consₗ N b).compl₂ φ.1 x (lmul N a n t) := by
  rw [LinearMap.compl₂_apply, LinearMap.compl₂_apply, consₗ_apply, consₗ_apply,
    cons_mul_mem N b x n.2, bimodHom_map_lmul φ n.2]

/-- The map `x ⊗ t ↦ x ⊗ φ t` commutes with the multiplications by `N`. -/
theorem consLift_comp_mem {a b : ℕ} (φ : bimodHom N a b) :
    consLift N a ((consₗ N b).compl₂ φ.1) (cons_comp_balanced φ) ∈ bimodHom N (a + 1) (b + 1) := by
  intro n hn t
  induction t using cons_induction with
  | cons x y =>
    refine ⟨?_, ?_⟩
    · rw [← cons_lmul, consLift_cons, consLift_cons, LinearMap.compl₂_apply,
        LinearMap.compl₂_apply, consₗ_apply, consₗ_apply, cons_lmul]
    · rw [← cons_rmul, consLift_cons, consLift_cons, LinearMap.compl₂_apply,
        LinearMap.compl₂_apply, consₗ_apply, consₗ_apply, bimodHom_map_rmul φ hn, cons_rmul]
  | add s t hs ht =>
    refine ⟨?_, ?_⟩
    · rw [map_add, map_add, map_add, map_add, hs.1, ht.1]
    · rw [map_add, map_add, map_add, map_add, hs.2, ht.2]

/-- A map of bimodules extended by the identity of one more factor on the left:
`x ⊗ t ↦ x ⊗ φ t`. -/
noncomputable def consMap {a b : ℕ} (φ : bimodHom N a b) : bimodHom N (a + 1) (b + 1) :=
  ⟨consLift N a ((consₗ N b).compl₂ φ.1) (cons_comp_balanced φ), consLift_comp_mem φ⟩

/-- The extension by one factor on the left on `x ⊗ t`. -/
theorem consMap_cons {a b : ℕ} (φ : bimodHom N a b) (x : M) (t : TensorPowerSucc N a) :
    (consMap φ).1 (cons N a x t) = cons N b x (φ.1 t) :=
  consLift_cons N a _ (cons_comp_balanced φ) x t

/-- The extension by one factor on the left commutes with the left multiplications by all
elements of `M`. -/
theorem consMap_lmul {a b : ℕ} (φ : bimodHom N a b) (c : M) (t : TensorPowerSucc N (a + 1)) :
    (consMap φ).1 (lmul N (a + 1) c t) = lmul N (b + 1) c ((consMap φ).1 t) := by
  induction t using cons_induction with
  | cons x y => rw [← cons_lmul, consMap_cons, consMap_cons, cons_lmul]
  | add s t hs ht => rw [map_add, map_add, hs, ht, map_add, map_add]

/-- The extension by one factor on the left commutes with the right multiplication by `c` when
the map does. -/
theorem consMap_rmul {a b : ℕ} (φ : bimodHom N a b) {c : M}
    (hc : ∀ t, φ.1 (rmul N a c t) = rmul N b c (φ.1 t)) (t : TensorPowerSucc N (a + 1)) :
    (consMap φ).1 (rmul N (a + 1) c t) = rmul N (b + 1) c ((consMap φ).1 t) := by
  induction t using cons_induction with
  | cons x y => rw [← cons_rmul, consMap_cons, consMap_cons, hc, cons_rmul]
  | add s t hs ht => rw [map_add, map_add, hs, ht, map_add, map_add]

/-! ### The maps of bimodules that act on the last or on the first factors -/

variable (N)

section Expect

variable (E : M →ₗ[ℂ] M) (hEl : ∀ n ∈ N, ∀ x, E (n * x) = n * E x)
  (hEr : ∀ n ∈ N, ∀ x, E (x * n) = E x * n)

include hEr in
/-- For a map `E` of bimodules over `N`, the map `y ⊗ x ↦ y E(x)` is a map of bimodules. -/
theorem expect_mem_bimodHom (k : ℕ) : expect N E hEl k ∈ bimodHom N (k + 1) k :=
  fun n hn t => ⟨expect_lmul N E hEl k n t, expect_rmul N E hEl hEr k hn t⟩

include hEr in
/-- The relation over `N` that `x ⊗ t ↦ E(x) t` needs. -/
theorem lmul_comp_balanced (k : ℕ) (n : N) (x : M) (t : TensorPowerSucc N k) :
    (lmul N k).comp E (x * n) t = (lmul N k).comp E x (lmul N k n t) := by
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hEr n n.2, lmul_apply, lmul_apply,
    lmul_apply, smul_smul, Algebra.TensorProduct.tmul_mul_tmul, ← op_mul, mul_one]

include hEl in
/-- For a map `E` of bimodules over `N`, the map `x ⊗ t ↦ E(x) t` is a map of bimodules. -/
theorem consLift_lmul_comp_mem (k : ℕ) :
    consLift N k ((lmul N k).comp E) (lmul_comp_balanced N E hEr k) ∈ bimodHom N (k + 1) k := by
  intro n hn t
  induction t using cons_induction with
  | cons x y =>
    refine ⟨?_, ?_⟩
    · rw [← cons_lmul, consLift_cons, consLift_cons, LinearMap.comp_apply, LinearMap.comp_apply,
        hEl n hn, lmul_apply, lmul_apply, lmul_apply, smul_smul,
        Algebra.TensorProduct.tmul_mul_tmul, ← op_mul, mul_one]
    · rw [← cons_rmul, consLift_cons, consLift_cons]
      exact lmul_rmul_comm N k (E x) n y
  | add s t hs ht =>
    refine ⟨?_, ?_⟩
    · rw [map_add, map_add, map_add, map_add, hs.1, ht.1]
    · rw [map_add, map_add, map_add, map_add, hs.2, ht.2]

end Expect

/-- The map `t ↦ 1 ⊗ t` is a map of bimodules. -/
theorem cons_one_mem_bimodHom (k : ℕ) : cons N k 1 ∈ bimodHom N k (k + 1) := fun n hn t =>
  ⟨by rw [← cons_mul_mem N k 1 hn, one_mul, ← cons_lmul, mul_one], cons_rmul N k 1 n t⟩

/-- For families `b`, `bs` of elements of `M` that are dual to each other for a map `E : M → N`,
the map `t ↦ ∑ i, t (b i) ⊗ bs i` is a map of bimodules. -/
theorem sum_snoc_rmul_mem_bimodHom (E : M →ₗ[ℂ] M) {ι : Type*} [Fintype ι] (b bs : ι → M)
    (hEN : ∀ x, E x ∈ N) (hb : ∀ x, ∑ i, b i * E (bs i * x) = x)
    (hbs : ∀ x, ∑ i, E (x * b i) * bs i = x) (k : ℕ) :
    ∑ i, (snoc N k).flip (bs i) ∘ₗ rmul N k (b i) ∈ bimodHom N k (k + 1) := by
  intro n hn t
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.flip_apply, map_sum]
  refine ⟨Finset.sum_congr rfl fun i _ => by rw [← lmul_rmul_comm, snoc_lmul], ?_⟩
  have h1 : ∀ i, snoc N k (rmul N k (b i) (rmul N k n t)) (bs i) =
      ∑ j, snoc N k (rmul N k (b j) t) (E (bs j * n * b i) * bs i) := fun i => by
    rw [← rmul_mul]
    conv_lhs => rw [← hb (n * b i)]
    rw [map_sum, LinearMap.sum_apply, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [rmul_mul, snoc_rmul N k (hEN _), mul_assoc]
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← map_sum, hbs, snoc_mul_right]

/-! ### Inserting a central vector -/

section Central

variable {n : ℕ} (c : TensorPowerSucc N n) (hc : ∀ a ∈ N, lmul N n a c = rmul N n a c)

include hc in
/-- For a central vector `c`, the map `x ↦ c ⊗ x` on `M` is a map of bimodules. -/
theorem snoc_central_mem_bimodHom :
    (snoc N n c).comp (zeroEquiv N).toLinearMap ∈ bimodHom N 0 (n + 1) := by
  intro a ha t
  refine ⟨?_, ?_⟩
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, lmul_apply,
      zeroEquiv_tmul_smul, mul_one, ← snoc_lmul, hc a ha, snoc_rmul N n ha]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, rmul_apply,
      zeroEquiv_tmul_smul, one_mul, snoc_mul_right]

include hc in
/-- For a central vector `c`, the map `x ↦ x ⊗ c` on `M` is a map of bimodules. -/
theorem cons_central_mem_bimodHom :
    ((consₗ N n).flip c).comp (zeroEquiv N).toLinearMap ∈ bimodHom N 0 (n + 1) := by
  intro a ha t
  refine ⟨?_, ?_⟩
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.flip_apply,
      LinearMap.flip_apply, consₗ_apply, consₗ_apply, lmul_apply, zeroEquiv_tmul_smul, mul_one,
      cons_lmul]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.flip_apply,
      LinearMap.flip_apply, consₗ_apply, consₗ_apply, rmul_apply, zeroEquiv_tmul_smul, one_mul,
      ← cons_rmul, ← hc a ha, cons_mul_mem N n _ ha]

end Central

/-- The scalars of `M` are central: their left and right multiplications agree on every tensor
power. -/
theorem lmul_eq_rmul_of_mem_bot {a : M} (ha : a ∈ (⊥ : Subalgebra ℂ M)) (k : ℕ)
    (t : TensorPowerSucc N k) : lmul N k a t = rmul N k a t := by
  obtain ⟨r, rfl⟩ := Algebra.mem_bot.1 ha
  rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, LinearMap.smul_apply,
    LinearMap.smul_apply, lmul_one, rmul_one]

/-- A map of bimodules sends the central vectors of a tensor power to central vectors. -/
theorem bimodHom_map_mem_centralVectors {a b : ℕ} (φ : bimodHom N a b)
    (t : TensorPowerSucc N a) (ht : t ∈ TensorPower.centralVectors N a.succPNat) :
    φ.1 t ∈ TensorPower.centralVectors N b.succPNat :=
  fun n => bimodHom_map_central φ (fun m hm => ht ⟨m, hm⟩) n n.2

end TensorPowerSucc

end Subfactor
