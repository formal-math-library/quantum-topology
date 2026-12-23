import Canon.Subfactor.ElementaryMaps

/-!
# The elementary maps between tensor powers: how they are computed

The maps of `Canon.Subfactor.ElementaryMaps` are built by extending a map of bimodules on the
last or on the first factors of a tensor power by the identity of the other factors. This file
gives the rules by which they are computed on `y ⊗ x` and on `x ⊗ t`, their values on pure
tensors and the relations between them.
-/

namespace Subfactor

open scoped TensorProduct
open MulOpposite

universe u

namespace TensorPowerSucc

variable {M : Type u} [Ring M] [Algebra ℂ M] (N : Subalgebra ℂ M)

/-! ### Tuples and pure tensors -/

/-- Removing a place before the last from a tuple with a new last entry. -/
theorem removeNth_castSucc_snoc {α : Type*} {n : ℕ} (p : Fin (n + 1)) (f : Fin (n + 1) → α)
    (a : α) :
    Fin.removeNth p.castSucc (Fin.snoc f a : Fin (n + 2) → α) = Fin.snoc (Fin.removeNth p f) a := by
  ext j
  induction j using Fin.lastCases with
  | last =>
    rw [Fin.removeNth_apply, Fin.succAbove_castSucc_of_le p (Fin.last n) (Fin.le_last p),
      Fin.succ_last, Fin.snoc_last, Fin.snoc_last]
  | cast j =>
    rw [Fin.removeNth_apply, Fin.castSucc_succAbove_castSucc, Fin.snoc_castSucc,
      Fin.snoc_castSucc, Fin.removeNth_apply]

/-- Removing a place before the last keeps the last entry. -/
theorem removeNth_castSucc_eq_snoc {α : Type*} {n : ℕ} (p : Fin (n + 1)) (q : Fin (n + 2) → α) :
    Fin.removeNth p.castSucc q =
      Fin.snoc (Fin.removeNth p (Fin.init q)) (q (Fin.last (n + 1))) := by
  conv_lhs => rw [← Fin.snoc_init_self q]
  exact removeNth_castSucc_snoc p (Fin.init q) (q (Fin.last (n + 1)))

/-- Inserting an entry before the last keeps the last entry. -/
theorem insertNth_castSucc_eq_snoc {α : Type*} {n : ℕ} (p : Fin (n + 1)) (x : α)
    (q : Fin (n + 1) → α) :
    (Fin.insertNth p.castSucc x q : Fin (n + 2) → α) =
      Fin.snoc (Fin.insertNth p x (Fin.init q) : Fin (n + 1) → α) (q (Fin.last n)) := by
  rw [Fin.insertNth_eq_iff]
  refine ⟨?_, ?_⟩
  · rw [Fin.snoc_castSucc, Fin.insertNth_apply_same]
  · rw [removeNth_castSucc_snoc, Fin.removeNth_insertNth, Fin.snoc_init_self]

/-- A pure tensor is its first factors followed by its last factor. -/
theorem mkTprod_eq_snoc (k : ℕ) (m : Fin (k + 2) → M) :
    mkTprod N (k + 1) m = snoc N k (mkTprod N k (Fin.init m)) (m (Fin.last (k + 1))) := by
  rw [mkTprod_apply, mkTprod_apply, snoc_mk_tprod, Fin.snoc_init_self]

/-- A pure tensor is its first factor followed by the other factors. -/
theorem mkTprod_eq_cons (k : ℕ) (m : Fin (k + 2) → M) :
    mkTprod N (k + 1) m = cons N k (m 0) (mkTprod N k (Fin.tail m)) := by
  rw [mkTprod_apply, mkTprod_apply, cons_mk_tprod, Fin.cons_self_tail]

/-- Right multiplication on a pure tensor. -/
theorem rmul_mkTprod (k : ℕ) (c : M) (m : Fin (k + 1) → M) :
    rmul N k c (mkTprod N k m) =
      mkTprod N k (Function.update m (Fin.last k) (m (Fin.last k) * c)) := by
  rw [rmul_apply, mkTprod_apply, mkTprod_apply, one_tmul_smul_mk_tprod]

/-- Left multiplication on a pure tensor. -/
theorem lmul_mkTprod (k : ℕ) (c : M) (m : Fin (k + 1) → M) :
    lmul N k c (mkTprod N k m) = mkTprod N k (Function.update m 0 (c * m 0)) := by
  rw [lmul_apply, mkTprod_apply, mkTprod_apply, tmul_one_smul_mk_tprod]

/-- Inserting a copy of the entry of index `j` before it or after it gives the same tuple. -/
theorem insertNth_castSucc_self {α : Type*} {n : ℕ} (j : Fin n) (m : Fin n → α) :
    (Fin.insertNth j.castSucc (m j) m : Fin (n + 1) → α) = Fin.insertNth j.succ (m j) m := by
  rw [Fin.insertNth_eq_iff]
  refine ⟨?_, ?_⟩
  · rw [← Fin.succAbove_succ_self j, Fin.insertNth_apply_succAbove]
  · ext i
    rw [Fin.removeNth_apply]
    rcases lt_trichotomy i j with h | rfl | h
    · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.2 h),
        ← Fin.succAbove_of_castSucc_lt j.succ i (Fin.castSucc_lt_succ_iff.2 h.le),
        Fin.insertNth_apply_succAbove]
    · rw [Fin.succAbove_castSucc_self, Fin.insertNth_apply_same]
    · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.2 h.le),
        ← Fin.succAbove_of_le_castSucc j.succ i (Fin.succ_le_castSucc_iff.2 h),
        Fin.insertNth_apply_succAbove]

/-- A linear map on a tensor power is determined by its values on the pure tensors. -/
theorem linearMap_ext_mkTprod {X : Type*} [AddCommGroup X] [Module ℂ X] {k : ℕ}
    {f g : TensorPowerSucc N k →ₗ[ℂ] X} (h : ∀ m, f (mkTprod N k m) = g (mkTprod N k m)) :
    f = g := by
  refine LinearMap.ext fun t => ?_
  induction t using induction_on with
  | tprod m => exact h m
  | add s t hs ht => rw [map_add, map_add, hs, ht]

/-- The unit of `M`, as a vector of the tensor power with one factor, is central. -/
theorem lmul_mkTprod_one (a : M) :
    lmul N 0 a (mkTprod N 0 ![1]) = rmul N 0 a (mkTprod N 0 ![1]) := by
  rw [lmul_mkTprod, rmul_mkTprod]
  congr 1
  funext i
  obtain rfl : i = 0 := Fin.eq_zero i
  simp

/-- A new first factor and a new last factor are added in either order. -/
theorem cons_snoc (k : ℕ) (x : M) (y : TensorPowerSucc N k) (z : M) :
    cons N (k + 1) x (snoc N k y z) = snoc N (k + 1) (cons N k x y) z := by
  induction y using induction_on with
  | tprod m =>
    rw [snoc_mk_tprod, cons_mk_tprod, cons_mk_tprod, snoc_mk_tprod, Fin.cons_snoc_eq_snoc_cons]
  | add s t hs ht =>
    rw [map_add, LinearMap.add_apply, map_add, hs, ht, map_add, map_add, LinearMap.add_apply]

end TensorPowerSucc

namespace elementaryMaps

open TensorPowerSucc

variable {M : Type u} [Ring M] [Algebra ℂ M] (N : Subalgebra ℂ M)

/-! ### The rules of computation -/

section Expect

variable (E : M →ₗ[ℂ] M) (hEl : ∀ n ∈ N, ∀ x, E (n * x) = n * E x)
  (hEr : ∀ n ∈ N, ∀ x, E (x * n) = E x * n)

/-- `expectNext` on one more factor. -/
theorem expectNext_succ_eq (k : ℕ) (j : Fin (k + 2)) :
    expectNext N E hEl hEr (k + 1) j =
      Fin.lastCases ⟨expect N E hEl (k + 1), expect_mem_bimodHom N E hEl hEr (k + 1)⟩
        (fun i => snocMap (expectNext N E hEl hEr k i)) j :=
  rfl

/-- At the last place, `expectNext` is `y ⊗ x ↦ y E(x)`. -/
theorem expectNext_last_snoc (k : ℕ) (y : TensorPowerSucc N k) (x : M) :
    (expectNext N E hEl hEr k (Fin.last k)).1 (snoc N k y x) = rmul N k (E x) y := by
  cases k with
  | zero => exact expect_snoc N E hEl 0 y x
  | succ k =>
    rw [expectNext_succ_eq, Fin.lastCases_last]
    exact expect_snoc N E hEl (k + 1) y x

/-- At an earlier place, `expectNext` acts on the factors before the last one. -/
theorem expectNext_castSucc_snoc (k : ℕ) (i : Fin (k + 1)) (y : TensorPowerSucc N (k + 1))
    (x : M) :
    (expectNext N E hEl hEr (k + 1) i.castSucc).1 (snoc N (k + 1) y x) =
      snoc N k ((expectNext N E hEl hEr k i).1 y) x := by
  rw [expectNext_succ_eq, Fin.lastCases_castSucc, snocMap_snoc]

/-- At the first place, `expectAt` is `x ⊗ t ↦ δ • E(x) t`. -/
theorem expectAt_zero_cons (δ : ℂ) (k : ℕ) (x : M) (t : TensorPowerSucc N k) :
    (expectAt N E hEl hEr δ k 0).1 (cons N k x t) = δ • lmul N k (E x) t := by
  rw [expectAt, Fin.cases_zero, Submodule.coe_smul, LinearMap.smul_apply, consLift_cons,
    LinearMap.comp_apply]

/-- At a later place, `expectAt` is a multiple of `expectNext`. -/
theorem expectAt_succ (δ : ℂ) (k : ℕ) (i : Fin (k + 1)) (t : TensorPowerSucc N (k + 1)) :
    (expectAt N E hEl hEr δ k i.succ).1 t = δ • (expectNext N E hEl hEr k i).1 t := by
  rw [expectAt, Fin.cases_succ, Submodule.coe_smul, LinearMap.smul_apply]

end Expect

/-- At the last place, `mulAt` is `y ⊗ x ↦ y x`. -/
theorem mulAt_last_snoc (k : ℕ) (y : TensorPowerSucc N k) (x : M) :
    (mulAt N k (Fin.last k)).1 (snoc N k y x) = rmul N k x y :=
  expectNext_last_snoc N LinearMap.id _ _ k y x

/-- At an earlier place, `mulAt` acts on the factors before the last one. -/
theorem mulAt_castSucc_snoc (k : ℕ) (i : Fin (k + 1)) (y : TensorPowerSucc N (k + 1)) (x : M) :
    (mulAt N (k + 1) i.castSucc).1 (snoc N (k + 1) y x) = snoc N k ((mulAt N k i).1 y) x :=
  expectNext_castSucc_snoc N LinearMap.id _ _ k i y x

/-- `unitBefore` on one more factor. -/
theorem unitBefore_succ_eq (k : ℕ) (j : Fin (k + 2)) :
    unitBefore N (k + 1) j =
      Fin.cases ⟨cons N (k + 1) 1, cons_one_mem_bimodHom N (k + 1)⟩
        (fun i => consMap (unitBefore N k i)) j :=
  rfl

/-- At the first place, `unitBefore` is `t ↦ 1 ⊗ t`. -/
theorem unitBefore_zero (k : ℕ) (t : TensorPowerSucc N k) :
    (unitBefore N k 0).1 t = cons N k 1 t := by
  cases k with
  | zero => rfl
  | succ k => rw [unitBefore_succ_eq, Fin.cases_zero]

/-- At a later place, `unitBefore` acts on the factors after the first one. -/
theorem unitBefore_succ_cons (k : ℕ) (i : Fin (k + 1)) (x : M) (t : TensorPowerSucc N k) :
    (unitBefore N (k + 1) i.succ).1 (cons N k x t) = cons N (k + 1) x ((unitBefore N k i).1 t) := by
  rw [unitBefore_succ_eq, Fin.cases_succ, consMap_cons]

section Basis

variable (E : M →ₗ[ℂ] M) {ι : Type*} [Fintype ι] (b bs : ι → M) (hEN : ∀ x, E x ∈ N)
  (hb : ∀ x, ∑ i, b i * E (bs i * x) = x) (hbs : ∀ x, ∑ i, E (x * b i) * bs i = x)

/-- `basisAfter` on one more factor. -/
theorem basisAfter_succ_eq (k : ℕ) (j : Fin (k + 2)) :
    basisAfter N E b bs hEN hb hbs (k + 1) j =
      Fin.lastCases
        ⟨∑ i, (snoc N (k + 1)).flip (bs i) ∘ₗ rmul N (k + 1) (b i),
          sum_snoc_rmul_mem_bimodHom N E b bs hEN hb hbs (k + 1)⟩
        (fun i => snocMap (basisAfter N E b bs hEN hb hbs k i)) j :=
  rfl

/-- At the last place, `basisAfter` is the sum of the maps `t ↦ t (b i) ⊗ bs i`. -/
theorem basisAfter_last_eq (k : ℕ) :
    (basisAfter N E b bs hEN hb hbs k (Fin.last k)).1 =
      ∑ i, (snoc N k).flip (bs i) ∘ₗ rmul N k (b i) := by
  cases k with
  | zero => rfl
  | succ k => rw [basisAfter_succ_eq, Fin.lastCases_last]

/-- At the last place, `basisAfter` is `t ↦ ∑ i, t (b i) ⊗ bs i`. -/
theorem basisAfter_last (k : ℕ) (t : TensorPowerSucc N k) :
    (basisAfter N E b bs hEN hb hbs k (Fin.last k)).1 t =
      ∑ i, snoc N k (rmul N k (b i) t) (bs i) := by
  rw [basisAfter_last_eq]
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.flip_apply]

/-- At an earlier place, `basisAfter` acts on the factors before the last one. -/
theorem basisAfter_castSucc_snoc (k : ℕ) (i : Fin (k + 1)) (y : TensorPowerSucc N k) (x : M) :
    (basisAfter N E b bs hEN hb hbs (k + 1) i.castSucc).1 (snoc N k y x) =
      snoc N (k + 1) ((basisAfter N E b bs hEN hb hbs k i).1 y) x := by
  rw [basisAfter_succ_eq, Fin.lastCases_castSucc, snocMap_snoc]

/-- The value of `scaledBasisAfter`. -/
theorem scaledBasisAfter_apply (δ : ℂ) (k : ℕ) (j : Fin (k + 1)) (t : TensorPowerSucc N k) :
    (scaledBasisAfter N E b bs hEN hb hbs δ k j).1 t =
      δ⁻¹ • (basisAfter N E b bs hEN hb hbs k j).1 t :=
  rfl

end Basis

section Central

variable {n : ℕ} (c : TensorPowerSucc N n) (hc : ∀ a ∈ N, lmul N n a c = rmul N n a c)

/-- On one factor, `prepend` is `x ↦ c ⊗ x`. -/
theorem prepend_zero (x : TensorPowerSucc N 0) :
    (prepend N c hc 0).1 x = snoc N n c (zeroEquiv N x) :=
  rfl

/-- On more factors, `prepend` acts on the factors before the last one. -/
theorem prepend_succ_snoc (k : ℕ) (y : TensorPowerSucc N k) (x : M) :
    (prepend N c hc (k + 1)).1 (snoc N k y x) = snoc N (n + k + 1) ((prepend N c hc k).1 y) x :=
  snocMap_snoc (prepend N c hc k) y x

/-- `insertAt` on one more factor. -/
theorem insertAt_succ_eq (k : ℕ) (j : Fin (k + 3)) :
    insertAt N c hc (k + 1) j =
      Fin.cases (prepend N c hc (k + 1)) (fun i => consMap (insertAt N c hc k i)) j :=
  rfl

/-- At the first place, `insertAt` is `t ↦ c ⊗ t`. -/
theorem insertAt_zero (k : ℕ) : insertAt N c hc k 0 = prepend N c hc k := by
  cases k with
  | zero => rfl
  | succ k => rw [insertAt_succ_eq, Fin.cases_zero]

/-- On one factor and at the second place, `insertAt` is `x ↦ x ⊗ c`. -/
theorem insertAt_zero_one (x : TensorPowerSucc N 0) :
    (insertAt N c hc 0 1).1 x = cons N n (zeroEquiv N x) c :=
  rfl

/-- `insertAt` depends on the central vector only. -/
theorem insertAt_congr {c' : TensorPowerSucc N n} (h : c = c')
    (hc' : ∀ a ∈ N, lmul N n a c' = rmul N n a c') (k : ℕ) (j : Fin (k + 2)) :
    insertAt N c hc k j = insertAt N c' hc' k j := by
  subst h
  rfl

/-- At a later place, `insertAt` acts on the factors after the first one. -/
theorem insertAt_succ_cons (k : ℕ) (i : Fin (k + 2)) (x : M) (t : TensorPowerSucc N k) :
    (insertAt N c hc (k + 1) i.succ).1 (cons N k x t) =
      cons N (n + k + 1) x ((insertAt N c hc k i).1 t) := by
  rw [insertAt_succ_eq, Fin.cases_succ, consMap_cons]
  rfl

end Central

/-- The first component of `withRestriction` is the map. -/
theorem withRestriction_fst {a b : ℕ} (φ : bimodHom N a b) : (withRestriction N φ).1 = φ.1 :=
  rfl

/-- The second component of `withRestriction` takes the values of the map. -/
theorem coe_withRestriction_snd {a b : ℕ} (φ : bimodHom N a b)
    (v : TensorPower.centralVectors N a.succPNat) :
    ((withRestriction N φ).2 v).1 = φ.1 v.1 :=
  rfl

/-! ### Values on pure tensors -/

section Expect

variable (E : M →ₗ[ℂ] M) (hEl : ∀ n ∈ N, ∀ x, E (n * x) = n * E x)
  (hEr : ∀ n ∈ N, ∀ x, E (x * n) = E x * n)

/-- **The value of `expectNext` on a pure tensor**: the factor of index `j` is multiplied by `E`
of the next one, which is removed. -/
theorem expectNext_mkTprod : ∀ (k : ℕ) (j : Fin (k + 1)) (m : Fin (k + 2) → M),
    (expectNext N E hEl hEr k j).1 (mkTprod N (k + 1) m) =
      mkTprod N k (Fin.removeNth j.succ
        (Function.update m j.castSucc (m j.castSucc * E (m j.succ))))
  | 0, j, m => by
    obtain rfl : j = Fin.last 0 := Fin.eq_zero j
    rw [mkTprod_eq_snoc, expectNext_last_snoc, rmul_mkTprod, Fin.succ_last, Fin.removeNth_last,
      Fin.init_update_castSucc]
    rfl
  | k + 1, j, m => by
    induction j using Fin.lastCases with
    | last =>
      rw [mkTprod_eq_snoc, expectNext_last_snoc, rmul_mkTprod, Fin.succ_last, Fin.removeNth_last,
        Fin.init_update_castSucc]
      rfl
    | cast i =>
      rw [mkTprod_eq_snoc, expectNext_castSucc_snoc, expectNext_mkTprod k i, Fin.succ_castSucc,
        removeNth_castSucc_eq_snoc, Fin.init_update_castSucc,
        Function.update_of_ne (Fin.castSucc_lt_last _).ne', mkTprod_apply, mkTprod_apply,
        snoc_mk_tprod]
      rfl

/-- **The value of `expectAt` at the first place on a pure tensor**: the first factor is removed
and `E` of it is multiplied into the next one. -/
theorem expectAt_zero_mkTprod (δ : ℂ) (k : ℕ) (m : Fin (k + 2) → M) :
    (expectAt N E hEl hEr δ k 0).1 (mkTprod N (k + 1) m) =
      δ • mkTprod N k (Function.update (Fin.tail m) 0 (E (m 0) * m 1)) := by
  rw [mkTprod_eq_cons, expectAt_zero_cons, lmul_mkTprod]
  rfl

end Expect

/-- **The value of `mulAt` on a pure tensor**: the factor of index `j` is multiplied by the next
one, which is removed. -/
theorem mulAt_mkTprod (k : ℕ) (j : Fin (k + 1)) (m : Fin (k + 2) → M) :
    (mulAt N k j).1 (mkTprod N (k + 1) m) =
      mkTprod N k (Fin.removeNth j.succ (Function.update m j.castSucc (m j.castSucc * m j.succ))) :=
  expectNext_mkTprod N LinearMap.id _ _ k j m

/-- **The value of `unitBefore` on a pure tensor**: the unit is inserted at the place `j`. -/
theorem unitBefore_mkTprod : ∀ (k : ℕ) (j : Fin (k + 1)) (m : Fin (k + 1) → M),
    (unitBefore N k j).1 (mkTprod N k m) = mkTprod N (k + 1) (Fin.insertNth j.castSucc 1 m)
  | k, j, m => by
    induction j using Fin.cases with
    | zero =>
      rw [unitBefore_zero, Fin.castSucc_zero, Fin.insertNth_zero', mkTprod_apply, mkTprod_apply,
        cons_mk_tprod]
    | succ i =>
      cases k with
      | zero => exact i.elim0
      | succ k =>
        rw [mkTprod_eq_cons, unitBefore_succ_cons, unitBefore_mkTprod k i, ← Fin.succ_castSucc,
          ← Fin.cons_self_tail m, Fin.insertNth_succ_cons, Fin.cons_zero, Fin.tail_cons,
          mkTprod_apply, mkTprod_apply, cons_mk_tprod]

section Basis

variable (E : M →ₗ[ℂ] M) {ι : Type*} [Fintype ι] (b bs : ι → M) (hEN : ∀ x, E x ∈ N)
  (hb : ∀ x, ∑ i, b i * E (bs i * x) = x) (hbs : ∀ x, ∑ i, E (x * b i) * bs i = x)

/-- **The value of `basisAfter` on a pure tensor**: the factor of index `j` is multiplied by the
elements `b i` and the elements `bs i` are inserted after it. -/
theorem basisAfter_mkTprod : ∀ (k : ℕ) (j : Fin (k + 1)) (m : Fin (k + 1) → M),
    (basisAfter N E b bs hEN hb hbs k j).1 (mkTprod N k m) =
      ∑ i, mkTprod N (k + 1) (Fin.insertNth j.succ (bs i) (Function.update m j (m j * b i)))
  | 0, j, m => by
    obtain rfl : j = Fin.last 0 := Fin.eq_zero j
    rw [basisAfter_last]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [rmul_mkTprod, Fin.succ_last, Fin.insertNth_last', mkTprod_apply, mkTprod_apply,
      snoc_mk_tprod]
  | k + 1, j, m => by
    induction j using Fin.lastCases with
    | last =>
      rw [basisAfter_last]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [rmul_mkTprod, Fin.succ_last, Fin.insertNth_last', mkTprod_apply, mkTprod_apply,
        snoc_mk_tprod]
    | cast i =>
      rw [mkTprod_eq_snoc, basisAfter_castSucc_snoc, basisAfter_mkTprod k i, map_sum,
        LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Fin.succ_castSucc, insertNth_castSucc_eq_snoc, Fin.init_update_castSucc,
        Function.update_of_ne (Fin.castSucc_lt_last _).ne', mkTprod_apply, mkTprod_apply,
        snoc_mk_tprod]
      rfl

end Basis

/-! ### Relations between the maps -/

/-- **The unit on the left.** Inserting the unit before a factor and multiplying it with that
factor changes nothing: `μ (η t) = t`. -/
theorem mulAt_unitBefore (k : ℕ) (j : Fin (k + 1)) (t : TensorPowerSucc N k) :
    (mulAt N k j).1 ((unitBefore N k j).1 t) = t := by
  induction t using induction_on with
  | tprod m =>
    rw [← mkTprod_apply, unitBefore_mkTprod, mulAt_mkTprod]
    congr 1
    have h1 : (Fin.insertNth j.castSucc 1 m : Fin (k + 2) → M) j.castSucc = 1 :=
      Fin.insertNth_apply_same _ _ _
    have h2 : (Fin.insertNth j.castSucc 1 m : Fin (k + 2) → M) j.succ = m j := by
      rw [← Fin.succAbove_castSucc_self j, Fin.insertNth_apply_succAbove]
    rw [h1, h2, one_mul, Fin.update_insertNth, insertNth_castSucc_self, Fin.removeNth_insertNth]
  | add s t hs ht => rw [map_add, map_add, hs, ht]

section Expect

variable (E : M →ₗ[ℂ] M) (hEl : ∀ n ∈ N, ∀ x, E (n * x) = n * E x)
  (hEr : ∀ n ∈ N, ∀ x, E (x * n) = E x * n)

/-- For a unital `E`, applying `E` to an inserted unit and multiplying the result into the
factor before it changes nothing. -/
theorem expectNext_unitBefore_succ (hE1 : E 1 = 1) (k : ℕ) (i : Fin k)
    (t : TensorPowerSucc N k) :
    (expectNext N E hEl hEr k i.castSucc).1 ((unitBefore N k i.succ).1 t) = t := by
  induction t using induction_on with
  | tprod m =>
    rw [← mkTprod_apply, unitBefore_mkTprod, expectNext_mkTprod]
    congr 1
    rw [Fin.succ_castSucc, Fin.insertNth_apply_same, hE1, mul_one, Function.update_eq_self,
      Fin.removeNth_insertNth]
  | add s t hs ht => rw [map_add, map_add, hs, ht]

/-- **The expectation of the unit.** For a unital `E`, inserting the unit and applying `E` to it
multiplies by `δ`: `a (η t) = δ • t`. -/
theorem expectAt_unitBefore (hE1 : E 1 = 1) (δ : ℂ) (k : ℕ) (j : Fin (k + 1))
    (t : TensorPowerSucc N k) :
    (expectAt N E hEl hEr δ k j.castSucc).1 ((unitBefore N k j).1 t) = δ • t := by
  induction j using Fin.cases with
  | zero => rw [Fin.castSucc_zero, unitBefore_zero, expectAt_zero_cons, hE1, lmul_one]
  | succ i =>
    rw [← Fin.succ_castSucc, expectAt_succ, expectNext_unitBefore_succ N E hEl hEr hE1]

end Expect

/-- **The unit on the right.** Inserting the unit after a factor and multiplying that factor
with it changes nothing. -/
theorem mulAt_castSucc_unitBefore_succ (k : ℕ) (i : Fin k) (t : TensorPowerSucc N k) :
    (mulAt N k i.castSucc).1 ((unitBefore N k i.succ).1 t) = t :=
  expectNext_unitBefore_succ N LinearMap.id _ _ rfl k i t

section Basis

variable (E : M →ₗ[ℂ] M) {ι : Type*} [Fintype ι] (b bs : ι → M) (hEN : ∀ x, E x ∈ N)
  (hb : ∀ x, ∑ i, b i * E (bs i * x) = x) (hbs : ∀ x, ∑ i, E (x * b i) * bs i = x)

/-- Inserting a dual pair of families after a factor and then multiplying that factor by `F` of
the inserted one multiplies by `r` when `∑ i, b i * F (bs i) = r • 1`. -/
theorem expectNext_basisAfter (F : M →ₗ[ℂ] M) (hFl : ∀ n ∈ N, ∀ x, F (n * x) = n * F x)
    (hFr : ∀ n ∈ N, ∀ x, F (x * n) = F x * n) {r : ℂ} (hr : ∑ i, b i * F (bs i) = r • 1)
    (k : ℕ) (j : Fin (k + 1)) (t : TensorPowerSucc N k) :
    (expectNext N F hFl hFr k j).1 ((basisAfter N E b bs hEN hb hbs k j).1 t) = r • t := by
  induction t using induction_on with
  | tprod m =>
    rw [← mkTprod_apply, basisAfter_mkTprod, map_sum]
    have h : ∀ i, (expectNext N F hFl hFr k j).1 (mkTprod N (k + 1)
        (Fin.insertNth j.succ (bs i) (Function.update m j (m j * b i)))) =
        mkTprod N k (Function.update m j (m j * (b i * F (bs i)))) := fun i => by
      rw [expectNext_mkTprod]
      congr 1
      have h1 : (Fin.insertNth j.succ (bs i) (Function.update m j (m j * b i)) :
          Fin (k + 2) → M) j.castSucc = m j * b i := by
        rw [← Fin.succAbove_succ_self j, Fin.insertNth_apply_succAbove, Function.update_self]
      rw [Fin.insertNth_apply_same, h1]
      conv_lhs => rw [← Fin.succAbove_succ_self j]
      rw [Fin.removeNth_update_succAbove, Fin.removeNth_insertNth, Function.update_idem,
        mul_assoc]
    rw [Finset.sum_congr rfl fun i _ => h i, ← MultilinearMap.map_update_sum, ← Finset.mul_sum,
      hr, mul_smul_comm, mul_one, MultilinearMap.map_update_smul, Function.update_eq_self]
  | add s t hs ht => rw [map_add, map_add, hs, ht, smul_add]

/-- **Multiplying the inserted basis.** If `∑ i, b i * bs i = r • 1`, inserting the two families
after a factor and multiplying them gives `r` times the identity: `μ (κ t) = r • t`. -/
theorem mulAt_basisAfter {r : ℂ} (hr : ∑ i, b i * bs i = r • 1) (k : ℕ) (j : Fin (k + 1))
    (t : TensorPowerSucc N k) :
    (mulAt N k j).1 ((basisAfter N E b bs hEN hb hbs k j).1 t) = r • t :=
  expectNext_basisAfter N E b bs hEN hb hbs LinearMap.id _ _ hr k j t

/-- **The expectation of the inserted basis.** Inserting the two families after a factor and
applying `E` to the second one gives back the tensor, up to the factor `δ`. -/
theorem expectAt_succ_basisAfter (hEl : ∀ n ∈ N, ∀ x, E (n * x) = n * E x)
    (hEr : ∀ n ∈ N, ∀ x, E (x * n) = E x * n) (δ : ℂ) (k : ℕ) (j : Fin (k + 1))
    (t : TensorPowerSucc N k) :
    (expectAt N E hEl hEr δ k j.succ).1 ((basisAfter N E b bs hEN hb hbs k j).1 t) = δ • t := by
  have h1 : ∑ i, b i * E (bs i) = (1 : ℂ) • (1 : M) := by
    rw [one_smul]
    have h := hb 1
    simp only [mul_one] at h
    exact h
  rw [expectAt_succ, expectNext_basisAfter N E b bs hEN hb hbs E hEl hEr h1, one_smul]

/-- **The basis does not matter.** Two pairs of families that are dual to each other for the
same map `E` give the same map. -/
theorem basisAfter_eq {ι' : Type*} [Fintype ι'] (b' bs' : ι' → M)
    (hb' : ∀ x, ∑ i, b' i * E (bs' i * x) = x) (hbs' : ∀ x, ∑ i, E (x * b' i) * bs' i = x) :
    ∀ (k : ℕ) (j : Fin (k + 1)),
      basisAfter N E b bs hEN hb hbs k j = basisAfter N E b' bs' hEN hb' hbs' k j := by
  have hlast : ∀ k, (∑ i, (snoc N k).flip (bs i) ∘ₗ rmul N k (b i)) =
      ∑ i, (snoc N k).flip (bs' i) ∘ₗ rmul N k (b' i) := by
    intro k
    refine LinearMap.ext fun t => ?_
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.flip_apply]
    have h1 : ∀ i, snoc N k (rmul N k (b i) t) (bs i) =
        ∑ l, snoc N k (rmul N k (b' l) t) (E (bs' l * b i) * bs i) := fun i => by
      conv_lhs => rw [← hb' (b i)]
      rw [map_sum, LinearMap.sum_apply, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [rmul_mul, snoc_rmul N k (hEN _)]
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← map_sum, hbs]
  intro k
  induction k with
  | zero => intro j; exact Subtype.ext (hlast 0)
  | succ k ih =>
    intro j
    induction j using Fin.lastCases with
    | last =>
      refine Subtype.ext ?_
      rw [basisAfter_last_eq, basisAfter_last_eq, hlast]
    | cast i =>
      rw [basisAfter_succ_eq, basisAfter_succ_eq, Fin.lastCases_castSucc,
        Fin.lastCases_castSucc, ih i]

/-- **Multiplying the inserted basis**, with the scalar: if `∑ i, b i * bs i = r • 1`, then
`μ (κ t) = (δ⁻¹ * r) • t`. -/
theorem mulAt_scaledBasisAfter {r : ℂ} (hr : ∑ i, b i * bs i = r • 1) (δ : ℂ) (k : ℕ)
    (j : Fin (k + 1)) (t : TensorPowerSucc N k) :
    (mulAt N k j).1 ((scaledBasisAfter N E b bs hEN hb hbs δ k j).1 t) = (δ⁻¹ * r) • t := by
  rw [scaledBasisAfter_apply, map_smul, mulAt_basisAfter N E b bs hEN hb hbs hr, smul_smul]

/-- **The expectation of the inserted basis**, with the scalars: for `δ ≠ 0`, inserting the two
families after a factor and applying `E` to the second one gives back the tensor:
`a (κ t) = t`. -/
theorem expectAt_succ_scaledBasisAfter (hEl : ∀ n ∈ N, ∀ x, E (n * x) = n * E x)
    (hEr : ∀ n ∈ N, ∀ x, E (x * n) = E x * n) {δ : ℂ} (hδ : δ ≠ 0) (k : ℕ) (j : Fin (k + 1))
    (t : TensorPowerSucc N k) :
    (expectAt N E hEl hEr δ k j.succ).1 ((scaledBasisAfter N E b bs hEN hb hbs δ k j).1 t) =
      t := by
  rw [scaledBasisAfter_apply, map_smul, expectAt_succ_basisAfter N E b bs hEN hb hbs hEl hEr,
    smul_smul, inv_mul_cancel₀ hδ, one_smul]

/-- **The basis does not matter**, with the scalar. -/
theorem scaledBasisAfter_eq {ι' : Type*} [Fintype ι'] (b' bs' : ι' → M)
    (hb' : ∀ x, ∑ i, b' i * E (bs' i * x) = x) (hbs' : ∀ x, ∑ i, E (x * b' i) * bs' i = x)
    (δ : ℂ) (k : ℕ) (j : Fin (k + 1)) :
    scaledBasisAfter N E b bs hEN hb hbs δ k j =
      scaledBasisAfter N E b' bs' hEN hb' hbs' δ k j := by
  rw [scaledBasisAfter, scaledBasisAfter, basisAfter_eq N E b bs hEN hb hbs b' bs' hb' hbs']

end Basis

end elementaryMaps

end Subfactor
