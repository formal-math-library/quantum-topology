import Canon.Other.Proofs.DiagramAlgebra.MarkovTrace
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.HeckeAlgebra.NormalForm
import Mathlib.Tactic.LinearCombination

/-!
# Existence and uniqueness of Ocneanu and Markov traces

For every `τ` there is exactly one Ocneanu trace with parameter `τ` on the inductive limit of
the Hecke algebras. It is the composite of the conditional expectations
`HeckeAlgebra a b (n + 1) → HeckeAlgebra a b n`, which are bimodule maps sending `y * T * x` to
`τ • (y * x)`. Cyclicity is proved by induction on the number of strands.
-/

namespace Canon.HeckeAlgebra

variable {R : Type*} [CommRing R] {a b τ : R} {n : ℕ}

variable (a b n) in
/-- A coset word of the algebra on `n + 1` strands with its last generator removed. -/
noncomputable def lowerWord (k : ℕ) : HeckeAlgebra a b n :=
  ((List.range' k (n - 1 - k)).map (gen a b n)).prod

/-- A coset word other than the empty one is its lower word followed by the last generator. -/
theorem cosetWord_eq_lowerWord_mul {k : ℕ} (h : k ≤ n) :
    cosetWord a b (n + 1) k =
      ofLE (n + 1).le_succ (lowerWord a b (n + 1) k) * gen a b (n + 2) n := by
  rw [cosetWord, lowerWord, show n + 1 - k = n - k + 1 by omega, List.range'_1_concat,
    List.map_append, List.prod_append, map_list_prod, List.map_map,
    show k + (n - k) = n by omega]
  simp only [Nat.add_sub_cancel, List.map_singleton, List.prod_singleton]
  congr 2
  refine List.map_congr_left fun i hi ↦ (ofLE_gen _ ?_).symm
  have := List.mem_range'_1.1 hi
  omega

/-- A lower word is a coset word of one strand fewer. -/
theorem lowerWord_eq_cosetWord (k : ℕ) : lowerWord a b (n + 1) k = cosetWord a b n k := rfl

/-- The last generator commutes with the algebra on two strands fewer. -/
theorem commute_gen_ofLE (z : HeckeAlgebra a b n) :
    Commute (gen a b (n + 2) n) (ofLE (n + 1).le_succ (ofLE n.le_succ z)) := by
  induction z using induction_on with
  | scalar r =>
    rw [AlgHom.commutes, AlgHom.commutes]
    exact Algebra.commute_algebraMap_right r _
  | gen i =>
    rw [T_eq_gen, ofLE_gen _ (by omega), ofLE_gen _ (by omega)]
    exact gen_comm (Or.inr (by omega))
  | mul x y hx hy => rw [map_mul, map_mul]; exact hx.mul_right hy
  | add x y hx hy => rw [map_add, map_add]; exact hx.add_right hy

variable (a b τ n) in
/-- The conditional expectation onto the algebra with one strand fewer: it keeps the coefficient
of the empty coset word and replaces the last generator in the other words by `τ`. -/
noncomputable def condExp : HeckeAlgebra a b (n + 1) →ₗ[R] HeckeAlgebra a b n :=
  LinearMap.comp
    ((LinearMap.proj (φ := fun _ : Fin (n + 1) ↦ HeckeAlgebra a b n) (Fin.last n)) +
      τ • ∑ k : Fin n, LinearMap.comp (LinearMap.mulLeft R (lowerWord a b n k.val))
        (LinearMap.proj (φ := fun _ : Fin (n + 1) ↦ HeckeAlgebra a b n) k.castSucc))
    (toCoords a b n)

/-- The expectation of a nonempty coset word times `x` is `τ` times the lower word times `x`. -/
theorem condExp_cosetWord_mul (k : Fin n) (x : HeckeAlgebra a b n) :
    condExp a b τ n (cosetWord a b n k.val * ofLE n.le_succ x) =
      τ • (lowerWord a b n k.val * x) := by
  rw [show cosetWord a b n k.val * ofLE n.le_succ x = ofCoords a b n (Pi.single k.castSucc x) from
    (ofCoords_single k.castSucc x).symm]
  simp [condExp, toCoords_ofCoords, Pi.single_apply, k.castSucc_lt_last.ne']

/-- The expectation fixes the algebra with one strand fewer. -/
theorem condExp_ofLE (x : HeckeAlgebra a b n) :
    condExp a b τ n (ofLE n.le_succ x) = x := by
  rw [show ofLE n.le_succ x = ofCoords a b n (Pi.single (Fin.last n) x) by
    rw [ofCoords_single, Fin.val_last, cosetWord_self, one_mul]]
  simp [condExp, toCoords_ofCoords, Fin.ext_iff, Nat.ne_of_lt]

/-- The expectation is linear over the smaller algebra on the right. -/
theorem condExp_mul_ofLE (h : HeckeAlgebra a b (n + 1)) (x : HeckeAlgebra a b n) :
    condExp a b τ n (h * ofLE n.le_succ x) = condExp a b τ n h * x := by
  induction h using induction_coset with
  | word k y =>
    rw [mul_assoc, ← map_mul]
    induction k using Fin.lastCases with
    | last => simp only [Fin.val_last, cosetWord_self, one_mul, condExp_ofLE]
    | cast k =>
      simp only [Fin.val_castSucc, condExp_cosetWord_mul, smul_mul_assoc, mul_assoc]
  | add u v hu hv => rw [add_mul, map_add, map_add, hu, hv, add_mul]

/-- The expectation replaces the last generator between elements of the smaller algebra by `τ`. -/
theorem condExp_mul_gen_mul (y x : HeckeAlgebra a b (n + 1)) :
    condExp a b τ (n + 1)
        (ofLE (n + 1).le_succ y * gen a b (n + 2) n * ofLE (n + 1).le_succ x) = τ • (y * x) := by
  induction y using induction_coset generalizing x with
  | word k z =>
    rw [map_mul (ofLE (n + 1).le_succ), mul_assoc _ (ofLE (n + 1).le_succ (ofLE n.le_succ z)),
      ← (commute_gen_ofLE z).eq, ← mul_assoc, ← lowerWord_eq_cosetWord,
      ← cosetWord_eq_lowerWord_mul (Nat.le_of_lt_succ k.isLt), mul_assoc, ← map_mul,
      condExp_cosetWord_mul, mul_assoc]
  | add u v hu hv => simp only [map_add, add_mul, smul_add, hu, hv]

/-- The expectation is linear over the smaller algebra on the left. -/
theorem condExp_ofLE_mul (x : HeckeAlgebra a b n) (h : HeckeAlgebra a b (n + 1)) :
    condExp a b τ n (ofLE n.le_succ x * h) = x * condExp a b τ n h := by
  induction h using induction_coset with
  | word k y =>
    induction k using Fin.lastCases with
    | last => simp only [Fin.val_last, cosetWord_self, one_mul, ← map_mul, condExp_ofLE]
    | cast k =>
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := k.isLt; omega⟩
      rw [Fin.val_castSucc, condExp_cosetWord_mul,
        cosetWord_eq_lowerWord_mul (Nat.le_of_lt_succ k.isLt), ← mul_assoc, ← mul_assoc,
        ← map_mul, condExp_mul_gen_mul, mul_smul_comm, mul_assoc]
  | add u v hu hv => rw [mul_add, map_add, map_add, hu, hv, mul_add]

/-- The expectation of an element of the smaller algebra between two last generators. -/
theorem condExp_gen_mul_gen (x : HeckeAlgebra a b (n + 1)) :
    condExp a b τ (n + 1) (gen a b (n + 2) n * ofLE (n + 1).le_succ x * gen a b (n + 2) n) =
      (a * τ) • x + b • ofLE n.le_succ (condExp a b τ n x) := by
  induction x using induction_coset with
  | word k z =>
    induction k using Fin.lastCases with
    | last =>
      simp only [Fin.val_last, cosetWord_self, one_mul, condExp_ofLE]
      rw [(commute_gen_ofLE z).eq, mul_assoc, gen_mul_self (by omega), mul_add, mul_smul_comm,
        mul_smul_comm, mul_one, map_add, map_smul, map_smul, condExp_ofLE]
      rw [show ofLE (n + 1).le_succ (ofLE n.le_succ z) * gen a b (n + 2) n =
          ofLE (n + 1).le_succ (ofLE n.le_succ z) * gen a b (n + 2) n *
            ofLE (n + 1).le_succ 1 by rw [map_one, mul_one],
        condExp_mul_gen_mul, mul_one, smul_smul]
    | cast k =>
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := k.isLt; omega⟩
      rw [Fin.val_castSucc, condExp_cosetWord_mul,
        cosetWord_eq_lowerWord_mul (Nat.le_of_lt_succ k.isLt)]
      set u := lowerWord a b (m + 1) k.val
      set T₂ := gen a b (m + 3) (m + 1)
      set S := gen a b (m + 2) m
      set U := ofLE (a := a) (b := b) (m + 2).le_succ (ofLE (m + 1).le_succ u) with hU
      set Z := ofLE (a := a) (b := b) (m + 2).le_succ (ofLE (m + 1).le_succ z) with hZ
      set S' := ofLE (a := a) (b := b) (m + 2).le_succ S with hS'
      have hbraid : T₂ * S' * T₂ = S' * T₂ * S' := by
        rw [hS', ofLE_gen _ (by omega)]
        exact (gen_braid (by omega)).symm
      have hu : T₂ * U = U * T₂ := (commute_gen_ofLE u).eq
      have hz : T₂ * Z = Z * T₂ := (commute_gen_ofLE z).eq
      have hexp : T₂ * ofLE (m + 2).le_succ (ofLE (m + 1).le_succ u * S * ofLE (m + 1).le_succ z) *
          T₂ = ofLE (m + 2).le_succ (ofLE (m + 1).le_succ u * S) * T₂ *
            ofLE (m + 2).le_succ (S * ofLE (m + 1).le_succ z) := by
        simp only [map_mul, ← hU, ← hZ, ← hS']
        calc T₂ * (U * S' * Z) * T₂ = T₂ * U * (S' * (Z * T₂)) := by simp only [mul_assoc]
          _ = U * T₂ * (S' * (T₂ * Z)) := by rw [hu, hz]
          _ = U * (T₂ * S' * T₂) * Z := by simp only [mul_assoc]
          _ = _ := by rw [hbraid]; simp only [mul_assoc]
      rw [hexp]
      calc condExp a b τ (m + 2) (ofLE (m + 2).le_succ (ofLE (m + 1).le_succ u * S) * T₂ *
              ofLE (m + 2).le_succ (S * ofLE (m + 1).le_succ z))
        _ = τ • (ofLE (m + 1).le_succ u * (S * S) * ofLE (m + 1).le_succ z) := by
            rw [condExp_mul_gen_mul]
            simp only [mul_assoc]
        _ = _ := by
            rw [gen_mul_self (by omega), mul_add, add_mul, smul_add, mul_smul_comm,
              smul_mul_assoc, mul_smul_comm, mul_one, smul_mul_assoc, ← map_mul, map_smul,
              smul_smul, mul_comm τ a, smul_comm τ b]
  | add u v hu hv =>
    simp only [map_add, mul_add, add_mul, smul_add, hu, hv]
    abel

variable (a b τ) in
/-- The Ocneanu trace on the algebra on `n` strands, built from the conditional expectations. -/
noncomputable def traceAux : (n : ℕ) → HeckeAlgebra a b n →ₗ[R] R
  | 0 => (zeroEquiv a b).toLinearMap
  | n + 1 => (traceAux n).comp (condExp a b τ n)

/-- The trace on one strand more is the trace of the expectation. -/
theorem traceAux_succ (h : HeckeAlgebra a b (n + 1)) :
    traceAux a b τ (n + 1) h = traceAux a b τ n (condExp a b τ n h) := rfl

/-- The traces are compatible with the inclusions. -/
theorem traceAux_ofLE {m : ℕ} (h : n ≤ m) (x : HeckeAlgebra a b n) :
    traceAux a b τ m (ofLE h x) = traceAux a b τ n x := by
  induction m, h using Nat.le_induction with
  | base => rw [show ofLE le_rfl x = x from DirectedSystem.map_self (f := fun _ _ h ↦ ofLE h) x]
  | succ m h ih =>
    rw [← show ofLE m.le_succ (ofLE h x) = ofLE (h.trans m.le_succ) x from
      DirectedSystem.map_map (f := fun _ _ h ↦ ofLE h) h m.le_succ x, traceAux_succ, condExp_ofLE,
      ih]

/-- The trace of one is one. -/
theorem traceAux_one : traceAux a b τ n 1 = 1 := by
  rw [← map_one (ofLE (a := a) (b := b) n.zero_le), traceAux_ofLE]
  exact map_one (zeroEquiv a b)

/-- The trace is symmetric. -/
theorem traceAux_mul_comm : ∀ (n : ℕ) (x y : HeckeAlgebra a b n),
    traceAux a b τ n (x * y) = traceAux a b τ n (y * x)
  | 0, x, y => by simp [traceAux, mul_comm]
  | n + 1, x, y => by
    induction y using induction_on generalizing x with
    | scalar r => rw [Algebra.commutes]
    | mul u v hu hv => rw [← mul_assoc, hv, ← mul_assoc, hu, mul_assoc]
    | add u v hu hv => rw [mul_add, add_mul, map_add, map_add, hu, hv]
    | gen i =>
      rw [T_eq_gen]
      obtain hi | hi : i.val + 1 < n ∨ i.val + 1 = n := by omega
      · rw [← ofLE_gen n.le_succ hi, traceAux_succ, traceAux_succ, condExp_mul_ofLE,
          condExp_ofLE_mul, traceAux_mul_comm n]
      · obtain ⟨i, hi'⟩ := i
        obtain rfl : n = i + 1 := hi.symm
        change traceAux a b τ (i + 2) (x * gen a b (i + 2) i) =
          traceAux a b τ (i + 2) (gen a b (i + 2) i * x)
        induction x using induction_coset with
        | word k z =>
          rw [traceAux_succ (n := i + 1), traceAux_succ (n := i + 1)]
          induction k using Fin.lastCases with
          | last =>
            simp only [Fin.val_last, cosetWord_self, one_mul]
            have h₁ := condExp_mul_gen_mul (τ := τ) z 1
            have h₂ := condExp_mul_gen_mul (τ := τ) 1 z
            rw [map_one, mul_one, mul_one] at h₁
            rw [map_one, one_mul, one_mul] at h₂
            rw [h₁, h₂]
          | cast k =>
            rw [Fin.val_castSucc, cosetWord_eq_lowerWord_mul (Nat.le_of_lt_succ k.isLt)]
            set u := lowerWord a b (i + 1) k.val
            rw [mul_assoc (ofLE _ u), mul_assoc (ofLE _ u), condExp_ofLE_mul, condExp_gen_mul_gen]
            simp only [← mul_assoc]
            rw [condExp_mul_ofLE, condExp_gen_mul_gen, mul_add, add_mul, map_add, map_add,
              mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc]
            simp only [map_smul]
            rw [traceAux_succ (ofLE i.le_succ _ * z), traceAux_succ (u * ofLE _ _),
              condExp_mul_ofLE, condExp_ofLE_mul]
        | add u v hu hv => rw [add_mul, mul_add, map_add, map_add, hu, hv]

variable (a b τ) in
/-- The Ocneanu trace on the inductive limit. -/
noncomputable def ocneanuTrace : Limit a b →ₗ[R] R :=
  DirectLimit.Module.lift R ℕ (HeckeAlgebra a b) (fun _ _ h ↦ ofLE h) (traceAux a b τ)
    fun _ _ h x ↦ traceAux_ofLE h x

/-- On each level the Ocneanu trace is that of the level. -/
theorem ocneanuTrace_toLimit (x : HeckeAlgebra a b n) :
    ocneanuTrace a b τ (toLimit a b n x) = traceAux a b τ n x := rfl

/-- Two elements of the limit come from a common level. -/
theorem exists_toLimit₂ (x y : Limit a b) :
    ∃ m u v, toLimit a b m u = x ∧ toLimit a b m v = y := by
  induction x using DirectLimit.induction with | _ i u
  induction y using DirectLimit.induction with | _ j v
  exact ⟨max i j, ofLE (le_max_left i j) u, ofLE (le_max_right i j) v, toLimit_ofLE _ _,
    toLimit_ofLE _ _⟩

/-- The last generator is the value of `gen` at the last index. -/
theorem T_last_eq_gen : T a b (n + 2) (Fin.last n) = gen a b (n + 2) n :=
  T_eq_gen (n := n + 2) (Fin.last n)

/-- The trace built from the expectations is an Ocneanu trace with parameter `τ`. -/
theorem isOcneanuTrace_ocneanuTrace : IsOcneanuTrace τ (ocneanuTrace a b τ) where
  map_one := by rw [← map_one (toLimit a b 0), ocneanuTrace_toLimit, traceAux_one]
  map_mul_comm x y := by
    obtain ⟨m, u, v, rfl, rfl⟩ := exists_toLimit₂ x y
    rw [← map_mul, ← map_mul, ocneanuTrace_toLimit, ocneanuTrace_toLimit, traceAux_mul_comm]
  map_mul_T n x := by
    rw [← toLimit_ofLE (n + 1).le_succ x, ← map_mul, ocneanuTrace_toLimit, ocneanuTrace_toLimit,
      traceAux_succ, T_last_eq_gen]
    have h := condExp_mul_gen_mul (τ := τ) x 1
    rw [map_one, mul_one, mul_one] at h
    rw [h, map_smul, smul_eq_mul, traceAux_ofLE]

/-- An Ocneanu trace agrees on each level with the trace built from the expectations. -/
theorem IsOcneanuTrace.toLimit_eq {tr : Limit a b →ₗ[R] R} (h : IsOcneanuTrace τ tr) :
    ∀ (n : ℕ) (x : HeckeAlgebra a b n), tr (toLimit a b n x) = traceAux a b τ n x
  | 0, x => by
    obtain ⟨r, rfl⟩ := (zeroEquiv a b).symm.surjective x
    have hr : (zeroEquiv a b).symm r = r • 1 := Algebra.algebraMap_eq_smul_one r
    simp only [hr, map_smul, map_one, h.map_one, traceAux_one]
  | n + 1, x => by
    induction x using induction_coset with
    | word k z =>
      induction k using Fin.lastCases with
      | last =>
        simp only [Fin.val_last, cosetWord_self, one_mul]
        rw [toLimit_ofLE, h.toLimit_eq n z, traceAux_ofLE]
      | cast k =>
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := k.isLt; omega⟩
        rw [Fin.val_castSucc, traceAux_succ, condExp_cosetWord_mul, map_smul,
          cosetWord_eq_lowerWord_mul (Nat.le_of_lt_succ k.isLt), map_mul, h.map_mul_comm,
          ← map_mul, ← mul_assoc, ← map_mul, map_mul, toLimit_ofLE, ← T_last_eq_gen, h.map_mul_T,
          h.toLimit_eq (m + 1), traceAux_mul_comm, smul_eq_mul]
    | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]

/-- The Ocneanu trace with parameter `τ` is unique. -/
theorem IsOcneanuTrace.eq_ocneanuTrace {tr : Limit a b →ₗ[R] R} (h : IsOcneanuTrace τ tr) :
    tr = ocneanuTrace a b τ :=
  DirectLimit.Module.hom_ext fun n ↦ LinearMap.ext (h.toLimit_eq n)

/-- For every parameter there is exactly one Ocneanu trace. -/
theorem existsUnique_isOcneanuTrace : ∃! tr : Limit a b →ₗ[R] R, IsOcneanuTrace τ tr :=
  ⟨_, isOcneanuTrace_ocneanuTrace, fun _ h ↦ h.eq_ocneanuTrace⟩

/-- For the parameters `(q - 1, q)` a Markov trace with parameter `η` is the same as an Ocneanu
trace with parameter `q - (1 + q) * η`. -/
theorem isMarkovTrace_iff_isOcneanuTrace {q η : R} (hq : IsUnit (1 + q))
    {tr : Limit (q - 1) q →ₗ[R] R} :
    IsMarkovTrace hq η tr ↔ IsOcneanuTrace (q - (1 + q) * η) tr := by
  have key : ∀ (n : ℕ) (x : HeckeAlgebra (q - 1) q (n + 1)),
      (1 + q) * tr (toLimit (q - 1) q (n + 1) x *
          toLimit (q - 1) q (n + 2) (idempotent hq (Fin.last n : Fin (n + 1)))) =
        q * tr (toLimit (q - 1) q (n + 1) x) -
          tr (toLimit (q - 1) q (n + 1) x *
            toLimit (q - 1) q (n + 2) (T (q - 1) q (n + 2) (Fin.last n))) := by
    intro n x
    rw [idempotent, map_smul, map_sub, map_smul, map_one, mul_smul_comm, mul_sub, mul_smul_comm,
      mul_one, map_smul, map_sub, map_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      IsUnit.mul_val_inv, one_mul]
  refine ⟨fun h ↦ ⟨h.toIsTrace, fun n x ↦ ?_⟩, fun h ↦ ⟨h.toIsTrace, fun n x ↦ ?_⟩⟩
  · linear_combination key n x - (1 + q) * h.map_mul_idempotent n x
  · refine hq.mul_left_cancel ?_
    linear_combination key n x - h.map_mul_T n x

end Canon.HeckeAlgebra
