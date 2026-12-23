/-
Commuting the kernel of a skew derivation of the positive part past the powers of a lowering
generator.
-/
import Canon.Lemmas.QuantumGroup.PBW.BraidOp

/-!
# The kernel of `derL i` and the powers of `K_i⁻¹ F_i`

Let `U` be the quantum group of the root lattice datum of a Cartan datum, `q` not a root of
unity, and let `ψ_i = -K_i⁻¹ F_i`, the image of `E i` under the inverse of the braid operator
`T_i`.  For `s` in the kernel of the skew derivation `derL i` of the positive part,

  `s ψ_i = ψ_i · A s + D s`,  `A s = K_i s K_i⁻¹`,  `D s = -c_i K_i⁻¹ (derR i (K_i s K_i⁻¹)) K_i`,

and `A`, `D` preserve the kernel of `derL i`.  Iterating, `s ψ_i ^ n` is a combination
`∑ m ≤ n, ψ_i ^ m · (strCoeff n m) s` with explicit operators `strCoeff n m`, words in `A`
and `D`.

## Main results

* `Uq.mul_psi_pow`: the expansion of `s ψ_i ^ n`.
* `Uq.strCoeff_self`, `Uq.strCoeff_mem`: the leading coefficient is `K_i ^ n s K_i ^ (-n)`, and
  all coefficients stay in every subspace stable under `A` and `D`.
* `Uq.exists_psi_pow`: `ψ_i ^ n` is a nonzero multiple of `F_i ^ n K_i ^ (-n)`.
* `Uq.rootLattice_E_pow_ne_zero`, `Uq.rootLattice_F_pow_ne_zero`: the powers of the generators
  do not vanish.
-/

noncomputable section

namespace QuantumGroup

namespace Uq

variable {I : Type*} [DecidableEq I] {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I}

variable (q C) in
/-- The element `ψ_i = -K_i⁻¹ F_i`, the image of `E i` under the inverse of the braid
operator `T_i`. -/
def psi (i : I) : Uq k q (RootDatum.rootLattice C) :=
  -(K k q (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root i) * F k q
      (RootDatum.rootLattice C) i)

variable (q C) in
/-- The operator `A s = K_i s K_i⁻¹`. -/
def strA (i : I) : Uq k q (RootDatum.rootLattice C) →ₗ[k] Uq k q (RootDatum.rootLattice C) :=
  (conjK q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i)).toLinearMap

variable (q C) in
/-- The operator `D s = -c_i K_i⁻¹ (derR i (K_i s K_i⁻¹)) K_i`. -/
def strD (i : I) : Uq k q (RootDatum.rootLattice C) →ₗ[k] Uq k q (RootDatum.rootLattice C) :=
  -(Words.cst q C i) • ((conjK q (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root
      i)).toLinearMap ∘ₗ
    derRU q (RootDatum.rootLattice C) i ∘ₗ (conjK q (RootDatum.rootLattice C)
        ((RootDatum.rootLattice C).root i)).toLinearMap)

variable (q C) in
/-- The operators with `s ψ_i ^ n = ∑ m ≤ n, ψ_i ^ m · (strCoeff i n m) s` for `s` in the kernel
of `derL i`. -/
def strCoeff (i : I) : ℕ → ℕ → (Uq k q (RootDatum.rootLattice C) →ₗ[k] Uq k q
    (RootDatum.rootLattice C))
  | 0, 0 => LinearMap.id
  | 0, _ + 1 => 0
  | n + 1, 0 => strD q C i ∘ₗ strCoeff i n 0
  | n + 1, m + 1 => strA q C i ∘ₗ strCoeff i n m + strD q C i ∘ₗ strCoeff i n (m + 1)

/-- The coefficient operators above the diagonal vanish. -/
theorem strCoeff_eq_zero (i : I) {n m : ℕ} (h : n < m) :
    strCoeff q C i n m = (0 : Uq k q (RootDatum.rootLattice C) →ₗ[k] Uq k q
        (RootDatum.rootLattice C)) := by
  induction n generalizing m with
  | zero =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp h)
    rfl
  | succ n ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp (by omega : 0 < m))
    rw [strCoeff, ih (by omega), ih (by omega), LinearMap.comp_zero, LinearMap.comp_zero,
      add_zero]

/-- The leading coefficient operator is the conjugation by `K_i ^ n`. -/
theorem strCoeff_self (i : I) (n : ℕ) (s : Uq k q (RootDatum.rootLattice C)) :
    strCoeff q C i n n s = conjK q (RootDatum.rootLattice C) (n • (RootDatum.rootLattice C).root i)
        s := by
  induction n with
  | zero => rw [zero_smul, conjK_zero]; rfl
  | succ n ih =>
    rw [strCoeff, strCoeff_eq_zero i (Nat.lt_succ_self n), LinearMap.comp_zero, add_zero,
      LinearMap.comp_apply, ih, succ_nsmul', conjK_add]
    rfl

/-- The coefficient operators preserve every subspace stable under `A` and `D`. -/
theorem strCoeff_mem (i : I) (V : Submodule k (Uq k q (RootDatum.rootLattice C)))
    (hA : ∀ v ∈ V, strA q C i v ∈ V)
    (hD : ∀ v ∈ V, strD q C i v ∈ V) {s : Uq k q (RootDatum.rootLattice C)} (hs : s ∈ V) (n m : ℕ) :
    strCoeff q C i n m s ∈ V := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => exact hs
    | succ m => exact Submodule.zero_mem _
  | succ n ih =>
    cases m with
    | zero => exact hD _ (ih 0)
    | succ m => exact Submodule.add_mem _ (hA _ (ih m)) (hD _ (ih (m + 1)))

omit [DecidableEq I] in
/-- `ψ_i ^ n` is a nonzero multiple of `F_i ^ n K_i ^ (-n)`. -/
theorem exists_psi_pow (i : I) (n : ℕ) :
    ∃ γ : kˣ, psi q C i ^ n = (γ : k) • (F k q (RootDatum.rootLattice C) i ^ n *
      K k q (RootDatum.rootLattice C) (-(n • (RootDatum.rootLattice C).root i))) := by
  induction n with
  | zero => exact ⟨1, by rw [pow_zero, pow_zero, zero_smul, neg_zero, K_zero, mul_one,
      Units.val_one, one_smul]⟩
  | succ n ih =>
    obtain ⟨γ, hγ⟩ := ih
    refine ⟨-(γ * q ^ (-(RootDatum.rootLattice C).pairing i (-(n • (RootDatum.rootLattice C).root i)
        + -(RootDatum.rootLattice C).root i))), ?_⟩
    have h1 : -((n + 1) • (RootDatum.rootLattice C).root i) =
        -(n • (RootDatum.rootLattice C).root i) + -(RootDatum.rootLattice C).root i := by
          rw [succ_nsmul, neg_add]
    rw [pow_succ, hγ, psi, mul_neg, smul_mul_assoc, mul_assoc, ← mul_assoc (K k q _ _), K_mul_K,
      K_mul_F, mul_smul_comm, ← mul_assoc, ← pow_succ, h1, smul_smul, Units.val_neg, neg_smul,
      Units.val_mul]

variable (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
  (hrad : ∀ x ∈ Words.radical q C,
    Words.eval (k := k) (E k q (RootDatum.rootLattice C)) x = 0)
include hq hrad

/-- Conjugation by `K_i` preserves the kernel of `derL i`. -/
theorem conjK_root_mem_kerL (i : I) {u : Uq k q (RootDatum.rootLattice C)}
    (hu : u ∈ kerL q (RootDatum.rootLattice C) i) :
    conjK q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) u ∈ kerL q
        (RootDatum.rootLattice C) i := by
  refine ⟨conjK_mem_posSub _ hu.1, LinearMap.mem_ker.mpr ?_⟩
  rw [derLU_conjK_root hq (eval_E_eq_zero_iff hq hrad) i i hu.1, LinearMap.mem_ker.mp hu.2,
    map_zero, smul_zero]

/-- Conjugation by `K_i⁻¹` preserves the kernel of `derL i`. -/
theorem conjK_neg_root_mem_kerL (i : I) {u : Uq k q (RootDatum.rootLattice C)}
    (hu : u ∈ kerL q (RootDatum.rootLattice C) i) :
    conjK q (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root i) u ∈ kerL q
        (RootDatum.rootLattice C) i := by
  refine ⟨conjK_mem_posSub _ hu.1, LinearMap.mem_ker.mpr ?_⟩
  rw [derLU_conjK_neg_root hq (eval_E_eq_zero_iff hq hrad) i i hu.1, LinearMap.mem_ker.mp hu.2,
    map_zero, smul_zero]

/-- The skew derivations `derR j` preserve the kernel of `derL i`. -/
theorem derRU_mem_kerL (i j : I) {u : Uq k q (RootDatum.rootLattice C)}
    (hu : u ∈ kerL q (RootDatum.rootLattice C) i) :
    derRU q (RootDatum.rootLattice C) j u ∈ kerL q (RootDatum.rootLattice C) i := by
  refine ⟨derRU_mem_posSub j u, LinearMap.mem_ker.mpr ?_⟩
  rw [derLU_derRU_comm hq (eval_E_eq_zero_iff hq hrad) i j hu.1, LinearMap.mem_ker.mp hu.2,
    map_zero]

/-- The operator `A` preserves the kernel of `derL i`. -/
theorem strA_mem_kerL (i : I) {u : Uq k q (RootDatum.rootLattice C)}
    (hu : u ∈ kerL q (RootDatum.rootLattice C) i) :
    strA q C i u ∈ kerL q (RootDatum.rootLattice C) i :=
  conjK_root_mem_kerL hq hrad i hu

/-- The operator `D` preserves the kernel of `derL i`. -/
theorem strD_mem_kerL (i : I) {u : Uq k q (RootDatum.rootLattice C)}
    (hu : u ∈ kerL q (RootDatum.rootLattice C) i) :
    strD q C i u ∈ kerL q (RootDatum.rootLattice C) i :=
  Submodule.smul_mem _ _ (conjK_neg_root_mem_kerL hq hrad i
    (derRU_mem_kerL hq hrad i i (conjK_root_mem_kerL hq hrad i hu)))

/-- Moving an element of the kernel of `derL i` past `ψ_i`: `s ψ_i = ψ_i · A s + D s`. -/
theorem mul_psi (i : I) {s : Uq k q (RootDatum.rootLattice C)}
    (hs : s ∈ kerL q (RootDatum.rootLattice C) i) :
    s * psi q C i = psi q C i * strA q C i s + strD q C i s := by
  have h1 : s * K k q (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root i) =
      K k q (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root i) * conjK q
          (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) s := by
    rw [mul_K_eq_K_mul_conjK, neg_neg]
  have hs' := conjK_root_mem_kerL hq hrad i hs
  have h2 := mul_F_sub hq (eval_E_eq_zero_iff hq hrad) i hs'.1
  rw [LinearMap.mem_ker.mp hs'.2, mul_zero, sub_zero] at h2
  have h3 : conjK q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) s * F k q
      (RootDatum.rootLattice C) i =
      F k q (RootDatum.rootLattice C) i * conjK q (RootDatum.rootLattice C)
          ((RootDatum.rootLattice C).root i) s +
        Words.cst q C i • (derRU q (RootDatum.rootLattice C) i
          (conjK q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) s) * K k q
              (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i)) := by
    rw [← h2, add_comm, sub_add_cancel]
  calc s * psi q C i
      = -(K k q (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root i) *
          (conjK q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) s * F k q
              (RootDatum.rootLattice C) i)) := by
        rw [psi, mul_neg, ← mul_assoc, h1, mul_assoc]
    _ = psi q C i * strA q C i s + strD q C i s := by
        rw [h3, psi, strA, strD]
        simp only [LinearMap.smul_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
          conjK_apply (-(RootDatum.rootLattice C).root i), neg_neg, mul_add, mul_smul_comm, neg_add,
              neg_mul, mul_assoc,
          neg_smul]

/-- Moving an element of the kernel of `derL i` past a power of `ψ_i`. -/
theorem mul_psi_pow (i : I) {s : Uq k q (RootDatum.rootLattice C)}
    (hs : s ∈ kerL q (RootDatum.rootLattice C) i) (n : ℕ) :
    s * psi q C i ^ n =
      ∑ m ∈ Finset.range (n + 1), psi q C i ^ m * strCoeff q C i n m s := by
  induction n with
  | zero =>
    rw [pow_zero, mul_one, Finset.sum_range_one, pow_zero, one_mul]
    rfl
  | succ n ih =>
    have hw : ∀ m, strCoeff q C i n m s ∈ kerL q (RootDatum.rootLattice C) i := fun m =>
      strCoeff_mem i _ (fun v hv => strA_mem_kerL hq hrad i hv)
        (fun v hv => strD_mem_kerL hq hrad i hv) hs n m
    rw [pow_succ, ← mul_assoc, ih, Finset.sum_mul]
    have h1 : ∀ m ∈ Finset.range (n + 1),
        psi q C i ^ m * strCoeff q C i n m s * psi q C i =
          psi q C i ^ (m + 1) * strA q C i (strCoeff q C i n m s) +
            psi q C i ^ m * strD q C i (strCoeff q C i n m s) := by
      intro m _
      rw [mul_assoc, mul_psi hq hrad i (hw m), mul_add, ← mul_assoc, ← pow_succ]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib,
      Finset.sum_range_succ' _ (n + 1)]
    have h2 : ∀ m ∈ Finset.range (n + 1),
        psi q C i ^ (m + 1) * strCoeff q C i (n + 1) (m + 1) s =
          psi q C i ^ (m + 1) * strA q C i (strCoeff q C i n m s) +
            psi q C i ^ (m + 1) * strD q C i (strCoeff q C i n (m + 1) s) := by
      intro m _
      rw [← mul_add]
      rfl
    rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, add_assoc]
    congr 1
    rw [Finset.sum_range_succ' _ n, Finset.sum_range_succ, strCoeff_eq_zero i (Nat.lt_succ_self n),
      LinearMap.zero_apply, map_zero, mul_zero, add_zero]
    rfl

/-- The skew derivations `derR j` kill the unit. -/
theorem derRU_one (j : I) : derRU q (RootDatum.rootLattice C) j
    (1 : Uq k q (RootDatum.rootLattice C)) = 0 := by
  have h := derRU_eval hq (eval_E_eq_zero_iff hq hrad) j (Finsupp.single [] (1 : k))
  rw [Words.eval_single, List.map_nil, List.prod_nil, one_smul] at h
  rw [h, Words.derR_single, Words.derRWord, smul_zero, map_zero]

/-- The value of `derR i` on a power of `E i`. -/
theorem derRU_E_pow_succ (i : I) (n : ℕ) :
    derRU q (RootDatum.rootLattice C) i (E k q (RootDatum.rootLattice C) i ^ (n + 1)) =
      (∑ s ∈ Finset.range (n + 1), ((q ^ (C.pairing i i * (s : ℤ)) : kˣ) : k)) •
        E k q (RootDatum.rootLattice C) i ^ n := by
  have hker := eval_E_eq_zero_iff hq hrad
  have hpow : ∀ m : ℕ, E k q (RootDatum.rootLattice C) i ^ m ∈
      posSub q (RootDatum.rootLattice C) := fun m =>
    mem_posSub_of_mem_adjoin_E (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_range_self i))
        m)
  induction n with
  | zero =>
    have h1 := derRU_one hq hrad i
    have h2 := derRU_mul_E hq hker i i (one_mem_posSub (q := q) (R := RootDatum.rootLattice C))
    rw [one_mul, if_pos rfl, h1, zero_mul, smul_zero, add_zero] at h2
    rw [zero_add, pow_one, h2, Finset.sum_range_one, pow_zero]
    simp
  | succ n ih =>
    rw [pow_succ, derRU_mul_E hq hker i i (hpow (n + 1)), if_pos rfl, ih, smul_mul_assoc,
      ← pow_succ, smul_smul, Finset.sum_range_succ' _ (n + 1), add_smul, Finset.mul_sum]
    rw [add_comm]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Units.val_mul, ← zpow_add]
      congr 2
      push_cast
      ring
    · simp

/-- The powers of the generators `E i` do not vanish. -/
theorem rootLattice_E_pow_ne_zero (i : I) (n : ℕ) :
    E k q (RootDatum.rootLattice C) i ^ n ≠ 0 := by
  induction n with
  | zero =>
    rw [pow_zero, ← K_zero (k := k) (q := q) (R := RootDatum.rootLattice C)]
    exact K_ne_zero k q _ 0
  | succ n ih =>
    intro h
    have h1 := derRU_E_pow_succ hq hrad i n
    rw [h, map_zero] at h1
    rcases smul_eq_zero.mp h1.symm with h2 | h2
    · exact Words.sum_zpow_pairing_ne_zero hq i (n + 1) (Nat.succ_ne_zero n) h2
    · exact ih h2

/-- The powers of the generators `F i` do not vanish. -/
theorem rootLattice_F_pow_ne_zero (i : I) (n : ℕ) :
    F k q (RootDatum.rootLattice C) i ^ n ≠ 0 := by
  intro h
  have h1 := congrArg (chevalleyHom k q (RootDatum.rootLattice C)) h
  rw [map_pow, chevalleyHom_F, map_zero] at h1
  exact rootLattice_E_pow_ne_zero hq hrad i n h1

end Uq

end QuantumGroup
