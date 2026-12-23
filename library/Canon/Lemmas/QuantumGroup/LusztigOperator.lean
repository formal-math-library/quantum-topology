/-
Lusztig's operators on the integrable modules of a quantum group: values on strings, the inverse,
the weights and the commutation with the generators of the same index.
-/
import Canon.QuantumGroup.LusztigOperator
import Canon.Lemmas.QuantumGroup.BraidSum
import Canon.Lemmas.QuantumGroup.RootFormUq

/-!
# Lusztig's operators on integrable modules

Let `M` be a module over the quantum group `Uq k q R` that is the direct sum of its weight
spaces, with `E_i` and `F_i` locally nilpotent, and let `q` be not a root of unity.  Then `M` is
spanned by the strings `F_i^(j) η`, `j ≤ N`, of its primitive vectors (`E_i η = 0`,
`K_i η = q_i ^ N η`), and the operators `T_i⁻¹ = Uq.lusztigTInv q R M i` and
`T_i = Uq.lusztigT q R M i` are computed on them (Lusztig, Introduction to Quantum Groups,
Proposition 5.2.2):

* `Uq.lusztigTInv_dividedPower_smul`:
  `T_i⁻¹ (F_i^(j) η) = (-1)^j q_i^(-j (N - j + 1)) F_i^(N-j) η`;
* `Uq.lusztigT_dividedPower_smul`:
  `T_i (F_i^(j) η) = (-1)^(N + j) q_i^(N - 2 j + j (N - j + 1)) F_i^(N-j) η`;
* `Uq.lusztigT_mul_lusztigTInv`, `Uq.lusztigTInv_mul_lusztigT`: the two operators are inverse to
  each other;
* `Uq.lusztigT_eq_braidOperator`: `T_i` is given on the vectors of weight `λ` by the sum
  `∑ (-1)^b q_i^(b - a c) E_i^(a) F_i^(b) E_i^(c)` over `b - a - c = ⟨λ, α_i^∨⟩`, Lusztig's
  `T''_{i,1}`;
* `Uq.lusztigTInv_mem_weightSpace`: `T_i⁻¹` maps the vectors of weight `λ` to vectors of weight
  `s_i λ`;
* `Uq.E_smul_lusztigTInv`, `Uq.F_smul_lusztigTInv`: `E_i T_i⁻¹ = T_i⁻¹ (-F_i K_i)` and
  `F_i T_i⁻¹ = T_i⁻¹ (-K_i⁻¹ E_i)`.

The last section computes both operators on the strings of the highest weight vector of the
modules `V(λ) = IntegrableModule.RootForm C n` over `ℚ(q)`.
-/

namespace QuantumGroup

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
variable {k : Type*} [Field k] {q : kˣ} {R : LatticeDatum C Λ}
variable {M : Type*} [AddCommGroup M] [Module k M] [Module (Uq k q R) M]
  [IsScalarTower k (Uq k q R) M]

namespace Uq

/-! ### The sum of the definition -/

/-- The sum of the definition of `T_i⁻¹`, written with the action of the divided powers: the
sum over the pairs `(a, c)` of natural numbers with `b = a + c - n ≥ 0` of
`(-1)^b q_i^(a c - b) F_i^(a) E_i^(b) F_i^(c) x`. -/
theorem lusztigSum_eq_finsum (i : I) (n : ℤ) (x : M) :
    lusztigSum q R M i n x =
      ∑ᶠ p : ℕ × ℕ,
        if 0 ≤ (p.1 : ℤ) + p.2 - n then
          ((-1 : k) ^ ((p.1 : ℤ) + p.2 - n).toNat *
            (((q ^ C.d i) ^ ((p.1 : ℤ) * p.2 - ((p.1 : ℤ) + p.2 - n)) : kˣ) : k)) •
            dividedPowerB (q ^ C.d i) (F k q R i) p.1 •
              dividedPowerB (q ^ C.d i) (E k q R i) ((p.1 : ℤ) + p.2 - n).toNat •
                dividedPowerB (q ^ C.d i) (F k q R i) p.2 • x
        else 0 := by
  unfold lusztigSum lusztigTerm
  refine finsum_congr fun p => ?_
  split_ifs with h
  · simp only [smul_assoc, mul_smul]
  · rw [zero_smul, zero_smul]

/-- The sum `∑ (-1)^b q_i^(a c - b) F_i^(a) E_i^(b) F_i^(c) x` over `a - b + c = n` of the
definition of `T_i⁻¹` is the braid sum of the endomorphisms of `F_i` and `E_i`, in this order,
with the parameter `q_i⁻¹` and the integer `-n`. -/
theorem lusztigSum_eq_braidSum (i : I) (n : ℤ) (x : M) :
    lusztigSum q R M i n x =
      braidSum (q ^ C.d i)⁻¹ (q ^ C.d i) (toEnd q R M (F k q R i)) (toEnd q R M (E k q R i))
        (-n) x := by
  unfold lusztigSum braidSum
  refine finsum_congr fun p => ?_
  have e : (p.1 : ℤ) + p.2 - n = -n + p.1 + p.2 := by ring
  rw [lusztigTerm, e]
  split_ifs with h
  · have hx3 : (dividedPowerB (q ^ C.d i) (F k q R i) p.1 *
          dividedPowerB (q ^ C.d i) (E k q R i) (-n + p.1 + p.2).toNat *
          dividedPowerB (q ^ C.d i) (F k q R i) p.2) • x =
        dividedPowerB (q ^ C.d i) (toEnd q R M (F k q R i)) p.1
          (dividedPowerB (q ^ C.d i) (toEnd q R M (E k q R i)) (-n + p.1 + p.2).toNat
            (dividedPowerB (q ^ C.d i) (toEnd q R M (F k q R i)) p.2 x)) := by
      rw [mul_smul, mul_smul, dividedPower_smul_eq, dividedPower_smul_eq, dividedPower_smul_eq]
    rw [smul_assoc, hx3, Int.toNat_of_nonneg h, inv_zpow', neg_sub]
  · rw [zero_smul, zero_smul]

/-- On a module on which `E_i` and `F_i` are locally nilpotent, the operator `T_i⁻¹` is the
endomorphism given on the weight space of weight `wt` by the sum of the definition with
`n = wt (root i) / d i`. -/
theorem lusztigTInv_eq_weightwise (i : I) (hE : ∀ x : M, ∃ N : ℕ, E k q R i ^ N • x = 0)
    (hF : ∀ x : M, ∃ N : ℕ, F k q R i ^ N • x = 0) :
    lusztigTInv q R M i = weightwise q R M fun wt =>
      (isLinearMap_lusztigSum q R M i hE hF (wt (R.root i) / (C.d i : ℤ))).mk' _ := by
  classical
  unfold lusztigTInv weightwise
  by_cases h : DirectSum.IsInternal (weightSpace q R M)
  · rw [dif_pos ⟨h, hE, hF⟩, dif_pos h]
  · rw [dif_neg fun h' => h h'.1, dif_neg h]

open Classical in
/-- On a module that is the direct sum of its weight spaces, with `E_i` and `F_i` locally
nilpotent, `T_i⁻¹` has the value of the sum of the definition with `n = wt (root i) / d i` at
every vector of weight `wt`. -/
theorem lusztigTInv_apply_of_mem_weightSpace (i : I)
    (hint : DirectSum.IsInternal (weightSpace q R M))
    (hE : ∀ x : M, ∃ N : ℕ, E k q R i ^ N • x = 0)
    (hF : ∀ x : M, ∃ N : ℕ, F k q R i ^ N • x = 0) {wt : Λ →+ ℤ} {x : M}
    (hx : x ∈ weightSpace q R M wt) :
    lusztigTInv q R M i x = lusztigSum q R M i (wt (R.root i) / (C.d i : ℤ)) x := by
  classical
  unfold lusztigTInv
  rw [dif_pos ⟨hint, hE, hF⟩]
  exact toModule_comp_subtype_ofBijective_symm_apply _ hint
    (fun wt => (isLinearMap_lusztigSum q R M i hE hF (wt (R.root i) / (C.d i : ℤ))).mk' _) wt hx

open Classical in
/-- The operator `T_i⁻¹` is zero on a module that is not the direct sum of its weight spaces
or on which `E_i` or `F_i` is not locally nilpotent. -/
theorem lusztigTInv_eq_zero_of_not (i : I)
    (h : ¬ (DirectSum.IsInternal (weightSpace q R M) ∧
      (∀ x : M, ∃ N : ℕ, E k q R i ^ N • x = 0) ∧ ∀ x : M, ∃ N : ℕ, F k q R i ^ N • x = 0)) :
    lusztigTInv q R M i = 0 := by
  classical
  unfold lusztigTInv
  rw [dif_neg h]

open Classical in
/-- The operator `T_i` is zero on a module that is not the direct sum of its weight spaces or
on which `E_i` or `F_i` is not locally nilpotent. -/
theorem lusztigT_eq_zero_of_not (i : I)
    (h : ¬ (DirectSum.IsInternal (weightSpace q R M) ∧
      (∀ x : M, ∃ N : ℕ, E k q R i ^ N • x = 0) ∧ ∀ x : M, ∃ N : ℕ, F k q R i ^ N • x = 0)) :
    lusztigT q R M i = 0 := by
  rw [lusztigT, lusztigTInv_eq_zero_of_not i h, Ring.inverse_zero]

/-- Each term `(-1)^b q_i^(a c - b) F_i^(a) E_i^(b) F_i^(c)` with `a - b + c = n` lowers the
weight by `n α_i`. -/
theorem lusztigTerm_smul_mem_weightSpace (i : I) (n : ℤ) (p : ℕ × ℕ) {wt : Λ →+ ℤ} {x : M}
    (hx : x ∈ weightSpace q R M wt) :
    lusztigTerm q R i n p • x ∈ weightSpace q R M (wt - n • R.pairing i) := by
  unfold lusztigTerm
  by_cases h : 0 ≤ (p.1 : ℤ) + p.2 - n
  · have e : wt - p.2 • R.pairing i + ((p.1 : ℤ) + p.2 - n).toNat • R.pairing i -
        p.1 • R.pairing i = wt - n • R.pairing i := by
      have hn : n = (p.1 : ℤ) + p.2 - (((p.1 : ℤ) + p.2 - n).toNat : ℤ) := by omega
      conv_rhs => rw [hn, sub_smul, add_smul, natCast_zsmul, natCast_zsmul, natCast_zsmul]
      abel
    rw [smul_assoc, mul_smul, mul_smul, ← e]
    exact Submodule.smul_mem _ _ (dividedPower_F_smul_mem_weightSpace
      (dividedPower_E_smul_mem_weightSpace (dividedPower_F_smul_mem_weightSpace hx i _ _) i _ _)
      i _ _)
  · rw [if_neg h, zero_smul, zero_smul]
    exact Submodule.zero_mem _

open Classical in
/-- **`T_i⁻¹` reflects the weights.**  On a module that is the direct sum of its weight spaces,
with `E_i` and `F_i` locally nilpotent, `T_i⁻¹` maps the vectors of weight `λ` to vectors of
weight `s_i λ = λ - ⟨λ, α_i^∨⟩ α_i`. -/
theorem lusztigTInv_mem_weightSpace (i : I) (hint : DirectSum.IsInternal (weightSpace q R M))
    (hE : ∀ x : M, ∃ N : ℕ, E k q R i ^ N • x = 0)
    (hF : ∀ x : M, ∃ N : ℕ, F k q R i ^ N • x = 0) {wt : Λ →+ ℤ} {x : M}
    (hx : x ∈ weightSpace q R M wt) :
    lusztigTInv q R M i x ∈
      weightSpace q R M (wt - (wt (R.root i) / (C.d i : ℤ)) • R.pairing i) := by
  rw [lusztigTInv_apply_of_mem_weightSpace i hint hE hF hx]
  exact finsum_induction _ (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _)
    fun p => lusztigTerm_smul_mem_weightSpace i _ p hx

/-! ### The values of `T_i⁻¹` on strings -/

/-- **The sum of the definition on a string** (Lusztig, Introduction to Quantum Groups,
Proposition 5.2.2).  Let `q` be not a root of unity and `F_i` locally nilpotent, and let `η` be
a vector with `E_i η = 0` and `K_i η = q_i ^ N η`.  For `j ≤ N` the sum
`∑ (-1)^b q_i^(a c - b) F_i^(a) E_i^(b) F_i^(c)` over `a - b + c = N - 2 j` sends `F_i^(j) η` to
`(-1)^j q_i^(-j (N - j + 1)) F_i^(N-j) η`. -/
theorem lusztigSum_dividedPower_smul (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I)
    (hF : ∀ x : M, ∃ N : ℕ, F k q R i ^ N • x = 0) {η : M} {N j : ℕ} (hj : j ≤ N)
    (hEη : E k q R i • η = 0)
    (hKη : K k q R (R.root i) • η = (((q ^ C.d i) ^ (N : ℤ) : kˣ) : k) • η) :
    lusztigSum q R M i ((N : ℤ) - 2 * j) (dividedPowerB (q ^ C.d i) (F k q R i) j • η) =
      ((-1 : k) ^ j * (((q ^ C.d i) ^ (-((j : ℤ) * ((N : ℤ) - j + 1))) : kˣ) : k)) •
        dividedPowerB (q ^ C.d i) (F k q R i) (N - j) • η := by
  have hv := pow_ne_one_of_not_root (C := C) hq i
  have hT := isQuantumSl2Triple q R M i
  have hKK' := hT.K_mul_K'
  have hK'K := hT.K'_mul_K
  have hKE := toEnd_K_root_mul_E q R M i
  have hKF := toEnd_K_root_mul_F q R M i
  have hEF := toEnd_E_mul_F_sub q R M i
  have hK'F := KBinomial.K'_mul_F hKK' hK'K hKF
  have hK'E := KBinomial.K'_mul_E hKK' hK'K hKE
  have hFE : toEnd q R M (F k q R i) * toEnd q R M (E k q R i) -
      toEnd q R M (E k q R i) * toEnd q R M (F k q R i) =
      (((q ^ C.d i : kˣ) : k) - ((q ^ C.d i : kˣ) : k)⁻¹)⁻¹ •
        (toEnd q R M (K k q R (-R.root i)) - toEnd q R M (K k q R (R.root i))) := by
    rw [← neg_sub, hEF, ← smul_neg, neg_sub]
  have hη : toEnd q R M (K k q R (R.root i)) η = ((q ^ C.d i : kˣ) : k) ^ (N : ℤ) • η := by
    rw [toEnd_apply, hKη, Units.val_zpow_eq_zpow_val]
  have hEη' : toEnd q R M (E k q R i) η = 0 := hEη
  -- the lowest vector of the string is primitive for the exchanged operators
  have hξw := apply_dividedPower_apply_of_mul_eq_smul_mul hKF hη N
  have hξK' : toEnd q R M (K k q R (-R.root i))
      (dividedPowerB (q ^ C.d i) (toEnd q R M (F k q R i)) N η) =
      ((q ^ C.d i : kˣ) : k) ^ (N : ℤ) •
        dividedPowerB (q ^ C.d i) (toEnd q R M (F k q R i)) N η := by
    rw [inv_apply_of_apply_eq_zpow_smul hK'K hξw]
    congr 2
    ring
  have hξF : toEnd q R M (F k q R i)
      (dividedPowerB (q ^ C.d i) (toEnd q R M (F k q R i)) N η) = 0 := by
    have h := hT.F_pow_succ_apply_eq_zero
      (zpow_ne_one_of_not_root (zpow_ne_one_of_pow_ne_one hq) i)
      (exists_toEnd_pow_apply_eq_zero hF) (l := N) (u := η)
      (by rw [toEnd_apply, hKη]) hEη'
    rw [dividedPowerB, LinearMap.smul_apply, map_smul, ← Module.End.mul_apply, ← pow_succ', h,
      smul_zero]
  have hstr : ∀ m : ℕ, m ≤ N →
      dividedPowerB (q ^ C.d i) (toEnd q R M (E k q R i)) m
        (dividedPowerB (q ^ C.d i) (toEnd q R M (F k q R i)) N η) =
      dividedPowerB (q ^ C.d i) (toEnd q R M (F k q R i)) (N - m) η := by
    intro m hm
    rw [dividedPower_apply_dividedPower_apply_of_primitive_nat hv hKK' hK'K hKE hKF hEF hη hEη'
      hm (Nat.le_add_right N m), Nat.add_sub_cancel_left, qBinomial_self, one_smul]
  have h := braidSum_apply_dividedPower_apply_primitive (E := toEnd q R M (F k q R i))
    (F := toEnd q R M (E k q R i)) (K := toEnd q R M (K k q R (-R.root i)))
    (K' := toEnd q R M (K k q R (R.root i))) hv hK'K hKK' hK'F hK'E hFE (u := (q ^ C.d i)⁻¹)
    (fun n m => qBinomial_inv (q ^ C.d i) n m) hξK' hξF (j := N - j) (Nat.sub_le N j)
  rw [hstr (N - j) (Nat.sub_le N j), Nat.sub_sub_self hj, hstr j hj] at h
  have e1 : (N : ℤ) - 2 * ((N - j : ℕ) : ℤ) = -((N : ℤ) - 2 * j) := by
    rw [Nat.cast_sub hj]
    ring
  have e2 : -((N : ℤ) - 2 * j) +
      ((N - j : ℕ) : ℤ) * ((N : ℤ) - ((N - j : ℕ) : ℤ) + 1) = (j : ℤ) * ((N : ℤ) - j + 1) := by
    rw [Nat.cast_sub hj]
    ring
  have e3 : (-1 : k) ^ (N + (N - j)) = (-1) ^ j := by
    have : N + (N - j) = 2 * (N - j) + j := by omega
    rw [this, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [e1, e2, e3, inv_zpow'] at h
  rw [lusztigSum_eq_braidSum, dividedPower_smul_eq, dividedPower_smul_eq, h]

/-- **The values of `T_i⁻¹` on strings** (Lusztig, Introduction to Quantum Groups, Proposition
5.2.2).  Let `q` be not a root of unity and let `M` be the sum of its weight spaces, with `E_i`
and `F_i` locally nilpotent.  If `E_i η = 0` and `K_i η = q_i ^ N η`, then for `j ≤ N`
`T_i⁻¹ (F_i^(j) η) = (-1)^j q_i^(-j (N - j + 1)) F_i^(N-j) η`. -/
theorem lusztigTInv_dividedPower_smul (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hsup : ⨆ wt, weightSpace q R M wt = ⊤) (i : I)
    (hE : ∀ x : M, ∃ N : ℕ, E k q R i ^ N • x = 0)
    (hF : ∀ x : M, ∃ N : ℕ, F k q R i ^ N • x = 0) {η : M} {N j : ℕ} (hj : j ≤ N)
    (hEη : E k q R i • η = 0)
    (hKη : K k q R (R.root i) • η = (((q ^ C.d i) ^ (N : ℤ) : kˣ) : k) • η) :
    lusztigTInv q R M i (dividedPowerB (q ^ C.d i) (F k q R i) j • η) =
      ((-1 : k) ^ j * (((q ^ C.d i) ^ (-((j : ℤ) * ((N : ℤ) - j + 1))) : kˣ) : k)) •
        dividedPowerB (q ^ C.d i) (F k q R i) (N - j) • η := by
  rw [lusztigTInv_eq_weightwise i hE hF,
    weightwise_apply_of_K_root_smul hq hsup i
      (fun n => (isLinearMap_lusztigSum q R M i hE hF n).mk' _)
      (K_root_smul_dividedPower_F_smul i hKη j)]
  exact lusztigSum_dividedPower_smul hq i hF hj hEη hKη

/-- On a module that is the sum of its weight spaces, with `E_i` and `F_i` locally nilpotent and
`q` not a root of unity, `T_i⁻¹` has the value of the sum of the definition with the integer `n`
at every vector on which `K_i` acts as `q_i ^ n`. -/
theorem lusztigTInv_apply_of_K_root_smul (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hsup : ⨆ wt, weightSpace q R M wt = ⊤) (i : I)
    (hE : ∀ x : M, ∃ N : ℕ, E k q R i ^ N • x = 0)
    (hF : ∀ x : M, ∃ N : ℕ, F k q R i ^ N • x = 0) {n : ℤ} {x : M}
    (hx : K k q R (R.root i) • x = (((q ^ C.d i) ^ n : kˣ) : k) • x) :
    lusztigTInv q R M i x = lusztigSum q R M i n x := by
  rw [lusztigTInv_eq_weightwise i hE hF]
  exact weightwise_apply_of_K_root_smul hq hsup i
    (fun n => (isLinearMap_lusztigSum q R M i hE hF n).mk' _) hx

/-! ### The operator `T_i` -/

variable (q R M) in
/-- The endomorphism of a module over the quantum group, with `E_i` and `F_i` locally nilpotent,
that is given on the weight space of weight `wt` by the sum
`∑ (-1)^b q_i^(b - a c) E_i^(a) F_i^(b) E_i^(c)` over `b - a - c = wt (root i) / d i`: Lusztig's
`T''_{i,1}`.  It is the operator `T_i` (`lusztigT_eq_braidOperator`). -/
noncomputable def braidOperator (i : I) (hE : ∀ x : M, ∃ N : ℕ, E k q R i ^ N • x = 0)
    (hF : ∀ x : M, ∃ N : ℕ, F k q R i ^ N • x = 0) : Module.End k M :=
  weightwise q R M fun wt =>
    (isLinearMap_braidSum (q ^ C.d i) (q ^ C.d i) (exists_toEnd_pow_apply_eq_zero hE)
      (exists_toEnd_pow_apply_eq_zero hF) (wt (R.root i) / (C.d i : ℤ))).mk' _

/-- The operator of `T''_{i,1}` has the value of its sum with the integer `n` at every vector on
which `K_i` acts as `q_i ^ n`. -/
theorem braidOperator_apply_of_K_root_smul (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hsup : ⨆ wt, weightSpace q R M wt = ⊤) (i : I)
    (hE : ∀ x : M, ∃ N : ℕ, E k q R i ^ N • x = 0)
    (hF : ∀ x : M, ∃ N : ℕ, F k q R i ^ N • x = 0) {n : ℤ} {x : M}
    (hx : K k q R (R.root i) • x = (((q ^ C.d i) ^ n : kˣ) : k) • x) :
    braidOperator q R M i hE hF x =
      braidSum (q ^ C.d i) (q ^ C.d i) (toEnd q R M (E k q R i)) (toEnd q R M (F k q R i)) n x :=
  weightwise_apply_of_K_root_smul hq hsup i
    (fun n => (isLinearMap_braidSum (q ^ C.d i) (q ^ C.d i) (exists_toEnd_pow_apply_eq_zero hE)
      (exists_toEnd_pow_apply_eq_zero hF) n).mk' _) hx

/-- **The values of `T''_{i,1}` on strings.**  If `E_i η = 0` and `K_i η = q_i ^ N η`, then for
`j ≤ N` the operator of `T''_{i,1}` sends `F_i^(j) η` to
`(-1)^(N + j) q_i^(N - 2 j + j (N - j + 1)) F_i^(N-j) η`. -/
theorem braidOperator_dividedPower_smul (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hsup : ⨆ wt, weightSpace q R M wt = ⊤) (i : I)
    (hE : ∀ x : M, ∃ N : ℕ, E k q R i ^ N • x = 0)
    (hF : ∀ x : M, ∃ N : ℕ, F k q R i ^ N • x = 0) {η : M} {N j : ℕ} (hj : j ≤ N)
    (hEη : E k q R i • η = 0)
    (hKη : K k q R (R.root i) • η = (((q ^ C.d i) ^ (N : ℤ) : kˣ) : k) • η) :
    braidOperator q R M i hE hF (dividedPowerB (q ^ C.d i) (F k q R i) j • η) =
      ((-1 : k) ^ (N + j) *
          (((q ^ C.d i) ^ ((N : ℤ) - 2 * j + j * ((N : ℤ) - j + 1)) : kˣ) : k)) •
        dividedPowerB (q ^ C.d i) (F k q R i) (N - j) • η := by
  have hη : toEnd q R M (K k q R (R.root i)) η = ((q ^ C.d i : kˣ) : k) ^ (N : ℤ) • η := by
    rw [toEnd_apply, hKη, Units.val_zpow_eq_zpow_val]
  rw [braidOperator_apply_of_K_root_smul hq hsup i hE hF
      (K_root_smul_dividedPower_F_smul i hKη j), dividedPower_smul_eq, dividedPower_smul_eq]
  exact braidSum_apply_dividedPower_apply_primitive (pow_ne_one_of_not_root (C := C) hq i)
    (isQuantumSl2Triple q R M i).K_mul_K' (isQuantumSl2Triple q R M i).K'_mul_K
    (toEnd_K_root_mul_E q R M i) (toEnd_K_root_mul_F q R M i) (toEnd_E_mul_F_sub q R M i)
    (fun _ _ => rfl) hη hEη hj

/-- The operator of `T''_{i,1}` is a left inverse of `T_i⁻¹`. -/
theorem braidOperator_mul_lusztigTInv (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hsup : ⨆ wt, weightSpace q R M wt = ⊤) (i : I)
    (hE : ∀ x : M, ∃ N : ℕ, E k q R i ^ N • x = 0)
    (hF : ∀ x : M, ∃ N : ℕ, F k q R i ^ N • x = 0) :
    braidOperator q R M i hE hF * lusztigTInv q R M i = 1 := by
  refine LinearMap.ext fun x => ?_
  refine string_induction_of_iSup_weightSpace hq hsup i hE hF
    (P := fun x => (braidOperator q R M i hE hF * lusztigTInv q R M i) x =
      (1 : Module.End k M) x) (by simp) (fun x y hx hy => by rw [map_add, map_add, hx, hy])
    (fun N j η hj hEη hKη => ?_) x
  have hs : ((-1 : k) ^ j * (((q ^ C.d i) ^ (-((j : ℤ) * ((N : ℤ) - j + 1))) : kˣ) : k)) *
      ((-1 : k) ^ (N + (N - j)) *
        (((q ^ C.d i) ^ ((N : ℤ) - 2 * ((N - j : ℕ) : ℤ) +
          ((N - j : ℕ) : ℤ) * ((N : ℤ) - ((N - j : ℕ) : ℤ) + 1)) : kˣ) : k)) = 1 := by
    have e1 : j + (N + (N - j)) = 2 * N := by omega
    have e2 : -((j : ℤ) * ((N : ℤ) - j + 1)) + ((N : ℤ) - 2 * ((N : ℤ) - j) +
        ((N : ℤ) - j) * ((N : ℤ) - ((N : ℤ) - j) + 1)) = 0 := by ring
    rw [mul_mul_mul_comm, ← pow_add, ← Units.val_mul, ← zpow_add, Nat.cast_sub hj, e1, e2,
      pow_mul, neg_one_sq, one_pow, zpow_zero, Units.val_one, one_mul]
  rw [Module.End.mul_apply, lusztigTInv_dividedPower_smul hq hsup i hE hF hj hEη hKη, map_smul,
    braidOperator_dividedPower_smul hq hsup i hE hF (Nat.sub_le N j) hEη hKη,
    Nat.sub_sub_self hj, smul_smul, hs, one_smul, Module.End.one_apply]

/-- The operator of `T''_{i,1}` is a right inverse of `T_i⁻¹`. -/
theorem lusztigTInv_mul_braidOperator (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hsup : ⨆ wt, weightSpace q R M wt = ⊤) (i : I)
    (hE : ∀ x : M, ∃ N : ℕ, E k q R i ^ N • x = 0)
    (hF : ∀ x : M, ∃ N : ℕ, F k q R i ^ N • x = 0) :
    lusztigTInv q R M i * braidOperator q R M i hE hF = 1 := by
  refine LinearMap.ext fun x => ?_
  refine string_induction_of_iSup_weightSpace hq hsup i hE hF
    (P := fun x => (lusztigTInv q R M i * braidOperator q R M i hE hF) x =
      (1 : Module.End k M) x) (by simp) (fun x y hx hy => by rw [map_add, map_add, hx, hy])
    (fun N j η hj hEη hKη => ?_) x
  have hs : ((-1 : k) ^ (N + j) *
        (((q ^ C.d i) ^ ((N : ℤ) - 2 * j + j * ((N : ℤ) - j + 1)) : kˣ) : k)) *
      ((-1 : k) ^ (N - j) *
        (((q ^ C.d i) ^ (-(((N - j : ℕ) : ℤ) * ((N : ℤ) - ((N - j : ℕ) : ℤ) + 1))) : kˣ) : k)) =
      1 := by
    have e1 : N + j + (N - j) = 2 * N := by omega
    have e2 : (N : ℤ) - 2 * j + j * ((N : ℤ) - j + 1) +
        -(((N : ℤ) - j) * ((N : ℤ) - ((N : ℤ) - j) + 1)) = 0 := by ring
    rw [mul_mul_mul_comm, ← pow_add, ← Units.val_mul, ← zpow_add, Nat.cast_sub hj, e1, e2,
      pow_mul, neg_one_sq, one_pow, zpow_zero, Units.val_one, one_mul]
  rw [Module.End.mul_apply, braidOperator_dividedPower_smul hq hsup i hE hF hj hEη hKη, map_smul,
    lusztigTInv_dividedPower_smul hq hsup i hE hF (Nat.sub_le N j) hEη hKη,
    Nat.sub_sub_self hj, smul_smul, hs, one_smul, Module.End.one_apply]

/-- **The operator `T_i` is Lusztig's `T''_{i,1}`.**  On a module that is the sum of its weight
spaces, with `E_i` and `F_i` locally nilpotent and `q` not a root of unity, the inverse `T_i` of
`T_i⁻¹` is the operator given on the vectors of weight `λ` by the sum
`∑ (-1)^b q_i^(b - a c) E_i^(a) F_i^(b) E_i^(c)` over `b - a - c = ⟨λ, α_i^∨⟩`. -/
theorem lusztigT_eq_braidOperator (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hsup : ⨆ wt, weightSpace q R M wt = ⊤) (i : I)
    (hE : ∀ x : M, ∃ N : ℕ, E k q R i ^ N • x = 0)
    (hF : ∀ x : M, ∃ N : ℕ, F k q R i ^ N • x = 0) :
    lusztigT q R M i = braidOperator q R M i hE hF :=
  Ring.inverse_unit (⟨lusztigTInv q R M i, braidOperator q R M i hE hF,
    lusztigTInv_mul_braidOperator hq hsup i hE hF,
    braidOperator_mul_lusztigTInv hq hsup i hE hF⟩ : (Module.End k M)ˣ)

/-- `T_i T_i⁻¹ = 1` on a module that is the sum of its weight spaces, with `E_i` and `F_i`
locally nilpotent, when `q` is not a root of unity. -/
theorem lusztigT_mul_lusztigTInv (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hsup : ⨆ wt, weightSpace q R M wt = ⊤) (i : I)
    (hE : ∀ x : M, ∃ N : ℕ, E k q R i ^ N • x = 0)
    (hF : ∀ x : M, ∃ N : ℕ, F k q R i ^ N • x = 0) :
    lusztigT q R M i * lusztigTInv q R M i = 1 := by
  rw [lusztigT_eq_braidOperator hq hsup i hE hF]
  exact braidOperator_mul_lusztigTInv hq hsup i hE hF

/-- `T_i⁻¹ T_i = 1` on a module that is the sum of its weight spaces, with `E_i` and `F_i`
locally nilpotent, when `q` is not a root of unity. -/
theorem lusztigTInv_mul_lusztigT (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hsup : ⨆ wt, weightSpace q R M wt = ⊤) (i : I)
    (hE : ∀ x : M, ∃ N : ℕ, E k q R i ^ N • x = 0)
    (hF : ∀ x : M, ∃ N : ℕ, F k q R i ^ N • x = 0) :
    lusztigTInv q R M i * lusztigT q R M i = 1 := by
  rw [lusztigT_eq_braidOperator hq hsup i hE hF]
  exact lusztigTInv_mul_braidOperator hq hsup i hE hF

/-- **The values of `T_i` on strings.**  If `E_i η = 0` and `K_i η = q_i ^ N η`, then for
`j ≤ N`, `T_i (F_i^(j) η) = (-1)^(N + j) q_i^(N - 2 j + j (N - j + 1)) F_i^(N-j) η`. -/
theorem lusztigT_dividedPower_smul (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hsup : ⨆ wt, weightSpace q R M wt = ⊤) (i : I)
    (hE : ∀ x : M, ∃ N : ℕ, E k q R i ^ N • x = 0)
    (hF : ∀ x : M, ∃ N : ℕ, F k q R i ^ N • x = 0) {η : M} {N j : ℕ} (hj : j ≤ N)
    (hEη : E k q R i • η = 0)
    (hKη : K k q R (R.root i) • η = (((q ^ C.d i) ^ (N : ℤ) : kˣ) : k) • η) :
    lusztigT q R M i (dividedPowerB (q ^ C.d i) (F k q R i) j • η) =
      ((-1 : k) ^ (N + j) *
          (((q ^ C.d i) ^ ((N : ℤ) - 2 * j + j * ((N : ℤ) - j + 1)) : kˣ) : k)) •
        dividedPowerB (q ^ C.d i) (F k q R i) (N - j) • η := by
  rw [lusztigT_eq_braidOperator hq hsup i hE hF]
  exact braidOperator_dividedPower_smul hq hsup i hE hF hj hEη hKη

open Classical in
/-- On a module that is the direct sum of its weight spaces, with `E_i` and `F_i` locally
nilpotent and `q` not a root of unity, `T_i` has the value of the sum of `T''_{i,1}` with
`n = wt (root i) / d i` at every vector of weight `wt`. -/
theorem lusztigT_apply_of_mem_weightSpace (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I)
    (hint : DirectSum.IsInternal (weightSpace q R M))
    (hE : ∀ x : M, ∃ N : ℕ, E k q R i ^ N • x = 0)
    (hF : ∀ x : M, ∃ N : ℕ, F k q R i ^ N • x = 0) {wt : Λ →+ ℤ} {x : M}
    (hx : x ∈ weightSpace q R M wt) :
    lusztigT q R M i x =
      braidSum (q ^ C.d i) (q ^ C.d i) (toEnd q R M (E k q R i)) (toEnd q R M (F k q R i))
        (wt (R.root i) / (C.d i : ℤ)) x := by
  rw [lusztigT_eq_braidOperator hq hint.submodule_iSup_eq_top i hE hF, braidOperator]
  exact weightwise_apply_of_mem (iSupIndep_weightSpace hq) hint.submodule_iSup_eq_top _ hx

/-! ### The commutation with `E_i` and `F_i` -/

/-- `F_i F_i^(j) = [j + 1] F_i^(j+1)` on every vector, when `q` is not a root of unity. -/
theorem F_smul_dividedPower_F_smul (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I) (j : ℕ) (x : M) :
    F k q R i • dividedPowerB (q ^ C.d i) (F k q R i) j • x =
      qInt (q ^ C.d i) ((1 + j : ℕ) : ℤ) • dividedPowerB (q ^ C.d i) (F k q R i) (1 + j) • x := by
  have h := dividedPower_mul_dividedPower (q ^ C.d i) (F k q R i) (m := 1) (n := j)
    (KBinomial.qFactorial_ne_zero (pow_ne_one_of_not_root (C := C) hq i) _)
  rw [dividedPower_one, qBinomial_one_right] at h
  rw [← mul_smul, h, smul_assoc]

/-- If `E_i η = 0` and `K_i η = q_i ^ N η`, then `E_i F_i^(m) η = [N + 1 - m] F_i^(m-1) η` for
`1 ≤ m ≤ N + 1`. -/
theorem E_smul_dividedPower_F_smul (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I) {η : M} {N m : ℕ}
    (hm1 : 1 ≤ m) (hmN : m ≤ N + 1) (hEη : E k q R i • η = 0)
    (hKη : K k q R (R.root i) • η = (((q ^ C.d i) ^ (N : ℤ) : kˣ) : k) • η) :
    E k q R i • dividedPowerB (q ^ C.d i) (F k q R i) m • η =
      qInt (q ^ C.d i) ((N + 1 - m : ℕ) : ℤ) •
        dividedPowerB (q ^ C.d i) (F k q R i) (m - 1) • η := by
  have hη : toEnd q R M (K k q R (R.root i)) η = ((q ^ C.d i : kˣ) : k) ^ (N : ℤ) • η := by
    rw [toEnd_apply, hKη, Units.val_zpow_eq_zpow_val]
  have h := dividedPower_apply_dividedPower_apply_of_primitive_nat
    (pow_ne_one_of_not_root (C := C) hq i) (isQuantumSl2Triple q R M i).K_mul_K'
    (isQuantumSl2Triple q R M i).K'_mul_K (toEnd_K_root_mul_E q R M i)
    (toEnd_K_root_mul_F q R M i) (toEnd_E_mul_F_sub q R M i) hη hEη (a := 1) (i := m) hm1 hmN
  rw [dividedPower_one, qBinomial_one_right, toEnd_apply, ← dividedPower_smul_eq,
    ← dividedPower_smul_eq] at h
  exact h

/-- If `F_i` is locally nilpotent, `E_i η = 0` and `K_i η = q_i ^ N η`, then
`F_i^(N+1) η = 0`. -/
theorem dividedPower_F_succ_smul_eq_zero (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I)
    (hF : ∀ x : M, ∃ N : ℕ, F k q R i ^ N • x = 0) {η : M} {N : ℕ} (hEη : E k q R i • η = 0)
    (hKη : K k q R (R.root i) • η = (((q ^ C.d i) ^ (N : ℤ) : kˣ) : k) • η) :
    dividedPowerB (q ^ C.d i) (F k q R i) (N + 1) • η = 0 := by
  have h := (isQuantumSl2Triple q R M i).F_pow_succ_apply_eq_zero
    (zpow_ne_one_of_not_root (zpow_ne_one_of_pow_ne_one hq) i)
    (exists_toEnd_pow_apply_eq_zero hF) (l := N) (u := η) (by rw [toEnd_apply, hKη]) hEη
  rw [toEnd_pow_apply] at h
  rw [dividedPowerB, smul_assoc, h, smul_zero]

/-- **The commutation of `T_i⁻¹` with `E_i`.**  On a module that is the sum of its weight spaces,
with `E_i` and `F_i` locally nilpotent and `q` not a root of unity,
`E_i (T_i⁻¹ x) = T_i⁻¹ ((-F_i K_i) x)`: the identity `P(s_α) (T_α(u) x) = u P(s_α) x` of the
sources for `u = E_α`, where `T_α (E_α) = -F_α K_α`. -/
theorem E_smul_lusztigTInv (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hsup : ⨆ wt, weightSpace q R M wt = ⊤) (i : I)
    (hE : ∀ x : M, ∃ N : ℕ, E k q R i ^ N • x = 0)
    (hF : ∀ x : M, ∃ N : ℕ, F k q R i ^ N • x = 0) (x : M) :
    E k q R i • lusztigTInv q R M i x =
      lusztigTInv q R M i ((-(F k q R i * K k q R (R.root i))) • x) := by
  refine string_induction_of_iSup_weightSpace hq hsup i hE hF
    (P := fun x => E k q R i • lusztigTInv q R M i x =
      lusztigTInv q R M i ((-(F k q R i * K k q R (R.root i))) • x))
    (by simp) (fun x y hx hy => by rw [map_add, smul_add, smul_add, map_add, hx, hy])
    (fun N j η hj hEη hKη => ?_) x
  have hR : (-(F k q R i * K k q R (R.root i))) • dividedPowerB (q ^ C.d i) (F k q R i) j • η =
      (-((((q ^ C.d i) ^ ((N : ℤ) - 2 * j) : kˣ) : k) * qInt (q ^ C.d i) ((1 + j : ℕ) : ℤ))) •
        dividedPowerB (q ^ C.d i) (F k q R i) (1 + j) • η := by
    rw [neg_smul, mul_smul, K_root_smul_dividedPower_F_smul i hKη j, smul_comm (F k q R i),
      F_smul_dividedPower_F_smul hq i j η, smul_smul, neg_smul]
  have hL : E k q R i • lusztigTInv q R M i (dividedPowerB (q ^ C.d i) (F k q R i) j • η) =
      ((-1 : k) ^ j * (((q ^ C.d i) ^ (-((j : ℤ) * ((N : ℤ) - j + 1))) : kˣ) : k)) •
        E k q R i • dividedPowerB (q ^ C.d i) (F k q R i) (N - j) • η := by
    rw [lusztigTInv_dividedPower_smul hq hsup i hE hF hj hEη hKη, smul_comm (E k q R i)]
  rw [hL, hR, map_smul]
  rcases Nat.lt_or_ge j N with hjN | hjN
  · have e1 : N + 1 - (N - j) = 1 + j := by omega
    have e2 : N - j - 1 = N - (1 + j) := by omega
    have hu : (((q ^ C.d i) ^ (-((j : ℤ) * ((N : ℤ) - j + 1))) : kˣ) : k) =
        (((q ^ C.d i) ^ ((N : ℤ) - 2 * j) : kˣ) : k) *
          (((q ^ C.d i) ^ (-(((1 + j : ℕ) : ℤ) * ((N : ℤ) - ((1 + j : ℕ) : ℤ) + 1))) : kˣ) :
            k) := by
      rw [← Units.val_mul, ← zpow_add]
      congr 2
      push_cast
      ring
    rw [lusztigTInv_dividedPower_smul hq hsup i hE hF (show 1 + j ≤ N by omega) hEη hKη,
      E_smul_dividedPower_F_smul hq i (N := N) (m := N - j) (by omega) (by omega) hEη hKη,
      smul_smul, smul_smul, e1, e2, hu, pow_add, pow_one]
    congr 1
    ring
  · obtain rfl : j = N := le_antisymm hj hjN
    rw [Nat.sub_self, dividedPower_zero, one_smul, hEη, smul_zero, add_comm 1 j,
      dividedPower_F_succ_smul_eq_zero hq i hF hEη hKη, map_zero, smul_zero]

/-- **The commutation of `T_i⁻¹` with `F_i`.**  On a module that is the sum of its weight spaces,
with `E_i` and `F_i` locally nilpotent and `q` not a root of unity,
`F_i (T_i⁻¹ x) = T_i⁻¹ ((-K_i⁻¹ E_i) x)`: the identity `P(s_α) (T_α(u) x) = u P(s_α) x` of the
sources for `u = F_α`, where `T_α (F_α) = -K_α⁻¹ E_α`. -/
theorem F_smul_lusztigTInv (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hsup : ⨆ wt, weightSpace q R M wt = ⊤) (i : I)
    (hE : ∀ x : M, ∃ N : ℕ, E k q R i ^ N • x = 0)
    (hF : ∀ x : M, ∃ N : ℕ, F k q R i ^ N • x = 0) (x : M) :
    F k q R i • lusztigTInv q R M i x =
      lusztigTInv q R M i ((-(K k q R (-R.root i) * E k q R i)) • x) := by
  refine string_induction_of_iSup_weightSpace hq hsup i hE hF
    (P := fun x => F k q R i • lusztigTInv q R M i x =
      lusztigTInv q R M i ((-(K k q R (-R.root i) * E k q R i)) • x))
    (by simp) (fun x y hx hy => by rw [map_add, smul_add, smul_add, map_add, hx, hy])
    (fun N j η hj hEη hKη => ?_) x
  have hL : F k q R i • lusztigTInv q R M i (dividedPowerB (q ^ C.d i) (F k q R i) j • η) =
      ((-1 : k) ^ j * (((q ^ C.d i) ^ (-((j : ℤ) * ((N : ℤ) - j + 1))) : kˣ) : k) *
          qInt (q ^ C.d i) ((1 + (N - j) : ℕ) : ℤ)) •
        dividedPowerB (q ^ C.d i) (F k q R i) (1 + (N - j)) • η := by
    rw [lusztigTInv_dividedPower_smul hq hsup i hE hF hj hEη hKη, smul_comm (F k q R i),
      F_smul_dividedPower_F_smul hq i (N - j) η, smul_smul]
  rw [hL, neg_smul, mul_smul (K k q R (-R.root i)) (E k q R i)]
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [dividedPower_zero, one_smul, hEη, smul_zero, neg_zero, map_zero, Nat.sub_zero,
      add_comm 1 N, dividedPower_F_succ_smul_eq_zero hq i hF hEη hKη, smul_zero]
  · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have hKw := K_root_smul_dividedPower_F_smul i hKη j
    have hK'w : K k q R (-R.root i) • dividedPowerB (q ^ C.d i) (F k q R i) j • η =
        (((q ^ C.d i) ^ (-((N : ℤ) - 2 * j)) : kˣ) : k) •
          dividedPowerB (q ^ C.d i) (F k q R i) j • η := by
      have h := (isQuantumSl2Triple q R M i).K'_apply_of_K_apply
        (v := dividedPowerB (q ^ C.d i) (F k q R i) j • η) (by rw [toEnd_apply]; exact hKw)
      rw [toEnd_apply] at h
      rw [h, zpow_neg, Units.val_inv_eq_inv_val]
    have e1 : N + 1 - (j + 1) = 1 + (N - (j + 1)) := by omega
    have e2 : 1 + (N - (j + 1)) = N - j := by omega
    have hu : (((q ^ C.d i) ^ (-(((j + 1 : ℕ) : ℤ) * ((N : ℤ) - ((j + 1 : ℕ) : ℤ) + 1))) : kˣ) :
          k) =
        (((q ^ C.d i) ^ (-((N : ℤ) - 2 * j)) : kˣ) : k) *
          (((q ^ C.d i) ^ (-((j : ℤ) * ((N : ℤ) - j + 1))) : kˣ) : k) := by
      rw [← Units.val_mul, ← zpow_add]
      congr 2
      push_cast
      ring
    rw [E_smul_dividedPower_F_smul hq i (N := N) (m := j + 1) (by omega) (by omega) hEη hKη,
      Nat.add_sub_cancel, smul_comm (K k q R (-R.root i)), hK'w, map_neg, map_smul, map_smul,
      lusztigTInv_dividedPower_smul hq hsup i hE hF (show j ≤ N by omega) hEη hKη, smul_smul,
      smul_smul, ← neg_smul, e1, e2, hu, pow_succ]
    congr 1
    ring

/-! ### The trivial module -/

section Trivial

variable (q R) (V : Type*) [AddCommGroup V] [Module k V]

/-- Every vector of the trivial module has weight `0`. -/
theorem weightSpace_trivial_zero :
    weightSpace q R (RepModule (scalarRep V (trivialHom q R))) 0 = ⊤ := by
  rw [eq_top_iff]
  intro v _ μ
  obtain ⟨x, rfl⟩ := (RepModule.of _).surjective v
  simp

/-- `E_i` and `F_i` kill the trivial module. -/
theorem E_smul_trivial (i : I) (v : RepModule (scalarRep V (trivialHom q R))) :
    E k q R i • v = 0 ∧ F k q R i • v = 0 := by
  obtain ⟨x, rfl⟩ := (RepModule.of _).surjective v
  simp

/-- If `q` is not a root of unity, `T_i⁻¹` is the identity of the trivial module. -/
theorem lusztigTInv_trivial (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I) :
    lusztigTInv q R (RepModule (scalarRep V (trivialHom q R))) i = 1 := by
  have hsup : ⨆ wt, weightSpace q R (RepModule (scalarRep V (trivialHom q R))) wt = ⊤ :=
    eq_top_iff.mpr (le_iSup_of_le 0 (weightSpace_trivial_zero q R V).ge)
  refine LinearMap.ext fun v => ?_
  obtain ⟨x, rfl⟩ := (RepModule.of (scalarRep V (trivialHom q R))).surjective v
  have h := lusztigTInv_dividedPower_smul hq hsup i
    (fun v => ⟨1, by rw [pow_one]; exact (E_smul_trivial q R V i v).1⟩)
    (fun v => ⟨1, by rw [pow_one]; exact (E_smul_trivial q R V i v).2⟩)
    (η := RepModule.of (scalarRep V (trivialHom q R)) x) (N := 0) (j := 0) le_rfl
    (E_smul_trivial q R V i _).1 (by simp)
  simpa using h

/-- If `q` is not a root of unity, `T_i` is the identity of the trivial module. -/
theorem lusztigT_trivial (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I) :
    lusztigT q R (RepModule (scalarRep V (trivialHom q R))) i = 1 := by
  rw [lusztigT, lusztigTInv_trivial q R V hq i, Ring.inverse_one]

open Classical in
/-- At `q = 1` every vector of a trivial module has every weight, and a non-zero trivial module
is not the direct sum of its weight spaces. -/
theorem not_isInternal_weightSpace_trivial_one [Nontrivial V] (i : I) :
    ¬ DirectSum.IsInternal
      (weightSpace (1 : kˣ) R (RepModule (scalarRep V (trivialHom (1 : kˣ) R)))) := by
  intro h
  have htop : ∀ wt : Λ →+ ℤ,
      weightSpace (1 : kˣ) R (RepModule (scalarRep V (trivialHom (1 : kˣ) R))) wt = ⊤ := by
    intro wt
    rw [eq_top_iff]
    intro v _ μ
    obtain ⟨x, rfl⟩ := (RepModule.of _).surjective v
    simp
  have hne : (0 : Λ →+ ℤ) ≠ R.pairing i := by
    intro h0
    have h1 := congrArg (fun f : Λ →+ ℤ => f (R.root i)) h0
    simp only [AddMonoidHom.zero_apply] at h1
    rw [R.pairing_root, C.cartan_diag] at h1
    have := C.d_pos i
    omega
  have hd := h.submodule_iSupIndep.pairwiseDisjoint hne
  rw [Function.onFun, htop, htop, disjoint_top] at hd
  have : Nontrivial (RepModule (scalarRep V (trivialHom (1 : kˣ) R))) :=
    inferInstanceAs (Nontrivial V)
  exact top_ne_bot hd

/-- At `q = 1` the operator `T_i⁻¹` of a non-zero trivial module takes its default value. -/
theorem lusztigTInv_trivial_one [Nontrivial V] (i : I) :
    lusztigTInv (1 : kˣ) R (RepModule (scalarRep V (trivialHom (1 : kˣ) R))) i = 0 :=
  lusztigTInv_eq_zero_of_not i fun h => not_isInternal_weightSpace_trivial_one R V i h.1

/-- At `q = 1` the operator `T_i` of a non-zero trivial module takes its default value. -/
theorem lusztigT_trivial_one [Nontrivial V] (i : I) :
    lusztigT (1 : kˣ) R (RepModule (scalarRep V (trivialHom (1 : kˣ) R))) i = 0 :=
  lusztigT_eq_zero_of_not i fun h => not_isInternal_weightSpace_trivial_one R V i h.1

end Trivial

end Uq

/-! ### The modules `V(λ)` -/

namespace IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

/-- On `V(λ)`, for `j ≤ n i = ⟨h_i, λ⟩`,
`T_i⁻¹ (θ_i^(j) v_λ) = (-1)^j q_i^(-j (n i - j + 1)) θ_i^(n i - j) v_λ`. -/
theorem lusztigTInv_dividedPower_theta_smul_vector (i : I) {j : ℕ} (hj : j ≤ n i) :
    Uq.lusztigTInv (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C) (IntegrableModule.RootForm C n) i
        (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (LusztigAlgebraB.theta C i) j • vector C n) =
      ((-1 : RatFunc ℚ) ^ j *
          ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ (-((j : ℤ) * ((n i : ℤ) - j + 1)))) •
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (LusztigAlgebraB.theta C i) (n i - j) • vector C n := by
  have h := Uq.lusztigTInv_dividedPower_smul mk0_X_pow_ne_one (iSup_uq_weightSpace_eq_top C n) i
    (exists_E_pow_smul_eq_zero C n i) (exists_F_pow_smul_eq_zero C n i) hj (E_smul_vector C n i)
    (K_root_smul_vector C n i)
  rw [dividedPower_F_smul_eq, dividedPower_F_smul_eq] at h
  rw [h, Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val, Units.val_mk0]

/-- On `V(λ)`, for `j ≤ n i = ⟨h_i, λ⟩`,
`T_i (θ_i^(j) v_λ) = (-1)^(n i + j) q_i^(n i - 2 j + j (n i - j + 1)) θ_i^(n i - j) v_λ`. -/
theorem lusztigT_dividedPower_theta_smul_vector (i : I) {j : ℕ} (hj : j ≤ n i) :
    Uq.lusztigT (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C) (IntegrableModule.RootForm C n) i
        (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (LusztigAlgebraB.theta C i) j • vector C n) =
      ((-1 : RatFunc ℚ) ^ (n i + j) *
          ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^
            ((n i : ℤ) - 2 * j + (j : ℤ) * ((n i : ℤ) - j + 1))) •
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (LusztigAlgebraB.theta C i) (n i - j) • vector C n := by
  have h := Uq.lusztigT_dividedPower_smul mk0_X_pow_ne_one (iSup_uq_weightSpace_eq_top C n) i
    (exists_E_pow_smul_eq_zero C n i) (exists_F_pow_smul_eq_zero C n i) hj (E_smul_vector C n i)
    (K_root_smul_vector C n i)
  rw [dividedPower_F_smul_eq, dividedPower_F_smul_eq] at h
  rw [h, Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val, Units.val_mk0]

/-- `T_i⁻¹ v_λ = θ_i^(n i) v_λ`: the highest weight vector goes to the lowest vector of its
string. -/
theorem lusztigTInv_vector (i : I) :
    Uq.lusztigTInv (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C) (IntegrableModule.RootForm C n) i (vector C n) =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (LusztigAlgebraB.theta C i) (n i) • vector C n := by
  have h := lusztigTInv_dividedPower_theta_smul_vector C n i (Nat.zero_le (n i))
  rwa [dividedPower_zero, one_smul, pow_zero, Nat.cast_zero, zero_mul, neg_zero, zpow_zero,
    one_mul, one_smul, Nat.sub_zero] at h

/-- If `n i = ⟨h_i, λ⟩ = 1`, then `T_i⁻¹ (θ_i v_λ) = -q_i⁻¹ v_λ`. -/
theorem lusztigTInv_theta_smul_vector (i : I) (hn : n i = 1) :
    Uq.lusztigTInv (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C) (IntegrableModule.RootForm C n) i
        (LusztigAlgebraB.theta C i • vector C n) =
      -((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ • vector C n := by
  have h := lusztigTInv_dividedPower_theta_smul_vector C n i (j := 1) (by rw [hn])
  rw [hn, dividedPower_one, Nat.sub_self, dividedPower_zero, one_smul, pow_one] at h
  rw [h]
  norm_num

/-- If `n i = ⟨h_i, λ⟩ = 1`, then `T_i (θ_i v_λ) = v_λ`. -/
theorem lusztigT_theta_smul_vector (i : I) (hn : n i = 1) :
    Uq.lusztigT (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C) (IntegrableModule.RootForm C n) i
        (LusztigAlgebraB.theta C i • vector C n) = vector C n := by
  have h := lusztigT_dividedPower_theta_smul_vector C n i (j := 1) (by rw [hn])
  rw [hn, dividedPower_one, Nat.sub_self, dividedPower_zero, one_smul] at h
  rw [h]
  norm_num

end IntegrableModule.RootForm

end QuantumGroup
