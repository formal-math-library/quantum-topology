/-
Weights, generation, simplicity and tensor products with one-dimensional modules of the highest
weight representations of the unrolled quantum group of `sl(2)`.
-/
import Canon.QuantumGroup.UnrolledHighestWeight
import Canon.Hopf.FDRep.Tensor
import Canon.Lemmas.CGP.QPow
import Canon.Lemmas.QuantumGroup.Unrolled
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Trace

/-!
# Highest weight representations of `U_q^H sl(2)`: weights, generation, simplicity

For the representations `highestWeightRep r n lam h` on `Fin n → ℂ` with basis `v_0, …, v_(n-1)`:

* `highestWeightRep_F_pow_single_zero`: `F ^ j v_0 = v_j`, so `v_0` generates;
* `hasEigenvalue_highestWeightRep_H_iff`: the weights are the numbers `lam - 2 j`;
* `highestWeightRep_E_apply`, `highestWeightRep_F_apply`, `highestWeightRep_H_apply`: the
  actions in components;
* `highestWeightRep_eq_top_of_stable`: if no coefficient `c_j`, `0 < j < n`, vanishes, a nonzero
  subspace stable under `E` and `F` is everything;
* `highestWeightRep_exists_stable`: if some `c_m`, `0 < m < n`, vanishes, there is a stable
  subspace that is neither zero nor everything;
* `hwCoeff_typical`, `hwCoeff_typical_ne_zero`, `hwCoeff_typical_eq_zero`,
  `hwCoeff_standard_ne_zero`: the coefficients for the highest weights `α + r - 1` and `i`;
* `exists_linearEquiv_tensor_oneDim`, `nonempty_tensor_oneDim_iso`: tensoring with the
  one-dimensional representation of weight `m r` shifts the highest weight by `m r`;
* `nonempty_oneDim_zero_iso_unit`: the one-dimensional representation of weight `0` is the
  trivial representation;
* `trace_highestWeightRep_H`, `eq_of_highestWeightRep_iso`: isomorphic highest weight
  representations of the same dimension have the same highest weight.
-/

open Matrix TensorProduct

namespace QuantumGroup

namespace UnrolledSl2

variable {r n : ℕ} {lam : ℂ}

/-- Highest weight representations with equal highest weights are equal. -/
theorem highestWeightRep_congr {lam' : ℂ} (hlam : lam = lam') (h : hwCoeff r lam n = 0)
    (h' : hwCoeff r lam' n = 0) : highestWeightRep r n lam h = highestWeightRep r n lam' h' := by
  subst hlam
  rfl

/-- The vector `v_0` generates a highest weight representation under `F`: `F ^ j v_0 = v_j`. -/
theorem highestWeightRep_F_pow_single_zero (h : hwCoeff r lam n = 0) {j : ℕ} (hj : j < n) :
    ((highestWeightRep r n lam h).ρ F ^ j) (Pi.single ⟨0, Nat.zero_lt_of_lt hj⟩ 1) =
      (Pi.single ⟨j, hj⟩ 1 : Fin n → ℂ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, ih (Nat.lt_of_succ_lt hj)]
    exact highestWeightRep_F_single h hj

/-- The eigenvalues of `H` on a highest weight representation of highest weight `lam` are the
numbers `lam - 2 j` with `j < n`. -/
theorem hasEigenvalue_highestWeightRep_H_iff (h : hwCoeff r lam n = 0) (μ : ℂ) :
    Module.End.HasEigenvalue ((highestWeightRep r n lam h).ρ H) μ ↔
      ∃ j : Fin n, lam - 2 * (j : ℕ) = μ := by
  rw [highestWeightRep_H, hwH]
  exact hasEigenvalue_toLin'_diagonal_iff _

/-- The components of `E w` in a highest weight representation: `(E w)_i = c_(i+1) w_(i+1)`,
and `(E w)_(n-1) = 0`. -/
theorem highestWeightRep_E_apply (h : hwCoeff r lam n = 0) (w : Fin n → ℂ) (i : Fin n) :
    (highestWeightRep r n lam h).ρ E w i =
      if h' : (i : ℕ) + 1 < n then hwCoeff r lam (i + 1) * w ⟨i + 1, h'⟩ else 0 := by
  rw [highestWeightRep_E, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  split_ifs with h'
  · rw [Finset.sum_eq_single (⟨i + 1, h'⟩ : Fin n)]
    · simp [hwE]
    · intro j _ hj
      have : ¬ ((j : ℕ) = i + 1) := fun hji => hj (Fin.ext hji)
      simp [hwE, this]
    · intro hi
      exact absurd (Finset.mem_univ _) hi
  · refine Finset.sum_eq_zero fun j _ => ?_
    have : ¬ ((j : ℕ) = i + 1) := fun hji => h' (hji ▸ j.2)
    simp [hwE, this]

/-- In a highest weight representation whose coefficients `c_j`, `0 < j < n`, do not vanish,
a subspace stable under `E` that contains a nonzero vector contains the highest weight vector
`v_0`. -/
theorem highestWeightRep_single_zero_mem (h : hwCoeff r lam n = 0)
    (hc : ∀ j, 0 < j → j < n → hwCoeff r lam j ≠ 0) (W : Submodule ℂ (Fin n → ℂ))
    (hE : ∀ w ∈ W, (highestWeightRep r n lam h).ρ E w ∈ W) {w : Fin n → ℂ} (hw : w ∈ W)
    (hw0 : w ≠ 0) : ∃ hn : 0 < n, (Pi.single ⟨0, hn⟩ 1 : Fin n → ℂ) ∈ W := by
  have key : ∀ m : ℕ, ∀ w : Fin n → ℂ, w ∈ W → w ≠ 0 → (∀ j : Fin n, m < (j : ℕ) → w j = 0) →
      ∃ hn : 0 < n, (Pi.single ⟨0, hn⟩ 1 : Fin n → ℂ) ∈ W := by
    intro m
    induction m with
    | zero =>
      intro w hw hw0 hsupp
      have hn : 0 < n := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · exact absurd (Subsingleton.elim w 0) hw0
        · exact hn
      refine ⟨hn, ?_⟩
      have hw' : w = w ⟨0, hn⟩ • (Pi.single ⟨0, hn⟩ 1 : Fin n → ℂ) := by
        ext j
        by_cases hj : (j : ℕ) = 0
        · have : j = ⟨0, hn⟩ := Fin.ext hj
          subst this
          simp
        · have hj' : j ≠ ⟨0, hn⟩ := fun hj' => hj (by rw [hj'])
          rw [hsupp j (Nat.pos_of_ne_zero hj)]
          simp [hj']
      obtain ⟨c, hc0⟩ : ∃ c, c = w ⟨0, hn⟩ := ⟨_, rfl⟩
      rw [← hc0] at hw'
      have hne : c ≠ 0 := by
        intro h0
        rw [h0, zero_smul] at hw'
        exact hw0 hw'
      have : (Pi.single ⟨0, hn⟩ 1 : Fin n → ℂ) = c⁻¹ • w := by
        rw [hw', smul_smul, inv_mul_cancel₀ hne, one_smul]
      rw [this]
      exact W.smul_mem _ hw
    | succ m ih =>
      intro w hw hw0 hsupp
      by_cases hm : ∃ hm : m + 1 < n, w ⟨m + 1, hm⟩ ≠ 0
      · obtain ⟨hm, hwm⟩ := hm
        refine ih _ (hE w hw) ?_ ?_
        · intro h0
          have h1 := congrFun h0 ⟨m, Nat.lt_of_succ_lt hm⟩
          rw [highestWeightRep_E_apply, dif_pos hm] at h1
          exact mul_ne_zero (hc (m + 1) (Nat.succ_pos m) hm) hwm h1
        · intro j hj
          rw [highestWeightRep_E_apply]
          split_ifs with h'
          · rw [hsupp ⟨j + 1, h'⟩ (Nat.succ_lt_succ hj), mul_zero]
          · rfl
      · refine ih w hw hw0 ?_
        intro j hj
        rcases Nat.lt_or_ge (m + 1) (j : ℕ) with h1 | h1
        · exact hsupp j h1
        · have hj' : (j : ℕ) = m + 1 := by omega
          by_contra hwj
          exact hm ⟨hj' ▸ j.2, by
            have : (⟨m + 1, hj' ▸ j.2⟩ : Fin n) = j := Fin.ext hj'.symm
            rwa [this]⟩
  exact key n w hw hw0 fun j hj => absurd j.2 (by omega)

/-- **Simplicity.**  In a highest weight representation whose coefficients `c_j`, `0 < j < n`,
do not vanish, a nonzero subspace stable under `E` and `F` is the whole space. -/
theorem highestWeightRep_eq_top_of_stable (h : hwCoeff r lam n = 0)
    (hc : ∀ j, 0 < j → j < n → hwCoeff r lam j ≠ 0) (W : Submodule ℂ (Fin n → ℂ))
    (hE : ∀ w ∈ W, (highestWeightRep r n lam h).ρ E w ∈ W)
    (hF : ∀ w ∈ W, (highestWeightRep r n lam h).ρ F w ∈ W) (hW : W ≠ ⊥) : W = ⊤ := by
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff W).1 hW
  obtain ⟨hn, h0⟩ := highestWeightRep_single_zero_mem h hc W hE hw hw0
  have hall : ∀ j : ℕ, ∀ hj : j < n, (Pi.single ⟨j, hj⟩ 1 : Fin n → ℂ) ∈ W := by
    intro j
    induction j with
    | zero => exact fun _ => h0
    | succ j ih =>
      intro hj
      rw [← highestWeightRep_F_single h hj]
      exact hF _ (ih (Nat.lt_of_succ_lt hj))
  rw [eq_top_iff, ← (Pi.basisFun ℂ (Fin n)).span_eq, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  rw [Pi.basisFun_apply]
  exact hall j j.2

/-- The components of `F w` in a highest weight representation: `(F w)_i = w_(i-1)`, and
`(F w)_0 = 0`. -/
theorem highestWeightRep_F_apply (h : hwCoeff r lam n = 0) (w : Fin n → ℂ) (i : Fin n) :
    (highestWeightRep r n lam h).ρ F w i =
      if 0 < (i : ℕ) then w ⟨i - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ else 0 := by
  rw [highestWeightRep_F, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  split_ifs with h'
  · rw [Finset.sum_eq_single (⟨i - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ : Fin n)]
    · have : (i : ℕ) = (i : ℕ) - 1 + 1 := by omega
      simp [hwF, ← this]
    · intro j _ hj
      have : ¬ ((i : ℕ) = j + 1) := fun hji => hj (Fin.ext (by simp [hji]))
      simp [hwF, this]
    · intro hi
      exact absurd (Finset.mem_univ _) hi
  · refine Finset.sum_eq_zero fun j _ => ?_
    have : ¬ ((i : ℕ) = j + 1) := fun hji => h' (by omega)
    simp [hwF, this]

/-- The components of `H w` in a highest weight representation: `(H w)_i = (lam - 2 i) w_i`. -/
theorem highestWeightRep_H_apply (h : hwCoeff r lam n = 0) (w : Fin n → ℂ) (i : Fin n) :
    (highestWeightRep r n lam h).ρ H w i = (lam - 2 * (i : ℕ)) * w i := by
  rw [highestWeightRep_H, Matrix.toLin'_apply, hwH, Matrix.mulVec_diagonal]

/-- The components of `K w` in a highest weight representation:
`(K w)_i = q ^ (lam - 2 i) w_i`. -/
theorem highestWeightRep_K_apply (h : hwCoeff r lam n = 0) (w : Fin n → ℂ) (i : Fin n) :
    (highestWeightRep r n lam h).ρ K w i = CGP.qPow r (lam - 2 * (i : ℕ)) * w i := by
  rw [highestWeightRep_K, Matrix.toLin'_apply, hwK, Matrix.mulVec_diagonal]

/-- `q ^ (k r) = (-1) ^ k` for an integer `k` and `r ≥ 1`. -/
theorem qPow_intCast_mul_cast_self (hr : r ≠ 0) (k : ℤ) :
    CGP.qPow r ((k : ℂ) * r) = (-1) ^ k := by
  have h : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  have h1 : (Real.pi : ℂ) * Complex.I * ((k : ℂ) * r) / r = k * (Real.pi * Complex.I) := by
    field_simp
  rw [CGP.qPow, h1, Complex.exp_int_mul, Complex.exp_pi_mul_I]

/-- **Failure of simplicity.**  If a coefficient `c_m` with `0 < m < n` vanishes, the vectors
whose first `m` components vanish form a subspace of the highest weight representation that is
stable under `E`, `F` and `H`, is not zero and is not everything. -/
theorem highestWeightRep_exists_stable (h : hwCoeff r lam n = 0) {m : ℕ} (hm0 : 0 < m)
    (hmn : m < n) (hcm : hwCoeff r lam m = 0) :
    ∃ W : Submodule ℂ (Fin n → ℂ), W ≠ ⊥ ∧ W ≠ ⊤ ∧
      (∀ w ∈ W, (highestWeightRep r n lam h).ρ E w ∈ W) ∧
      (∀ w ∈ W, (highestWeightRep r n lam h).ρ F w ∈ W) ∧
      (∀ w ∈ W, (highestWeightRep r n lam h).ρ H w ∈ W) := by
  refine ⟨{ carrier := {w | ∀ j : Fin n, (j : ℕ) < m → w j = 0}
            add_mem' := fun {a b} ha hb j hj => by simp [ha j hj, hb j hj]
            zero_mem' := fun j _ => rfl
            smul_mem' := fun c a ha j hj => by simp [ha j hj] }, ?_, ?_, ?_, ?_, ?_⟩
  · intro hbot
    have hmem : (Pi.single ⟨m, hmn⟩ 1 : Fin n → ℂ) ∈
        ({ carrier := {w | ∀ j : Fin n, (j : ℕ) < m → w j = 0}
           add_mem' := fun {a b} ha hb j hj => by simp [ha j hj, hb j hj]
           zero_mem' := fun j _ => rfl
           smul_mem' := fun c a ha j hj => by simp [ha j hj] } : Submodule ℂ (Fin n → ℂ)) := by
      intro j hj
      have : j ≠ ⟨m, hmn⟩ := fun hjm => by rw [hjm] at hj; exact lt_irrefl _ hj
      simp [this]
    rw [hbot, Submodule.mem_bot] at hmem
    have := congrFun hmem ⟨m, hmn⟩
    simp at this
  · intro htop
    have hmem : (Pi.single ⟨0, Nat.zero_lt_of_lt hmn⟩ 1 : Fin n → ℂ) ∈
        ({ carrier := {w | ∀ j : Fin n, (j : ℕ) < m → w j = 0}
           add_mem' := fun {a b} ha hb j hj => by simp [ha j hj, hb j hj]
           zero_mem' := fun j _ => rfl
           smul_mem' := fun c a ha j hj => by simp [ha j hj] } : Submodule ℂ (Fin n → ℂ)) := by
      rw [htop]
      exact Submodule.mem_top
    have := hmem ⟨0, Nat.zero_lt_of_lt hmn⟩ hm0
    simp at this
  · intro w hw j hj
    rw [highestWeightRep_E_apply]
    split_ifs with h'
    · rcases Nat.lt_or_ge ((j : ℕ) + 1) m with h1 | h1
      · rw [hw ⟨j + 1, h'⟩ h1, mul_zero]
      · have hjm : (j : ℕ) + 1 = m := by omega
        have hc0 : hwCoeff r lam ((j : ℕ) + 1) = 0 := by rw [hjm, hcm]
        rw [hc0, zero_mul]
    · rfl
  · intro w hw j hj
    rw [highestWeightRep_F_apply]
    split_ifs with h'
    · exact hw _ (lt_of_le_of_lt (Nat.sub_le _ _) hj)
    · rfl
  · intro w hw j hj
    rw [highestWeightRep_H_apply, hw j hj, mul_zero]

/-- The symbol `{x}` is odd: `{-x} = -{x}`. -/
theorem qBrace_neg_eq (r : ℕ) (x : ℂ) : CGP.qBrace r (-x) = -CGP.qBrace r x := by
  unfold CGP.qBrace
  rw [neg_neg]
  ring

/-- The coefficients of `E` for the highest weight `α + r - 1` in the form of the literature:
`c_j = {j}{j - α} / {1}²`. -/
theorem hwCoeff_typical (hr : r ≠ 0) (α : ℂ) (j : ℕ) :
    hwCoeff r (α + r - 1) j = CGP.qBrace r j * CGP.qBrace r (j - α) / CGP.qBrace r 1 ^ 2 := by
  have h1 : α + r - 1 + 1 - (j : ℂ) = -((j : ℂ) - α) + r := by ring
  rw [hwCoeff, h1, CGP.qBrace_add_cast_self _ hr, qBrace_neg_eq, neg_neg]

/-- For `α` not an integer, or an integer multiple of `r`, the coefficients `c_j`, `0 < j < r`,
of `E` for the highest weight `α + r - 1` do not vanish. -/
theorem hwCoeff_typical_ne_zero {α : ℂ} (hα : (∀ a : ℤ, α ≠ a) ∨ ∃ a : ℤ, α = a * r) {j : ℕ}
    (hj : 0 < j) (hjr : j < r) : hwCoeff r (α + r - 1) j ≠ 0 := by
  have hr : r ≠ 0 := by omega
  rw [hwCoeff_typical hr]
  have h1 : CGP.qBrace r 1 ≠ 0 := CGP.QBrace.one_ne_zero (by omega)
  have h2 : CGP.qBrace r (j : ℂ) ≠ 0 := CGP.QBrace.natCast_ne_zero hj hjr
  have h3 : CGP.qBrace r ((j : ℂ) - α) ≠ 0 := by
    rw [Ne, CGP.QBrace.eq_zero_iff hr]
    rintro ⟨b, hb⟩
    rcases hα with hα | ⟨a, ha⟩
    · refine hα ((j : ℤ) - b * r) ?_
      push_cast
      linear_combination -hb
    · have h4 : ((j : ℤ) : ℂ) = (((a + b) * r : ℤ) : ℂ) := by
        push_cast
        linear_combination hb + ha
      have h5 : (j : ℤ) = (a + b) * r := by exact_mod_cast h4
      have h6 : (r : ℤ) ∣ (j : ℤ) := ⟨a + b, by rw [h5]; ring⟩
      have h7 := Int.le_of_dvd (by exact_mod_cast hj) h6
      omega
  exact div_ne_zero (mul_ne_zero h2 h3) (pow_ne_zero 2 h1)

/-- For an integer `a` congruent to `m` modulo `r`, the coefficient `c_m` of `E` for the highest
weight `a + r - 1` vanishes. -/
theorem hwCoeff_typical_eq_zero (hr : r ≠ 0) {a : ℤ} {m : ℕ} (h : (r : ℤ) ∣ a - m) :
    hwCoeff r ((a : ℂ) + r - 1) m = 0 := by
  obtain ⟨b, hb⟩ := h
  have h1 : (m : ℂ) - (a : ℂ) = ((-b : ℤ) : ℂ) * r := by
    have h2 : ((a - m : ℤ) : ℂ) = ((r * b : ℤ) : ℂ) := by rw [hb]
    push_cast at h2 ⊢
    linear_combination -h2
  rw [hwCoeff_typical hr, h1, CGP.qBrace_intCast_mul_cast_self hr, mul_zero, zero_div]

/-- For `0 < j ≤ i < r` the coefficient `c_j` of `E` for the highest weight `i` does not
vanish. -/
theorem hwCoeff_standard_ne_zero {i j : ℕ} (hj : 0 < j) (hji : j ≤ i) (hir : i < r) :
    hwCoeff r i j ≠ 0 := by
  have h1 : CGP.qBrace r 1 ≠ 0 := CGP.QBrace.one_ne_zero (by omega)
  have h2 : CGP.qBrace r (j : ℂ) ≠ 0 := CGP.QBrace.natCast_ne_zero hj (by omega)
  have h3 : CGP.qBrace r ((i : ℂ) + 1 - (j : ℂ)) ≠ 0 := by
    have h4 : (i : ℂ) + 1 - (j : ℂ) = ((i + 1 - j : ℕ) : ℂ) := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [h4]
    exact CGP.QBrace.natCast_ne_zero (by omega) (by omega)
  exact div_ne_zero (mul_ne_zero h2 h3) (pow_ne_zero 2 h1)

/-- The components of `K⁻¹ w` in a highest weight representation:
`(K⁻¹ w)_i = q ^ (-(lam - 2 i)) w_i`. -/
theorem highestWeightRep_Kinv_apply (h : hwCoeff r lam n = 0) (w : Fin n → ℂ) (i : Fin n) :
    (highestWeightRep r n lam h).ρ Kinv w i = CGP.qPow r (-(lam - 2 * (i : ℕ))) * w i := by
  rw [highestWeightRep_Kinv, Matrix.toLin'_apply, hwKinv, Matrix.mulVec_diagonal]

/-- `{x + m r} = (-1) ^ m {x}` for an integer `m` and `r ≥ 1`. -/
theorem qBrace_add_intCast_mul (hr : r ≠ 0) (x : ℂ) (m : ℤ) :
    CGP.qBrace r (x + m * r) = (-1) ^ m * CGP.qBrace r x := by
  have h1 : -(x + (m : ℂ) * r) = -x + ((-m : ℤ) : ℂ) * r := by
    push_cast
    ring
  have h2 : ((-1 : ℂ) ^ m)⁻¹ = (-1) ^ m := by
    rw [← inv_zpow, inv_neg_one]
  unfold CGP.qBrace
  rw [h1, ← CGP.qPow_mul_qPow, ← CGP.qPow_mul_qPow, qPow_intCast_mul_cast_self hr,
    qPow_intCast_mul_cast_self hr, zpow_neg, h2]
  ring

/-- The coefficients of `E` for the highest weight `lam + m r` are `(-1) ^ m` times those for
`lam`. -/
theorem hwCoeff_add_intCast_mul (hr : r ≠ 0) (lam : ℂ) (m : ℤ) (i : ℕ) :
    hwCoeff r (lam + m * r) i = (-1) ^ m * hwCoeff r lam i := by
  have h1 : lam + (m : ℂ) * r + 1 - (i : ℂ) = lam + 1 - i + m * r := by ring
  rw [hwCoeff, hwCoeff, h1, qBrace_add_intCast_mul hr]
  ring

/-- The five generators `E`, `F`, `K`, `K⁻¹`, `H` generate the unrolled quantum group as an
algebra. -/
theorem adjoin_generators_eq_top {k : Type*} [Field k] {q : kˣ} :
    Algebra.adjoin k ({E, F, K, Kinv, H} : Set (UnrolledSl2 k q)) = ⊤ := by
  rw [eq_top_iff]
  rintro a -
  obtain ⟨x, rfl⟩ := mk_surjective a
  induction x using FreeAlgebra.induction with
  | grade0 c =>
    rw [AlgHom.commutes]
    exact Subalgebra.algebraMap_mem _ c
  | grade1 i =>
    apply Algebra.subset_adjoin
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  | mul a b ha hb =>
    rw [map_mul]
    exact Subalgebra.mul_mem _ ha hb
  | add a b ha hb =>
    rw [map_add]
    exact Subalgebra.add_mem _ ha hb

/-- **Tensoring with a one-dimensional module.**  The tensor product of the highest weight
representation of highest weight `lam` with the one-dimensional representation on which `H` acts
by `m r` is the highest weight representation of highest weight `lam + m r`: the map
`v ⊗ w ↦ w_0 v` is a linear equivalence commuting with the action, where the algebra acts on the
tensor product through the coproduct. -/
theorem exists_linearEquiv_tensor_oneDim (hr : r ≠ 0) (h : hwCoeff r lam n = 0) (m : ℤ)
    (h1 : hwCoeff r (m * r) 1 = 0) (h' : hwCoeff r (lam + m * r) n = 0) :
    ∃ e : (Fin n → ℂ) ⊗[ℂ] (Fin 1 → ℂ) ≃ₗ[ℂ] (Fin n → ℂ),
      Hopf.IsRepHom
        (Hopf.tensorRep (highestWeightRep r n lam h).ρ (highestWeightRep r 1 (m * r) h1).ρ)
        (highestWeightRep r n (lam + m * r) h').ρ e.toLinearMap ∧
      ∀ (v : Fin n → ℂ) (w : Fin 1 → ℂ), e (v ⊗ₜ[ℂ] w) = w 0 • v := by
  have he : ∀ (v : Fin n → ℂ) (w : Fin 1 → ℂ),
      ((TensorProduct.congr (LinearEquiv.refl ℂ (Fin n → ℂ))
        (LinearEquiv.funUnique (Fin 1) ℂ ℂ)).trans (TensorProduct.rid ℂ (Fin n → ℂ)))
        (v ⊗ₜ[ℂ] w) = w 0 • v := by
    intro v w
    simp
  have hE1 : ∀ w : Fin 1 → ℂ, (highestWeightRep r 1 (m * r) h1).ρ E w 0 = 0 := by
    intro w
    rw [highestWeightRep_E_apply, dif_neg (by simp)]
  have hF1 : ∀ w : Fin 1 → ℂ, (highestWeightRep r 1 (m * r) h1).ρ F w 0 = 0 := by
    intro w
    rw [highestWeightRep_F_apply, if_neg (by simp)]
  have hH1 : ∀ w : Fin 1 → ℂ, (highestWeightRep r 1 (m * r) h1).ρ H w 0 = (m * r) * w 0 := by
    intro w
    rw [highestWeightRep_H_apply]
    simp
  have hK1 : ∀ w : Fin 1 → ℂ, (highestWeightRep r 1 (m * r) h1).ρ K w 0 = (-1) ^ m * w 0 := by
    intro w
    rw [highestWeightRep_K_apply]
    simp [qPow_intCast_mul_cast_self hr]
  have hKinv1 : ∀ w : Fin 1 → ℂ,
      (highestWeightRep r 1 (m * r) h1).ρ Kinv w 0 = (-1) ^ m * w 0 := by
    intro w
    have h2 : -((m : ℂ) * r - 2 * ((0 : Fin 1) : ℕ)) = ((-m : ℤ) : ℂ) * r := by
      simp
    have h3 : ((-1 : ℂ) ^ m)⁻¹ = (-1) ^ m := by
      rw [← inv_zpow, inv_neg_one]
    rw [highestWeightRep_Kinv_apply, h2, qPow_intCast_mul_cast_self hr, zpow_neg, h3]
  refine ⟨_, Hopf.isRepHom_of_adjoin_eq_top adjoin_generators_eq_top ?_, he⟩
  rintro a (rfl | rfl | rfl | rfl | rfl)
  · apply TensorProduct.ext'
    intro v w
    rw [LinearMap.comp_apply, LinearMap.comp_apply, tensorRep_E, LinearMap.add_apply,
      TensorProduct.map_tmul, TensorProduct.map_tmul, LinearEquiv.coe_coe,
      map_add, he, he, he, map_smul]
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, LinearMap.id_apply]
    rw [hE1, hK1, highestWeightRep_E_apply, highestWeightRep_E_apply]
    split_ifs with hi
    · rw [hwCoeff_add_intCast_mul hr]
      ring
    · ring
  · apply TensorProduct.ext'
    intro v w
    rw [LinearMap.comp_apply, LinearMap.comp_apply, tensorRep_F, LinearMap.add_apply,
      TensorProduct.map_tmul, TensorProduct.map_tmul, LinearEquiv.coe_coe,
      map_add, he, he, he, map_smul]
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, LinearMap.id_apply]
    rw [hF1, highestWeightRep_F_apply, highestWeightRep_F_apply]
    split_ifs with hi
    · ring
    · ring
  · apply TensorProduct.ext'
    intro v w
    rw [LinearMap.comp_apply, LinearMap.comp_apply, tensorRep_K,
      TensorProduct.map_tmul, LinearEquiv.coe_coe, he, he, map_smul]
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hK1, highestWeightRep_K_apply, highestWeightRep_K_apply]
    have h2 : lam + (m : ℂ) * r - 2 * ((i : ℕ) : ℂ) = lam - 2 * ((i : ℕ) : ℂ) + m * r := by ring
    rw [h2, ← CGP.qPow_mul_qPow, qPow_intCast_mul_cast_self hr]
    ring
  · apply TensorProduct.ext'
    intro v w
    rw [LinearMap.comp_apply, LinearMap.comp_apply, tensorRep_Kinv,
      TensorProduct.map_tmul, LinearEquiv.coe_coe, he, he, map_smul]
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hKinv1, highestWeightRep_Kinv_apply, highestWeightRep_Kinv_apply]
    have h2 : -(lam + (m : ℂ) * r - 2 * ((i : ℕ) : ℂ)) =
        -(lam - 2 * ((i : ℕ) : ℂ)) + ((-m : ℤ) : ℂ) * r := by
      push_cast
      ring
    have h3 : ((-1 : ℂ) ^ m)⁻¹ = (-1) ^ m := by
      rw [← inv_zpow, inv_neg_one]
    rw [h2, ← CGP.qPow_mul_qPow, qPow_intCast_mul_cast_self hr, zpow_neg, h3]
    ring
  · apply TensorProduct.ext'
    intro v w
    rw [LinearMap.comp_apply, LinearMap.comp_apply, tensorRep_H, LinearMap.add_apply,
      TensorProduct.map_tmul, TensorProduct.map_tmul, LinearEquiv.coe_coe,
      map_add, he, he, he, map_smul]
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, LinearMap.id_apply]
    rw [hH1, highestWeightRep_H_apply, highestWeightRep_H_apply]
    ring

open CategoryTheory MonoidalCategory

/-- In the monoidal category of finite-dimensional representations, the tensor product of the
highest weight representation of highest weight `lam` with the one-dimensional representation on
which `H` acts by `m r` is isomorphic to the highest weight representation of highest weight
`lam + m r`. -/
theorem nonempty_tensor_oneDim_iso (hr : r ≠ 0) (h : hwCoeff r lam n = 0) (m : ℤ) {mu : ℂ}
    (hmu : mu = m * r) (h1 : hwCoeff r mu 1 = 0) {lam' : ℂ} (hlam : lam' = lam + m * r)
    (h' : hwCoeff r lam' n = 0) :
    Nonempty (highestWeightRep r n lam h ⊗ highestWeightRep r 1 mu h1 ≅
      highestWeightRep r n lam' h') := by
  subst hmu hlam
  obtain ⟨e, he, -⟩ := exists_linearEquiv_tensor_oneDim hr h m h1 h'
  exact ⟨Hopf.FDRep.isoOfLinearEquiv e he⟩

/-- The one-dimensional representation on which `H` acts by zero is isomorphic to the unit
object of the monoidal category of finite-dimensional representations, the trivial
representation. -/
theorem nonempty_oneDim_zero_iso_unit {mu : ℂ} (hmu : mu = 0) (h1 : hwCoeff r mu 1 = 0) :
    Nonempty (highestWeightRep r 1 mu h1 ≅ 𝟙_ (Hopf.FDRep ℂ (UnrolledSl2 ℂ (rootQ r)))) := by
  subst hmu
  refine ⟨Hopf.FDRep.isoOfLinearEquiv (LinearEquiv.funUnique (Fin 1) ℂ ℂ)
    (Hopf.isRepHom_of_adjoin_eq_top adjoin_generators_eq_top ?_)⟩
  rintro a (rfl | rfl | rfl | rfl | rfl)
  · refine LinearMap.ext fun w => ?_
    change (highestWeightRep r 1 0 h1).ρ E w 0 =
      Hopf.trivialRep ℂ (UnrolledSl2 ℂ (rootQ r)) E (w 0)
    rw [trivialRep_E, highestWeightRep_E_apply, dif_neg (by simp)]
    rfl
  · refine LinearMap.ext fun w => ?_
    change (highestWeightRep r 1 0 h1).ρ F w 0 =
      Hopf.trivialRep ℂ (UnrolledSl2 ℂ (rootQ r)) F (w 0)
    rw [trivialRep_F, highestWeightRep_F_apply, if_neg (by simp)]
    rfl
  · refine LinearMap.ext fun w => ?_
    change (highestWeightRep r 1 0 h1).ρ K w 0 =
      Hopf.trivialRep ℂ (UnrolledSl2 ℂ (rootQ r)) K (w 0)
    rw [trivialRep_K, highestWeightRep_K_apply]
    simp [CGP.qPow_zero_eq_one]
  · refine LinearMap.ext fun w => ?_
    change (highestWeightRep r 1 0 h1).ρ Kinv w 0 =
      Hopf.trivialRep ℂ (UnrolledSl2 ℂ (rootQ r)) Kinv (w 0)
    rw [trivialRep_Kinv, highestWeightRep_Kinv_apply]
    simp [CGP.qPow_zero_eq_one]
  · refine LinearMap.ext fun w => ?_
    change (highestWeightRep r 1 0 h1).ρ H w 0 =
      Hopf.trivialRep ℂ (UnrolledSl2 ℂ (rootQ r)) H (w 0)
    rw [trivialRep_H, highestWeightRep_H_apply]
    simp

/-- The trace of `H` on a highest weight representation of dimension `n` and highest weight
`lam` is `n lam - n (n - 1)`. -/
theorem trace_highestWeightRep_H (h : hwCoeff r lam n = 0) :
    LinearMap.trace ℂ (Fin n → ℂ) ((highestWeightRep r n lam h).ρ H) =
      n * lam - n * (n - 1) := by
  have h1 : ∀ m : ℕ, ∑ j ∈ Finset.range m, (j : ℂ) = m * (m - 1) / 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  rw [highestWeightRep_H, Matrix.trace_toLin'_eq, hwH, Matrix.trace_diagonal,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum,
    Fin.sum_univ_eq_sum_range (fun j => (j : ℂ)) n, h1, nsmul_eq_mul]
  ring

/-- Isomorphic highest weight representations of the same nonzero dimension have the same
highest weight. -/
theorem eq_of_highestWeightRep_iso {lam' : ℂ} (hn : n ≠ 0) (h : hwCoeff r lam n = 0)
    (h' : hwCoeff r lam' n = 0) (e : highestWeightRep r n lam h ≅ highestWeightRep r n lam' h') :
    lam = lam' := by
  have h1 : e.inv.1 ∘ₗ e.hom.1 = LinearMap.id := congrArg Subtype.val e.hom_inv_id
  have h2 : e.hom.1 ∘ₗ (highestWeightRep r n lam h).ρ H =
      (highestWeightRep r n lam' h').ρ H ∘ₗ e.hom.1 := e.hom.2 H
  have h4 : e.hom.1 ∘ₗ e.inv.1 = LinearMap.id := congrArg Subtype.val e.inv_hom_id
  have h3 : LinearMap.trace ℂ (Fin n → ℂ) ((highestWeightRep r n lam' h').ρ H) =
      LinearMap.trace ℂ (Fin n → ℂ) ((highestWeightRep r n lam h).ρ H) := by
    calc LinearMap.trace ℂ (Fin n → ℂ) ((highestWeightRep r n lam' h').ρ H)
        = LinearMap.trace ℂ (Fin n → ℂ)
            ((highestWeightRep r n lam' h').ρ H ∘ₗ (e.hom.1 ∘ₗ e.inv.1)) := by
          rw [h4, LinearMap.comp_id]
      _ = LinearMap.trace ℂ (Fin n → ℂ)
            (e.hom.1 ∘ₗ ((highestWeightRep r n lam h).ρ H ∘ₗ e.inv.1)) := by
          rw [← LinearMap.comp_assoc, ← h2, LinearMap.comp_assoc]
      _ = LinearMap.trace ℂ (Fin n → ℂ)
            (((highestWeightRep r n lam h).ρ H ∘ₗ e.inv.1) ∘ₗ e.hom.1) :=
          LinearMap.trace_comp_comm' _ _
      _ = LinearMap.trace ℂ (Fin n → ℂ) ((highestWeightRep r n lam h).ρ H) := by
          rw [LinearMap.comp_assoc, h1, LinearMap.comp_id]
  rw [trace_highestWeightRep_H, trace_highestWeightRep_H] at h3
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have h5 : (n : ℂ) * lam = n * lam' := by linear_combination -h3
  exact mul_left_cancel₀ hn' h5

/-- Isomorphic finite-dimensional representations have the same dimension. -/
theorem finrank_eq_of_fdRep_iso {M N : Hopf.FDRep ℂ (UnrolledSl2 ℂ (rootQ r))} (e : M ≅ N) :
    Module.finrank ℂ M.V = Module.finrank ℂ N.V :=
  (LinearEquiv.ofLinearMap e.hom.1 e.inv.1 (congrArg Subtype.val e.inv_hom_id)
    (congrArg Subtype.val e.hom_inv_id)).finrank_eq

end UnrolledSl2

end QuantumGroup
