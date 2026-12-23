import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.OrderAtZero
import Canon.Other.Proofs.Lemmas.QuantumGroup.StringDecomposition
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# The tensor rule in rank one

A string of length `a + 1` tensored with a string of a boson is spanned by vectors `A s l`, the
pure tensors `F^(s) u ⊗ θ^(l) w`, on which the two operators act by explicit formulas. Modulo `q`
the strings of the tensor product follow the tensor rule of crystal bases.

## Main statements

* `Canon.CrystalLattice.IsBosonString.dividedPow_topVector_sub_mem`: the strings modulo `q`.
* `Canon.CrystalLattice.IsBosonString.raise_sub_mem`,
  `Canon.CrystalLattice.IsBosonString.lower_sub_mem`: the tensor rule.
-/

noncomputable section

open Canon.StringDecomposition Finset

namespace Canon.CrystalLattice

variable {M : Type*} [AddCommGroup M] [Module (RatFunc ℚ) M]

/-- The coefficient of `A s l` in the image of `A (s + 1) l` under the lowering of the first
factor. -/
def stringCoeff (d a s : ℕ) : RatFunc ℚ :=
  RatFunc.X ^ (-((d : ℤ) * s)) * (1 - RatFunc.X ^ (2 * (d : ℤ) * ((a : ℤ) - s)))

/-- The vectors `A s l` transform under `Θ` and `e` as the pure tensors `F^(s) u ⊗ θ^(l) w` of a
highest vector `u` of weight `a` and a vector `w` killed by the skew derivation. -/
structure IsBosonString (d a : ℕ) (A : ℕ → ℕ → M) (Θ e : Module.End (RatFunc ℚ) M) : Prop where
  vanish : ∀ s l, a < s → A s l = 0
  theta_eq : ∀ s l, Θ (A s l) = (qNat (qVar ^ d) (s + 1) : RatFunc ℚ) • A (s + 1) l +
    (RatFunc.X ^ ((d : ℤ) * ((a : ℤ) - 2 * s)) * qNat (qVar ^ d) (l + 1) : RatFunc ℚ) • A s (l + 1)
  e_eq : ∀ s l, e (A s l) = (if s = 0 then 0 else stringCoeff d a (s - 1) • A (s - 1) l) +
    if l = 0 then 0 else
      (RatFunc.X : RatFunc ℚ) ^ ((d : ℤ) * ((a : ℤ) - 2 * s - ((l - 1 : ℕ) : ℤ))) • A s (l - 1)
  rel : ∀ x, e (Θ x) = x + ((RatFunc.X : RatFunc ℚ) ^ (-(2 * (d : ℤ)))) • Θ (e x)
  indep : LinearIndependent (RatFunc ℚ) fun p : Fin (a + 1) × ℕ => A p.1 p.2

/-- The coefficients of the vector of bottom degree of the `t`-th string. -/
def topCoeff (d a t k : ℕ) : RatFunc ℚ :=
  ∏ j ∈ range k,
    -(RatFunc.X ^ ((d : ℤ) * ((a : ℤ) - t + 1))) / (1 - RatFunc.X ^ (2 * (d : ℤ) * ((a : ℤ) - j)))

/-- The coefficients of the `r`-th divided power applied to the bottom of the `t`-th string. -/
def rankOneCoeff (d a t : ℕ) : ℕ → ℕ → (RatFunc ℚ)
  | 0, s => topCoeff d a t s
  | r + 1, s => (qNat (qVar ^ d) s * rankOneCoeff d a t r (s - 1) +
      RatFunc.X ^ ((d : ℤ) * ((a : ℤ) - 2 * s)) * qNat (qVar ^ d) (t + r + 1 - s) *
        rankOneCoeff d a t r s) / qNat (qVar ^ d) (r + 1)

/-- The bounds on the coefficients of the `r`-th vector of the `t`-th string: modulo `q` only the
coefficient at `s = min r (a - t)` survives, and beyond it the order grows linearly. -/
structure CoeffBound (d a t r : ℕ) : Prop where
  main : HasOrderGE 1 (rankOneCoeff d a t r (min r (a - t)) - 1)
  below : ∀ s < min r (a - t), HasOrderGE 1 (rankOneCoeff d a t r s)
  above : ∀ s, min r (a - t) < s → s ≤ a →
    HasOrderGE ((d : ℤ) * (((s : ℤ) - (min r (a - t) : ℕ)) *
      ((a : ℤ) - t - (min r (a - t) : ℕ) + 1))) (rankOneCoeff d a t r s)

/-- The combination of the vectors `A s l` with `s + l = N`. -/
def comb (A : ℕ → ℕ → M) (N : ℕ) (c : ℕ → (RatFunc ℚ)) : M :=
  ∑ p ∈ antidiagonal N, c p.1 • A p.1 p.2

/-- The span over `A_0` of the vectors `A s l` with `s + l = N`. -/
def levelSpan (A : ℕ → ℕ → M) (N : ℕ) : Submodule regularAtZero M :=
  Submodule.span regularAtZero ((fun p : ℕ × ℕ => A p.1 p.2) '' ↑(antidiagonal N))

lemma mem_levelSpan (A : ℕ → ℕ → M) {s l N : ℕ} (h : s + l = N) : A s l ∈ levelSpan A N :=
  Submodule.subset_span ⟨(s, l), by simpa using h, rfl⟩

variable {d a : ℕ}

lemma qNat_qVar_pow_succ_ne_zero (hd : 0 < d) (n : ℕ) :
    (qNat (qVar ^ d) (n + 1) : RatFunc ℚ) ≠ 0 :=
  right_ne_zero_of_mul (ne_zero_of_hasOrderGE_sub_one (hasOrderGE_qNat_succ_sub_one hd n))

lemma sum_X_zpow_eq (r : ℕ) :
    ∑ s ∈ range (r + 1), ((RatFunc.X : RatFunc ℚ) ^ (-(2 * (d : ℤ)))) ^ s =
      RatFunc.X ^ (-((d : ℤ) * r)) * qNat (qVar ^ d) (r + 1) := by
  rw [qNat_qVar_pow, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ RatFunc.X_ne_zero]
  congr 1
  push_cast
  ring

lemma dividedPow_succ_apply (Θ : Module.End (RatFunc ℚ) M) (r : ℕ) (x : M) :
    dividedPow Θ (qFactorial (qVar ^ d)) (r + 1) x =
      (qNat (qVar ^ d) (r + 1) : RatFunc ℚ)⁻¹ • Θ (dividedPow Θ (qFactorial (qVar ^ d)) r x) := by
  simp only [dividedPow, LinearMap.smul_apply, map_smul, smul_smul, pow_succ_apply,
    qFactorial_succ, mul_inv_rev]

lemma coeffBound_zero (hd : 0 < d) {t : ℕ} : CoeffBound d a t 0 := by
  have key : ∀ s ≤ a, HasOrderGE ((d : ℤ) * ((s : ℤ) * ((a : ℤ) - t + 1))) (topCoeff d a t s) := by
    intro s
    induction s with
    | zero => intro _; simpa [topCoeff] using hasOrderGE_one
    | succ s ih =>
      intro hs
      rw [topCoeff, prod_range_succ]
      have h1 := (hasOrderGE_X_zpow ((d : ℤ) * ((a : ℤ) - t + 1))).neg.mul
        (hasOrderGE_zero_iff.2 (inv_mem_of_sub_one
          (hasOrderGE_one_sub_X_zpow hd (j := (a : ℤ) - s) (by omega))))
      rw [← div_eq_mul_inv] at h1
      exact ((ih (by omega)).mul h1).mono (le_of_eq (by push_cast; ring))
  refine ⟨by simpa [rankOneCoeff, topCoeff] using hasOrderGE_zero 1, by simp, fun s _ hs => ?_⟩
  simpa [rankOneCoeff] using key s hs

lemma CoeffBound.order {t r : ℕ} (hb : CoeffBound d a t r) (ht : t ≤ a) {s : ℕ} (hs : s ≤ a) :
    HasOrderGE 0 (rankOneCoeff d a t r s) := by
  rcases lt_trichotomy s (min r (a - t)) with h | h | h
  · exact (hb.below s h).mono zero_le_one
  · subst h
    simpa using (hb.main.mono zero_le_one).add hasOrderGE_one
  · refine (hb.above s h hs).mono ?_
    have h1 : ((min r (a - t) : ℕ) : ℤ) ≤ (a : ℤ) - t := by omega
    exact mul_nonneg (by positivity) (mul_nonneg (by omega) (by omega))

/-- The recursion of the coefficients bounds the two contributions to the next coefficient. -/
lemma hasOrderGE_rankOneCoeff_succ (hd : 0 < d) {t r s : ℕ} {m m₁ m₂ : ℤ}
    (h1 : 1 ≤ s → HasOrderGE m₁ (rankOneCoeff d a t r (s - 1)))
    (h2 : s ≤ t + r → HasOrderGE m₂ (rankOneCoeff d a t r s))
    (e1 : 1 ≤ s → m ≤ (d : ℤ) * ((r : ℤ) + 1 - s) + m₁)
    (e2 : s ≤ t + r → m ≤ (d : ℤ) * ((a : ℤ) - t - s) + m₂) :
    HasOrderGE m (rankOneCoeff d a t (r + 1) s) := by
  rw [rankOneCoeff, add_div, mul_div_right_comm, mul_assoc,
    mul_div_assoc (RatFunc.X ^ _ : RatFunc ℚ), mul_div_right_comm (qNat _ _ : RatFunc ℚ)]
  refine HasOrderGE.add ?_ ?_
  · rcases Nat.eq_zero_or_pos s with rfl | hs
    · simpa [qNat_zero] using hasOrderGE_zero m
    · exact ((hasOrderGE_qNat_div hd s r).mul (h1 hs)).mono (e1 hs)
  · rcases le_or_gt s (t + r) with hs | hs
    · refine ((hasOrderGE_qNat_div hd (t + r + 1 - s) r).mul (h2 hs)).X_zpow_mul ?_
      refine (e2 hs).trans_eq ?_
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    · simpa [show t + r + 1 - s = 0 by omega, qNat_zero] using hasOrderGE_zero m

lemma CoeffBound.succ_of_lt (hd : 0 < d) {t r : ℕ} (hb : CoeffBound d a t r) (ht : t ≤ a)
    (hr : r < a - t) : CoeffBound d a t (r + 1) := by
  have hmin : min r (a - t) = r := by omega
  have hmin' : min (r + 1) (a - t) = r + 1 := by omega
  have hd' : (1 : ℤ) ≤ d := by exact_mod_cast hd
  have ha := hb.above
  rw [hmin] at ha
  refine ⟨?_, fun s hs => ?_, fun s hs hsa => ?_⟩
  · rw [hmin', rankOneCoeff, add_tsub_cancel_right, add_div,
      mul_div_cancel_left₀ _ (qNat_qVar_pow_succ_ne_zero hd r), add_sub_right_comm]
    refine HasOrderGE.add (by simpa [hmin] using hb.main) ?_
    rw [mul_assoc, mul_div_assoc, mul_div_right_comm]
    refine ((hasOrderGE_qNat_div hd (t + r + 1 - (r + 1)) r).mul
      (ha (r + 1) (by omega) (by omega))).X_zpow_mul ?_
    rw [show t + r + 1 - (r + 1) = t by omega]
    have h2 : (1 : ℤ) ≤ (a : ℤ) - t - r := by omega
    push_cast
    nlinarith
  · rw [hmin'] at hs
    refine hasOrderGE_rankOneCoeff_succ hd (m₁ := 0) (m₂ := 0)
      (fun _ => hb.order ht (by omega)) (fun _ => hb.order ht (by omega))
      (fun _ => ?_) (fun _ => ?_)
    · have : (1 : ℤ) ≤ (r : ℤ) + 1 - s := by omega
      nlinarith
    · have : (1 : ℤ) ≤ (a : ℤ) - t - s := by omega
      nlinarith
  · rw [hmin'] at hs ⊢
    refine hasOrderGE_rankOneCoeff_succ hd
      (fun _ => ha (s - 1) (by omega) (by omega)) (fun _ => ha s (by omega) hsa)
      (fun _ => le_of_eq ?_) (fun _ => ?_)
    · rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    · have h1 : (0 : ℤ) ≤ (a : ℤ) - t - r := by omega
      have h2 : (0 : ℤ) ≤ (d : ℤ) := by positivity
      push_cast
      nlinarith [mul_nonneg h2 h1]

namespace IsBosonString

variable {A : ℕ → ℕ → M} {Θ e : Module.End (RatFunc ℚ) M} (h : IsBosonString d a A Θ e)

include h

lemma theta_comb (N : ℕ) (c : ℕ → (RatFunc ℚ)) : Θ (comb A N c) = comb A (N + 1) fun s =>
    qNat (qVar ^ d) s * c (s - 1) +
      RatFunc.X ^ ((d : ℤ) * ((a : ℤ) - 2 * s)) * qNat (qVar ^ d) (N + 1 - s) * c s := by
  simp only [comb, map_sum, map_smul, h.theta_eq, smul_add, sum_add_distrib, add_smul, smul_smul]
  congr 1
  · rw [Finset.Nat.sum_antidiagonal_succ]
    simp [qNat_zero, mul_comm]
  · rw [Finset.Nat.sum_antidiagonal_succ']
    simp only [Nat.sub_self, qNat_zero, mul_zero, zero_mul, zero_smul, zero_add]
    refine sum_congr rfl fun p hp => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    rw [show N + 1 - p.1 = p.2 + 1 by omega, mul_comm]

lemma e_comb (N : ℕ) (c : ℕ → (RatFunc ℚ)) : e (comb A (N + 1) c) = comb A N fun s =>
    stringCoeff d a s * c (s + 1) +
      RatFunc.X ^ ((d : ℤ) * ((a : ℤ) - 2 * s - ((N - s : ℕ) : ℤ))) * c s := by
  simp only [comb, map_sum, map_smul, h.e_eq, smul_add, sum_add_distrib, add_smul]
  congr 1
  · rw [Finset.Nat.sum_antidiagonal_succ]
    simp [smul_smul, mul_comm]
  · rw [Finset.Nat.sum_antidiagonal_succ']
    simp only [if_true, smul_zero, zero_add, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false,
      Nat.add_sub_cancel, smul_smul]
    refine sum_congr rfl fun p hp => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    rw [show N - p.1 = p.2 by omega, mul_comm]

lemma coeff_eq_of_comb_eq {N : ℕ} {c c' : ℕ → (RatFunc ℚ)} (heq : comb A N c = comb A N c') {s : ℕ}
    (hsN : s ≤ N) (hsa : s ≤ a) : c s = c' s := by
  have hinj : Function.Injective fun i : Fin (min N a + 1) =>
      ((⟨i, by have := i.2; omega⟩ : Fin (a + 1)), N - i) := fun i j hij => by
    simpa [Fin.ext_iff] using congrArg Prod.fst hij
  have li := Fintype.linearIndependent_iff.1 (h.indep.comp _ hinj) fun i => c i - c' i
  refine sub_eq_zero.1 (li ?_ ⟨s, by omega⟩)
  simp only [Function.comp_def, sub_smul, sum_sub_distrib, sub_eq_zero]
  have key : ∀ g : ℕ → (RatFunc ℚ),
      ∑ i : Fin (min N a + 1), g i • A i (N - i) = comb A N g := fun g => by
    rw [comb, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Fin.sum_univ_eq_sum_range (fun i => g i • A i (N - i))]
    refine sum_subset (range_subset_range.2 (by omega)) fun i hi hi' => ?_
    simp only [mem_range] at hi hi'
    rw [h.vanish i _ (by omega), smul_zero]
  rw [key, key, heq]

lemma e_dividedPow (hd : 0 < d) {z : M} (hz : e z = 0) (r : ℕ) :
    e (dividedPow Θ (qFactorial (qVar ^ d)) (r + 1) z) =
      (RatFunc.X : RatFunc ℚ) ^ (-((d : ℤ) * r)) • dividedPow Θ (qFactorial (qVar ^ d)) r z := by
  simp only [dividedPow, LinearMap.smul_apply, map_smul, boson_e_pow_succ h.rel hz,
    sum_X_zpow_eq, smul_smul, qFactorial_succ, mul_inv_rev]
  congr 1
  field_simp [qNat_qVar_pow_succ_ne_zero hd r]

/-- The bottom vector of the `t`-th string. -/
lemma e_topVector (hd : 0 < d) {t : ℕ} (ht : t ≤ a) : e (comb A t (topCoeff d a t)) = 0 := by
  rcases t with _ | t
  · simp [comb, h.e_eq]
  rw [h.e_comb t]
  refine sum_eq_zero fun p hp => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hp
  have hpt : (p.1 : ℤ) ≤ t := by omega
  have hne : (1 : RatFunc ℚ) - RatFunc.X ^ (2 * (d : ℤ) * ((a : ℤ) - p.1)) ≠ 0 :=
    ne_zero_of_hasOrderGE_sub_one (hasOrderGE_one_sub_X_zpow hd (by omega))
  dsimp only
  rw [topCoeff, prod_range_succ, stringCoeff, show t - p.1 = p.2 by omega]
  refine smul_eq_zero_of_left ?_ _
  rw [topCoeff, mul_comm (∏ _ ∈ _, _), mul_assoc, ← mul_assoc (1 - _), neg_div, mul_neg,
    mul_div_cancel₀ _ hne, neg_mul, mul_neg, ← mul_assoc, ← zpow_add₀ RatFunc.X_ne_zero,
    show -((d : ℤ) * p.1) + (d : ℤ) * ((a : ℤ) - ((t + 1 : ℕ) : ℤ) + 1) =
      (d : ℤ) * ((a : ℤ) - 2 * p.1 - p.2) by
        have : (p.1 : ℤ) + p.2 = t := by exact_mod_cast hp
        push_cast
        rw [← this]
        ring, neg_add_cancel]

lemma dividedPow_topVector (t : ℕ) : ∀ r,
    dividedPow Θ (qFactorial (qVar ^ d)) r (comb A t (topCoeff d a t)) =
      comb A (t + r) (rankOneCoeff d a t r)
  | 0 => by
    simp only [dividedPow, pow_zero, qFactorial_zero, inv_one, one_smul, Module.End.one_apply]
    rfl
  | r + 1 => by
    rw [dividedPow_succ_apply (d := d) Θ, dividedPow_topVector t r, h.theta_comb, comb, smul_sum,
      ← add_assoc, comb]
    refine sum_congr rfl fun p _ => ?_
    rw [smul_smul, rankOneCoeff, div_eq_inv_mul]

lemma coeff_back (hd : 0 < d) {t r s : ℕ} (ht : t ≤ a) (hs : s ≤ t + r) (hsa : s ≤ a) :
    rankOneCoeff d a t r s =
      RatFunc.X ^ ((d : ℤ) * r) * stringCoeff d a s * rankOneCoeff d a t (r + 1) (s + 1) +
        RatFunc.X ^ ((d : ℤ) * ((a : ℤ) - s - t)) * rankOneCoeff d a t (r + 1) s := by
  have e1 := h.e_dividedPow hd (h.e_topVector hd ht) r
  rw [h.dividedPow_topVector t (r + 1), h.dividedPow_topVector t r, ← add_assoc,
    h.e_comb] at e1
  simp only [comb, smul_sum, smul_smul] at e1
  have e2 := h.coeff_eq_of_comb_eq
    (N := t + r) (c := fun s => stringCoeff d a s * rankOneCoeff d a t (r + 1) (s + 1) +
      RatFunc.X ^ ((d : ℤ) * ((a : ℤ) - 2 * s - ((t + r - s : ℕ) : ℤ))) *
        rankOneCoeff d a t (r + 1) s)
    (c' := fun s => RatFunc.X ^ (-((d : ℤ) * r)) * rankOneCoeff d a t r s) e1 hs hsa
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have e3 := congrArg ((RatFunc.X : RatFunc ℚ) ^ ((d : ℤ) * r) * ·) e2
  simp only [mul_add, ← mul_assoc, ← zpow_add₀ hX] at e3
  rw [add_neg_cancel, zpow_zero, one_mul] at e3
  rw [← e3, Nat.cast_sub hs]
  push_cast
  ring_nf

lemma coeffBound_succ_of_le (hd : 0 < d) {t r : ℕ} (hb : CoeffBound d a t r) (ht : t ≤ a)
    (hr : a - t ≤ r) : CoeffBound d a t (r + 1) := by
  have hmin : min r (a - t) = a - t := by omega
  have hmin' : min (r + 1) (a - t) = a - t := by omega
  have hd' : (1 : ℤ) ≤ d := by exact_mod_cast hd
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hc : ((a - t : ℕ) : ℤ) = (a : ℤ) - t := by omega
  have ha : ∀ s, a - t < s → s ≤ a →
      HasOrderGE ((d : ℤ) * ((s : ℤ) - ((a : ℤ) - t))) (rankOneCoeff d a t r s) := fun s h1 h2 => by
    simpa [hmin, hc] using hb.above s (by omega) h2
  have back : ∀ s, a - t ≤ s → s ≤ a → rankOneCoeff d a t (r + 1) s =
      (RatFunc.X : RatFunc ℚ) ^ ((d : ℤ) * ((s : ℤ) - ((a : ℤ) - t))) * (rankOneCoeff d a t r s -
        RatFunc.X ^ ((d : ℤ) * ((r : ℤ) - s)) *
          ((1 - RatFunc.X ^ (2 * (d : ℤ) * ((a : ℤ) - s))) *
            rankOneCoeff d a t (r + 1) (s + 1))) := fun s h1 h2 => by
    rw [h.coeff_back hd ht (show s ≤ t + r by omega) h2, stringCoeff,
      ← mul_assoc (_ ^ _ : RatFunc ℚ),
      ← zpow_add₀ hX, show (d : ℤ) * r + -((d : ℤ) * s) = (d : ℤ) * ((r : ℤ) - s) by ring,
      mul_assoc (_ ^ _ : RatFunc ℚ), add_sub_cancel_left, ← mul_assoc, ← zpow_add₀ hX,
      show (d : ℤ) * ((s : ℤ) - ((a : ℤ) - t)) + (d : ℤ) * ((a : ℤ) - s - t) = 0 by ring, zpow_zero,
      one_mul]
  have hone : ∀ j : ℤ, 0 ≤ j → HasOrderGE 0 (1 - (RatFunc.X : RatFunc ℚ) ^ (2 * (d : ℤ) * j)) :=
    fun j hj => hasOrderGE_one.sub ((hasOrderGE_X_zpow _).mono (by positivity))
  have above : ∀ n s, s = a - n → a - t < s → s ≤ a →
      HasOrderGE ((d : ℤ) * ((s : ℤ) - ((a : ℤ) - t))) (rankOneCoeff d a t (r + 1) s) := by
    intro n
    induction n with
    | zero =>
      intro s e1 h1 h2
      rw [back s (by omega) h2, show ((a : ℤ) - s) = 0 by omega, mul_zero, zpow_zero, sub_self,
        zero_mul, mul_zero, sub_zero]
      exact (hb.order ht h2).X_zpow_mul (by simp)
    | succ n ih =>
      intro s e1 h1 h2
      rcases h2.eq_or_lt with h3 | h3
      · rw [back s (by omega) h2, show ((a : ℤ) - s) = 0 by omega, mul_zero, zpow_zero, sub_self,
          zero_mul, mul_zero, sub_zero]
        exact (hb.order ht h2).X_zpow_mul (by simp)
      rw [back s (by omega) h2]
      refine HasOrderGE.X_zpow_mul (n := 0) (((ha s h1 h2).mono ?_).sub ?_) (by simp)
      · exact mul_nonneg (by positivity) (by omega)
      · refine ((hone _ (by omega)).mul
          (ih (s + 1) (by omega) (by omega) (by omega))).X_zpow_mul ?_
        rw [zero_add, ← mul_add]
        exact mul_nonneg (by positivity) (by push_cast; omega)
  refine ⟨?_, fun s hs => ?_, fun s hs hsa => ?_⟩
  · rw [hmin', back (a - t) le_rfl (by omega), hc, sub_self, mul_zero, zpow_zero, one_mul,
      sub_right_comm]
    refine HasOrderGE.sub (by simpa [hmin] using hb.main) ?_
    rcases Nat.eq_zero_or_pos t with rfl | ht0
    · simpa [hc] using hasOrderGE_zero 1
    · refine ((hone _ (by omega)).mul
        (above (a - (a - t + 1)) (a - t + 1) (by omega) (by omega) (by omega))).X_zpow_mul ?_
      push_cast [hc]
      nlinarith
  · rw [hmin'] at hs
    refine hasOrderGE_rankOneCoeff_succ hd (m₁ := 0) (m₂ := 0)
      (fun _ => hb.order ht (by omega)) (fun _ => hb.order ht (by omega))
      (fun _ => ?_) (fun _ => ?_)
    · have : (1 : ℤ) ≤ (r : ℤ) + 1 - s := by omega
      nlinarith
    · have : (1 : ℤ) ≤ (a : ℤ) - t - s := by omega
      nlinarith
  · rw [hmin'] at hs ⊢
    simpa [hc] using above (a - s) s (by omega) hs hsa

lemma coeffBound (hd : 0 < d) {t : ℕ} (ht : t ≤ a) : ∀ r, CoeffBound d a t r
  | 0 => coeffBound_zero hd
  | r + 1 => by
    rcases lt_or_ge r (a - t) with hr | hr
    · exact (coeffBound hd ht r).succ_of_lt hd ht hr
    · exact h.coeffBound_succ_of_le hd (coeffBound hd ht r) ht hr

/-- Modulo `q` the vectors of the strings are the vectors `A s l`. -/
theorem dividedPow_topVector_sub_mem (hd : 0 < d) {t : ℕ} (ht : t ≤ a) (r : ℕ) :
    dividedPow Θ (qFactorial (qVar ^ d)) r (comb A t (topCoeff d a t)) -
      A (min r (a - t)) (t + r - min r (a - t)) ∈ qMul (levelSpan A (t + r)) := by
  have hb := h.coeffBound hd ht r
  rw [h.dividedPow_topVector, comb, ← Finset.add_sum_erase _ _
    (show (min r (a - t), t + r - min r (a - t)) ∈ antidiagonal (t + r) by
      rw [HasAntidiagonal.mem_antidiagonal]; omega)]
  rw [add_sub_right_comm]
  refine add_mem ?_ (sum_mem fun p hp => ?_)
  · rw [show ∀ (c : RatFunc ℚ) (x : M), c • x - x = (c - 1) • x from fun c x => by
      rw [sub_smul, one_smul]]
    exact smul_mem_qMul_of_isSmall (isSmall_iff_hasOrderGE.2 hb.main) (mem_levelSpan A (by omega))
  · rw [mem_erase, HasAntidiagonal.mem_antidiagonal] at hp
    have hne : p.1 ≠ min r (a - t) := fun e => hp.1 (Prod.ext e (by omega))
    rcases le_or_gt p.1 a with hpa | hpa
    · refine smul_mem_qMul_of_isSmall (isSmall_iff_hasOrderGE.2 ?_) (mem_levelSpan A hp.2)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hb.below _ hlt
      · refine (hb.above _ hgt hpa).mono ?_
        have h1 : (1 : ℤ) ≤ (p.1 : ℤ) - (min r (a - t) : ℕ) := by omega
        have h2 : ((min r (a - t) : ℕ) : ℤ) ≤ (a : ℤ) - t := by omega
        have h3 : (1 : ℤ) ≤ d := by exact_mod_cast hd
        nlinarith [mul_le_mul h1 (show (1 : ℤ) ≤ (a : ℤ) - t - (min r (a - t) : ℕ) + 1 by omega)
          zero_le_one (by omega)]
    · rw [h.vanish _ _ hpa, smul_zero]
      exact zero_mem _

end IsBosonString

/-- The `r`-th vector of the `t`-th string of the tensor product. -/
def stringVector (d a : ℕ) (A : ℕ → ℕ → M) (Θ : Module.End (RatFunc ℚ) M) (t r : ℕ) : M :=
  dividedPow Θ (qFactorial (qVar ^ d)) r (comb A t (topCoeff d a t))

namespace IsBosonString

variable {A : ℕ → ℕ → M} {Θ e : Module.End (RatFunc ℚ) M} (h : IsBosonString d a A Θ e) (hd : 0 < d)

include h hd

lemma stringVector_mem {t : ℕ} (ht : t ≤ a) (r : ℕ) :
    stringVector d a A Θ t r ∈ levelSpan A (t + r) := by
  rw [← sub_add_cancel (stringVector d a A Θ t r) (A (min r (a - t)) (t + r - min r (a - t)))]
  exact add_mem (qMul_le _ (h.dividedPow_topVector_sub_mem hd ht r))
    (mem_levelSpan A (by omega))

/-- The string vectors of one degree span the span of the vectors `A s l` of that degree. -/
lemma levelSpan_le (N : ℕ) : levelSpan A N ≤ Submodule.span regularAtZero
    {x | ∃ t r, t ≤ a ∧ t + r = N ∧ stringVector d a A Θ t r = x} := by
  refine le_of_le_sup_qMul (Submodule.fg_span ((antidiagonal N).finite_toSet.image _))
    (Submodule.span_le.2 ?_)
  rintro _ ⟨⟨s, l⟩, hp, rfl⟩
  rw [SetLike.mem_coe, HasAntidiagonal.mem_antidiagonal] at hp
  simp only [SetLike.mem_coe] at hp ⊢
  rcases le_or_gt s a with hsa | hsa
  · have := h.dividedPow_topVector_sub_mem hd (t := min l (a - s)) (by omega) (N - min l (a - s))
    rw [show min l (a - s) + (N - min l (a - s)) = N by omega,
      show min (N - min l (a - s)) (a - min l (a - s)) = s by omega,
      show N - s = l by omega] at this
    rw [show A s l = stringVector d a A Θ (min l (a - s)) (N - min l (a - s)) +
      -(stringVector d a A Θ (min l (a - s)) (N - min l (a - s)) - A s l) by abel]
    exact add_mem (Submodule.mem_sup_left (Submodule.subset_span
      ⟨_, _, by omega, by omega, rfl⟩)) (Submodule.mem_sup_right (neg_mem this))
  · simp only [h.vanish _ _ hsa]
    exact zero_mem _

/-- A map that shifts the strings up obeys the tensor rule modulo `q`: it moves the first factor
when `s + l < a` and the second otherwise. -/
theorem raise_sub_mem (G : Module.End (RatFunc ℚ) M)
    (hG : ∀ u, e u = 0 → ∀ r, G (dividedPow Θ (qFactorial (qVar ^ d)) r u) =
      dividedPow Θ (qFactorial (qVar ^ d)) (r + 1) u) {s l : ℕ} (hs : s ≤ a) :
    G (A s l) - (if s + l < a then A (s + 1) l else A s (l + 1)) ∈
      qMul (levelSpan A (s + l + 1)) := by
  set t := min l (a - s) with ht
  set r := s + l - t with hr
  have hS : ∀ x ∈ levelSpan A (s + l), G x ∈ levelSpan A (s + l + 1) := fun x hx => by
    refine (Submodule.span_le (p := (levelSpan A (s + l + 1)).comap
      (G.restrictScalars regularAtZero))).2 ?_ (h.levelSpan_le hd (s + l) hx)
    rintro _ ⟨t', r', ht', e', rfl⟩
    change G (stringVector d a A Θ t' r') ∈ levelSpan A (s + l + 1)
    rw [stringVector, hG _ (h.e_topVector hd ht') r', ← e', add_assoc]
    exact h.stringVector_mem hd ht' (r' + 1)
  have h1 := h.dividedPow_topVector_sub_mem hd (t := t) (by omega) r
  rw [show t + r = s + l by omega, show min r (a - t) = s by omega, Nat.add_sub_cancel_left] at h1
  have h2 := map_mem_qMul G hS h1
  rw [map_sub, hG _ (h.e_topVector hd (by omega)) r] at h2
  have h3 := h.dividedPow_topVector_sub_mem hd (t := t) (by omega) (r + 1)
  rw [show t + (r + 1) = s + l + 1 by omega] at h3
  have e4 : A (min (r + 1) (a - t)) (s + l + 1 - min (r + 1) (a - t)) =
      if s + l < a then A (s + 1) l else A s (l + 1) := by
    split_ifs with hlt
    · congr <;> omega
    · congr <;> omega
  rw [e4] at h3
  have h4 := sub_mem h3 h2
  rwa [sub_sub_sub_cancel_left] at h4

/-- A map that shifts the strings down obeys the tensor rule modulo `q`. -/
theorem lower_sub_mem (G : Module.End (RatFunc ℚ) M) (h0 : ∀ u, e u = 0 → G u = 0)
    (hG : ∀ u, e u = 0 → ∀ r, G (dividedPow Θ (qFactorial (qVar ^ d)) (r + 1) u) =
      dividedPow Θ (qFactorial (qVar ^ d)) r u) {s l N : ℕ} (hs : s ≤ a) (hN : s + l = N + 1) :
    G (A s l) - (if s = 0 ∧ l ≤ a then 0 else if s + l ≤ a then A (s - 1) l else A s (l - 1)) ∈
      qMul (levelSpan A N) := by
  set t := min l (a - s) with ht
  set r := s + l - t with hr
  have hz : ∀ t', dividedPow Θ (qFactorial (qVar ^ d)) 0 (comb A t' (topCoeff d a t')) =
      comb A t' (topCoeff d a t') := fun t' => by simp [dividedPow, qFactorial_zero]
  have hS : ∀ x ∈ levelSpan A (N + 1), G x ∈ levelSpan A N := fun x hx => by
    refine (Submodule.span_le (p := (levelSpan A N).comap
      (G.restrictScalars regularAtZero))).2 ?_ (h.levelSpan_le hd (N + 1) hx)
    rintro _ ⟨t', r', ht', e', rfl⟩
    change G (stringVector d a A Θ t' r') ∈ levelSpan A N
    rcases r' with _ | r'
    · rw [stringVector, hz, h0 _ (h.e_topVector hd ht')]
      exact zero_mem _
    · rw [stringVector, hG _ (h.e_topVector hd ht') r', show N = t' + r' by omega]
      exact h.stringVector_mem hd ht' r'
  have h1 := h.dividedPow_topVector_sub_mem hd (t := t) (by omega) r
  rw [show t + r = N + 1 by omega, show min r (a - t) = s by omega,
    show N + 1 - s = l by omega] at h1
  have h2 := map_mem_qMul G hS h1
  rw [map_sub] at h2
  rcases Nat.eq_zero_or_pos r with hr0 | hr0
  · rw [hr0, hz, h0 _ (h.e_topVector hd (by omega)), zero_sub] at h2
    rw [if_pos (by omega), sub_zero]
    exact neg_mem_iff.1 h2
  · obtain ⟨r', hr'⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    rw [hr', hG _ (h.e_topVector hd (by omega)) r'] at h2
    have h3 := h.dividedPow_topVector_sub_mem hd (t := t) (by omega) r'
    rw [show t + r' = N by omega] at h3
    have e4 : A (min r' (a - t)) (N - min r' (a - t)) = if s = 0 ∧ l ≤ a then 0
        else if s + l ≤ a then A (s - 1) l else A s (l - 1) := by
      split_ifs with hA hlt
      · omega
      · rw [show min r' (a - t) = s - 1 by omega, show N - (s - 1) = l by omega]
      · rw [show min r' (a - t) = s by omega, show N - s = l - 1 by omega]
    rw [e4] at h3
    have h4 := sub_mem h3 h2
    rwa [sub_sub_sub_cancel_left] at h4

end IsBosonString

end Canon.CrystalLattice

end
