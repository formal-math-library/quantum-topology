import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Borel's lemma and smooth continuation of curves beyond their ends

Every sequence of vectors is the sequence of derivatives at zero of a smooth curve. Hence a curve
that is smooth on a closed interval, with one-sided derivatives at the ends, continues to a smooth
curve on the whole line.

## Main results

* `Canon.exists_contDiff_iteratedDeriv_eq`: Borel's lemma in one variable.
* `Canon.exists_contDiff_eqOn_Icc`: smooth continuation beyond a closed interval.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff Nat

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- Each order has a bumped monomial with bounded derivatives and one prescribed derivative. -/
private theorem exists_term (n : ℕ) (a : E) :
    ∃ (F : ℝ → E) (M : ℕ → ℝ), ContDiff ℝ ∞ F ∧ (∀ k, 0 ≤ M k) ∧
      (∀ k y, ‖iteratedDeriv k F y‖ ≤ M k) ∧
      ∀ k, iteratedDeriv k F 0 = if k = n then a else 0 := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  set c : ℝ → ℝ := fun y => y ^ n / n ! with hcdef
  have hc : ContDiff ℝ ∞ c := (contDiff_id.pow n).div_const _
  set F : ℝ → E := fun y => (χ y * c y) • a with hFdef
  have hF : ContDiff ℝ ∞ F := (χ.contDiff.mul hc).smul contDiff_const
  have hFs : HasCompactSupport F := χ.hasCompactSupport.mul_right.smul_right
  have hbound : ∀ k, ∃ C, 0 ≤ C ∧ ∀ y, ‖iteratedDeriv k F y‖ ≤ C := fun k => by
    obtain ⟨C, hC⟩ := (hFs.iteratedFDeriv k).exists_bound_of_continuous
      (hF.continuous_iteratedFDeriv (mod_cast le_top))
    exact ⟨C, (norm_nonneg _).trans (hC 0), fun y =>
      by rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact hC y⟩
  choose M hM0 hM using hbound
  refine ⟨F, M, hF, hM0, hM, fun k => ?_⟩
  have hev : F =ᶠ[𝓝 (0 : ℝ)] fun y => c y • a := by
    filter_upwards [χ.eventuallyEq_one] with y hy
    simp [hFdef, hy]
  rw [hev.iteratedDeriv_eq, iteratedDeriv_smul_const (hc.of_le (mod_cast le_top)).contDiffAt,
    hcdef, iteratedDeriv_div_const, iteratedDeriv_fun_pow_zero]
  split_ifs with h
  · subst h
    rw [div_self (Nat.cast_ne_zero.2 k.factorial_ne_zero), one_smul]
  · simp

/-- Scaling bounds all derivatives of order below `n` by `(1 / 2) ^ n`. -/
private theorem exists_scale (n : ℕ) {M : ℕ → ℝ} (hM : ∀ k, 0 ≤ M k) :
    ∃ τ : ℝ, 1 ≤ τ ∧ ∀ k < n, τ ^ k / τ ^ n * M k ≤ (1 / 2) ^ n := by
  refine ⟨1 + 2 ^ n * ∑ k ∈ Finset.range n, M k,
    le_add_of_nonneg_right (mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => hM k)),
    fun k hk => ?_⟩
  set τ := 1 + 2 ^ n * ∑ k ∈ Finset.range n, M k with hτ
  have h1 : 1 ≤ τ :=
    le_add_of_nonneg_right (mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => hM k))
  have hpos : 0 < τ := one_pos.trans_le h1
  have h2 : M k ≤ (1 / 2) ^ n * τ := by
    rw [hτ, mul_add, one_div, inv_pow, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_mul]
    exact (Finset.single_le_sum (fun j _ => hM j) (Finset.mem_range.2 hk)).trans
      (le_add_of_nonneg_left (by positivity))
  calc τ ^ k / τ ^ n * M k ≤ τ ^ k / τ ^ n * ((1 / 2) ^ n * τ) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = τ ^ (k + 1) / τ ^ n * (1 / 2) ^ n := by ring
    _ ≤ 1 * (1 / 2) ^ n := mul_le_mul_of_nonneg_right
        ((div_le_one (by positivity)).2 (pow_le_pow_right₀ h1 hk)) (by positivity)
    _ = _ := one_mul _

/-- Every sequence of vectors is the sequence of derivatives at zero of a smooth curve. -/
theorem exists_contDiff_iteratedDeriv_eq (a : ℕ → E) :
    ∃ f : ℝ → E, ContDiff ℝ ∞ f ∧ ∀ n, iteratedDeriv n f 0 = a n := by
  choose F M hF hM0 hM hF0 using fun n => exists_term n (a n)
  choose τ hτ hτM using fun n => exists_scale n (hM0 n)
  have hpos : ∀ n, 0 < τ n := fun n => one_pos.trans_le (hτ n)
  obtain ⟨f, hfdef⟩ : ∃ f : ℕ → ℝ → E, f = fun n x => (τ n ^ n)⁻¹ • F n (τ n * x) := ⟨_, rfl⟩
  have hf : ∀ n, ContDiff ℝ ∞ (f n) := fun n => by
    rw [hfdef]; exact ((hF n).comp (contDiff_const.mul contDiff_id)).const_smul _
  have hfk : ∀ n k x, iteratedDeriv k (f n) x =
      (τ n ^ k / τ n ^ n) • iteratedDeriv k (F n) (τ n * x) := fun n k x => by
    rw [hfdef, iteratedDeriv_fun_const_smul_field,
      iteratedDeriv_comp_const_smul ((hF n).of_le (mod_cast le_top)), smul_smul, inv_mul_eq_div]
  set v : ℕ → ℕ → ℝ := fun k n =>
    if k < n then (1 / 2) ^ n else τ n ^ k / τ n ^ n * M n k
  have hv : ∀ k : ℕ, Summable (v k) := fun k =>
    Summable.congr_cofinite summable_geometric_two (by
      rw [Nat.cofinite_eq_atTop]
      filter_upwards [eventually_gt_atTop k] with n hn
      simp [v, hn])
  have hle : ∀ k n x, ‖iteratedFDeriv ℝ k (f n) x‖ ≤ v k n := fun k n x => by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hfk, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (pow_nonneg (hpos n).le _) (pow_nonneg (hpos n).le _))]
    refine (mul_le_mul_of_nonneg_left (hM n k _) (div_nonneg (pow_nonneg (hpos n).le _)
      (pow_nonneg (hpos n).le _))).trans ?_
    simp only [v]
    split_ifs with hkn
    exacts [hτM n k hkn, le_rfl]
  have hsum : ∀ k : ℕ, iteratedDeriv k (fun x => ∑' n, f n x) 0 =
      ∑' n, iteratedDeriv k (f n) 0 := fun k => by
    simp only [iteratedDeriv_eq_iteratedFDeriv]
    rw [iteratedFDeriv_tsum_apply (N := ⊤) hf (fun k _ => hv k)
      (fun k n x _ => hle k n x) (le_top (a := (k : ℕ∞))) 0]
    have hs : Summable fun n => iteratedFDeriv ℝ k (f n) 0 :=
      Summable.of_norm_bounded (hv k) fun n => hle k n 0
    exact ContinuousMultilinearMap.tsum_eval hs _
  have hsmooth : ContDiff ℝ ∞ fun x => ∑' n, f n x :=
    contDiff_tsum (N := ⊤) hf (fun k _ => hv k) fun k n x _ => hle k n x
  refine ⟨_, hsmooth, fun k => ?_⟩
  rw [hsum]
  refine (tsum_congr fun n => ?_).trans (tsum_ite_eq k a)
  rw [hfk, mul_zero, hF0]
  by_cases h : k = n
  · subst h
    simp [(hpos k).ne']
  · simp [h, Ne.symm h]

/-- A curve smooth on a closed interval continues to a smooth curve on the line. -/
theorem exists_contDiff_eqOn_Icc {a b : ℝ} (hab : a < b) {u : ℝ → E}
    (hu : ContDiffOn ℝ ∞ u (Icc a b)) : ∃ g, ContDiff ℝ ∞ g ∧ EqOn g u (Icc a b) := by
  have hI : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  obtain ⟨A, hA, hA'⟩ := exists_contDiff_iteratedDeriv_eq
    fun n => iteratedDerivWithin n u (Icc a b) a
  obtain ⟨B, hB, hB'⟩ := exists_contDiff_iteratedDeriv_eq
    fun n => iteratedDerivWithin n u (Icc a b) b
  set G : ℕ → ℝ → E := fun k x =>
    if x < a then iteratedDeriv k A (x - a)
    else if x ≤ b then iteratedDerivWithin k u (Icc a b) x else iteratedDeriv k B (x - b)
    with hGdef
  have hGI : ∀ k, ∀ x ∈ Icc a b, G k x = iteratedDerivWithin k u (Icc a b) x := fun k x hx => by
    simp [hGdef, not_lt.2 hx.1, hx.2]
  have hGA : ∀ k, ∀ x ∈ Iic a, G k x = iteratedDeriv k A (x - a) := fun k x hx => by
    rcases eq_or_lt_of_le (mem_Iic.1 hx) with rfl | h
    · rw [hGI k x (left_mem_Icc.2 hab.le), sub_self, hA']
    · simp [hGdef, h]
  have hGB : ∀ k, ∀ x ∈ Ici b, G k x = iteratedDeriv k B (x - b) := fun k x hx => by
    rcases eq_or_lt_of_le (mem_Ici.1 hx) with rfl | h
    · rw [hGI k _ (right_mem_Icc.2 hab.le), sub_self, hB']
    · simp [hGdef, not_lt.2 (hab.trans h).le, not_le.2 h]
  have hpiece : ∀ (k : ℕ) (S : Set ℝ) (D : ℕ → ℝ → E) (x : ℝ), IsClosed S →
      (∀ j, ∀ y ∈ S, G j y = D j y) → (x ∈ S → HasDerivWithinAt (D k) (D (k + 1) x) S x) →
      HasDerivWithinAt (G k) (G (k + 1) x) S x := fun k S D x hS hG hD => by
    by_cases hx : x ∈ S
    · rw [hG (k + 1) x hx]
      exact (hD hx).congr (hG k) (hG k x hx)
    · exact HasFDerivWithinAt.of_notMem_closure (by rwa [hS.closure_eq])
  have hshift : ∀ (C : ℝ → E), ContDiff ℝ ∞ C → ∀ (c : ℝ) (k : ℕ) (S : Set ℝ) (x : ℝ),
      HasDerivWithinAt (fun y => iteratedDeriv k C (y - c)) (iteratedDeriv (k + 1) C (x - c)) S x :=
    fun C hC c k S x => by
    have h :=
      ((hC.differentiable_iteratedDeriv k (mod_cast ENat.natCast_lt_top k)) (x - c)).hasDerivAt
    rw [← iteratedDeriv_succ] at h
    exact (h.comp_sub_const x c).hasDerivWithinAt
  have hd : ∀ k x, HasDerivAt (G k) (G (k + 1) x) x := fun k x => by
    rw [← hasDerivWithinAt_univ, show (univ : Set ℝ) = Iic a ∪ Icc a b ∪ Ici b by
      rw [Iic_union_Icc_eq_Iic hab.le, Iic_union_Ici]]
    refine ((hpiece k _ _ x isClosed_Iic hGA fun _ => hshift A hA a k _ x).union
      (hpiece k _ _ x isClosed_Icc hGI fun hx => ?_)).union
      (hpiece k _ _ x isClosed_Ici hGB fun _ => hshift B hB b k _ x)
    rw [iteratedDerivWithin_succ]
    exact ((hu.differentiableOn_iteratedDerivWithin (mod_cast ENat.natCast_lt_top k) hI) x
      hx).hasDerivWithinAt
  have hiter : ∀ k, iteratedDeriv k (G 0) = G k := fun k => by
    induction k with
    | zero => rw [iteratedDeriv_zero]
    | succ k ih => rw [iteratedDeriv_succ, ih]; exact funext fun x => (hd k x).deriv
  refine ⟨G 0, contDiff_of_differentiable_iteratedDeriv fun k _ => ?_, fun x hx => ?_⟩
  · rw [hiter]
    exact fun x => (hd k x).differentiableAt
  · rw [hGI 0 x hx, iteratedDerivWithin_zero]

end Canon
