/-
The bounded solution of `v' + A v + P(t) v = f` for a diagonal `A` and a time dependent term `P`
of the same order which is small relative to it.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.DiagonalGreen
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.Multiplier
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.ScalarEnergy
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# A small term of first order

Let `b` be a Hilbert basis, `lam` eigenvalues that stay away from zero and leave bounded sets, and
`Q t k` vectors that are small relative to `lam` as a matrix and as its transpose.  The equation
with the coefficients `lam k ⟪b k, v⟫ + ⟪Q t k, v⟫` has exactly one bounded solution for every
bounded continuous right hand side, and the operator of solutions is, up to a small error, finite
dimensional and Lipschitz in time.  The proof is by weighted energy: on finitely many modes by
continuity in the size of the term, then by exhaustion.

## Main definitions

* `FarTopology.InstantonClosed.Cylinder.IsSmallTerm b lam Q ε`: the relative bounds.
* `FarTopology.InstantonClosed.Cylinder.IsVaryingSolution b lam Q f v`: the equation.

## Main results

* `FarTopology.InstantonClosed.Cylinder.IsVaryingSolution.eq_zero`: uniqueness.
* `FarTopology.InstantonClosed.Cylinder.exists_varyingGreen`: the operator of solutions.
-/

open Filter Topology Set Real MeasureTheory
open scoped RealInnerProductSpace BoundedContinuousFunction

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (b : HilbertBasis ι ℝ H) (lam : ι → ℝ)

/-- The matrix `⟪Q t j, b k⟫` and its transpose are at most `ε` relative to `lam`. -/
structure IsSmallTerm (Q : ℝ → ι → H) (ε : ℝ) : Prop where
  /-- Each row is continuous in time. -/
  continuous : ∀ k, Continuous fun t => Q t k
  /-- The matrix is relatively small. -/
  sum_inner_le : ∀ t (F G : Finset ι) (c : ι → ℝ),
    ∑ j ∈ G, (∑ k ∈ F, c k * ⟪Q t j, b k⟫) ^ 2 ≤ ε ^ 2 * ∑ k ∈ F, (lam k * c k) ^ 2
  /-- The transpose is relatively small. -/
  norm_sum_le : ∀ t (G : Finset ι) (c : ι → ℝ),
    ‖∑ k ∈ G, c k • Q t k‖ ^ 2 ≤ ε ^ 2 * ∑ k ∈ G, (lam k * c k) ^ 2

/-- The equation with the term `Q` in the coefficients of the basis. -/
def IsVaryingSolution (Q : ℝ → ι → H) (f v : ℝ → H) : Prop :=
  ∀ k t, HasDerivAt (fun s => ⟪b k, v s⟫)
    (⟪b k, f t⟫ - lam k * ⟪b k, v t⟫ - ⟪Q t k, v t⟫) t

variable {b lam} {Q : ℝ → ι → H} {ε μ : ℝ}

/-- Vectors with equal coefficients agree. -/
theorem eq_of_inner_eq {x y : H} (h : ∀ k, ⟪b k, x⟫ = ⟪b k, y⟫) : x = y :=
  b.repr.injective (lp.ext (funext fun k => by
    simpa only [HilbertBasis.repr_apply_apply] using h k))

/-- The square of the norm on finitely many modes. -/
theorem norm_sq_eq_sum_of_cut {F : Finset ι} {x : H} (h : cut b F x = x) :
    ‖x‖ ^ 2 = ∑ k ∈ F, ⟪b k, x⟫ ^ 2 := by
  conv_lhs => rw [← real_inner_self_eq_norm_sq]; arg 2; rw [← h]
  simp [cut_apply, sum_inner, real_inner_smul_left, sq]

namespace IsSmallTerm

/-- The term is small on finitely many modes. -/
theorem sum_inner_cut_le (h : IsSmallTerm b lam Q ε) (t : ℝ) (F G : Finset ι) (x : H) :
    ∑ j ∈ G, ⟪Q t j, cut b F x⟫ ^ 2 ≤ ε ^ 2 * ∑ k ∈ F, (lam k * ⟪b k, x⟫) ^ 2 := by
  simpa [cut_apply, inner_sum, inner_smul_right] using h.sum_inner_le t F G fun k => ⟪b k, x⟫

/-- Each row is bounded. -/
theorem norm_le (h : IsSmallTerm b lam Q ε) (t : ℝ) (k : ι) : ‖Q t k‖ ≤ |ε * lam k| := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (abs_nonneg _) two_ne_zero).1 ?_
  simpa [sq_abs, mul_pow] using h.norm_sum_le t {k} fun _ => 1

/-- Divided by the eigenvalues the term is bounded. -/
theorem sum_inner_div_sq_le (h : IsSmallTerm b lam Q ε) (hlam : ∀ k, lam k ≠ 0) (t : ℝ)
    (G : Finset ι) (x : H) :
    ∑ k ∈ G, (⟪Q t k, x⟫ / lam k) ^ 2 ≤ ε ^ 2 * ‖x‖ ^ 2 := by
  set c := fun k => ⟪Q t k, x⟫ / lam k ^ 2
  set S := ∑ k ∈ G, (⟪Q t k, x⟫ / lam k) ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hc : ⟪∑ k ∈ G, c k • Q t k, x⟫ = S := by
    simp only [sum_inner, real_inner_smul_left, hS, c, div_pow]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hn : ‖∑ k ∈ G, c k • Q t k‖ ^ 2 ≤ ε ^ 2 * S := by
    refine (h.norm_sum_le t G c).trans_eq ?_
    congr 1
    exact Finset.sum_congr rfl fun k _ => by
      simp only [c]
      field_simp [hlam k]
  have h1 : S ^ 2 ≤ ε ^ 2 * ‖x‖ ^ 2 * S := by
    calc S ^ 2 = ⟪∑ k ∈ G, c k • Q t k, x⟫ ^ 2 := by rw [hc]
      _ ≤ (‖∑ k ∈ G, c k • Q t k‖ * ‖x‖) ^ 2 :=
          sq_le_sq.2 ((abs_real_inner_le_norm _ _).trans (le_abs_self _))
      _ ≤ ε ^ 2 * ‖x‖ ^ 2 * S := by
          rw [mul_pow, mul_right_comm]
          exact mul_le_mul_of_nonneg_right hn (sq_nonneg _)
  rcases hS0.eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · exact le_of_mul_le_mul_right (by linarith [sq S]) h0

end IsSmallTerm

/-- An exhaustion by finitely many modes. -/
theorem exists_exhaustion (hfin : ∀ N, ∃ F : Finset ι, ∀ k ∉ F, N ≤ |lam k|) :
    ∃ F : ℕ → Finset ι, Monotone F ∧ Tendsto F atTop atTop ∧
      ∀ n, ∀ k ∉ F n, (n : ℝ) ≤ |lam k| := by
  classical
  choose F₀ hF₀ using fun n : ℕ => hfin n
  refine ⟨fun n => (Finset.range (n + 1)).biUnion F₀, fun m n hmn => ?_, ?_, fun n k hk => ?_⟩
  · exact Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_mono (by omega))
  · refine tendsto_atTop_finset_of_monotone
      (fun m n hmn => Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_mono (by omega)))
      fun k => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt |lam k|
    exact ⟨n, Finset.mem_biUnion.2 ⟨n, Finset.self_mem_range_succ n,
      not_not.1 fun hk => (hF₀ n k hk).not_gt hn⟩⟩
  · exact hF₀ n k fun h => hk (Finset.mem_biUnion.2 ⟨n, Finset.self_mem_range_succ n, h⟩)

/-- The weighted integral of a bounded function. -/
theorem integral_weight_mul_le {σ t₀ C : ℝ} (hσ : 0 < σ) (hC : 0 ≤ C) {φ : ℝ → ℝ}
    (hφ : Continuous φ) (hφC : ∀ t, φ t ≤ C) {p q : ℝ} (hpq : p ≤ q) :
    ∫ t in p..q, energyWeight σ t₀ t * φ t ≤ 2 / σ * C := by
  have hw := continuous_energyWeight σ t₀
  refine (intervalIntegral.integral_mono_on hpq ((hw.mul hφ).intervalIntegrable _ _)
    ((hw.mul continuous_const).intervalIntegrable _ _) fun t _ =>
      mul_le_mul_of_nonneg_left (hφC t) (energyWeight_pos σ t₀ t).le).trans ?_
  show ∫ t in p..q, energyWeight σ t₀ t * C ≤ _
  rw [intervalIntegral.integral_mul_const]
  exact mul_le_mul_of_nonneg_right (integral_energyWeight_le hσ hpq) hC

/-- A bounded solution of the diagonal equation lives on the modes of its right hand side. -/
theorem IsSolution.cut_eq {g : ℝ → H} {u : ℝ →ᵇ H} (hu : IsSolution b lam g u)
    (hlam : ∀ k, lam k ≠ 0) {F : Finset ι} (hg : ∀ k ∉ F, ∀ t, ⟪b k, g t⟫ = 0) (t : ℝ) :
    cut b F (u t) = u t := by
  classical
  refine eq_of_inner_eq (b := b) fun k => ?_
  rw [inner_cut]
  split_ifs with hk
  · rfl
  · refine (congrFun (eq_zero_of_hasDerivAt (u := fun s => ⟪b k, u s⟫) (a := lam k) (η := 0)
      (ε := 0) (C := ‖u‖ / 2) (fun s => ?_) (by simpa using (hlam k).lt_or_gt) fun s => ?_) t).symm
    · exact (hu k s).congr_deriv (by rw [hg k hk]; ring)
    · simp only [neg_zero, zero_mul, exp_zero]
      linarith [(abs_inner_le (b := b) k (u s)).trans (u.norm_coe_le_norm s)]

section Window

variable (hQ : IsSmallTerm b lam Q ε) (hε : 16 * ε ^ 2 ≤ 1) (hμ : 0 < μ)
  (hlam : ∀ k, μ ≤ |lam k|)

include hQ hε hμ hlam in
/-- **Energy on finitely many modes**, for the term scaled by `s`. -/
theorem window_energy_le {F : Finset ι} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {f v : ℝ →ᵇ H}
    (hv : ∀ t, cut b F (v t) = v t)
    (hd : ∀ k ∈ F, ∀ t, HasDerivAt (fun r => ⟪b k, v r⟫)
      (⟪b k, f t⟫ - lam k * ⟪b k, v t⟫ - s * ⟪Q t k, v t⟫) t) (t₀ : ℝ) :
    (∀ p q, p ≤ q → ∫ t in p..q, energyWeight (μ / 2) t₀ t *
        ∑ k ∈ F, (lam k * ⟪b k, v t⟫) ^ 2 ≤ 32 * ‖f‖ ^ 2 / μ) ∧
      ∑ k ∈ F, |lam k| * ⟪b k, v t₀⟫ ^ 2 ≤ exp (μ / 2) * (64 * ‖f‖ ^ 2 / μ) := by
  have hσ : 0 < μ / 2 := by positivity
  have h := sum_energy_le (F := F) (lam := lam) (c := fun k t => ⟪b k, v t⟫)
    (g := fun k t => ⟪b k, f t⟫) (q := fun k t => s * ⟪Q t k, v t⟫) (ε := ε) (C := ‖v‖)
    (D := 2 / (μ / 2) * ‖f‖ ^ 2) (t₀ := t₀) hσ (fun k _ => by linarith [hlam k])
    (fun k hk t => (hd k hk t).congr_deriv (by ring))
    (fun k _ => continuous_const.inner f.continuous)
    (fun k _ => continuous_const.mul ((hQ.continuous k).inner v.continuous))
    (fun k _ t => (abs_inner_le k _).trans (v.norm_coe_le_norm t))
    (by linarith [sq_nonneg ε]) (fun t => ?_) fun p q hpq => ?_
  · refine ⟨fun p q hpq => (h.1 p q hpq).trans_eq (by ring), ?_⟩
    have h2 := mul_le_mul_of_nonneg_left h.2 (exp_pos (μ / 2)).le
    rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul] at h2
    exact h2.trans_eq (by ring)
  · refine le_trans ?_ (hQ.sum_inner_cut_le t F F (v t))
    rw [hv t]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hs.1 hs.2)
  · exact integral_weight_mul_le hσ (sq_nonneg _)
      (continuous_finsetSum _ fun k _ => (continuous_const.inner f.continuous).pow 2)
      (fun t => (sum_inner_sq_le F (f t)).trans
        (pow_le_pow_left₀ (norm_nonneg _) (f.norm_coe_le_norm t) 2)) hpq

variable [CompleteSpace H] (hfin : ∀ N, ∃ F : Finset ι, ∀ k ∉ F, N ≤ |lam k|)

include hQ hε hμ hlam hfin in
/-- **Solutions on finitely many modes**, by continuity in the size of the term. -/
theorem exists_window_solution (F : Finset ι) (f : ℝ →ᵇ H) :
    ∃ v : ℝ →ᵇ H, (∀ t, cut b F (v t) = v t) ∧ ∀ k ∈ F, ∀ t,
      HasDerivAt (fun r => ⟪b k, v r⟫)
        (⟪b k, f t⟫ - lam k * ⟪b k, v t⟫ - ⟪Q t k, v t⟫) t := by
  classical
  have hk0 : ∀ k, lam k ≠ 0 := fun k => abs_pos.1 (hμ.trans_le (hlam k))
  let m : ℝ →ᵇ (H →L[ℝ] H) := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => ∑ k ∈ F, ((innerSL ℝ (Q t k)).comp (cut b F)).smulRight (b k))
    (continuous_finsetSum _ fun k _ => ((ContinuousLinearMap.smulRightL ℝ H H).flip
      (b k)).continuous.comp
        (((innerSL ℝ).continuous.comp (hQ.continuous k)).clm_comp continuous_const))
    (∑ k ∈ F, |ε * lam k| * ‖cut b F‖) fun t =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => by
        rw [ContinuousLinearMap.norm_smulRight_apply, b.orthonormal.1 k, mul_one]
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        rw [innerSL_apply_norm]
        exact mul_le_mul_of_nonneg_right (hQ.norm_le t k) (norm_nonneg _))
  have hm : ∀ k t x, ⟪b k, m t x⟫ = if k ∈ F then ⟪Q t k, cut b F x⟫ else 0 := by
    intro k t x
    have h := orthonormal_iff_ite.1 b.orthonormal
    simp [m, inner_sum, inner_smul_right, h]
  let G := diagGreen (b := b) hμ hlam hfin
  let M := G.comp (mulOp m)
  let T := fun s : ℝ => (1 : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)) + s • M
  set K := exp (μ / 2) * (64 / μ) / μ with hK
  set C := 1 + √K * ‖mulOp m‖
  -- a lower bound, uniform in `s`
  have hlow : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v, ‖v‖ ≤ C * ‖T s v‖ := by
    intro s hs v
    set y := T s v
    set u := -(s • M v) with hu
    have hvy : v = y + u := by simp [y, u, T]
    have hsol : IsSolution b lam (⇑(-(s • mulOp m v))) u := by
      have h := (isSolution_diagGreen (b := b) hμ hlam hfin (mulOp m v)).smul (-s)
      convert h using 1 <;> ext <;> simp [u, M, G]
    have hcut : ∀ t, cut b F (u t) = u t := hsol.cut_eq hk0 fun k hk t => by
      simp [inner_smul_right, hm, hk]
    have hen := fun t₀ => (window_energy_le hQ hε hμ hlam hs (f := -(s • mulOp m y)) (v := u)
      hcut (fun k hk t => (hsol k t).congr_deriv (by
        have h1 : cut b F (v t) = cut b F (y t) + u t := by rw [hvy]; simp [hcut]
        simp [inner_smul_right, hm, hk, h1, inner_add_right]
        ring)) t₀).2
    have hf : ‖-(s • mulOp m y)‖ ≤ ‖mulOp m‖ * ‖y‖ := by
      rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans ((mulOp m).le_opNorm y)
    have hu2 : ‖u‖ ≤ √K * (‖mulOp m‖ * ‖y‖) := by
      refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun t => ?_
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
      rw [mul_pow, sq_sqrt (by positivity), norm_sq_eq_sum_of_cut (hcut t)]
      refine le_of_mul_le_mul_left ?_ hμ
      rw [Finset.mul_sum]
      refine le_trans ((Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_right (hlam k) (sq_nonneg _)).trans (hen t)) ?_
      rw [hK, ← mul_assoc μ, mul_div_cancel₀ _ hμ.ne', mul_assoc, div_mul_eq_mul_div]
      gcongr
    calc ‖v‖ ≤ ‖y‖ + ‖u‖ := by rw [hvy]; exact norm_add_le _ _
      _ ≤ C * ‖y‖ := by simp only [C]; linarith
  -- continuity in `s`
  obtain ⟨N, hN⟩ := exists_nat_gt (C * ‖M‖)
  have hC0 : 0 ≤ C := by positivity
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have hnear : ∀ x : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H), ‖x‖ < 1 → IsUnit (1 - x) := fun x hx =>
    let _ : NormedRing ((ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)) := ContinuousLinearMap.toNormedRing
    isUnit_one_sub_of_norm_lt_one hx
  have hunit : ∀ n : ℕ, n ≤ N → IsUnit (T (n / N)) := by
    intro n
    induction n with
    | zero => intro; simp [T]
    | succ n ih =>
      intro hn
      obtain ⟨U, hU⟩ := ih (by omega)
      have hs : (n : ℝ) / N ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by
        rw [div_le_one hN0]; exact_mod_cast (by omega : n ≤ N)⟩
      have hinv : ‖(↑U⁻¹ : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H))‖ ≤ C :=
        ContinuousLinearMap.opNorm_le_bound _ hC0 fun y => by
          refine (hlow _ hs _).trans_eq ?_
          rw [← hU, ← mul_apply_eq_comp, Units.mul_inv, one_apply_eq_self]
      have hstep : T ((n + 1 : ℕ) / N) =
          (U : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)) * (1 - -((1 / N : ℝ) • (↑U⁻¹ * M))) := by
        rw [sub_neg_eq_add, mul_add, mul_one, mul_smul_comm, Units.mul_inv_cancel_left, hU]
        simp only [T, Nat.cast_succ, add_div, add_smul, add_assoc]
      rw [hstep]
      refine U.isUnit.mul (hnear _ ?_)
      refine (ContinuousLinearMap.opNorm_neg _).trans_lt
        ((ContinuousLinearMap.opNorm_smul_le _ _).trans_lt ?_)
      rw [Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / N),
        div_mul_eq_mul_div, one_mul, div_lt_one hN0]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans_lt
        ((mul_le_mul_of_nonneg_right hinv (norm_nonneg M)).trans_lt hN)
  obtain ⟨U, hU⟩ := hunit N le_rfl
  rw [div_self hN0.ne'] at hU
  let fF := mulOp (BoundedContinuousFunction.const ℝ (cut b F)) f
  set v := (↑U⁻¹ : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)) (G fF)
  have hv : v + M v = G fF := by
    have h : (U : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)) v = G fF := by
      rw [← mul_apply_eq_comp, Units.mul_inv, one_apply_eq_self]
    simpa [hU, T] using h
  have hsol : IsSolution b lam (⇑(fF - mulOp m v)) v := by
    have h := isSolution_diagGreen (b := b) hμ hlam hfin (fF - mulOp m v)
    rwa [map_sub, show diagGreen (b := b) hμ hlam hfin (mulOp m v) = M v from rfl,
      show diagGreen (b := b) hμ hlam hfin fF = G fF from rfl, ← hv, add_sub_cancel_right] at h
  have hcut : ∀ t, cut b F (v t) = v t := hsol.cut_eq hk0 fun k hk t => by
    simp [fF, inner_sub_right, inner_cut, hm, hk]
  exact ⟨v, hcut, fun k hk t => (hsol k t).congr_deriv (by
    simp [fF, inner_sub_right, inner_cut, hm, hk, hcut]
    ring)⟩

end Window

namespace IsVaryingSolution

variable {f f' v v' : ℝ → H}

/-- Solutions add. -/
theorem add (h : IsVaryingSolution b lam Q f v) (h' : IsVaryingSolution b lam Q f' v') :
    IsVaryingSolution b lam Q (f + f') (v + v') := fun k t => by
  simp only [Pi.add_apply, inner_add_right]
  exact ((h k t).add (h' k t)).congr_deriv (by ring)

/-- Solutions scale. -/
theorem smul (h : IsVaryingSolution b lam Q f v) (c : ℝ) :
    IsVaryingSolution b lam Q (c • f) (c • v) := fun k t => by
  simp only [Pi.smul_apply, inner_smul_right]
  exact ((h k t).const_mul c).congr_deriv (by ring)

/-- **Uniqueness.** -/
theorem eq_zero {v : ℝ →ᵇ H} (hv : IsVaryingSolution b lam Q 0 v)
    (hQ : IsSmallTerm b lam Q ε) (hε : 16 * ε ^ 2 ≤ 1) (hμ : 0 < μ)
    (hlam : ∀ k, μ ≤ |lam k|) (hfin : ∀ N, ∃ F : Finset ι, ∀ k ∉ F, N ≤ |lam k|) : v = 0 := by
  have hk0 : ∀ k, lam k ≠ 0 := fun k => abs_pos.1 (hμ.trans_le (hlam k))
  have hσ : 0 < μ / 2 := by positivity
  obtain ⟨Fn, -, hFn, -⟩ := exists_exhaustion hfin
  set w := energyWeight (μ / 2)
  have hwc : ∀ t₀, Continuous fun t => w t₀ t * ‖v t‖ ^ 2 := fun t₀ =>
    (continuous_energyWeight _ _).mul (v.continuous.norm.pow 2)
  have key : ∀ n : ℕ, ∀ t₀ p q, p ≤ q →
      ∫ t in p..q, w t₀ t * ‖v t‖ ^ 2 ≤ 2 / (μ / 2) * ‖v‖ ^ 2 / 2 ^ n := by
    intro n
    induction n with
    | zero =>
      intro t₀ p q hpq
      rw [pow_zero, div_one]
      exact integral_weight_mul_le hσ (sq_nonneg _) (v.continuous.norm.pow 2)
        (fun t => pow_le_pow_left₀ (norm_nonneg _) (v.norm_coe_le_norm t) 2) hpq
    | succ n ih =>
      intro t₀ p q hpq
      refine le_of_tendsto'
        (f := fun m => ∫ t in p..q, w t₀ t * ∑ k ∈ Fn m, ⟪b k, v t⟫ ^ 2) (x := atTop) ?_ fun m => ?_
      · refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
          (F := fun m t => w t₀ t * ∑ k ∈ Fn m, ⟪b k, v t⟫ ^ 2)
          (fun t => w t₀ t * ‖v t‖ ^ 2)
          (Eventually.of_forall fun m => (((continuous_energyWeight _ _).mul
            (continuous_finsetSum _ fun k _ =>
              (continuous_const.inner v.continuous).pow 2))).aestronglyMeasurable)
          (Eventually.of_forall fun m => ae_of_all _ fun t _ => by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (energyWeight_pos _ _ _).le
              (Finset.sum_nonneg fun k _ => sq_nonneg _))]
            exact mul_le_mul_of_nonneg_left (sum_inner_sq_le _ _) (energyWeight_pos _ _ _).le)
          ((hwc t₀).intervalIntegrable _ _)
          (ae_of_all _ fun t _ => Tendsto.const_mul _ ?_)
        rw [← real_inner_self_eq_norm_sq]
        refine Tendsto.congr (fun m => ?_) ((b.hasSum_inner_mul_inner (v t) (v t)).comp hFn)
        exact Finset.sum_congr rfl fun k _ => by simp [real_inner_comm (v t) (b k), sq]
      · have h := (sum_energy_le (F := Fn m) (lam := lam) (c := fun k t => ⟪b k, v t⟫ / lam k)
          (g := fun k t => -(⟪Q t k, v t⟫ / lam k)) (q := fun _ _ => 0) (ε := 0)
          (C := ‖v‖ / μ) (D := ε ^ 2 * (2 / (μ / 2) * ‖v‖ ^ 2 / 2 ^ n)) (t₀ := t₀) hσ
          (fun k _ => by linarith [hlam k])
          (fun k _ t => ((hv k t).div_const (lam k)).congr_deriv (by
            simp only [Pi.zero_apply, inner_zero_right]
            field_simp [hk0 k]
            ring))
          (fun k _ => (((hQ.continuous k).inner v.continuous).div_const _).neg)
          (fun k _ => continuous_const)
          (fun k _ t => by
            rw [abs_div]
            exact div_le_div₀ (norm_nonneg v) ((abs_inner_le k _).trans (v.norm_coe_le_norm t))
              hμ (hlam k))
          (by norm_num) (fun t => by simp) fun a c hac => ?_).1 p q hpq
        · refine le_trans (le_of_eq ?_) (h.trans ?_)
          · exact intervalIntegral.integral_congr fun t _ => by
              simp only [mul_div_cancel₀ _ (hk0 _), w]
          · rw [pow_succ (2 : ℝ) n, div_mul_eq_div_div]
            have : 0 ≤ 2 / (μ / 2) * ‖v‖ ^ 2 / 2 ^ n := by positivity
            nlinarith
        · refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih t₀ a c hac) (sq_nonneg ε))
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_mono_on hac
            (((continuous_energyWeight _ _).mul (continuous_finsetSum _ fun k _ =>
              ((((hQ.continuous k).inner v.continuous).div_const _).neg).pow 2)).intervalIntegrable
                _ _)
            (((hwc t₀).const_mul _).intervalIntegrable _ _) fun t _ => ?_
          rw [mul_left_comm]
          refine mul_le_mul_of_nonneg_left ?_ (energyWeight_pos _ _ _).le
          simpa only [neg_sq] using hQ.sum_inner_div_sq_le hk0 t _ (v t)
  refine DFunLike.ext _ _ fun t₁ => norm_le_zero_iff.1 (le_of_not_gt fun hpos => ?_)
  have hzero : ∫ t in t₁..t₁ + 1, w t₁ t * ‖v t‖ ^ 2 ≤ 0 :=
    ge_of_tendsto' (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))
      fun n => key n t₁ t₁ (t₁ + 1) (by linarith)
  refine hzero.not_gt ?_
  refine intervalIntegral.integral_pos (by linarith) (hwc t₁).continuousOn
    (fun t _ => mul_nonneg (energyWeight_pos _ _ _).le (sq_nonneg _))
    ⟨t₁, left_mem_Icc.2 (by linarith), mul_pos (energyWeight_pos _ _ _) (pow_pos hpos 2)⟩

end IsVaryingSolution

section Existence

variable [CompleteSpace H] (hQ : IsSmallTerm b lam Q ε) (hε : 16 * ε ^ 2 ≤ 1) (hμ : 0 < μ)
  (hlam : ∀ k, μ ≤ |lam k|) (hfin : ∀ N, ∃ F : Finset ι, ∀ k ∉ F, N ≤ |lam k|)

omit [CompleteSpace H] in
/-- The high modes of a vector with bounded energy. -/
theorem norm_sub_cut_le_of_energy {x : H} {E N : ℝ} (hN : 0 < N) (F : Finset ι)
    (hF : ∀ k ∉ F, N ≤ |lam k|) (hx : ∀ G : Finset ι, ∑ k ∈ G, |lam k| * ⟪b k, x⟫ ^ 2 ≤ E) :
    ‖x - cut b F x‖ ≤ √(E / N) := by
  classical
  have hE : 0 ≤ E := by simpa using hx ∅
  refine norm_le_of_sum_sq_le (b := b) (sqrt_nonneg _) fun G => ?_
  rw [sq_sqrt (div_nonneg hE hN.le), le_div_iff₀ hN, Finset.sum_mul]
  refine (Finset.sum_le_sum fun k _ => ?_).trans (hx G)
  rw [inner_sub_right, inner_cut]
  split_ifs with hk
  · rw [sub_self, zero_pow two_ne_zero, zero_mul]
    positivity
  · rw [sub_zero, mul_comm]
    exact mul_le_mul_of_nonneg_right (hF k hk) (sq_nonneg _)

include hQ hε hμ hlam hfin in
/-- **Existence.**  The bounded solution has bounded energy at each time. -/
theorem exists_varyingSolution (f : ℝ →ᵇ H) :
    ∃ v : ℝ →ᵇ H, IsVaryingSolution b lam Q f v ∧ ∀ t (G : Finset ι),
      ∑ k ∈ G, |lam k| * ⟪b k, v t⟫ ^ 2 ≤ exp (μ / 2) * (64 * ‖f‖ ^ 2 / μ) := by
  classical
  have hk0 : ∀ k, lam k ≠ 0 := fun k => abs_pos.1 (hμ.trans_le (hlam k))
  have hσ : 0 < μ / 2 := by positivity
  obtain ⟨Fn, hmono, hFn, hFn'⟩ := exists_exhaustion hfin
  choose v hsupp hd using fun n => exists_window_solution hQ hε hμ hlam hfin (Fn n) f
  set E := exp (μ / 2) * (64 * ‖f‖ ^ 2 / μ) with hE
  have hen := fun n => window_energy_le hQ hε hμ hlam (right_mem_Icc.2 zero_le_one) (hsupp n)
    (fun k hk t => (hd n k hk t).congr_deriv (by rw [one_mul]))
  have hzero : ∀ n, ∀ k ∉ Fn n, ∀ t, ⟪b k, v n t⟫ = 0 := fun n k hk t => by
    rw [← hsupp n t, inner_cut, if_neg hk]
  have hsumE : ∀ n t (G : Finset ι), ∑ k ∈ G, |lam k| * ⟪b k, v n t⟫ ^ 2 ≤ E := fun n t G => by
    refine le_trans (le_of_eq ?_) ((Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.inter_subset_right (s₁ := G)) fun k _ _ => by positivity).trans (hen n t).2)
    refine (Finset.sum_subset Finset.inter_subset_left fun k hk hk' => ?_).symm
    rw [hzero n k (fun h => hk' (Finset.mem_inter.2 ⟨hk, h⟩)) t]
    simp
  -- two windows
  set E' := exp (μ / 2) * (16 * (2 * (6 * ‖f‖ ^ 2 / μ))) with hE'
  have hdiff : ∀ n m, 0 < n → n ≤ m → ∀ k t₀,
      (⟪b k, v m t₀⟫ - ⟪b k, v n t₀⟫) ^ 2 ≤ |lam k| * (E' / (n : ℝ) ^ 2) := by
    intro n m hn hnm k t₀
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    by_cases hk : k ∈ Fn m
    swap
    · rw [hzero m k hk, hzero n k (fun h => hk (hmono hnm h)), sub_zero, zero_pow two_ne_zero]
      positivity
    set d := v m - v n with hd'
    set r := fun j t => if j ∈ Fn n then 0 else ⟪b j, f t⟫ - ⟪Q t j, v n t⟫
    have hrc : ∀ j, Continuous (r j) := fun j => by
      simp only [r]
      split_ifs
      · exact continuous_const
      · exact (continuous_const.inner f.continuous).sub ((hQ.continuous j).inner (v n).continuous)
    have hdsupp : ∀ t, cut b (Fn m) (d t) = d t := fun t => eq_of_inner_eq (b := b) fun j => by
      rw [inner_cut]
      split_ifs with hj
      · rfl
      · simp [hd', inner_sub_right, hzero m j hj, hzero n j (fun h => hj (hmono hnm h))]
    have hdd : ∀ j ∈ Fn m, ∀ t, HasDerivAt (fun s => ⟪b j, d s⟫)
        (r j t - lam j * ⟪b j, d t⟫ - ⟪Q t j, d t⟫) t := fun j hj t => by
      simp only [hd', BoundedContinuousFunction.coe_sub, Pi.sub_apply, inner_sub_right, r]
      by_cases hjn : j ∈ Fn n
      · exact ((hd m j hj t).sub (hd n j hjn t)).congr_deriv (by rw [if_pos hjn]; ring)
      · have h0 : (fun s => ⟪b j, v n s⟫) = fun _ => 0 := funext (hzero n j hjn)
        exact ((hd m j hj t).sub (h0 ▸ hasDerivAt_const t (0 : ℝ))).congr_deriv (by
          rw [if_neg hjn, hzero n j hjn t]; ring)
    have hr : ∀ t, ∑ j ∈ Fn m, (r j t / lam j) ^ 2 ≤
        2 / (n : ℝ) ^ 2 * ‖f‖ ^ 2 +
          2 / (n : ℝ) ^ 2 * ε ^ 2 * ∑ i ∈ Fn n, (lam i * ⟪b i, v n t⟫) ^ 2 := by
      intro t
      have hterm : ∀ j, (r j t / lam j) ^ 2 ≤
          2 / (n : ℝ) ^ 2 * (⟪b j, f t⟫ ^ 2 + ⟪Q t j, v n t⟫ ^ 2) := fun j => by
        simp only [r]
        split_ifs with hj
        · rw [zero_div, zero_pow two_ne_zero]
          positivity
        · rw [div_pow, ← sq_abs (lam j), div_mul_eq_mul_div]
          refine div_le_div₀ (by positivity) ?_ (by positivity)
            (pow_le_pow_left₀ hn0.le (hFn' n j hj) 2)
          nlinarith [sq_nonneg (⟪b j, f t⟫ + ⟪Q t j, v n t⟫)]
      refine (Finset.sum_le_sum fun j _ => hterm j).trans ?_
      rw [← Finset.mul_sum, Finset.sum_add_distrib, mul_add, mul_assoc _ (ε ^ 2)]
      gcongr
      · exact (sum_inner_sq_le _ _).trans
          (pow_le_pow_left₀ (norm_nonneg _) (f.norm_coe_le_norm t) 2)
      · simpa only [hsupp n t] using hQ.sum_inner_cut_le t (Fn n) (Fn m) (v n t)
    have h := (sum_energy_le (F := Fn m) (lam := lam) (c := fun j t => ⟪b j, d t⟫ / lam j)
      (g := fun j t => r j t / lam j) (q := fun j t => ⟪Q t j, d t⟫ / lam j) (ε := ε)
      (C := ‖d‖ / μ) (D := 2 * (6 * ‖f‖ ^ 2 / μ) / (n : ℝ) ^ 2) (t₀ := t₀) hσ
      (fun j _ => by linarith [hlam j])
      (fun j hj t => ((hdd j hj t).div_const (lam j)).congr_deriv (by field_simp [hk0 j]; ring))
      (fun j _ => (hrc j).div_const _)
      (fun j _ => ((hQ.continuous j).inner d.continuous).div_const _)
      (fun j _ t => by
        rw [abs_div]
        exact div_le_div₀ (norm_nonneg d) ((abs_inner_le j _).trans (d.norm_coe_le_norm t))
          hμ (hlam j))
      (by linarith [sq_nonneg ε]) (fun t => ?_) fun p q hpq => ?_).2
    · simp only [mul_div_assoc'] at h ⊢
      have h1 : |lam k| * (⟪b k, d t₀⟫ / lam k) ^ 2 ≤
          exp (μ / 2) * (16 * (2 * (6 * ‖f‖ ^ 2 / μ) / (n : ℝ) ^ 2)) := by
        refine (Finset.single_le_sum (f := fun j => |lam j| * (⟪b j, d t₀⟫ / lam j) ^ 2)
          (fun j _ => by positivity) hk).trans ?_
        have h2 := mul_le_mul_of_nonneg_left h (exp_pos (μ / 2)).le
        rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul] at h2
        exact h2.trans_eq (by ring)
      rw [show ⟪b k, v m t₀⟫ - ⟪b k, v n t₀⟫ = ⟪b k, d t₀⟫ by simp [hd', inner_sub_right]]
      calc ⟪b k, d t₀⟫ ^ 2 = |lam k| * (|lam k| * (⟪b k, d t₀⟫ / lam k) ^ 2) := by
            rw [← mul_assoc, abs_mul_abs_self, div_pow]
            field_simp [hk0 k]
        _ ≤ _ := (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans_eq (by rw [hE']; ring)
    · refine (hQ.sum_inner_div_sq_le hk0 t (Fn m) (d t)).trans_eq ?_
      rw [norm_sq_eq_sum_of_cut (hdsupp t)]
      simp only [mul_div_cancel₀ _ (hk0 _)]
    · have hw := continuous_energyWeight (μ / 2) t₀
      have hfc : Continuous fun t => ∑ i ∈ Fn n, (lam i * ⟪b i, v n t⟫) ^ 2 :=
        continuous_finsetSum _ fun i _ =>
          (continuous_const.mul (continuous_const.inner (v n).continuous)).pow 2
      refine (intervalIntegral.integral_mono_on hpq
        ((hw.mul (continuous_finsetSum _ fun j _ => ((hrc j).div_const _).pow 2)).intervalIntegrable
          _ _) ?_ fun t _ => (mul_le_mul_of_nonneg_left (hr t)
            (energyWeight_pos _ _ t).le).trans_eq
              (show _ = 2 / (n : ℝ) ^ 2 * ‖f‖ ^ 2 * energyWeight (μ / 2) t₀ t +
                2 / (n : ℝ) ^ 2 * ε ^ 2 * (energyWeight (μ / 2) t₀ t *
                  ∑ i ∈ Fn n, (lam i * ⟪b i, v n t⟫) ^ 2) by ring)).trans ?_
      · exact ((continuous_const.mul hw).add
          (continuous_const.mul (hw.mul hfc))).intervalIntegrable _ _
      have hwa : Continuous fun t => 2 / (n : ℝ) ^ 2 * ‖f‖ ^ 2 * energyWeight (μ / 2) t₀ t :=
        continuous_const.mul hw
      have hwb : Continuous fun t => 2 / (n : ℝ) ^ 2 * ε ^ 2 * (energyWeight (μ / 2) t₀ t *
          ∑ i ∈ Fn n, (lam i * ⟪b i, v n t⟫) ^ 2) := continuous_const.mul (hw.mul hfc)
      rw [intervalIntegral.integral_add (hwa.intervalIntegrable _ _)
        (hwb.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      refine (add_le_add (mul_le_mul_of_nonneg_left (integral_energyWeight_le hσ hpq)
        (by positivity))
        (mul_le_mul_of_nonneg_left ((hen n t₀).1 p q hpq) (by positivity))).trans ?_
      have h3 : (0 : ℝ) ≤ ‖f‖ ^ 2 / μ / (n : ℝ) ^ 2 := by positivity
      have h4 : 2 / (n : ℝ) ^ 2 * ‖f‖ ^ 2 * (2 / (μ / 2)) +
          2 / (n : ℝ) ^ 2 * ε ^ 2 * (32 * ‖f‖ ^ 2 / μ) =
            (8 + 64 * ε ^ 2) * (‖f‖ ^ 2 / μ / (n : ℝ) ^ 2) := by ring
      rw [h4, show 2 * (6 * ‖f‖ ^ 2 / μ) / (n : ℝ) ^ 2 =
        12 * (‖f‖ ^ 2 / μ / (n : ℝ) ^ 2) by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) h3
  -- uniform convergence
  have hcauchy : CauchySeq v := Metric.cauchySeq_iff'.2 fun δ hδ => by
    obtain ⟨M, hM⟩ := exists_nat_gt (max 0 (E / (δ / 4) ^ 2))
    have hM0 : (0 : ℝ) < M := (le_max_left _ _).trans_lt hM
    have hMδ : √(E / M) ≤ δ / 4 := by
      rw [sqrt_le_left (by positivity), div_le_iff₀ hM0]
      have := (le_max_right (0 : ℝ) _).trans_lt hM
      rw [div_lt_iff₀ (by positivity)] at this
      linarith
    have hlim : Tendsto (fun n : ℕ => ∑ k ∈ Fn M, √(|lam k| * (E' / (n : ℝ) ^ 2))) atTop
        (𝓝 0) := by
      have h : Tendsto (fun n : ℕ => E' / (n : ℝ) ^ 2) atTop (𝓝 0) := tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
      simpa using tendsto_finsetSum (Fn M) fun k _ =>
        (h.const_mul |lam k|).sqrt
    obtain ⟨N, hN, hN0⟩ := ((hlim.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < δ / 4))).and
      (eventually_gt_atTop 0)).exists
    refine ⟨N, fun n hn => lt_of_le_of_lt
      ((BoundedContinuousFunction.dist_le (by positivity : (0 : ℝ) ≤ 3 * δ / 4)).2 fun t => ?_)
      (by linarith)⟩
    rw [dist_eq_norm]
    have hlow : ‖cut b (Fn M) (v n t) - cut b (Fn M) (v N t)‖ ≤ δ / 4 := by
      rw [cut_apply, cut_apply, ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => ?_).trans hN.le)
      rw [← sub_smul, norm_smul, b.orthonormal.1 k, mul_one, Real.norm_eq_abs]
      exact abs_le_sqrt (hdiff N n hN0 hn k t)
    have hh : ∀ j, ‖v j t - cut b (Fn M) (v j t)‖ ≤ δ / 4 := fun j =>
      (norm_sub_cut_le_of_energy hM0 _ (hFn' M) (hsumE j t)).trans hMδ
    calc ‖v n t - v N t‖ = ‖(v n t - cut b (Fn M) (v n t)) - (v N t - cut b (Fn M) (v N t)) +
          (cut b (Fn M) (v n t) - cut b (Fn M) (v N t))‖ := by abel_nf
      _ ≤ _ := by
        refine (norm_add_le _ _).trans ((add_le_add
          ((norm_sub_le _ _).trans (add_le_add (hh n) (hh N))) hlow).trans_eq ?_)
        ring
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hut : ∀ t, Tendsto (fun n => v n t) atTop (𝓝 (u t)) := fun t =>
    ((BoundedContinuousFunction.evalCLM ℝ t).continuous.tendsto u).comp hu
  refine ⟨u, fun k t => ?_, fun t G => le_of_tendsto'
    (tendsto_finsetSum _ fun k _ => (((tendsto_const_nhds.inner (hut t)).pow 2).const_mul _))
    fun n => hsumE n t G⟩
  have hkn : ∀ᶠ n in atTop, k ∈ Fn n := (hFn.eventually (eventually_ge_atTop {k})).mono
    fun n hn => hn (Finset.mem_singleton_self k)
  have huni : TendstoUniformly
      (fun n s => ⟪b k, f s⟫ - lam k * ⟪b k, v n s⟫ - ⟪Q s k, v n s⟫)
      (fun s => ⟪b k, f s⟫ - lam k * ⟪b k, u s⟫ - ⟪Q s k, u s⟫) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro η hη
    have hz : Tendsto (fun n => (|lam k| + |ε * lam k|) * dist (v n) u) atTop (𝓝 0) := by
      simpa using (tendsto_iff_dist_tendsto_zero.1 hu).const_mul (|lam k| + |ε * lam k|)
    filter_upwards [hz.eventually (Iio_mem_nhds hη)] with n hn s
    refine lt_of_le_of_lt ?_ hn
    have hsn : ‖v n s - u s‖ ≤ dist (v n) u := by
      rw [← dist_eq_norm]
      exact BoundedContinuousFunction.dist_coe_le_dist s
    rw [Real.dist_eq, add_mul]
    calc _ = |lam k * ⟪b k, v n s - u s⟫ + ⟪Q s k, v n s - u s⟫| := by
          rw [inner_sub_right, inner_sub_right]; ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add
          (by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left ((abs_inner_le k _).trans hsn) (abs_nonneg _))
          ((abs_real_inner_le_norm _ _).trans
            (mul_le_mul (hQ.norm_le s k) hsn (norm_nonneg _) (abs_nonneg _))))
  exact hasDerivAt_of_tendstoUniformly huni (hkn.mono fun n hn s => hd n k hn s)
    (fun s => tendsto_const_nhds.inner (hut s)) t

include hQ hε hμ hlam hfin in
/-- **The operator of solutions**, finite dimensional and Lipschitz in time up to small errors. -/
theorem exists_varyingGreen :
    ∃ G : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H), (∀ f : ℝ →ᵇ H, IsVaryingSolution b lam Q f (G f)) ∧
      (∀ v : ℝ →ᵇ H, IsVaryingSolution b lam Q 0 v → v = 0) ∧
      ∀ δ > 0, ∃ (W : Submodule ℝ H) (L : ℝ) (G₀ : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)),
        FiniteDimensional ℝ W ∧ (∀ f t, G₀ f t ∈ W) ∧ ‖G - G₀‖ ≤ δ ∧
          ∀ f s t, ‖G₀ f t - G₀ f s‖ ≤ L * ‖f‖ * |t - s| := by
  choose g hg hgE using exists_varyingSolution hQ hε hμ hlam hfin
  have huniq : ∀ v : ℝ →ᵇ H, IsVaryingSolution b lam Q 0 v → v = 0 := fun v hv =>
    hv.eq_zero hQ hε hμ hlam hfin
  have hext : ∀ {f : ℝ →ᵇ H} {u u' : ℝ →ᵇ H}, IsVaryingSolution b lam Q f u →
      IsVaryingSolution b lam Q f u' → u = u' := fun {f u u'} h h' => by
    refine sub_eq_zero.1 (huniq _ ?_)
    have := h.add (h'.smul (-1))
    simpa [← sub_eq_add_neg] using this
  set K := exp (μ / 2) * (64 / μ) with hK
  have hgE' : ∀ f t G, ∑ k ∈ G, |lam k| * ⟪b k, g f t⟫ ^ 2 ≤ K * ‖f‖ ^ 2 := fun f t G =>
    (hgE f t G).trans_eq (by rw [hK]; ring)
  have hsmall : ∀ {N}, 0 < N → ∀ {F : Finset ι}, (∀ k ∉ F, N ≤ |lam k|) → ∀ f t,
      ‖g f t - cut b F (g f t)‖ ≤ √(K / N) * ‖f‖ := fun {N} hN {F} hF f t => by
    refine (norm_sub_cut_le_of_energy hN F hF (hgE' f t)).trans_eq ?_
    rw [mul_div_right_comm, sqrt_mul (by positivity), sqrt_sq (norm_nonneg f)]
  have hgb : ∀ f, ‖g f‖ ≤ √(K / μ) * ‖f‖ := fun f =>
    (BoundedContinuousFunction.norm_le (by positivity)).2 fun t => by
      simpa [cut] using hsmall hμ (F := ∅) (fun k _ => hlam k) f t
  let G : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H) := LinearMap.mkContinuous
    { toFun := g
      map_add' := fun f f' => hext (hg _) ((hg f).add (hg f'))
      map_smul' := fun c f => hext (hg _) ((hg f).smul c) } (√(K / μ)) hgb
  refine ⟨G, hg, huniq, fun δ hδ => ?_⟩
  obtain ⟨F, hF⟩ := hfin (max 1 (K / δ ^ 2))
  set P : ℝ →ᵇ (H →L[ℝ] H) := BoundedContinuousFunction.const ℝ (cut b F)
  refine ⟨Submodule.span ℝ (b '' F),
    ∑ k ∈ F, (1 + |lam k| * √(K / μ) + |ε * lam k| * √(K / μ)), (mulOp P).comp G,
    FiniteDimensional.span_of_finite ℝ (F.finite_toSet.image _), fun f t => ?_, ?_,
    fun f s t => ?_⟩
  · simp only [ContinuousLinearMap.comp_apply, mulOp_apply, P,
      BoundedContinuousFunction.const_apply, cut_apply]
    exact Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨k, hk, rfl⟩)
  · refine ContinuousLinearMap.opNorm_le_bound _ hδ.le fun f => ?_
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun t => ?_
    refine (hsmall (zero_lt_one.trans_le (le_max_left _ _)) hF f t).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg f))
    rw [sqrt_le_left hδ.le, div_le_iff₀ (zero_lt_one.trans_le (le_max_left _ _))]
    calc K = δ ^ 2 * (K / δ ^ 2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  · show ‖cut b F (g f t) - cut b F (g f s)‖ ≤ _
    rw [cut_apply, cut_apply, ← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [← sub_smul, norm_smul, b.orthonormal.1 k, mul_one, ← Real.norm_eq_abs (t - s)]
    refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ => (hg f k x).hasDerivWithinAt) (fun x _ => ?_) convex_univ (mem_univ s)
        (mem_univ t)
    have hv := ((g f).norm_coe_le_norm x).trans (hgb f)
    refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
    simp only [Real.norm_eq_abs, abs_mul]
    rw [add_mul, add_mul, one_mul, mul_assoc, mul_assoc, ← abs_mul ε]
    exact add_le_add (add_le_add ((abs_inner_le k _).trans (f.norm_coe_le_norm x))
      (mul_le_mul_of_nonneg_left ((abs_inner_le k _).trans hv) (abs_nonneg _)))
      ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hQ.norm_le x k) hv (norm_nonneg _) (abs_nonneg _)))

end Existence

end FarTopology.InstantonClosed.Cylinder
