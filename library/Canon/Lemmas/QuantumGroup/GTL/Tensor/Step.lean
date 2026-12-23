/-
The step of the difference equation of the commutative R-matrix and the currents.
-/
import Canon.Lemmas.QuantumGroup.GTL.Tensor.Descend
import Canon.Lemmas.QuantumGroup.GTL.Tensor.PairCommutator
import Canon.Lemmas.QuantumGroup.GTL.Tensor.PairValue
import Canon.Lemmas.QuantumGroup.GTL.Tensor.Slot
import Canon.Lemmas.QuantumGroup.GTL.Tensor.StepContraction
import Canon.Lemmas.QuantumGroup.GTL.Tensor.StepLog
import Canon.Lemmas.QuantumGroup.GTL.Tensor.StepMoves

/-!
# The step and the currents

`RepPair.step` is `A(z)⁻¹` for the sign `+` and `A(z - l ħ)` for `-`, with `A` the rational
function with logarithm `RepPair.stepLog` at infinity; the R-matrices are the products over `± l ħ`
of its translates and the twist is their regularised product.  Its logarithm has commutators with
the currents of either factor given by differences of the logarithms of `RepPair.slotMult`.

## Main results

* `QuantumGroup.GTL.RepPair.exists_isStep`
* `QuantumGroup.GTL.RepPair.eventually_moves`: the R-matrix and the twist move past the currents
  by the multipliers and their regularised products.
-/

noncomputable section

open Filter Topology Finset Bornology

namespace QuantumGroup.GTL

open Yangian

universe u

variable {I : Type u} {C : CartanDatum I} {ħ : ℂ} {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
  (π : RepPair C ħ R) (l : ℕ) (c : I → I → LaurentPolynomial ℤ)

variable (ħ) in
/-- The step `± l ħ` of the solution of sign `σ`. -/
def stepShift (σ : Bool) : ℂ :=
  sgn σ * (l * ħ)

variable [Fintype I]

/-- `A(z)⁻¹` for the sign `+` and `A(z - l ħ)` for `-`. -/
def RepPair.step (σ : Bool) (z : ℂ) : π.cartan :=
  if σ then ratExpVal (-π.stepLog l c) z else ratExpVal (π.stepLog l c) (z - l * ħ)

/-- The residue at infinity of the logarithm of the solutions. -/
def RepPair.stepResidue : π.cartan :=
  -((l * ħ : ℂ)⁻¹ • π.stepLog l c 2)

/-- The solution of sign `σ` of the difference equation: the R-matrix. -/
def RepPair.rMatrix (σ : Bool) (s : ℂ) : π.cartan :=
  stepSolution (π.step l c σ) (stepShift ħ l σ) s

/-- The twist of sign `σ`. -/
def RepPair.twistElt (σ : Bool) (s : ℂ) : π.cartan :=
  regStepSolution (π.step l c σ) (stepShift ħ l σ) (π.stepResidue l c) s

/-- The logarithm of `A` as a sum of pairings. -/
def RepPair.stepSum (w : ℂ) : π.cartan :=
  ∑ i, ∑ j, ∑ r ∈ (c i j).coeff.support, ((c i j).coeff r : ℂ) •
    pairValue (π.log true i) (π.log false j) (w + ((l : ℂ) + r) * ħ / 2)

/-- The logarithm of the inverse of the step near infinity. -/
def RepPair.stepVal (σ : Bool) (z : ℂ) : π.cartan :=
  if σ then π.stepSum l c z else -π.stepSum l c (z - l * ħ)

variable {π l c} [FiniteDimensional ℂ R] {P : Bool → I → Finset ℂ} {K : ℕ}

/-- All coefficients of the logarithms have one geometric bound. -/
theorem RepPair.exists_log_bound (h : ∀ b, IsPoleBound (π.rep b) (P b) K) :
    ∃ r D : ℝ, 0 < r ∧ ∀ b i q, ‖π.log b i q‖ ≤ D * r ^ q := by
  choose r D hr ht _ using fun x : Bool × I => RepPair.exists_slotLog h x.1 x.2
  refine ⟨1 + ∑ x, r x, ∑ x, D x, by
    have := sum_nonneg fun x (_ : x ∈ univ) => (hr x).le
    linarith, fun b i q => (ht (b, i) q).trans ?_⟩
  have hD : ∀ x, 0 ≤ D x := fun x => nonneg_of_norm_le_mul_pow (ht x)
  refine mul_le_mul (single_le_sum (fun x _ => hD x) (mem_univ (b, i)))
    (pow_le_pow_left₀ (hr _).le ?_ q) (pow_nonneg (hr _).le q) (sum_nonneg fun x _ => hD x)
  linarith [single_le_sum (fun x _ => (hr x).le) (mem_univ (b, i))]

omit [FiniteDimensional ℂ R] in
/-- Translating the square of the variable costs a term of third order. -/
theorem norm_inv_sq_sub_le {δ z : ℂ} (hz : 2 * ‖δ‖ ≤ ‖z‖) (hz0 : z ≠ 0) :
    ‖(z ^ 2)⁻¹ - ((z + δ) ^ 2)⁻¹‖ ≤ 12 * ‖δ‖ / ‖z‖ ^ 3 := by
  have h0 : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have h1 : ‖z‖ / 2 ≤ ‖z + δ‖ := by
    have := norm_sub_norm_le z (-δ)
    rw [sub_neg_eq_add, norm_neg] at this
    linarith
  have h2 : z + δ ≠ 0 := norm_pos_iff.1 (by linarith)
  have e : (z ^ 2)⁻¹ - ((z + δ) ^ 2)⁻¹ = δ * (2 * z + δ) / (z ^ 2 * (z + δ) ^ 2) := by
    field_simp
    ring
  rw [e, norm_div, norm_mul, norm_mul, norm_pow, norm_pow]
  have h3 : ‖2 * z + δ‖ ≤ 3 * ‖z‖ := by
    have := norm_add_le (2 * z) δ
    rw [norm_mul, RCLike.norm_ofNat] at this
    linarith [norm_nonneg δ]
  calc ‖δ‖ * ‖2 * z + δ‖ / (‖z‖ ^ 2 * ‖z + δ‖ ^ 2)
      ≤ ‖δ‖ * (3 * ‖z‖) / (‖z‖ ^ 2 * (‖z‖ / 2) ^ 2) := by gcongr
    _ = _ := by field_simp; ring

/-- **The series of the logarithm of `A` and its leading term.** -/
theorem RepPair.exists_stepSum (h : ∀ b, IsPoleBound (π.rep b) (P b) K) :
    ∃ Y B : ℝ, ∀ z : ℂ, Y < ‖z‖ → AnalyticAt ℂ (π.stepSum l c) z ∧
      HasSum (fun m => (z ^ (m + 1))⁻¹ • π.stepLog l c (m + 1)) (π.stepSum l c z) ∧
      ‖π.stepSum l c z - (z ^ 2)⁻¹ • π.stepLog l c 2‖ ≤ B * (‖z‖ ^ 3)⁻¹ := by
  classical
  obtain ⟨r, D, hr, ht⟩ := RepPair.exists_log_bound h
  choose C₀ Y₀ hC₀ using fun x : I × I =>
    exists_norm_pairValue_add_le hr (ht true x.1) (ht false x.2)
  set δ : ℤ → ℂ := fun n => ((l : ℂ) + n) * ħ / 2
  set T : Finset (I × I × ℤ) :=
    univ.biUnion fun i => univ.biUnion fun j => (c i j).coeff.support.image fun n => (i, j, n)
  have hT : ∀ {i j n}, n ∈ (c i j).coeff.support → (i, j, n) ∈ T := fun {i j n} hn =>
    mem_biUnion.2 ⟨i, mem_univ i, mem_biUnion.2 ⟨j, mem_univ j, mem_image_of_mem _ hn⟩⟩
  set Y : ℝ := 32 * r + 1 + ∑ x ∈ T, (4 * ‖δ x.2.2‖ + 2 * |Y₀ (x.1, x.2.1)|)
  set B₁ : I × I × ℤ → ℝ := fun x => 8 * |C₀ (x.1, x.2.1)| +
    12 * ‖δ x.2.2‖ * ‖π.log true x.1 0 * π.log false x.2.1 0‖
  refine ⟨Y, ∑ i, ∑ j, ∑ n ∈ (c i j).coeff.support, |((c i j).coeff n : ℝ)| * B₁ (i, j, n),
    fun z hz => ?_⟩
  have hsmall : ∀ {i j n}, n ∈ (c i j).coeff.support →
      32 * r + 1 + 4 * ‖δ n‖ + 2 * |Y₀ (i, j)| < ‖z‖ := fun {i j n} hn => by
    have := single_le_sum (f := fun x : I × I × ℤ => 4 * ‖δ x.2.2‖ + 2 * |Y₀ (x.1, x.2.1)|)
      (fun _ _ => by positivity) (hT hn)
    linarith
  have hfar : ∀ {i j n}, n ∈ (c i j).coeff.support → ‖z‖ / 2 ≤ ‖z + δ n‖ := fun {i j n} hn => by
    have := norm_sub_norm_le z (-δ n)
    rw [sub_neg_eq_add, norm_neg] at this
    linarith [hsmall hn, abs_nonneg (Y₀ (i, j)), norm_nonneg (δ n)]
  refine ⟨?_, ?_, ?_⟩
  · refine Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ =>
      Finset.analyticAt_fun_sum _ fun n hn => AnalyticAt.fun_const_smul ?_
    exact (analyticAt_pairValue hr (ht true i) (ht false j)
      (by linarith [hfar hn, hsmall hn, abs_nonneg (Y₀ (i, j)), norm_nonneg (δ n)])).comp_of_eq
      (f := fun z : ℂ => z + δ n) (by fun_prop) rfl
  · simp only [RepPair.stepLog, RepPair.stepSum, smul_sum]
    refine hasSum_sum fun i _ => hasSum_sum fun j _ => hasSum_sum fun n hn => ?_
    simp only [smul_comm _ ((c i j).coeff n : ℂ)]
    exact (hasSum_pairCoeff hr.le (ht true i) (ht false j)
      (by linarith [hsmall hn, abs_nonneg (Y₀ (i, j)), norm_nonneg (δ n)])
      (by linarith [hsmall hn, abs_nonneg (Y₀ (i, j)), norm_nonneg (δ n)])).const_smul _
  · simp only [RepPair.stepLog, RepPair.stepSum, smul_sum, ← sum_sub_distrib, sum_mul]
    refine norm_sum_le_of_le _ fun i _ => norm_sum_le_of_le _ fun j _ =>
      norm_sum_le_of_le _ fun n hn => ?_
    rw [smul_comm _ ((c i j).coeff n : ℂ), ← smul_sub, norm_smul, Complex.norm_intCast, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h2 : pairCoeff (δ n) (π.log true i) (π.log false j) 2 =
        -(π.log true i 0 * π.log false j 0) := by
      rw [pairCoeff_eq_sum_pairDiag, Nat.antidiagonal_zero, sum_singleton, pairDiag_zero]
      simp
    rw [h2, smul_neg, sub_neg_eq_add]
    set u := π.log true i 0 * π.log false j 0
    have hy := hC₀ (i, j) (z + δ n)
      (by linarith [hfar hn, hsmall hn, le_abs_self (Y₀ (i, j)), norm_nonneg (δ n)])
    have hz0 : 0 < ‖z‖ := by linarith [hsmall hn, abs_nonneg (Y₀ (i, j)), norm_nonneg (δ n)]
    have hsq := norm_inv_sq_sub_le (δ := δ n) (z := z)
      (by linarith [hsmall hn, abs_nonneg (Y₀ (i, j)), norm_nonneg (δ n)]) (norm_pos_iff.1 hz0)
    rw [show pairValue (π.log true i) (π.log false j) (z + δ n) + (z ^ 2)⁻¹ • u =
        (pairValue (π.log true i) (π.log false j) (z + δ n) + ((z + δ n) ^ 2)⁻¹ • u) +
          ((z ^ 2)⁻¹ - ((z + δ n) ^ 2)⁻¹) • u by module]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul]
    refine (add_le_add hy (mul_le_mul_of_nonneg_right hsq (norm_nonneg _))).trans ?_
    have h8 : C₀ (i, j) / ‖z + δ n‖ ^ 3 ≤ 8 * |C₀ (i, j)| / ‖z‖ ^ 3 := by
      refine (div_le_div_of_nonneg_right (le_abs_self _) (by positivity)).trans ?_
      rw [show 8 * |C₀ (i, j)| / ‖z‖ ^ 3 = |C₀ (i, j)| / (‖z‖ / 2) ^ 3 by field_simp; ring]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
        (pow_le_pow_left₀ (by positivity) (hfar hn) 3)
    refine (add_le_add h8 le_rfl).trans_eq ?_
    simp only [B₁]
    ring

omit [FiniteDimensional ℂ R] in
/-- The residues at infinity of both signs agree. -/
theorem RepPair.neg_inv_smul_stepLog (σ : Bool) :
    -((stepShift ħ l σ)⁻¹ • sgn σ • π.stepLog l c 2) = π.stepResidue l c := by
  rw [RepPair.stepResidue, stepShift, smul_smul]
  congr 2
  cases σ <;> simp [sgn]

/-- **The step is a step**, with the logarithm `RepPair.stepVal`. -/
theorem RepPair.exists_isStep (h : ∀ b, IsPoleBound (π.rep b) (P b) K) (σ : Bool) :
    ∃ F : Finset ℂ,
      IsStep (π.step l c σ) (π.stepVal l c σ) (sgn σ • π.stepLog l c 2) F := by
  classical
  have hrat := RepPair.isRationalExp_stepLog h l c
  obtain ⟨Y, B, hY⟩ := RepPair.exists_stepSum (l := l) (c := c) h
  cases σ with
  | true =>
    obtain ⟨F, hF⟩ := hrat.neg.exists_finset_isUnit_ratExpVal
    obtain ⟨r, hr⟩ := hrat.neg.ratExpVal_eq_exp
    refine ⟨F, hrat.neg.meromorphicAt_ratExpVal, fun z hz => (hF z hz).1, fun z hz => (hF z hz).2,
      max (max r Y) (∑ f ∈ F, ‖f‖), B, fun z hz => ?_⟩
    simp only [max_lt_iff] at hz
    obtain ⟨ha, hs, hb⟩ := hY z hz.1.2
    refine ⟨fun hm => absurd (single_le_sum (fun f _ => norm_nonneg f) hm) (not_le.2 hz.2), ha,
      ?_, ?_⟩
    · simp only [RepPair.step, RepPair.stepVal, if_true]
      rw [hr z hz.1.1]
      simp [tsum_neg, hs.tsum_eq]
    · simpa [RepPair.stepVal, sgn] using hb
  | false =>
    obtain ⟨F, hF⟩ := hrat.exists_finset_isUnit_ratExpVal
    obtain ⟨r, hr⟩ := hrat.ratExpVal_eq_exp
    set o : ℂ := l * ħ
    set e₂ := π.stepLog l c 2
    have hsub : AnalyticAt ℂ (fun z : ℂ => z - o) 0 := by fun_prop
    refine ⟨F.image (· + o), fun z => ?_, fun z hz => ?_, fun z hz => ?_,
      max (max r Y) (∑ f ∈ F, ‖f‖) + 4 * ‖o‖ + 1, 8 * |B| + 12 * ‖o‖ * ‖e₂‖, fun z hz => ?_⟩
    · exact (hrat.meromorphicAt_ratExpVal _).comp_analyticAt
        (g := fun z : ℂ => z - o) (by fun_prop)
    · exact ((hF _ fun hm => hz (mem_image.2 ⟨_, hm, sub_add_cancel z o⟩)).1).comp_of_eq
        (f := fun z : ℂ => z - o) (by fun_prop) rfl
    · exact (hF _ fun hm => hz (mem_image.2 ⟨_, hm, sub_add_cancel z o⟩)).2
    have hzo : max (max r Y) (∑ f ∈ F, ‖f‖) < ‖z - o‖ := by
      linarith [norm_sub_norm_le z o, norm_nonneg o]
    simp only [max_lt_iff] at hzo
    obtain ⟨ha, hs, hb⟩ := hY (z - o) hzo.1.2
    refine ⟨fun hm => ?_, ?_, ?_, ?_⟩
    · obtain ⟨f, hf, rfl⟩ := mem_image.1 hm
      rw [add_sub_cancel_right] at hzo
      exact absurd (single_le_sum (fun f _ => norm_nonneg f) hf) (not_le.2 hzo.2)
    · exact (ha.comp_of_eq (f := fun z : ℂ => z - o) (by fun_prop) rfl).neg
    · simp only [RepPair.step, RepPair.stepVal, Bool.false_eq_true, if_false, neg_neg]
      rw [hr _ hzo.1.1, hs.tsum_eq]
    · have hmax : 0 ≤ max (max r Y) (∑ f ∈ F, ‖f‖) :=
        le_max_of_le_right (sum_nonneg fun f _ => norm_nonneg f)
      have hz0 : 0 < ‖z‖ := by linarith [norm_nonneg o]
      have hzh : ‖z‖ / 2 ≤ ‖z - o‖ := by linarith [norm_sub_norm_le z o, norm_nonneg o]
      have hsq := norm_inv_sq_sub_le (δ := -o) (z := z)
        (by rw [norm_neg]; linarith [norm_nonneg o]) (norm_pos_iff.1 hz0)
      rw [← sub_eq_add_neg, norm_neg] at hsq
      change ‖-π.stepSum l c (z - o) - (z ^ 2)⁻¹ • sgn false • e₂‖ ≤ _
      rw [show -π.stepSum l c (z - o) - (z ^ 2)⁻¹ • sgn false • e₂ =
          -(π.stepSum l c (z - o) - ((z - o) ^ 2)⁻¹ • e₂) +
            ((z ^ 2)⁻¹ - ((z - o) ^ 2)⁻¹) • e₂ by
        simp only [sgn, Bool.false_eq_true, if_false]; module]
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg, norm_smul]
      refine (add_le_add hb (mul_le_mul_of_nonneg_right hsq (norm_nonneg _))).trans ?_
      have h8 : B * (‖z - o‖ ^ 3)⁻¹ ≤ 8 * |B| / ‖z‖ ^ 3 := by
        refine (mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity)).trans ?_
        rw [show 8 * |B| / ‖z‖ ^ 3 = |B| * ((‖z‖ / 2) ^ 3)⁻¹ by field_simp; ring]
        exact mul_le_mul_of_nonneg_left
          (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hzh 3)) (abs_nonneg _)
      refine (add_le_add h8 le_rfl).trans_eq ?_
      ring

/-! ### The commutators with the currents -/

omit [Fintype I] in
/-- **The commutator of one pairing with the coefficients of a current.** -/
theorem RepPair.pairValue_commutator (h : ∀ b, IsPoleBound (π.rep b) (P b) K) {r D : ℝ}
    (hr : 0 < r) (ht : ∀ b i q, ‖π.log b i q‖ ≤ D * r ^ q) (b ε : Bool) (i j k : I) {p y : ℂ}
    (hp : p ∈ P b k) (hy : 4 * r + 4 * (‖p‖ + 1 + ‖sgn ε * shift C ħ i k‖) < ‖y‖) (n₀ : ℕ) :
    π.cartan.val (pairValue (π.log b i) (π.log (!b) j) y) *
        xPart (π.rep b) (P b) K ε k p n₀ =
      xPart (π.rep b) (P b) K ε k p n₀ *
          π.cartan.val (pairValue (π.log b i) (π.log (!b) j) y) +
        ∑ n ∈ range K, xPart (π.rep b) (P b) K ε k p (n₀ + n) *
          π.cartan.val (jet (fun z => logVal (π.log (!b) j) (y + z + sgn ε * shift C ħ i k) -
            logVal (π.log (!b) j) (y + z - sgn ε * shift C ħ i k)) p n) := by
  set β := sgn ε * shift C ħ i k
  have hy1 : 4 * r < ‖y‖ := by linarith [norm_nonneg p, norm_nonneg β]
  have hy2 : 4 * (‖p‖ + 1 + ‖β‖) < ‖y‖ := by linarith
  have hN : Tendsto (fun N : ℕ => range N ×ˢ range N) atTop atTop :=
    tendsto_atTop_finset_of_monotone (fun _ _ h => product_subset_product (range_mono h)
      (range_mono h)) fun x => ⟨x.1 + x.2 + 1, by simp⟩
  refine commutator_of_tendsto (ι := π.cartan.val)
    (x := fun n => xPart (π.rep b) (P b) K ε k p n) Metric.isOpen_ball
    (Metric.mem_ball_self one_pos) (h := fun N z => ∑ x ∈ range N ×ˢ range N,
      (pairKernel x.1 x.2 * (y ^ (x.1 + x.2 + 2))⁻¹ * (Polynomial.eval z (cPoly β x.1))) •
        π.log (!b) j x.2)
    (Λ := fun N => ∑ x ∈ range N ×ˢ range N,
      (pairKernel x.1 x.2 * (y ^ (x.1 + x.2 + 2))⁻¹) • (π.log b i x.1 * π.log (!b) j x.2))
    (fun N z _ => Finset.analyticAt_fun_sum _ fun x _ => AnalyticAt.fun_smul ?_ analyticAt_const)
    ?_ ?_ (fun N m => RepPair.sum_log_commutator (h b) ε i j k hp _ _ m) n₀
  · exact analyticAt_const.fun_mul ((cPoly β x.1).differentiable.analyticAt z)
  · refine TendstoUniformlyOn.tendstoLocallyUniformlyOn ?_
    have := tendstoUniformlyOn_cPoly_pairKernel (E := π.cartan) (b := β) hr.le (ht (!b) j)
      (K := ‖p‖ + 1) (by positivity) hy2 hy1
    refine (this.mono fun z hz => ?_).congr (Eventually.of_forall fun N z _ => by
      simp only [sum_product])
    rw [Metric.mem_ball, dist_eq_norm] at hz
    rw [mem_closedBall_zero_iff]
    linarith [norm_le_norm_add_norm_sub' z p]
  · refine Tendsto.congr (fun N => sum_congr rfl fun x _ => ?_)
      ((hasSum_pairValue hr.le (ht b i) (ht (!b) j) hy1).comp hN)
    simp only [smul_smul]

/-- **The commutators of the logarithm of `A` with the currents of either factor.** -/
theorem RepPair.exists_stepSum_commutator [DecidableEq I]
    (h : ∀ b, IsPoleBound (π.rep b) (P b) K) (hc : C.IsTCartanInverse l c) (b ε : Bool) {k : I}
    {p : ℂ} (hp : p ∈ P b k) :
    ∃ T : ℝ, ∀ w : ℂ, T < ‖w‖ → T < ‖slotDir b * p + w‖ → T < ‖slotDir b * p + w + l * ħ‖ →
      ∀ n₀, π.cartan.val (π.stepSum l c w) * xPart (π.rep b) (P b) K ε k p n₀ =
        xPart (π.rep b) (P b) K ε k p n₀ * π.cartan.val (π.stepSum l c w) +
          ∑ n ∈ range K, xPart (π.rep b) (P b) K ε k p (n₀ + n) *
            π.cartan.val (jet (fun z => π.slotLog b ε k (slotDir b * z + w + l * ħ)) p n -
              jet (fun z => π.slotLog b ε k (slotDir b * z + w)) p n) := by
  obtain ⟨r, D, hr, ht⟩ := RepPair.exists_log_bound h
  set μ := slotDir b
  set δ : ℤ → ℂ := fun n => ((l : ℂ) + n) * ħ / 2
  set Mδ : ℝ := ∑ i, ∑ j, ∑ n ∈ (c i j).coeff.support, ‖δ n‖
  set Mβ : ℝ := ∑ i, ‖shift C ħ i k‖
  refine ⟨8 * r + 8 * (‖p‖ + 1 + Mβ) + Mδ + 1, fun w hw hw₁ hw₂ n₀ => ?_⟩
  have hMδ : 0 ≤ Mδ := by positivity
  have hμ : ∀ y : ℂ, ‖μ * y‖ = ‖y‖ := fun y => by rw [norm_mul, norm_slotDir, one_mul]
  have hδ : ∀ {i j n}, n ∈ (c i j).coeff.support → ‖δ n‖ ≤ Mδ := fun {i j n} hn =>
    le_trans (single_le_sum (f := fun n => ‖δ n‖) (fun _ _ => norm_nonneg _) hn)
      (le_trans (single_le_sum (f := fun j => ∑ n ∈ (c i j).coeff.support, ‖δ n‖)
          (fun _ _ => by positivity) (mem_univ j))
        (single_le_sum (f := fun i => ∑ j, ∑ n ∈ (c i j).coeff.support, ‖δ n‖)
          (fun _ _ => by positivity) (mem_univ i)))
  have hβ : ∀ i', ‖sgn ε * shift C ħ i' k‖ ≤ Mβ := fun i' => by
    rw [norm_mul, show ‖sgn ε‖ = 1 by cases ε <;> simp [sgn], one_mul]
    exact single_le_sum (f := fun i' => ‖shift C ħ i' k‖) (fun _ _ => norm_nonneg _) (mem_univ i')
  -- the nodes of the current's factor and of the other one
  set fst : I → I → I := fun i j => if b then i else j
  set snd : I → I → I := fun i j => if b then j else i
  set y : ℤ → ℂ := fun n => μ * (w + δ n)
  have hpair : ∀ i j n, pairValue (π.log true i) (π.log false j) (w + δ n) =
      pairValue (π.log b (fst i j)) (π.log (!b) (snd i j)) (y n) := fun i j n => by
    cases b with
    | true => simp [fst, snd, y, μ, slotDir]
    | false =>
      simp only [fst, snd, y, μ, slotDir, Bool.not_false, Bool.false_eq_true, if_false]
      rw [neg_one_mul, pairValue_neg]
  set H : I → I → ℤ → ℂ → π.cartan := fun i j n z =>
    logVal (π.log (!b) (snd i j)) (y n + z + sgn ε * shift C ħ (fst i j) k) -
      logVal (π.log (!b) (snd i j)) (y n + z - sgn ε * shift C ħ (fst i j) k)
  have hyn : ∀ {i j n}, n ∈ (c i j).coeff.support →
      8 * r + 8 * (‖p‖ + 1 + Mβ) + 1 < ‖y n‖ := fun {i j n} hn => by
    simp only [y, hμ]
    have := norm_sub_norm_le w (-δ n)
    rw [sub_neg_eq_add, norm_neg] at this
    linarith [hδ hn]
  have hH : ∀ {i j n}, n ∈ (c i j).coeff.support → AnalyticAt ℂ (H i j n) p := by
    intro i j n hn
    have hlarge : ∀ β' : ℂ, ‖β'‖ ≤ Mβ → r < ‖y n + p + β'‖ := fun β' hβ' => by
      have h1 := norm_sub_norm_le (y n) (-(p + β'))
      rw [sub_neg_eq_add, norm_neg, ← add_assoc] at h1
      linarith [norm_add_le p β', hyn hn, norm_nonneg p, norm_nonneg β']
    refine AnalyticAt.sub ?_ ?_
    · exact (analyticAt_logVal hr (ht _ _) (hlarge _ (hβ _))).comp_of_eq
        (f := fun z => y n + z + sgn ε * shift C ħ (fst i j) k) (by fun_prop) rfl
    · refine (analyticAt_logVal hr (ht _ _) (hlarge (-(sgn ε * shift C ħ (fst i j) k))
        (by rw [norm_neg]; exact hβ _))).comp_of_eq
        (f := fun z => y n + z - sgn ε * shift C ħ (fst i j) k) (by fun_prop)
        (sub_eq_add_neg _ _)
  have hsum : (fun z => ∑ i, ∑ j, ∑ n ∈ (c i j).coeff.support,
      ((c i j).coeff n : ℂ) • H i j n z) =
      fun z => π.slotLog b ε k (μ * z + w + l * ħ) - π.slotLog b ε k (μ * z + w) := by
    funext z
    simp only [RepPair.slotLog, ← smul_sub]
    cases b with
    | true =>
      refine Eq.trans ?_ ((sum_shift_left hc (fun j x => logVal (π.log false j) x) ħ (w + z) ε k
        ).trans ?_)
      · refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun n _ => ?_
        simp [H, y, δ, fst, snd, μ, slotDir, add_right_comm]
      · simp [μ, slotDir, slotSign, add_comm]
    | false =>
      refine Eq.trans ?_ ((sum_shift_right hc (fun i x => logVal (π.log true i) x) ħ (w - z) ε k
        ).trans ?_)
      · refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun n _ => ?_
        have e : -(w + δ n) + z = -(w - z + ((l : ℂ) + n) * ħ / 2) := by simp only [δ]; ring
        simp only [H, y, fst, snd, μ, slotDir, Bool.not_false, Bool.false_eq_true, if_false,
          neg_one_mul, e]
      · simp only [μ, slotDir, slotSign, Bool.not_false, Bool.false_eq_true, if_false]
        rw [neg_one_mul, neg_smul, ← smul_neg, neg_sub]
        congr 3
        ring
  have hlogv : ∀ {t : ℂ}, r < ‖μ * p + t‖ →
      AnalyticAt ℂ (fun z => π.slotLog b ε k (μ * z + t)) p := fun {t} ht' =>
    (((analyticAt_logVal hr (ht (!b) k) (by rwa [hμ])).comp_of_eq
      (f := fun y => μ * y) (by fun_prop) rfl).fun_const_smul).comp_of_eq
        (f := fun z => μ * z + t) (by fun_prop) rfl
  have hr1 : r < ‖μ * p + w‖ := by linarith [norm_nonneg p, (by positivity : 0 ≤ Mβ)]
  have hr2 : r < ‖μ * p + (w + l * ħ)‖ := by
    rw [← add_assoc]
    linarith [norm_nonneg p, (by positivity : 0 ≤ Mβ)]
  have hjet : ∀ m, jet (fun z => π.slotLog b ε k (μ * z + w + l * ħ)) p m -
      jet (fun z => π.slotLog b ε k (μ * z + w)) p m =
        ∑ i, ∑ j, ∑ n ∈ (c i j).coeff.support, ((c i j).coeff n : ℂ) • jet (H i j n) p m := by
    intro m
    rw [← jet_sub (by simpa only [add_assoc] using hlogv hr2) (hlogv hr1), ← hsum,
      jet_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ =>
        Finset.analyticAt_fun_sum _ fun n hn => (hH hn).fun_const_smul]
    refine sum_congr rfl fun i _ => ?_
    rw [jet_sum _ fun j _ => Finset.analyticAt_fun_sum _ fun n hn => (hH hn).fun_const_smul]
    refine sum_congr rfl fun j _ => ?_
    rw [jet_sum _ fun n hn => (hH hn).fun_const_smul]
    exact sum_congr rfl fun n hn => jet_smul (hH hn) _ _
  simp only [RepPair.stepSum, hjet, map_sum, map_smul, sum_mul, mul_sum, smul_mul_assoc,
    mul_smul_comm]
  rw [sum_comm (s := range K), ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := range K), ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm (s := range K), ← sum_add_distrib]
  refine sum_congr rfl fun n hn => ?_
  rw [← smul_sum, ← smul_add, hpair]
  congr 1
  exact RepPair.pairValue_commutator h hr ht b ε (fst i j) (snd i j) k hp
    (by linarith [hyn hn, hβ (fst i j), norm_nonneg p, (by positivity : 0 ≤ Mβ)]) n₀

/-- The logarithm of the step has the commutators needed to move the solutions. -/
theorem RepPair.exists_isMovedBy [DecidableEq I] (h : ∀ b, IsPoleBound (π.rep b) (P b) K)
    (hc : C.IsTCartanInverse l c) (σ b ε : Bool) {k : I} {p : ℂ} (hp : p ∈ P b k) :
    ∃ Q : Finset ℂ, IsRegular (π.slotMult P K b ε k) (sgn ε • π.log (!b) k 0) Q ∧
      IsMovedBy π.cartan.val (fun n => xPart (π.rep b) (P b) K ε k p n) K p (slotDir b)
        (stepShift ħ l σ) (π.stepVal l c σ) (π.slotLog b ε k) (π.slotMult P K b ε k) Q := by
  obtain ⟨Q, hQ, -, r, hr, hlim⟩ := RepPair.exists_slotMult h b ε k
  obtain ⟨T, hT⟩ := RepPair.exists_stepSum_commutator h hc b ε hp
  set o : ℂ := l * ħ
  refine ⟨Q, hQ, ⟨fun m hm => part_eq_zero fun _ => hm, ?_, hQ.analytic,
    max r (max T 0 + ‖o‖), fun y hy => hr y ((le_max_left _ _).trans_lt hy), hlim, ?_⟩⟩
  · cases b <;> simp [slotDir]
  intro w h0 h1 h2 n₀
  have hT' : ∀ {a : ℂ}, max r (max T 0 + ‖o‖) < ‖a‖ → T < ‖a‖ ∧ T < ‖a - o‖ := fun {a} ha => by
    have := (le_max_right r _).trans_lt ha
    constructor <;> linarith [le_max_left T 0, norm_sub_norm_le a o, norm_nonneg o]
  cases σ with
  | true =>
    have e : stepShift ħ l true = o := by simp [stepShift, sgn, o]
    simp only [e, RepPair.stepVal, if_true] at h2 ⊢
    exact hT w (hT' h0).1 (hT' h1).1 (hT' h2).1 n₀
  | false =>
    have e : stepShift ħ l false = -o := by simp [stepShift, sgn, o]
    simp only [e, RepPair.stepVal, Bool.false_eq_true, if_false] at h2 ⊢
    have := hT (w - o) (hT' h0).2 (by rw [← add_sub_assoc]; exact (hT' h1).2)
      (by rw [add_assoc, sub_add_cancel]; exact (hT' h1).1) n₀
    rw [map_neg, neg_mul, mul_neg, this, neg_add, ← sum_neg_distrib]
    congr 1
    refine sum_congr rfl fun n _ => ?_
    rw [← mul_neg, ← map_neg, neg_sub]
    congr 3 <;> congr 1 <;> refine funext fun z => congrArg _ ?_ <;> ring_nf

omit [FiniteDimensional ℂ R] in
/-- The residue of the logarithm of the solutions shifts the currents by that of the multiplier. -/
theorem RepPair.stepResidue_mul [DecidableEq I] (h : ∀ b, IsPoleBound (π.rep b) (P b) K)
    (hc : C.IsTCartanInverse l c) (hlħ : (l * ħ : ℂ) ≠ 0) (b ε : Bool) {k : I} {p : ℂ}
    (hp : p ∈ P b k) (n₀ : ℕ) :
    π.cartan.val (π.stepResidue l c) * xPart (π.rep b) (P b) K ε k p n₀ =
      xPart (π.rep b) (P b) K ε k p n₀ * π.cartan.val (π.stepResidue l c) +
        xPart (π.rep b) (P b) K ε k p n₀ * π.cartan.val (sgn ε • π.log (!b) k 0) := by
  set x := xPart (π.rep b) (P b) K ε k p n₀
  set o : ℂ := l * ħ
  have hsingle : ∀ i j, π.cartan.val (π.log b i 0 * π.log (!b) j 0) * x =
      x * π.cartan.val (π.log b i 0 * π.log (!b) j 0) +
        x * π.cartan.val ((2 * (sgn ε * shift C ħ i k)) • π.log (!b) j 0) := by
    intro i j
    have := RepPair.sum_log_commutator (h b) ε i j k hp {((0 : ℕ), (0 : ℕ))} (fun _ => 1) n₀
    simp only [sum_singleton, one_smul, one_mul] at this
    rw [this, add_right_inj]
    rcases Nat.eq_zero_or_pos K with hK | hK
    · simp [x, xPart, part_eq_zero, hK]
    have e : (fun z => (Polynomial.eval z (cPoly (sgn ε * shift C ħ i k) 0)) • π.log (!b) j 0) =
        fun _ : ℂ => (2 * (sgn ε * shift C ħ i k)) • π.log (!b) j 0 := by
      funext z
      rw [eval_cPoly]
      congr 1
      push_cast
      ring
    rw [e, sum_eq_single_of_mem 0 (mem_range.2 hK) fun n _ hn => by simp [jet_const, hn]]
    simp [x]
  have hres : π.stepResidue l c = o⁻¹ • ∑ i, ∑ j, ∑ n ∈ (c i j).coeff.support,
      ((c i j).coeff n : ℂ) • (π.log true i 0 * π.log false j 0) := by
    rw [RepPair.stepResidue, ← smul_neg]
    simp only [RepPair.stepLog, ← sum_neg_distrib, ← smul_neg]
    refine congrArg _ (sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun n _ =>
      congrArg _ ?_)
    rw [pairCoeff_eq_sum_pairDiag, Nat.antidiagonal_zero, sum_singleton, pairDiag_zero]
    simp
  set fst : I → I → I := fun i j => if b then i else j
  set snd : I → I → I := fun i j => if b then j else i
  have hprod : ∀ i j, π.log true i 0 * π.log false j 0 =
      π.log b (fst i j) 0 * π.log (!b) (snd i j) 0 := fun i j => by
    cases b <;> simp [fst, snd, mul_comm]
  have hcontract : ∑ i, ∑ j, ∑ n ∈ (c i j).coeff.support, ((c i j).coeff n : ℂ) •
      ((2 * (sgn ε * shift C ħ (fst i j) k)) • π.log (!b) (snd i j) 0) =
        o • sgn ε • π.log (!b) k 0 := by
    cases b with
    | true =>
      refine Eq.trans ?_ ((sum_shift_left hc (fun j x => x • π.log false j 0) ħ 0 ε k).trans ?_)
      · refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun n _ =>
          congrArg _ ?_
        simp only [fst, snd, if_true, Bool.not_true, ← sub_smul]
        congr 1
        ring
      · simp only [Bool.not_true, ← sub_smul, zero_add, sub_zero, smul_comm o, o]
    | false =>
      refine Eq.trans ?_ ((sum_shift_right hc (fun i x => x • π.log true i 0) ħ 0 ε k).trans ?_)
      · refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun n _ =>
          congrArg _ ?_
        simp only [fst, snd, Bool.false_eq_true, if_false, Bool.not_false, ← sub_smul]
        congr 1
        ring
      · simp only [Bool.not_false, ← sub_smul, smul_comm o, o]
        congr 2
        ring
  rw [hres]
  simp only [hprod, map_smul, map_sum, smul_mul_assoc, sum_mul, hsingle, smul_add, sum_add_distrib,
    mul_smul_comm, mul_sum]
  rw [add_right_inj]
  have := congrArg (fun a => x * π.cartan.val a) hcontract
  simp only [map_sum, map_smul, mul_sum, mul_smul_comm] at this
  rw [this, inv_smul_smul₀ hlħ]

/-- **The R-matrix and the twist move past the currents**, off a discrete set. -/
theorem RepPair.eventually_moves [DecidableEq I] (h : ∀ b, IsPoleBound (π.rep b) (P b) K)
    (hc : C.IsTCartanInverse l c) (hlħ : (l * ħ : ℂ) ≠ 0) {σ : Bool}
    (hω : ∀ t : ℝ, t ≤ 0 → stepShift ħ l σ ≠ t) :
    ∀ᶠ s in codiscrete ℂ, ∀ b ε k, ∀ p ∈ P b k,
      Moves π.cartan.val (fun n => xPart (π.rep b) (P b) K ε k p n) K p (π.rMatrix l c σ s)
          (fun z => π.slotMult P K b ε k (slotDir b * z + s)) ∧
        Moves π.cartan.val (fun n => xPart (π.rep b) (P b) K ε k p n) K p (π.twistElt l c σ s)
          fun z => regProd 1 (π.slotMult P K b ε k) (sgn ε • π.log (!b) k 0)
            (slotDir b * z + s) := by
  obtain ⟨F, hF⟩ := RepPair.exists_isStep (l := l) (c := c) h σ
  simp only [eventually_all, eventually_all_finset]
  intro b ε k p hp
  obtain ⟨Q, hQ, hm⟩ := RepPair.exists_isMovedBy h hc σ b ε hp
  have h1 : ∀ t : ℝ, t ≤ 0 → (1 : ℂ) ≠ t := fun t ht e => by
    have : (1 : ℝ) = t := by exact_mod_cast e
    linarith
  filter_upwards [stepSet_mem_codiscrete hω F, regStepSet_mem_codiscrete hω F,
    (tendsto_add_codiscrete (slotDir b * p)).eventually (stepSet_mem_codiscrete h1 Q),
    (tendsto_add_codiscrete (slotDir b * p + 1)).eventually (stepSet_mem_codiscrete h1 Q)]
    with s hs hs' hsQ hsQ'
  replace hsQ : slotDir b * p + s ∉ Q := by simpa [add_comm] using hsQ 0
  replace hsQ' : slotDir b * p + s ∈ regSet 1 Q := fun n hn => hsQ' n (by
    convert hn using 1
    ring)
  refine ⟨hm.moves_stepSolution hF hω hs hsQ, ?_⟩
  rw [RepPair.twistElt, ← RepPair.neg_inv_smul_stepLog σ]
  refine hm.moves_regStepSolution hF hω hQ (fun n₀ => ?_) hs' hsQ'
  rw [RepPair.neg_inv_smul_stepLog]
  exact RepPair.stepResidue_mul h hc hlħ b ε hp n₀

end QuantumGroup.GTL
