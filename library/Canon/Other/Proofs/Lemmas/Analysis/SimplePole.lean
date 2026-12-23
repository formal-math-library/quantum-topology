import Canon.Other.Proofs.Lemmas.FiniteType.KZ.Tangential
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Linear equations at a simple pole with non-resonant residue

For `G' = (C / t + R t) G` with `R t = ∑ t ^ j r j`, and a residue `C` for which no positive
integer is in the spectrum of the bracket with `C`, there is one series `H t = ∑ t ^ m h m` with
`H 0 = 1` such that `G t = H t t ^ C` is a solution. When `C` and the coefficients depend
holomorphically on a parameter, so does its value at every point of the disc of convergence.

## Main definitions

* `Canon.SimplePole.IsNonResonant`: the hypothesis on the residue.
* `Canon.SimplePole.holomorphicPart`: the series `H`.
* `Canon.SimplePole.solution`: the solution `H t t ^ C`.
-/

noncomputable section

open Set Filter Topology NormedSpace Finset

namespace Canon.SimplePole

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]

/-- The bracket with `C`, as a bounded operator. -/
def bracket (C : 𝔸) : 𝔸 →L[ℂ] 𝔸 :=
  ContinuousLinearMap.mul ℂ 𝔸 C - (ContinuousLinearMap.mul ℂ 𝔸).flip C

/-- The operator `m - [C, ·]` that is inverted in degree `m`. -/
def shifted (C : 𝔸) (m : ℕ) : 𝔸 →L[ℂ] 𝔸 := (m : ℂ) • 1 - bracket C

/-- No positive integer lies in the spectrum of the bracket with `C`. -/
def IsNonResonant (C : 𝔸) : Prop := ∀ m, 0 < m → IsUnit (shifted C m)

/-- The Taylor coefficients of the holomorphic part of the normalised solution. -/
def coeff (C : 𝔸) (r : ℕ → 𝔸) : ℕ → 𝔸
  | 0 => 1
  | m + 1 => Ring.inverse (shifted C (m + 1)) (∑ j : Fin (m + 1), r j * coeff C r (m - j))
  termination_by m => m

/-- The regular part `∑ t ^ j r j` of the equation. -/
def regularPart (r : ℕ → 𝔸) (t : ℂ) : 𝔸 := ∑' j, t ^ j • r j

/-- The holomorphic part `∑ t ^ m h m` of the normalised solution. -/
def holomorphicPart (C : 𝔸) (r : ℕ → 𝔸) (t : ℂ) : 𝔸 := ∑' m, t ^ m • coeff C r m

/-- The normalised solution `H t t ^ C` at positive real `t`. -/
def solution (C : 𝔸) (r : ℕ → 𝔸) (t : ℝ) : 𝔸 :=
  holomorphicPart C r t * NilpotentODE.logExp C t

variable {C : 𝔸} {r : ℕ → 𝔸}

theorem bracket_apply (C x : 𝔸) : bracket C x = C * x - x * C := by
  simp [bracket]

theorem coeff_zero (C : 𝔸) (r : ℕ → 𝔸) : coeff C r 0 = 1 := by
  rw [coeff]

theorem coeff_succ (C : 𝔸) (r : ℕ → 𝔸) (m : ℕ) :
    coeff C r (m + 1) = Ring.inverse (shifted C (m + 1))
      (∑ j ∈ range (m + 1), r j * coeff C r (m - j)) := by
  rw [coeff, Fin.sum_univ_eq_sum_range fun j => r j * coeff C r (m - j)]

/-- The recursion that the coefficients satisfy. -/
theorem smul_coeff_succ (hC : IsNonResonant C) (r : ℕ → 𝔸) (m : ℕ) :
    ((m + 1 : ℕ) : ℂ) • coeff C r (m + 1) =
      bracket C (coeff C r (m + 1)) + ∑ j ∈ range (m + 1), r j * coeff C r (m - j) := by
  have h := congrArg (fun T : 𝔸 →L[ℂ] 𝔸 => T (∑ j ∈ range (m + 1), r j * coeff C r (m - j)))
    (Ring.mul_inverse_cancel (shifted C (m + 1)) (hC _ m.succ_pos))
  simp only [mul_apply_eq_comp, one_apply_eq_self, ← coeff_succ] at h
  rw [← h]
  simp [shifted]

/-- The coefficients are determined by the recursion. -/
theorem eq_coeff (hC : IsNonResonant C) {a : ℕ → 𝔸} (h0 : a 0 = 1)
    (h : ∀ m, ((m + 1 : ℕ) : ℂ) • a (m + 1) =
      bracket C (a (m + 1)) + ∑ j ∈ range (m + 1), r j * a (m - j)) :
    ∀ m, a m = coeff C r m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    cases m with
    | zero => rw [coeff_zero, h0]
    | succ m =>
      have e : shifted C (m + 1) (a (m + 1)) = ∑ j ∈ range (m + 1), r j * coeff C r (m - j) := by
        rw [← Finset.sum_congr rfl fun j (_ : j ∈ range (m + 1)) =>
          congrArg (r j * ·) (ih (m - j) (by omega))]
        simpa [shifted, sub_eq_iff_eq_add'] using h m
      rw [coeff_succ, ← e]
      have := congrArg (fun T : 𝔸 →L[ℂ] 𝔸 => T (a (m + 1)))
        (Ring.inverse_mul_cancel (shifted C (m + 1)) (hC _ m.succ_pos))
      simpa using this.symm

section Bound

variable {K M q s : ℝ}

omit [NormedAlgebra ℂ 𝔸] in
/-- A sequence bounded by a convolution with a geometric one, divided by the degree, is
geometric. -/
theorem norm_mul_pow_le {a : ℕ → 𝔸} (hK0 : 0 ≤ K) (h0 : ‖a 0‖ ≤ ‖(1 : 𝔸)‖)
    (ha : ∀ m, ‖a (m + 1)‖ ≤
      K / (m + 1 : ℕ) * ∑ j ∈ range (m + 1), ‖r j‖ * ‖a (m - j)‖)
    (hM : ∀ j, ‖r j‖ * s ^ j ≤ M * q ^ j) (hs : 0 ≤ s) (hq : 0 ≤ q) (hq1 : q < 1) (m : ℕ) :
    ‖a m‖ * s ^ m ≤
      max (K * M * s / (1 - q)) 1 ^ ⌈K * M * s / (1 - q)⌉₊ * ‖(1 : 𝔸)‖ := by
  set c := K * M * s / (1 - q) with hc
  set N := ⌈c⌉₊
  suffices key : ∀ m, ‖a m‖ * s ^ m ≤ max c 1 ^ min m N * ‖(1 : 𝔸)‖ from
    (key m).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (le_max_right _ _) (min_le_right _ _)) (norm_nonneg _))
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    cases m with
    | zero => simpa using h0
    | succ m =>
      set B := max c 1 ^ min m N * ‖(1 : 𝔸)‖
      have hB : 0 ≤ B := by positivity
      have hM0 : 0 ≤ M := by simpa using (mul_nonneg (norm_nonneg _) (by simp)).trans (hM 0)
      have hB' : ∀ j ∈ range (m + 1), ‖a (m - j)‖ * s ^ (m - j) ≤ B := fun j _ =>
        (ih (m - j) (by omega)).trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (le_max_right _ _) (by omega)) (norm_nonneg _))
      have hsum : (∑ j ∈ range (m + 1), ‖r j‖ * ‖a (m - j)‖) * s ^ m ≤ M / (1 - q) * B := by
        rw [Finset.sum_mul]
        refine (Finset.sum_le_sum (g := fun j => M * q ^ j * B) fun j hj => ?_).trans ?_
        · rw [← Nat.add_sub_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)), pow_add,
            Nat.add_sub_cancel_left, mul_mul_mul_comm]
          refine mul_le_mul (hM j) ?_ (by positivity) (by positivity)
          simpa using hB' j hj
        · rw [← Finset.sum_mul, ← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_right ?_ hB
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (((summable_geometric_of_lt_one hq hq1).sum_le_tsum _
            fun i _ => pow_nonneg hq i).trans_eq (tsum_geometric_of_lt_one hq hq1)) hM0
      have hstep : ‖a (m + 1)‖ * s ^ (m + 1) ≤ c / (m + 1 : ℕ) * B := by
        rw [pow_succ, ← mul_assoc]
        refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (ha m)
          (pow_nonneg hs m)) hs).trans ?_
        rw [mul_assoc (K / _)]
        refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum
          (div_nonneg hK0 (Nat.cast_nonneg _))) hs).trans (le_of_eq ?_)
        rw [hc]
        ring
      refine hstep.trans ?_
      rcases le_or_gt N m with hNm | hNm
      · rw [min_eq_right (hNm.trans m.le_succ), ← min_eq_right hNm]
        refine mul_le_of_le_one_left hB ((div_le_one (by positivity)).2 ?_)
        exact (Nat.le_ceil c).trans (by exact_mod_cast hNm.trans m.le_succ)
      · rw [min_eq_left (Nat.succ_le_of_lt hNm), ← Nat.succ_eq_add_one, pow_succ,
          mul_comm _ (max c 1), mul_assoc]
        simp only [B, min_eq_left hNm.le]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        refine (div_le_iff₀ (by positivity)).2 ((le_max_left c 1).trans ?_)
        exact le_mul_of_one_le_right (by positivity) (by simp)

/-- A uniform bound on the inverses and a geometric bound on the equation bound the coefficients
geometrically. -/
theorem norm_coeff_mul_pow_le (hK : ∀ m, 0 < m → ‖Ring.inverse (shifted C m)‖ ≤ K / m)
    (hM : ∀ j, ‖r j‖ * s ^ j ≤ M * q ^ j) (hs : 0 ≤ s) (hq : 0 ≤ q) (hq1 : q < 1) (m : ℕ) :
    ‖coeff C r m‖ * s ^ m ≤
      max (K * M * s / (1 - q)) 1 ^ ⌈K * M * s / (1 - q)⌉₊ * ‖(1 : 𝔸)‖ := by
  have hK0 : 0 ≤ K := by simpa using (norm_nonneg _).trans (hK 1 one_pos)
  refine norm_mul_pow_le hK0 (by simp [coeff_zero]) (fun m => ?_) hM hs hq hq1 m
  rw [coeff_succ]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  exact mul_le_mul (hK _ m.succ_pos) ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun j _ => norm_mul_le _ _)) (norm_nonneg _) (by positivity)

end Bound

theorem norm_le_norm_shifted_apply (C : 𝔸) (m : ℕ) (x : 𝔸) :
    ((m : ℝ) - ‖bracket C‖) * ‖x‖ ≤ ‖shifted C m x‖ := by
  have h1 := norm_sub_norm_le ((m : ℂ) • x) (bracket C x)
  have h2 := (bracket C).le_opNorm x
  have h3 : ‖(m : ℂ) • x‖ = m * ‖x‖ := by simp [norm_smul]
  have h4 : shifted C m x = (m : ℂ) • x - bracket C x := by simp [shifted]
  rw [h4, sub_mul]
  linarith

variable [CompleteSpace 𝔸]

/-- In degrees above the norm of the bracket the operator is invertible. -/
theorem isUnit_shifted_of_norm_lt {m : ℕ} (h : ‖bracket C‖ < m) : IsUnit (shifted C m) := by
  have hm : 0 < (m : ℝ) := (norm_nonneg _).trans_lt h
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have ht : ‖(m : ℂ)⁻¹ • bracket C‖ < 1 := by
    rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_lt_one₀ hm]
    exact h
  have := ((IsUnit.mk0 _ hm').map (algebraMap ℂ (𝔸 →L[ℂ] 𝔸))).mul (Units.oneSub _ ht).isUnit
  rwa [← Algebra.smul_def, Units.val_oneSub, smul_sub, smul_smul, mul_inv_cancel₀ hm', one_smul]
    at this

omit [CompleteSpace 𝔸] in
theorem norm_inverse_shifted_le_of_two_norm_le {m : ℕ} (hm : 0 < m) (h : 2 * ‖bracket C‖ ≤ m)
    (hu : IsUnit (shifted C m)) : ‖Ring.inverse (shifted C m)‖ ≤ 2 / m := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  set x := Ring.inverse (shifted C m) y
  have hy : shifted C m x = y := by
    simpa [x] using congrArg (fun T : 𝔸 →L[ℂ] 𝔸 => T y) (Ring.mul_inverse_cancel _ hu)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have := norm_le_norm_shifted_apply C m x
  rw [hy] at this
  rw [div_mul_eq_mul_div, le_div_iff₀ hm']
  nlinarith [norm_nonneg x]

section Parameter

variable {Z : Type*} [TopologicalSpace Z] {D : Z → 𝔸} {z₀ : Z}

omit [CompleteSpace 𝔸] in
theorem continuous_bracket : Continuous (bracket : 𝔸 → 𝔸 →L[ℂ] 𝔸) :=
  (ContinuousLinearMap.mul ℂ 𝔸).continuous.sub (ContinuousLinearMap.mul ℂ 𝔸).flip.continuous

/-- Near a non-resonant residue the residues are non-resonant, with inverses bounded by a
multiple of `1 / m`. -/
theorem exists_eventually_norm_inverse_shifted_le (hD : ContinuousAt D z₀)
    (h₀ : IsNonResonant (D z₀)) :
    ∃ K, ∀ᶠ z in 𝓝 z₀, IsNonResonant (D z) ∧
      ∀ m, 0 < m → ‖Ring.inverse (shifted (D z) m)‖ ≤ K / m := by
  set N := ⌈2 * (‖bracket (D z₀)‖ + 1)⌉₊
  set c : ℕ → ℝ := fun m => (‖Ring.inverse (shifted (D z₀) m)‖ + 1) * m
  have hc : ∀ m, 0 ≤ c m := fun m => by positivity
  refine ⟨max 2 (∑ m ∈ range (N + 1), c m), ?_⟩
  have hb : ∀ᶠ z in 𝓝 z₀, ‖bracket (D z)‖ < ‖bracket (D z₀)‖ + 1 :=
    (continuous_bracket.continuousAt.comp hD).norm.eventually_lt continuousAt_const (lt_add_one _)
  have hsmall : ∀ᶠ z in 𝓝 z₀, ∀ m ∈ range (N + 1), 0 < m →
      IsUnit (shifted (D z) m) ∧
        ‖Ring.inverse (shifted (D z) m)‖ ≤ ‖Ring.inverse (shifted (D z₀) m)‖ + 1 := by
    refine (range (N + 1)).eventually_all.2 fun m _ => ?_
    by_cases hm : 0 < m
    swap
    · exact Eventually.of_forall fun _ h => absurd h hm
    have hcont : ContinuousAt (fun z => shifted (D z) m) z₀ :=
      continuousAt_const.sub (continuous_bracket.continuousAt.comp hD)
    obtain ⟨u, hu⟩ := h₀ m hm
    have hinv : ContinuousAt (fun z => Ring.inverse (shifted (D z) m)) z₀ :=
      ContinuousAt.comp (g := Ring.inverse) (hu ▸ NormedRing.inverse_continuousAt u) hcont
    filter_upwards [hcont.eventually_mem (Units.isOpen.mem_nhds (h₀ m hm)),
      hinv.norm.eventually_lt continuousAt_const (lt_add_one _)] with z hz hz' _
    exact ⟨hz, hz'.le⟩
  filter_upwards [hb, hsmall] with z hz hz'
  have big : ∀ m, N < m → 2 * ‖bracket (D z)‖ ≤ m := fun m hm => by
    have hN : 2 * (‖bracket (D z₀)‖ + 1) ≤ (N : ℝ) := Nat.le_ceil _
    have : (N : ℝ) ≤ m := by exact_mod_cast hm.le
    linarith
  have hunit : IsNonResonant (D z) := fun m hm => by
    rcases le_or_gt m N with hmN | hmN
    · exact (hz' m (mem_range.2 (Nat.lt_succ_of_le hmN)) hm).1
    · refine isUnit_shifted_of_norm_lt ?_
      have := big m hmN
      have : (0 : ℝ) < m := by exact_mod_cast hm
      linarith [norm_nonneg (bracket (D z))]
  refine ⟨hunit, fun m hm => ?_⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rcases le_or_gt m N with hmN | hmN
  · have hmem : m ∈ range (N + 1) := mem_range.2 (Nat.lt_succ_of_le hmN)
    refine (hz' m hmem hm).2.trans ((le_div_iff₀ hm').2 ?_)
    exact (Finset.single_le_sum (fun i _ => hc i) hmem).trans (le_max_right _ _)
  · exact (norm_inverse_shifted_le_of_two_norm_le hm (big m hmN) (hunit m hm)).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) hm'.le)

end Parameter

variable {ρ : ℝ}

/-- The coefficients are geometric with every ratio inside the disc of convergence. -/
theorem exists_norm_coeff_mul_pow_le (hC : IsNonResonant C) {M : ℝ}
    (hr : ∀ j, ‖r j‖ * ρ ^ j ≤ M) {s : ℝ} (hs : 0 ≤ s) (hsρ : s < ρ) :
    ∃ B, ∀ m, ‖coeff C r m‖ * s ^ m ≤ B := by
  have hρ : 0 < ρ := hs.trans_lt hsρ
  obtain ⟨K, hK⟩ :=
    exists_eventually_norm_inverse_shifted_le (D := id) continuousAt_id hC
  refine ⟨_, norm_coeff_mul_pow_le (M := M) (q := s / ρ) hK.self_of_nhds.2 (fun j => ?_) hs
    (by positivity) ((div_lt_one hρ).2 hsρ)⟩
  rw [div_pow, mul_div_assoc', le_div_iff₀ (pow_pos hρ j), mul_right_comm]
  exact mul_le_mul_of_nonneg_right (hr j) (pow_nonneg hs j)

omit [CompleteSpace 𝔸] in
theorem summable_norm_pow_smul {a : ℕ → 𝔸} {s B : ℝ} (ha : ∀ m, ‖a m‖ * s ^ m ≤ B) {t : ℂ}
    (ht : ‖t‖ < s) : Summable fun m => ‖t ^ m • a m‖ := by
  have hs : 0 < s := (norm_nonneg _).trans_lt ht
  refine Summable.of_nonneg_of_le (fun m => norm_nonneg _) (fun m => ?_)
    ((summable_geometric_of_lt_one (by positivity) ((div_lt_one hs).2 ht)).mul_left B)
  rw [norm_smul, norm_pow, div_pow, mul_div_assoc', le_div_iff₀ (pow_pos hs m)]
  calc ‖t‖ ^ m * ‖a m‖ * s ^ m = ‖a m‖ * s ^ m * ‖t‖ ^ m := by ring
    _ ≤ B * ‖t‖ ^ m := mul_le_mul_of_nonneg_right (ha m) (by positivity)

/-- The equation satisfied by the holomorphic part. -/
theorem hasDerivAt_holomorphicPart (hC : IsNonResonant C) {M : ℝ}
    (hr : ∀ j, ‖r j‖ * ρ ^ j ≤ M) {t : ℂ} (ht : ‖t‖ < ρ) (ht0 : t ≠ 0) :
    HasDerivAt (holomorphicPart C r)
      (t⁻¹ • bracket C (holomorphicPart C r t) + regularPart r t * holomorphicPart C r t) t := by
  obtain ⟨s, hts, hsρ⟩ := exists_between ht
  have hs : 0 < s := (norm_nonneg _).trans_lt hts
  obtain ⟨B, hB⟩ := exists_norm_coeff_mul_pow_le hC hr hs.le hsρ
  obtain ⟨σ, htσ, hσs⟩ := exists_between hts
  have hσ : 0 < σ := (norm_nonneg _).trans_lt htσ
  set h := coeff C r
  have hu : Summable fun m : ℕ => B / σ * ((m : ℝ) ^ 1 * (σ / s) ^ m) :=
    (summable_pow_mul_geometric_of_norm_lt_one 1 (r := σ / s)
      (by rw [Real.norm_of_nonneg (by positivity)]; exact (div_lt_one hs).2 hσs)).mul_left _
  have hbound : ∀ (m : ℕ) (y : ℂ), y ∈ Metric.ball (0 : ℂ) σ →
      ‖((m : ℂ) * y ^ (m - 1)) • h m‖ ≤ B / σ * ((m : ℝ) ^ 1 * (σ / s) ^ m) := by
    intro m y hy
    rw [mem_ball_zero_iff] at hy
    rcases m.eq_zero_or_pos with rfl | hm
    · simp
    rw [norm_smul, norm_mul, Complex.norm_natCast, norm_pow, pow_one]
    calc (m : ℝ) * ‖y‖ ^ (m - 1) * ‖h m‖ ≤ m * σ ^ (m - 1) * (B / s ^ m) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) hy.le _) (Nat.cast_nonneg _))
            ((le_div_iff₀ (pow_pos hs m)).2 (hB m)) (norm_nonneg _) (by positivity)
      _ = B / σ * (m * (σ / s) ^ m) := by
          rw [div_pow, show σ ^ m = σ ^ (m - 1) * σ by rw [← pow_succ, Nat.sub_add_cancel hm]]
          field_simp
  have hd := hasDerivAt_tsum_of_isPreconnected (g := fun m y => y ^ m • h m)
    (g' := fun m y => ((m : ℂ) * y ^ (m - 1)) • h m) hu Metric.isOpen_ball
    (convex_ball 0 σ).isPreconnected (fun m y _ => (hasDerivAt_pow m y).smul_const (h m))
    hbound (Metric.mem_ball_self hσ) (summable_norm_pow_smul hB (by simpa using hs)).of_norm
    (y := t) (by simpa using htσ)
  refine hd.congr_deriv ?_
  have s0 : Summable fun m : ℕ => ((m : ℂ) * t ^ (m - 1)) • h m :=
    .of_norm_bounded hu fun m => hbound m t (by simpa using htσ)
  have sh : Summable fun m => ‖t ^ m • h m‖ := summable_norm_pow_smul hB hts
  have sr : Summable fun j => ‖t ^ j • r j‖ := summable_norm_pow_smul hr ht
  have e1 : regularPart r t * holomorphicPart C r t =
      ∑' m, t ^ m • ∑ j ∈ range (m + 1), r j * h (m - j) := by
    rw [regularPart, holomorphicPart, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm sr sh]
    refine tsum_congr fun m => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [smul_mul_smul_comm, ← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.1 (mem_range.1 hj))]
  have e2 : t⁻¹ • bracket C (holomorphicPart C r t) = ∑' m, t ^ m • bracket C (h (m + 1)) := by
    rw [holomorphicPart, sh.of_norm.tsum_eq_zero_add, map_add,
      ((summable_nat_add_iff 1).2 sh.of_norm).hasSum.mapL (bracket C) |>.tsum_eq.symm]
    simp only [h, coeff_zero, pow_zero, one_smul, map_smul]
    rw [show bracket C 1 = 0 by simp [bracket_apply], zero_add, ← tsum_const_smul'']
    exact tsum_congr fun m => by
      rw [smul_smul, pow_succ', ← mul_assoc, inv_mul_cancel₀ ht0, one_mul]
  have s2 : Summable fun m => t ^ m • bracket C (h (m + 1)) := by
    have := (((summable_nat_add_iff 1).2 sh.of_norm).map (bracket C)
      (bracket C).continuous).const_smul t⁻¹
    refine this.congr fun m => ?_
    simp only [Function.comp_apply, map_smul, smul_smul, pow_succ']
    rw [← mul_assoc, inv_mul_cancel₀ ht0, one_mul]
  rw [e1, e2, s0.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, zero_smul, zero_add, Nat.add_sub_cancel]
  have key : ∀ m, t ^ m • ∑ j ∈ range (m + 1), r j * h (m - j) =
      (((m + 1 : ℕ) : ℂ) * t ^ m) • h (m + 1) - t ^ m • bracket C (h (m + 1)) := fun m => by
    rw [mul_comm, ← smul_smul, smul_coeff_succ hC r m, smul_add, add_sub_cancel_left]
  simp only [key]
  have hs1 := (summable_nat_add_iff 1).2 s0
  simp only [Nat.add_sub_cancel] at hs1
  rw [hs1.tsum_sub s2]
  abel

/-- The normalised solution solves the equation on `(0, ρ)`. -/
theorem isSolutionOn_solution (hC : IsNonResonant C) {M : ℝ} (hr : ∀ j, ‖r j‖ * ρ ^ j ≤ M) :
    NilpotentODE.IsSolutionOn (NilpotentODE.poleCoeff C fun t => regularPart r t)
      (solution C r) (Ioo 0 ρ) := by
  intro t ht
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
  have hH : HasDerivAt (fun u : ℝ => holomorphicPart C r u) _ t :=
    (hasDerivAt_holomorphicPart hC hr (t := (t : ℂ))
      (by simpa [abs_of_pos ht.1] using ht.2) ht').scomp t (hasDerivAt_id t).ofReal_comp
  have hE : HasDerivAt (NilpotentODE.logExp C)
      ((t : ℂ)⁻¹ • C * NilpotentODE.logExp C t) t := by
    have := NilpotentODE.hasDerivAt_exp_smul C (Real.hasDerivAt_log ht.1.ne').ofReal_comp
    rw [Complex.ofReal_inv] at this
    exact this
  rw [Complex.ofReal_one, one_smul] at hH
  refine (hH.mul hE).congr_deriv ?_
  simp only [solution, NilpotentODE.poleCoeff, bracket_apply, smul_sub, add_mul, sub_mul,
    smul_mul_assoc, mul_smul_comm, mul_assoc]
  abel

section Holomorphic

variable {D : ℂ → 𝔸} {f : ℂ → ℕ → 𝔸} {U : Set ℂ}

omit [CompleteSpace 𝔸] in
theorem differentiableOn_bracket (hD : DifferentiableOn ℂ D U) :
    DifferentiableOn ℂ (fun z => bracket (D z)) U :=
  ((ContinuousLinearMap.mul ℂ 𝔸).differentiable.comp_differentiableOn hD).sub
    ((ContinuousLinearMap.mul ℂ 𝔸).flip.differentiable.comp_differentiableOn hD)

/-- The coefficients depend holomorphically on a parameter. -/
theorem differentiableOn_coeff (hD : DifferentiableOn ℂ D U)
    (hf : ∀ j, DifferentiableOn ℂ (fun z => f z j) U) (hC : ∀ z ∈ U, IsNonResonant (D z)) :
    ∀ m, DifferentiableOn ℂ (fun z => coeff (D z) (f z) m) U := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    cases m with
    | zero => simp [coeff_zero]
    | succ m =>
      simp only [coeff_succ]
      have hinv : DifferentiableOn ℂ (fun z => Ring.inverse (shifted (D z) (m + 1))) U :=
        fun z hz => (differentiableAt_inverse (hC z hz _ m.succ_pos)).comp_differentiableWithinAt
          (f := fun z => shifted (D z) (m + 1)) z
          ((differentiableOn_const _).sub (differentiableOn_bracket hD) z hz)
      refine DifferentiableOn.clm_apply hinv (DifferentiableOn.fun_sum fun j hj => ?_)
      exact (hf j).mul (ih (m - j) (by omega))

/-- The value of the holomorphic part at a point inside the disc depends holomorphically on a
parameter. -/
theorem differentiableOn_holomorphicPart (hU : IsOpen U) (hD : DifferentiableOn ℂ D U)
    (hf : ∀ j, DifferentiableOn ℂ (fun z => f z j) U) (hC : ∀ z ∈ U, IsNonResonant (D z))
    (hr : ∀ z ∈ U, ∃ M, ∀ᶠ w in 𝓝 z, ∀ j, ‖f w j‖ * ρ ^ j ≤ M) {t : ℂ} (ht : ‖t‖ < ρ) :
    DifferentiableOn ℂ (fun z => holomorphicPart (D z) (f z) t) U := by
  intro z hz
  obtain ⟨M, hM⟩ := hr z hz
  obtain ⟨K, hK⟩ := exists_eventually_norm_inverse_shifted_le
    ((hD z hz).continuousWithinAt.continuousAt (hU.mem_nhds hz)) (hC z hz)
  obtain ⟨s, hts, hsρ⟩ := exists_between ht
  have hs : 0 < s := (norm_nonneg _).trans_lt hts
  have hρ : 0 < ρ := hs.trans hsρ
  obtain ⟨V, hVsub, hVo, hzV⟩ := mem_nhds_iff.1 (inter_mem (hU.mem_nhds hz) (hM.and hK))
  set c := K * M * s / (1 - s / ρ)
  set B := max c 1 ^ ⌈c⌉₊ * ‖(1 : 𝔸)‖
  have hB : ∀ w ∈ V, ∀ m, ‖coeff (D w) (f w) m‖ * s ^ m ≤ B := fun w hw m => by
    obtain ⟨-, hMw, hKw⟩ := hVsub hw
    refine norm_coeff_mul_pow_le hKw.2 (fun j => ?_) hs.le (by positivity)
      ((div_lt_one hρ).2 hsρ) m
    rw [div_pow, mul_div_assoc', le_div_iff₀ (pow_pos hρ j), mul_right_comm]
    exact mul_le_mul_of_nonneg_right (hMw j) (pow_nonneg hs.le j)
  refine (DifferentiableOn.differentiableAt ?_ (hVo.mem_nhds hzV)).differentiableWithinAt
  refine Complex.differentiableOn_tsum_of_summable_norm
    (u := fun m => B * (‖t‖ / s) ^ m)
    ((summable_geometric_of_lt_one (by positivity) ((div_lt_one hs).2 hts)).mul_left B)
    (fun m => ((differentiableOn_coeff hD hf hC m).mono fun w hw => (hVsub hw).1).fun_const_smul _)
    hVo fun m w hw => ?_
  rw [norm_smul, norm_pow, div_pow, mul_div_assoc', le_div_iff₀ (pow_pos hs m)]
  calc ‖t‖ ^ m * ‖coeff (D w) (f w) m‖ * s ^ m
      = ‖coeff (D w) (f w) m‖ * s ^ m * ‖t‖ ^ m := by ring
    _ ≤ B * ‖t‖ ^ m := mul_le_mul_of_nonneg_right (hB w hw m) (by positivity)

end Holomorphic

end Canon.SimplePole
