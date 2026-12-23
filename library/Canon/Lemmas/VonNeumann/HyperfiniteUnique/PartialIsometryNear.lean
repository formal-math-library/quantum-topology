import Canon.Lemmas.VonNeumann.HyperfiniteUnique.Projections
import Canon.Lemmas.VonNeumann.RelativeDixmier
import Canon.Lemmas.VonNeumann.UnitBall

/-!
# A partial isometry near a projection

Let `M` be a factor with a trace sequence `Ξ`, trace `τ = vecSum Ξ` and trace norm
`‖a‖₂ = ‖ampApply Ξ a‖`. Two projections `p`, `f` of `M` of equal trace are joined by a partial
isometry `v` of `M` (`star v * v = f`, `v * star v = p`) that is as close to `f` as `p` is:
`‖v - f‖₂ ≤ 5 ‖p - f‖₂`. This is a step of the proof of Murray and von Neumann that the
hyperfinite factor of type II₁ is unique.

## Main statements

* `VonNeumannAlgebra.IsTraceSeq.exists_polar`: polar decomposition `x = u * |x|` in a von Neumann
  algebra with a trace sequence. The partial isometry `u` is the limit in trace norm of
  `x * (a + 1/(n+1))⁻¹ * a ^ (1/2)`, `a = star x * x`; the unit ball of `M` is complete for the
  trace norm.
* `VonNeumannAlgebra.IsTraceSeq.exists_partialIsometry_le_near`: the polar part `u` of `p * f`
  has `q = star u * u ≤ f`, `u * star u ≤ p`, `‖f - q‖₂ ≤ ‖p - f‖₂` and `‖u - q‖₂ ≤ 3 ‖p - f‖₂`.
* `VonNeumannAlgebra.IsTraceSeq.exists_partialIsometry_near`: the statement above; `v = u + w`
  with `w` a partial isometry from `f - q` to `p - u * star u`, two projections of equal trace.
-/

open scoped InnerProductSpace ComplexOrder
open Filter Topology

namespace VonNeumannAlgebra

universe u

namespace PolarAux

/-- The cut-off function `t ↦ t / (|t| + ε)`, which increases to the indicator of `t > 0` on the
nonnegative reals as `ε` decreases to `0`. -/
noncomputable def cut (ε t : ℝ) : ℝ := t / (|t| + ε)

/-- The function `t ↦ √t / (|t| + ε)`, an approximate inverse square root. -/
noncomputable def invSqrt (ε t : ℝ) : ℝ := Real.sqrt t / (|t| + ε)

/-- The cut-off function is continuous. -/
theorem continuous_cut {ε : ℝ} (hε : 0 < ε) : Continuous (cut ε) := by
  unfold cut
  exact continuous_id.div (continuous_abs.add continuous_const) fun t => by positivity

/-- The approximate inverse square root is continuous. -/
theorem continuous_invSqrt {ε : ℝ} (hε : 0 < ε) : Continuous (invSqrt ε) := by
  unfold invSqrt
  exact Real.continuous_sqrt.div (continuous_abs.add continuous_const) fun t => by positivity

/-- On the nonnegative reals, two approximate inverse square roots around `t` multiply to the
product of the two cut-offs. -/
theorem invSqrt_mul_mul_invSqrt {ε δ t : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (ht : 0 ≤ t) :
    invSqrt ε t * t * invSqrt δ t = cut ε t * cut δ t := by
  unfold invSqrt cut
  rw [abs_of_nonneg ht]
  have h := Real.mul_self_sqrt ht
  have h1 : t + ε ≠ 0 := by positivity
  have h2 : t + δ ≠ 0 := by positivity
  field_simp
  rw [pow_two, h]
  ring

/-- On the nonnegative reals, the approximate inverse square root times the square root is the
cut-off. -/
theorem invSqrt_mul_sqrt {ε t : ℝ} (ht : 0 ≤ t) : invSqrt ε t * Real.sqrt t = cut ε t := by
  unfold invSqrt cut
  rw [div_mul_eq_mul_div, Real.mul_self_sqrt ht]

/-- The cut-off is nonnegative on the nonnegative reals. -/
theorem cut_nonneg {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) : 0 ≤ cut ε t := by
  unfold cut; positivity

/-- The cut-off is at most `1` on the nonnegative reals. -/
theorem cut_le_one {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) : cut ε t ≤ 1 := by
  unfold cut
  rw [abs_of_nonneg ht, div_le_one (by positivity)]
  linarith

/-- The cut-off increases as `ε` decreases. -/
theorem cut_le_cut {ε δ t : ℝ} (hδ : 0 < δ) (hδε : δ ≤ ε) (ht : 0 ≤ t) : cut ε t ≤ cut δ t := by
  unfold cut
  rw [abs_of_nonneg ht]
  exact div_le_div_of_nonneg_left ht (by positivity) (by linarith)

/-- The function `t (1 - cut ε t)²` is at most `ε` on the nonnegative reals. -/
theorem mul_one_sub_cut_sq_le {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) :
    (1 - cut ε t) * t * (1 - cut ε t) ≤ ε := by
  have h1 : 1 - cut ε t = ε / (t + ε) := by
    unfold cut
    rw [abs_of_nonneg ht]
    field_simp
    ring
  rw [h1]
  have h2 : ε / (t + ε) * t * (ε / (t + ε)) = ε * (t * ε / (t + ε) ^ 2) := by
    field_simp
  rw [h2]
  have h3 : t * ε / (t + ε) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  nlinarith

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The `n`-th cut-off `a (a + 1/(n+1))⁻¹` of `a = star x * x`. -/
noncomputable def cutOp (x : H →L[ℂ] H) (n : ℕ) : H →L[ℂ] H :=
  cfc (cut (1 / ((n : ℝ) + 1))) (star x * x)

/-- The `n`-th approximate inverse square root `a ^ (1/2) (a + 1/(n+1))⁻¹` of `a = star x * x`. -/
noncomputable def invSqrtOp (x : H →L[ℂ] H) (n : ℕ) : H →L[ℂ] H :=
  cfc (invSqrt (1 / ((n : ℝ) + 1))) (star x * x)

variable (x : H →L[ℂ] H)

/-- The parameters `1 / (n + 1)` are positive. -/
theorem eps_pos (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity

/-- The parameters `1 / (n + 1)` decrease. -/
theorem eps_le {n m : ℕ} (hnm : n ≤ m) : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
  have : (n : ℝ) ≤ m := by exact_mod_cast hnm
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-- The spectrum of `star x * x` is nonnegative. -/
theorem spectrum_nonneg {t : ℝ} (ht : t ∈ spectrum ℝ (star x * x)) : 0 ≤ t :=
  spectrum_nonneg_of_nonneg (star_mul_self_nonneg x) ht

/-- Continuity of the `n`-th cut-off function on any set. -/
theorem continuousOn_cut (n : ℕ) (s : Set ℝ) : ContinuousOn (cut (1 / ((n : ℝ) + 1))) s :=
  (continuous_cut (eps_pos n)).continuousOn

/-- Continuity of the `n`-th approximate inverse square root on any set. -/
theorem continuousOn_invSqrt (n : ℕ) (s : Set ℝ) : ContinuousOn (invSqrt (1 / ((n : ℝ) + 1))) s :=
  (continuous_invSqrt (eps_pos n)).continuousOn

/-- The cut-offs of `star x * x` are self-adjoint. -/
theorem star_cutOp (n : ℕ) : star (cutOp x n) = cutOp x n :=
  (cfc_predicate (cut (1 / ((n : ℝ) + 1))) (star x * x)).star_eq

/-- The approximate inverse square roots of `star x * x` are self-adjoint. -/
theorem star_invSqrtOp (n : ℕ) : star (invSqrtOp x n) = invSqrtOp x n :=
  (cfc_predicate (invSqrt (1 / ((n : ℝ) + 1))) (star x * x)).star_eq

/-- The square root of `star x * x` is self-adjoint. -/
theorem star_sqrt : star (cfc Real.sqrt (star x * x)) = cfc Real.sqrt (star x * x) :=
  (cfc_predicate Real.sqrt (star x * x)).star_eq

/-- Two approximate inverse square roots around `star x * x` multiply to the product of the two
cut-offs. -/
theorem invSqrtOp_mul_mul_invSqrtOp (n m : ℕ) :
    invSqrtOp x n * (star x * x) * invSqrtOp x m = cutOp x n * cutOp x m := by
  unfold invSqrtOp cutOp
  calc cfc (invSqrt (1 / ((n : ℝ) + 1))) (star x * x) * (star x * x) *
        cfc (invSqrt (1 / ((m : ℝ) + 1))) (star x * x)
      = cfc (fun t => invSqrt (1 / ((n : ℝ) + 1)) t * t * invSqrt (1 / ((m : ℝ) + 1)) t)
          (star x * x) := by
        rw [cfc_mul (fun t => invSqrt (1 / ((n : ℝ) + 1)) t * t) (invSqrt (1 / ((m : ℝ) + 1)))
          (star x * x) ((continuousOn_invSqrt n _).mul continuousOn_id) (continuousOn_invSqrt m _),
          cfc_mul (invSqrt (1 / ((n : ℝ) + 1))) (fun t => t) (star x * x)
            (continuousOn_invSqrt n _) continuousOn_id, cfc_id' ℝ (star x * x)]
    _ = cfc (fun t => cut (1 / ((n : ℝ) + 1)) t * cut (1 / ((m : ℝ) + 1)) t) (star x * x) :=
        cfc_congr fun t ht =>
          invSqrt_mul_mul_invSqrt (eps_pos n) (eps_pos m) (spectrum_nonneg x ht)
    _ = _ := cfc_mul _ _ (star x * x) (continuousOn_cut n _) (continuousOn_cut m _)

/-- The square root times the `n`-th approximate inverse square root is the `n`-th cut-off. -/
theorem sqrt_mul_invSqrtOp (n : ℕ) : cfc Real.sqrt (star x * x) * invSqrtOp x n = cutOp x n := by
  unfold invSqrtOp cutOp
  rw [← cfc_mul Real.sqrt (invSqrt (1 / ((n : ℝ) + 1))) (star x * x)
    Real.continuous_sqrt.continuousOn (continuousOn_invSqrt n _)]
  exact cfc_congr fun t ht => (mul_comm _ _).trans (invSqrt_mul_sqrt (spectrum_nonneg x ht))

/-- The `n`-th approximate inverse square root times the square root is the `n`-th cut-off. -/
theorem invSqrtOp_mul_sqrt (n : ℕ) : invSqrtOp x n * cfc Real.sqrt (star x * x) = cutOp x n := by
  have h1 := congrArg star (sqrt_mul_invSqrtOp x n)
  rwa [star_mul, star_invSqrtOp, star_sqrt, star_cutOp] at h1

/-- The square root of `star x * x` squares to `star x * x`. -/
theorem sqrt_mul_sqrt : cfc Real.sqrt (star x * x) * cfc Real.sqrt (star x * x) = star x * x := by
  rw [← cfc_mul Real.sqrt Real.sqrt (star x * x) Real.continuous_sqrt.continuousOn
    Real.continuous_sqrt.continuousOn]
  conv_rhs => rw [← cfc_id' ℝ (star x * x)]
  exact cfc_congr fun t ht => Real.mul_self_sqrt (spectrum_nonneg x ht)

/-- The cut-offs of `star x * x` lie below `1`. -/
theorem cutOp_le_one (n : ℕ) : cutOp x n ≤ 1 :=
  cfc_le_one _ _ fun _ ht => cut_le_one (eps_pos n) (spectrum_nonneg x ht)

/-- The cut-offs of `star x * x` have norm at most `1`. -/
theorem norm_cutOp_le (n : ℕ) : ‖cutOp x n‖ ≤ 1 :=
  norm_cfc_le zero_le_one fun t ht => by
    rw [Real.norm_eq_abs, abs_of_nonneg (cut_nonneg (eps_pos n) (spectrum_nonneg x ht))]
    exact cut_le_one (eps_pos n) (spectrum_nonneg x ht)

/-- The difference of a later and an earlier cut-off dominates its own square. -/
theorem cutOp_sub_mul_self_le {n m : ℕ} (hnm : n ≤ m) :
    (cutOp x m - cutOp x n) * (cutOp x m - cutOp x n) ≤ cutOp x m - cutOp x n := by
  have hc : ContinuousOn (fun t => cut (1 / ((m : ℝ) + 1)) t - cut (1 / ((n : ℝ) + 1)) t)
      (spectrum ℝ (star x * x)) := (continuousOn_cut m _).sub (continuousOn_cut n _)
  have h2 : cutOp x m - cutOp x n =
      cfc (fun t => cut (1 / ((m : ℝ) + 1)) t - cut (1 / ((n : ℝ) + 1)) t) (star x * x) :=
    (cfc_sub _ _ (star x * x) (continuousOn_cut m _) (continuousOn_cut n _)).symm
  rw [h2, ← cfc_mul (fun t => cut (1 / ((m : ℝ) + 1)) t - cut (1 / ((n : ℝ) + 1)) t)
    (fun t => cut (1 / ((m : ℝ) + 1)) t - cut (1 / ((n : ℝ) + 1)) t) (star x * x) hc hc]
  refine cfc_mono (fun t ht => ?_) (hc.mul hc) hc
  have e1 := cut_le_cut (t := t) (eps_pos m) (eps_le hnm) (spectrum_nonneg x ht)
  have e2 := cut_le_one (eps_pos m) (spectrum_nonneg x ht)
  have e3 := cut_nonneg (eps_pos n) (spectrum_nonneg x ht)
  nlinarith

/-- The operators `x * cutOp x n` converge to `x` in operator norm, at the rate `1 / (n + 1)` for
the squared norm. -/
theorem norm_sub_mul_cutOp_sq_le (n : ℕ) : ‖x - x * cutOp x n‖ ^ 2 ≤ 1 / ((n : ℝ) + 1) := by
  have hcT : ContinuousOn (fun t => 1 - cut (1 / ((n : ℝ) + 1)) t) (spectrum ℝ (star x * x)) :=
    continuousOn_const.sub (continuousOn_cut n _)
  obtain ⟨T, hT⟩ : ∃ T : H →L[ℂ] H, T = cfc (fun t => 1 - cut (1 / ((n : ℝ) + 1)) t)
    (star x * x) := ⟨_, rfl⟩
  have hTs : star T = T := by
    rw [hT]
    exact (cfc_predicate (fun t => 1 - cut (1 / ((n : ℝ) + 1)) t) (star x * x)).star_eq
  have hT1 : T = 1 - cutOp x n := by
    rw [hT, cfc_sub (fun _ => (1 : ℝ)) (cut (1 / ((n : ℝ) + 1))) (star x * x) continuousOn_const
      (continuousOn_cut n _), cfc_const_one ℝ (star x * x)]
    rfl
  have h1 : x - x * cutOp x n = x * T := by rw [hT1, mul_sub, mul_one]
  have h2 : star (x * T) * (x * T) =
      cfc (fun t => (1 - cut (1 / ((n : ℝ) + 1)) t) * t * (1 - cut (1 / ((n : ℝ) + 1)) t))
        (star x * x) := by
    rw [cfc_mul (fun t => (1 - cut (1 / ((n : ℝ) + 1)) t) * t)
      (fun t => 1 - cut (1 / ((n : ℝ) + 1)) t) (star x * x) (hcT.mul continuousOn_id) hcT,
      cfc_mul (fun t => 1 - cut (1 / ((n : ℝ) + 1)) t) (fun t => t) (star x * x) hcT
        continuousOn_id, cfc_id' ℝ (star x * x), ← hT, star_mul, hTs]
    simp only [mul_assoc]
  rw [h1, pow_two, ← CStarRing.norm_star_mul_self, h2]
  refine norm_cfc_le (eps_pos n).le fun t ht => ?_
  have e1 := cut_le_one (eps_pos n) (spectrum_nonneg x ht)
  rw [Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (mul_nonneg (by linarith) (spectrum_nonneg x ht)) (by linarith))]
  exact mul_one_sub_cut_sq_le (eps_pos n) (spectrum_nonneg x ht)

/-- The approximate inverse square roots commute with whatever commutes with `star x * x`. -/
theorem commute_invSqrtOp {e : H →L[ℂ] H} (he : Commute e (star x * x)) (n : ℕ) :
    Commute (invSqrtOp x n) e :=
  he.symm.cfc_real _

/-- The approximate inverse square roots of `star x * x` lie in every von Neumann algebra that
contains `x`. -/
theorem invSqrtOp_mem {M : VonNeumannAlgebra H} (hx : x ∈ M) (n : ℕ) : invSqrtOp x n ∈ M :=
  cfc_mem M (mul_mem (star_mem hx) hx) _

/-- The approximants `x * invSqrtOp x n` of the polar part of `x` have the products of the
cut-offs as their Gram operators. -/
theorem star_mul_invSqrtOp_mul (n m : ℕ) :
    star (x * invSqrtOp x n) * (x * invSqrtOp x m) = cutOp x n * cutOp x m := by
  rw [← invSqrtOp_mul_mul_invSqrtOp, star_mul, star_invSqrtOp]
  simp only [mul_assoc]

/-- The approximants `x * invSqrtOp x n` of the polar part of `x` are contractions. -/
theorem norm_mul_invSqrtOp_le (n : ℕ) : ‖x * invSqrtOp x n‖ ≤ 1 := by
  have h1 : ‖x * invSqrtOp x n‖ * ‖x * invSqrtOp x n‖ ≤ 1 := by
    rw [← CStarRing.norm_star_mul_self, star_mul_invSqrtOp_mul]
    calc ‖cutOp x n * cutOp x n‖ ≤ ‖cutOp x n‖ * ‖cutOp x n‖ := norm_mul_le _ _
      _ ≤ 1 * 1 := mul_le_mul (norm_cutOp_le x n) (norm_cutOp_le x n) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  nlinarith [norm_nonneg (x * invSqrtOp x n)]

/-- For a contraction `x`, the operator `star x * x` lies below its square root. -/
theorem le_sqrt_of_norm_le_one (hx : ‖x‖ ≤ 1) : star x * x ≤ cfc Real.sqrt (star x * x) := by
  have ha1 : ‖star x * x‖ ≤ 1 := by
    rw [CStarRing.norm_star_mul_self]
    exact mul_le_one₀ hx (norm_nonneg x) hx
  have h1 : cfc (fun t : ℝ => t) (star x * x) ≤ cfc Real.sqrt (star x * x) := by
    refine cfc_mono (fun t ht => ?_) continuousOn_id Real.continuous_sqrt.continuousOn
    have ht0 := spectrum_nonneg x ht
    have ht1 : t ≤ 1 := by
      have h2 := spectrum.norm_le_norm_mul_of_mem ht
      rw [Real.norm_eq_abs, abs_of_nonneg ht0] at h2
      have h3 : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      exact h2.trans (mul_le_one₀ ha1 (norm_nonneg _) h3)
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  rwa [cfc_id' ℝ (star x * x) (IsSelfAdjoint.star_mul_self x)] at h1

end PolarAux

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H} {Ξ : lp (fun _ : ℕ => H) 2}

/-- The squared trace norm of `a` is the real part of the value of the functional at
`star a * a`. -/
theorem re_vecSum_star_mul_self (Ξ : lp (fun _ : ℕ => H) 2) (a : H →L[ℂ] H) :
    (vecSum Ξ (star a * a)).re = ‖ampApply Ξ a‖ ^ 2 := by
  rw [vecSum_star_mul_self, Complex.ofReal_re]

/-- The trace norm of a trace vector is dominated by the operator norm. -/
theorem IsTraceSeq.norm_ampApply_le_norm (hΞ : M.IsTraceSeq Ξ) (a : H →L[ℂ] H) :
    ‖ampApply Ξ a‖ ≤ ‖a‖ := by
  have h := norm_ampApply_le Ξ a
  rwa [hΞ.norm_eq, mul_one] at h

omit [CompleteSpace H] in
/-- Left multiplication by a fixed operator is continuous for the trace norm. -/
theorem tendsto_ampApply_mul_left (c : H →L[ℂ] H) {y : ℕ → H →L[ℂ] H} {z : H →L[ℂ] H}
    (h : Tendsto (fun n => ampApply Ξ (y n)) atTop (𝓝 (ampApply Ξ z))) :
    Tendsto (fun n => ampApply Ξ (c * y n)) atTop (𝓝 (ampApply Ξ (c * z))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at h ⊢
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) (by simpa using h.const_mul ‖c‖)
  rw [← ampApply_sub, ← mul_sub, ← ampApply_sub]
  exact norm_ampApply_mul_left_le Ξ c _

/-- Right multiplication by a fixed element of `M` is continuous on `M` for the trace norm. -/
theorem IsTraceSeq.tendsto_ampApply_mul_right (hΞ : M.IsTraceSeq Ξ) {c : H →L[ℂ] H}
    (hc : c ∈ M) {y : ℕ → H →L[ℂ] H} {z : H →L[ℂ] H} (hy : ∀ n, y n ∈ M) (hz : z ∈ M)
    (h : Tendsto (fun n => ampApply Ξ (y n)) atTop (𝓝 (ampApply Ξ z))) :
    Tendsto (fun n => ampApply Ξ (y n * c)) atTop (𝓝 (ampApply Ξ (z * c))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at h ⊢
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) (by simpa using h.const_mul ‖c‖)
  rw [← ampApply_sub, ← sub_mul, ← ampApply_sub]
  exact norm_ampApply_mul_le hΞ.mul_comm (sub_mem (hy n) hz) hc

/-- Two limits in trace norm of the same sequence agree, if they lie in `M`. -/
theorem IsTraceSeq.eq_of_tendsto (hΞ : M.IsTraceSeq Ξ) {y : ℕ → H →L[ℂ] H}
    {z z' : H →L[ℂ] H} (hz : z ∈ M) (hz' : z' ∈ M)
    (h : Tendsto (fun n => ampApply Ξ (y n)) atTop (𝓝 (ampApply Ξ z)))
    (h' : Tendsto (fun n => ampApply Ξ (y n)) atTop (𝓝 (ampApply Ξ z'))) : z = z' := by
  have h1 := tendsto_nhds_unique h h'
  have h2 : ampApply Ξ (z - z') = 0 := by rw [ampApply_sub, h1, sub_self]
  exact sub_eq_zero.1 (hΞ.faithful _ (sub_mem hz hz') h2)

open PolarAux in
/-- The approximants `x * invSqrtOp x n` of the polar part of `x` form a Cauchy sequence in trace
norm. -/
theorem IsTraceSeq.cauchySeq_ampApply_mul_invSqrtOp (hΞ : M.IsTraceSeq Ξ)
    (x : H →L[ℂ] H) : CauchySeq fun n => ampApply Ξ (x * invSqrtOp x n) := by
  set σ : ℕ → ℝ := fun n => (vecSum Ξ (cutOp x n)).re with hσ
  have hdiff : ∀ n m, n ≤ m →
      ‖ampApply Ξ (x * invSqrtOp x m - x * invSqrtOp x n)‖ ^ 2 ≤ σ m - σ n := by
    intro n m hnm
    have h1 : star (x * invSqrtOp x m - x * invSqrtOp x n) *
        (x * invSqrtOp x m - x * invSqrtOp x n) =
        (cutOp x m - cutOp x n) * (cutOp x m - cutOp x n) := by
      rw [star_sub, sub_mul, mul_sub, mul_sub, star_mul_invSqrtOp_mul, star_mul_invSqrtOp_mul,
        star_mul_invSqrtOp_mul, star_mul_invSqrtOp_mul]
      noncomm_ring
    have h4 := vecSum_mono Ξ (cutOp_sub_mul_self_le x hnm)
    rw [← re_vecSum_star_mul_self, h1, hσ]
    have h5 := (Complex.le_def.1 h4).1
    rwa [vecSum_sub, Complex.sub_re] at h5
  have hσmono : Monotone σ := monotone_nat_of_le_succ fun n => by
    have := hdiff n (n + 1) n.le_succ
    nlinarith [sq_nonneg ‖ampApply Ξ (x * invSqrtOp x (n + 1) - x * invSqrtOp x n)‖]
  have hσle : ∀ n, σ n ≤ 1 := by
    intro n
    have h2 := (Complex.le_def.1 (vecSum_mono Ξ (cutOp_le_one x n))).1
    rwa [hΞ.vecSum_one, Complex.one_re] at h2
  have hbdd : BddAbove (Set.range σ) := ⟨1, by rintro _ ⟨n, rfl⟩; exact hσle n⟩
  have hσlim : Tendsto σ atTop (𝓝 (⨆ n, σ n)) := tendsto_atTop_ciSup hσmono hbdd
  refine cauchySeq_of_le_tendsto_0' (fun n => Real.sqrt ((⨆ n, σ n) - σ n)) ?_ ?_
  · intro n m hnm
    rw [dist_eq_norm, norm_sub_rev, ← ampApply_sub]
    refine Real.le_sqrt_of_sq_le ((hdiff n m hnm).trans ?_)
    linarith [le_ciSup hbdd m]
  · have h1 : Tendsto (fun n => (⨆ n, σ n) - σ n) atTop (𝓝 0) := by
      simpa using hσlim.const_sub (⨆ n, σ n)
    have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
    rw [Real.sqrt_zero] at h2
    exact h2

open PolarAux in
/-- Polar decomposition in a von Neumann algebra with a trace vector: every `x` in `M` is
`u * |x|` with `|x|` the square root of `star x * x` and `u` a partial isometry of `M` whose
initial projection `star u * u` is a right unit of `x`; moreover `u` inherits the left units of
`x` in `M` and those right units of `x` in `M` that commute with `star x * x`. -/
theorem IsTraceSeq.exists_polar (hΞ : M.IsTraceSeq Ξ) {x : H →L[ℂ] H} (hx : x ∈ M) :
    ∃ u ∈ M, u * cfc Real.sqrt (star x * x) = x ∧ IsStarProjection (star u * u) ∧
      x * (star u * u) = x ∧ (∀ y ∈ M, y * x = x → y * u = u) ∧
      ∀ e ∈ M, Commute e (star x * x) → x * e = x → u * e = u := by
  obtain ⟨h, hh⟩ : ∃ h : H →L[ℂ] H, h = cfc Real.sqrt (star x * x) := ⟨_, rfl⟩
  have hhM : h ∈ M := by rw [hh]; exact cfc_mem M (mul_mem (star_mem hx) hx) _
  have hhs : star h = h := by rw [hh]; exact star_sqrt x
  have hhh : h * h = star x * x := by rw [hh]; exact sqrt_mul_sqrt x
  have hvM : ∀ n, x * invSqrtOp x n ∈ M := fun n => mul_mem hx (invSqrtOp_mem x hx n)
  obtain ⟨η, hη⟩ := cauchySeq_tendsto_of_complete (hΞ.cauchySeq_ampApply_mul_invSqrtOp x)
  obtain ⟨u, ⟨huM, hu1⟩, rfl⟩ := (isClosed_image_ampApply_ball M Ξ hΞ.faithful).mem_of_tendsto hη
    (Eventually.of_forall fun n => ⟨x * invSqrtOp x n, ⟨hvM n, norm_mul_invSqrtOp_le x n⟩, rfl⟩)
  -- `x = u * h`
  have hεlim : Tendsto (fun n : ℕ => Real.sqrt (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
    rw [Real.sqrt_zero] at h2
    exact h2
  have huh : u * h = x := by
    refine hΞ.eq_of_tendsto (mul_mem huM hhM) hx
      (hΞ.tendsto_ampApply_mul_right hhM hvM huM hη) ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hεlim
    rw [norm_sub_rev, ← ampApply_sub, mul_assoc, hh, invSqrtOp_mul_sqrt]
    exact (hΞ.norm_ampApply_le_norm _).trans
      (Real.le_sqrt_of_sq_le (norm_sub_mul_cutOp_sq_le x n))
  -- the initial projection
  have hvu : ∀ n, x * invSqrtOp x n = u * cutOp x n := fun n => by
    calc x * invSqrtOp x n = u * h * invSqrtOp x n := by rw [huh]
      _ = u * cutOp x n := by rw [mul_assoc, hh, sqrt_mul_invSqrtOp]
  obtain ⟨q, hq⟩ : ∃ q : H →L[ℂ] H, q = star u * u := ⟨_, rfl⟩
  have hqM : q ∈ M := by rw [hq]; exact mul_mem (star_mem huM) huM
  have hqs : star q = q := by rw [hq, star_mul, star_star]
  have hq1 : q ≤ 1 := by
    have h1 : ‖q‖ ≤ 1 := by
      rw [hq, CStarRing.norm_star_mul_self]
      nlinarith [norm_nonneg u]
    exact (CStarAlgebra.norm_le_one_iff_of_nonneg q
      (by rw [hq]; exact star_mul_self_nonneg u)).1 h1
  obtain ⟨c, hc⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 (sub_nonneg.2 hq1)
  have hcS0 : ∀ n, c * cutOp x n = 0 := fun n => by
    rw [← CStarRing.star_mul_self_eq_zero_iff]
    calc star (c * cutOp x n) * (c * cutOp x n) = cutOp x n * (star c * c) * cutOp x n := by
          rw [star_mul, star_cutOp]; simp only [mul_assoc]
      _ = cutOp x n * cutOp x n - star (u * cutOp x n) * (u * cutOp x n) := by
          rw [← hc, star_mul, star_cutOp, hq]; noncomm_ring
      _ = 0 := by rw [← hvu, star_mul_invSqrtOp_mul, sub_self]
  have hqS : ∀ n, q * cutOp x n = cutOp x n := fun n => by
    have h1 : (1 - q) * cutOp x n = 0 := by rw [hc, mul_assoc, hcS0, mul_zero]
    rw [sub_mul, one_mul, sub_eq_zero] at h1
    exact h1.symm
  have huv : ∀ n, star u * (x * invSqrtOp x n) = cutOp x n := fun n => by
    rw [hvu, ← mul_assoc, ← hq]; exact hqS n
  have lim1 : Tendsto (fun n => ampApply Ξ (cutOp x n)) atTop (𝓝 (ampApply Ξ q)) := by
    have h1 := tendsto_ampApply_mul_left (star u) hη
    rw [← hq] at h1
    simpa only [huv] using h1
  have lim2 : Tendsto (fun n => ampApply Ξ (cutOp x n)) atTop (𝓝 (ampApply Ξ (q * q))) := by
    have h1 := tendsto_ampApply_mul_left q lim1
    simpa only [hqS] using h1
  have hqq : q * q = q := (hΞ.eq_of_tendsto hqM (mul_mem hqM hqM) lim1 lim2).symm
  -- `x * q = x`
  have hhqh : h * q * h = star x * x := by
    calc h * q * h = star (u * h) * (u * h) := by
          rw [star_mul, hhs, hq]; simp only [mul_assoc]
      _ = star x * x := by rw [huh]
  have hqh : q * h = h := by
    have h1 : (1 - q) * h = 0 := by
      rw [← CStarRing.star_mul_self_eq_zero_iff]
      calc star ((1 - q) * h) * ((1 - q) * h)
          = h * h - h * q * h - (h * q * h - h * (q * q) * h) := by
            rw [star_mul, star_sub, star_one, hqs, hhs]; noncomm_ring
        _ = 0 := by rw [hqq, hhh, hhqh]; simp only [sub_self]
    rw [sub_mul, one_mul, sub_eq_zero] at h1
    exact h1.symm
  have hhq : h * q = h := by
    have h1 := congrArg star hqh
    rwa [star_mul, hqs, hhs] at h1
  have hxq : x * q = x := by
    calc x * q = u * (h * q) := by rw [← huh, mul_assoc]
      _ = x := by rw [hhq, huh]
  subst hq hh
  refine ⟨u, huM, huh, ⟨hqq, hqs⟩, hxq, ?_, ?_⟩
  · intro y hy hyx
    have h1 := tendsto_ampApply_mul_left y hη
    have h2 : ∀ n, y * (x * invSqrtOp x n) = x * invSqrtOp x n := fun n => by
      rw [← mul_assoc, hyx]
    simp only [h2] at h1
    exact hΞ.eq_of_tendsto (mul_mem hy huM) huM h1 hη
  · intro e he hea hxe
    have h1 := hΞ.tendsto_ampApply_mul_right he hvM huM hη
    have h2 : ∀ n, x * invSqrtOp x n * e = x * invSqrtOp x n := fun n => by
      rw [mul_assoc, (commute_invSqrtOp x hea n).eq, ← mul_assoc, hxe]
    simp only [h2] at h1
    exact hΞ.eq_of_tendsto (mul_mem huM he) huM h1 hη

/-- A projection has norm at most `1`. -/
theorem norm_le_one_of_isStarProjection {e : H →L[ℂ] H} (he : IsStarProjection e) : ‖e‖ ≤ 1 :=
  norm_le_one_of_partialIsometry
    (by rw [he.isSelfAdjoint.star_eq, he.isIdempotentElem.eq, he.isIdempotentElem.eq])

/-- An operator whose initial operator `star v * v` is a projection is fixed by it on the
right. -/
theorem mul_star_mul_self_of_isStarProjection {v : H →L[ℂ] H}
    (hv : IsStarProjection (star v * v)) : v * (star v * v) = v := by
  have h1 : v * (1 - star v * v) = 0 := by
    rw [← CStarRing.star_mul_self_eq_zero_iff]
    calc star (v * (1 - star v * v)) * (v * (1 - star v * v))
        = star v * v - star v * v * (star v * v) -
          (star v * v * (star v * v) - star v * v * (star v * v) * (star v * v)) := by
          rw [star_mul, star_sub, star_one, hv.isSelfAdjoint.star_eq]; noncomm_ring
      _ = 0 := by simp only [hv.isIdempotentElem.eq, sub_self]
  rw [mul_sub, mul_one, sub_eq_zero] at h1
  exact h1.symm

/-- The difference of a projection and a smaller projection is a projection. -/
theorem isStarProjection_sub_of_mul_eq {e e' : H →L[ℂ] H} (he : IsStarProjection e)
    (he' : IsStarProjection e') (h : e' * e = e') : IsStarProjection (e - e') := by
  have h' : e * e' = e' := by
    have h1 := congrArg star h
    rwa [star_mul, he.isSelfAdjoint.star_eq, he'.isSelfAdjoint.star_eq] at h1
  refine ⟨?_, ?_⟩
  · unfold IsIdempotentElem
    rw [sub_mul, mul_sub, mul_sub, he.isIdempotentElem.eq, he'.isIdempotentElem.eq, h, h', sub_self,
      sub_zero]
  · unfold IsSelfAdjoint
    rw [star_sub, he.isSelfAdjoint.star_eq, he'.isSelfAdjoint.star_eq]

/-- Let `p`, `f` be projections of `M` and `q ≤ f` a projection of `M` that is a right unit of
`p * f`. Then `q` is as close in trace norm to the absolute value of `p * f` as `p` is to `f`. -/
theorem IsTraceSeq.norm_ampApply_sub_sqrt_le (hΞ : M.IsTraceSeq Ξ) {p f q : H →L[ℂ] H}
    (hp : p ∈ M) (hf : f ∈ M) (hqM : q ∈ M) (hpp : IsStarProjection p) (hff : IsStarProjection f)
    (hqproj : IsStarProjection q) (hqf : q * f = q) (hxq : p * f * q = p * f) :
    ‖ampApply Ξ (q - cfc Real.sqrt (star (p * f) * (p * f)))‖ ≤ ‖ampApply Ξ (p - f)‖ := by
  have hps : star p = p := hpp.isSelfAdjoint.star_eq
  have hpi : p * p = p := hpp.isIdempotentElem.eq
  have hfs : star f = f := hff.isSelfAdjoint.star_eq
  have hqq : q * q = q := hqproj.isIdempotentElem.eq
  have hqs : star q = q := hqproj.isSelfAdjoint.star_eq
  have hfq : f * q = q := by
    have h1 := congrArg star hqf
    rwa [star_mul, hfs, hqs] at h1
  obtain ⟨x, hx⟩ : ∃ x : H →L[ℂ] H, x = p * f := ⟨_, rfl⟩
  rw [← hx] at hxq ⊢
  have hxx : star x * x = f * p * f := by
    rw [hx, star_mul, hps, hfs, mul_assoc f p, ← mul_assoc p p, hpi, mul_assoc]
  obtain ⟨h, hh⟩ : ∃ h : H →L[ℂ] H, h = cfc Real.sqrt (star x * x) := ⟨_, rfl⟩
  rw [← hh]
  have hhs : star h = h := by rw [hh]; exact PolarAux.star_sqrt x
  have hhh : h * h = star x * x := by rw [hh]; exact PolarAux.sqrt_mul_sqrt x
  have haq : star x * x * q = star x * x := by rw [mul_assoc, hxq]
  have hqa : q * (star x * x) = star x * x := by
    have h1 := congrArg star haq
    rwa [star_mul, hqs, star_mul, star_star] at h1
  have hhq : h * q = h := by
    have h1 : h * (1 - q) = 0 := by
      rw [← CStarRing.star_mul_self_eq_zero_iff]
      calc star (h * (1 - q)) * (h * (1 - q)) = (1 - q) * (h * h) * (1 - q) := by
            rw [star_mul, star_sub, star_one, hqs, hhs]; simp only [mul_assoc]
        _ = 0 := by rw [hhh, mul_assoc, mul_sub, mul_one, haq, sub_self, mul_zero]
    rw [mul_sub, mul_one, sub_eq_zero] at h1
    exact h1.symm
  have hqh : q * h = h := by
    have h1 := congrArg star hhq
    rwa [star_mul, hqs, hhs] at h1
  have hah : star x * x ≤ h := by
    rw [hh]
    refine PolarAux.le_sqrt_of_norm_le_one x ?_
    rw [hx]
    exact (norm_mul_le p f).trans (mul_le_one₀ (norm_le_one_of_isStarProjection hpp)
      (norm_nonneg f) (norm_le_one_of_isStarProjection hff))
  have h1 : star (q - h) * (q - h) = q - h - h + star x * x := by
    rw [star_sub, hqs, hhs, sub_mul, mul_sub, mul_sub, hqq, hqh, hhq, hhh]; abel
  have h2 : (vecSum Ξ (star x * x)).re ≤ (vecSum Ξ h).re :=
    (Complex.le_def.1 (vecSum_mono Ξ hah)).1
  have h4 : star x * x = q * p * q := by
    calc star x * x = q * (star x * x) * q := by rw [hqa, haq]
      _ = q * p * q := by rw [hxx, ← mul_assoc, ← mul_assoc, hqf, mul_assoc, hfq]
  have h3 : q - star x * x = star ((1 - p) * q) * ((1 - p) * q) := by
    have h5 : (1 - p) * (1 - p) = 1 - p := hpp.one_sub.isIdempotentElem.eq
    symm
    calc star ((1 - p) * q) * ((1 - p) * q) = q * ((1 - p) * (1 - p)) * q := by
          rw [star_mul, star_sub, star_one, hps, hqs]; simp only [mul_assoc]
      _ = q - q * p * q := by rw [h5, mul_sub, mul_one, sub_mul, hqq]
      _ = q - star x * x := by rw [h4]
  have h6 : ‖ampApply Ξ ((1 - p) * q)‖ ≤ ‖ampApply Ξ (p - f)‖ := by
    have h7 : (1 - p) * q = (1 - p) * ((f - p) * q) := by
      rw [sub_mul f p q, hfq, mul_sub (1 - p), sub_mul 1 p (p * q), one_mul, ← mul_assoc p p q,
        hpi, sub_self, sub_zero]
    have h8 : ‖ampApply Ξ (f - p)‖ = ‖ampApply Ξ (p - f)‖ := by
      rw [ampApply_sub, ampApply_sub, norm_sub_rev]
    rw [h7]
    calc ‖ampApply Ξ ((1 - p) * ((f - p) * q))‖
        ≤ ‖1 - p‖ * ‖ampApply Ξ ((f - p) * q)‖ := norm_ampApply_mul_left_le Ξ _ _
      _ ≤ 1 * (‖q‖ * ‖ampApply Ξ (f - p)‖) :=
          mul_le_mul (norm_le_one_of_isStarProjection hpp.one_sub)
            (norm_ampApply_mul_le hΞ.mul_comm (sub_mem hf hp) hqM) (norm_nonneg _) zero_le_one
      _ ≤ 1 * (1 * ‖ampApply Ξ (p - f)‖) := by
          rw [h8]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (norm_le_one_of_isStarProjection hqproj) (norm_nonneg _)) zero_le_one
      _ = ‖ampApply Ξ (p - f)‖ := by rw [one_mul, one_mul]
  have h8 : ‖ampApply Ξ (q - h)‖ ^ 2 ≤ ‖ampApply Ξ (p - f)‖ ^ 2 := by
    rw [← re_vecSum_star_mul_self, h1]
    have h9 : (vecSum Ξ (q - star x * x)).re ≤ ‖ampApply Ξ (p - f)‖ ^ 2 := by
      rw [h3, re_vecSum_star_mul_self]
      exact pow_le_pow_left₀ (norm_nonneg _) h6 2
    rw [vecSum_sub, Complex.sub_re] at h9
    rw [vecSum_add, vecSum_sub, vecSum_sub, Complex.add_re, Complex.sub_re, Complex.sub_re]
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h8

/-- For two projections `p`, `f` of `M` there is a partial isometry `u` of `M` from a
subprojection `q = star u * u` of `f` into `p` such that both `f - q` and `u - q` are small in
trace norm when `p - f` is: `‖f - q‖₂ ≤ ‖p - f‖₂` and `‖u - q‖₂ ≤ 3 ‖p - f‖₂` (`u` is the polar
part of `p * f`). -/
theorem IsTraceSeq.exists_partialIsometry_le_near (hΞ : M.IsTraceSeq Ξ)
    {p f : H →L[ℂ] H} (hp : p ∈ M) (hf : f ∈ M) (hpp : IsStarProjection p)
    (hff : IsStarProjection f) :
    ∃ u ∈ M, IsStarProjection (star u * u) ∧ star u * u * f = star u * u ∧ p * u = u ∧
      ‖ampApply Ξ (f - star u * u)‖ ≤ ‖ampApply Ξ (p - f)‖ ∧
      ‖ampApply Ξ (u - star u * u)‖ ≤ 3 * ‖ampApply Ξ (p - f)‖ := by
  have hps : star p = p := hpp.isSelfAdjoint.star_eq
  have hpi : p * p = p := hpp.isIdempotentElem.eq
  have hfs : star f = f := hff.isSelfAdjoint.star_eq
  have hfi : f * f = f := hff.isIdempotentElem.eq
  have hxM : p * f ∈ M := mul_mem hp hf
  have hxx : star (p * f) * (p * f) = f * p * f := by
    rw [star_mul, hps, hfs, mul_assoc f p, ← mul_assoc p p, hpi, mul_assoc]
  have hfa : Commute f (star (p * f) * (p * f)) := by
    unfold Commute SemiconjBy
    rw [hxx, ← mul_assoc, ← mul_assoc, hfi, mul_assoc (f * p), hfi]
  obtain ⟨u, huM, huh, hqproj, hxq, hleft, hright⟩ := hΞ.exists_polar hxM
  have hpu : p * u = u := hleft p hp (by rw [← mul_assoc, hpi])
  have huf : u * f = u := hright f hf hfa (by rw [mul_assoc, hfi])
  have huq : u * (star u * u) = u := mul_star_mul_self_of_isStarProjection hqproj
  have hu1 : ‖u‖ ≤ 1 := norm_le_one_of_partialIsometry (by rw [mul_assoc, huq])
  obtain ⟨q, hq⟩ : ∃ q : H →L[ℂ] H, q = star u * u := ⟨_, rfl⟩
  rw [← hq] at hqproj hxq huq
  have hqM : q ∈ M := by rw [hq]; exact mul_mem (star_mem huM) huM
  have hqf : q * f = q := by rw [hq, mul_assoc, huf]
  have hfq : f * q = q := by
    have h1 := congrArg star hqf
    rwa [star_mul, hfs, hqproj.isSelfAdjoint.star_eq] at h1
  have hgproj : IsStarProjection (f - q) := isStarProjection_sub_of_mul_eq hff hqproj hqf
  have hEg : ‖ampApply Ξ (f - q)‖ ≤ ‖ampApply Ξ (p - f)‖ := by
    have hpq : p * q = p * f := by rw [← hxq, mul_assoc, hfq]
    have h1 : (f - p) * (f - q) = f - q := by
      rw [sub_mul, mul_sub f f q, hfi, hfq, mul_sub p f q, hpq, sub_self, sub_zero]
    have h2 : ‖ampApply Ξ (f - p)‖ = ‖ampApply Ξ (p - f)‖ := by
      rw [ampApply_sub, ampApply_sub, norm_sub_rev]
    calc ‖ampApply Ξ (f - q)‖ = ‖ampApply Ξ ((f - p) * (f - q))‖ := by rw [h1]
      _ ≤ ‖f - q‖ * ‖ampApply Ξ (f - p)‖ :=
          norm_ampApply_mul_le hΞ.mul_comm (sub_mem hf hp) (sub_mem hf hqM)
      _ ≤ 1 * ‖ampApply Ξ (p - f)‖ := by
          rw [h2]
          exact mul_le_mul_of_nonneg_right (norm_le_one_of_isStarProjection hgproj)
            (norm_nonneg _)
      _ = ‖ampApply Ξ (p - f)‖ := one_mul _
  have hEqh := hΞ.norm_ampApply_sub_sqrt_le hp hf hqM hpp hff hqproj hqf hxq
  obtain ⟨h, hh⟩ : ∃ h : H →L[ℂ] H, h = cfc Real.sqrt (star (p * f) * (p * f)) := ⟨_, rfl⟩
  rw [← hh] at huh hEqh
  have h1 : u - q = u * (q - h) + ((p - f) * f + (f - q)) := by
    rw [mul_sub, huq, huh, sub_mul, hfi]; abel
  have e1 : ‖ampApply Ξ (u * (q - h))‖ ≤ ‖ampApply Ξ (p - f)‖ :=
    calc ‖ampApply Ξ (u * (q - h))‖ ≤ ‖u‖ * ‖ampApply Ξ (q - h)‖ :=
          norm_ampApply_mul_left_le Ξ u _
      _ ≤ 1 * ‖ampApply Ξ (p - f)‖ := mul_le_mul hu1 hEqh (norm_nonneg _) zero_le_one
      _ = ‖ampApply Ξ (p - f)‖ := one_mul _
  have e2 : ‖ampApply Ξ ((p - f) * f)‖ ≤ ‖ampApply Ξ (p - f)‖ :=
    calc ‖ampApply Ξ ((p - f) * f)‖ ≤ ‖f‖ * ‖ampApply Ξ (p - f)‖ :=
          norm_ampApply_mul_le hΞ.mul_comm (sub_mem hp hf) hf
      _ ≤ 1 * ‖ampApply Ξ (p - f)‖ :=
          mul_le_mul_of_nonneg_right (norm_le_one_of_isStarProjection hff) (norm_nonneg _)
      _ = ‖ampApply Ξ (p - f)‖ := one_mul _
  have hEuq : ‖ampApply Ξ (u - q)‖ ≤ 3 * ‖ampApply Ξ (p - f)‖ := by
    rw [h1, ampApply_add, ampApply_add]
    calc ‖ampApply Ξ (u * (q - h)) + (ampApply Ξ ((p - f) * f) + ampApply Ξ (f - q))‖
        ≤ ‖ampApply Ξ (u * (q - h))‖ + (‖ampApply Ξ ((p - f) * f)‖ + ‖ampApply Ξ (f - q)‖) :=
          (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
      _ ≤ 3 * ‖ampApply Ξ (p - f)‖ := by linarith
  subst hq
  exact ⟨u, huM, hqproj, hqf, hpu, hEg, hEuq⟩

/-- Two projections of equal trace are joined by a partial isometry that is close to the second
projection in trace norm, as soon as projections of equal trace are equivalent: there is `v` in
`M` with `star v * v = f`, `v * star v = p` and `‖v - f‖₂ ≤ 5 ‖p - f‖₂`. -/
theorem IsTraceSeq.exists_partialIsometry_near_of_equiv (hΞ : M.IsTraceSeq Ξ)
    (hequiv : ∀ e e' : H →L[ℂ] H, e ∈ M → e' ∈ M → IsStarProjection e → IsStarProjection e' →
      vecSum Ξ e = vecSum Ξ e' → ∃ w ∈ M, star w * w = e ∧ w * star w = e')
    {p f : H →L[ℂ] H} (hp : p ∈ M) (hf : f ∈ M) (hpp : IsStarProjection p)
    (hff : IsStarProjection f) (htr : vecSum Ξ p = vecSum Ξ f) :
    ∃ v ∈ M, star v * v = f ∧ v * star v = p ∧
      ‖ampApply Ξ (v - f)‖ ≤ 5 * ‖ampApply Ξ (p - f)‖ := by
  have hps : star p = p := hpp.isSelfAdjoint.star_eq
  obtain ⟨u, huM, hqproj, hqf, hpu, hEg, hEuq⟩ := hΞ.exists_partialIsometry_le_near hp hf hpp hff
  have huq : u * (star u * u) = u := mul_star_mul_self_of_isStarProjection hqproj
  obtain ⟨q, hq⟩ : ∃ q : H →L[ℂ] H, q = star u * u := ⟨_, rfl⟩
  rw [← hq] at hqproj hqf hEg hEuq huq
  have hqs : star q = q := hqproj.isSelfAdjoint.star_eq
  have hqM : q ∈ M := by rw [hq]; exact mul_mem (star_mem huM) huM
  have huf : u * f = u := by
    calc u * f = u * (q * f) := by rw [← mul_assoc, huq]
      _ = u := by rw [hqf, huq]
  -- the defect projection `g = f - q`
  obtain ⟨g, hg⟩ : ∃ g : H →L[ℂ] H, g = f - q := ⟨_, rfl⟩
  rw [← hg] at hEg
  have hgproj : IsStarProjection g := by
    rw [hg]; exact isStarProjection_sub_of_mul_eq hff hqproj hqf
  have hgM : g ∈ M := by rw [hg]; exact sub_mem hf hqM
  have hgs : star g = g := hgproj.isSelfAdjoint.star_eq
  have hgg : g * g = g := hgproj.isIdempotentElem.eq
  have hug : u * g = 0 := by rw [hg, mul_sub, huf, huq, sub_self]
  -- the final projection `p₀ = u * star u`
  obtain ⟨p₀, hp₀⟩ : ∃ p₀ : H →L[ℂ] H, p₀ = u * star u := ⟨_, rfl⟩
  have hp₀M : p₀ ∈ M := by rw [hp₀]; exact mul_mem huM (star_mem huM)
  have hp₀proj : IsStarProjection p₀ := by
    refine ⟨?_, ?_⟩
    · unfold IsIdempotentElem
      rw [hp₀, mul_assoc, ← mul_assoc (star u), ← hq, ← mul_assoc, huq]
    · unfold IsSelfAdjoint
      rw [hp₀, star_mul, star_star]
  have hup : star u * p = star u := by
    have h1 := congrArg star hpu
    rwa [star_mul, hps] at h1
  have hp₀p : p₀ * p = p₀ := by rw [hp₀, mul_assoc, hup]
  obtain ⟨r, hr⟩ : ∃ r : H →L[ℂ] H, r = p - p₀ := ⟨_, rfl⟩
  have hrproj : IsStarProjection r := by
    rw [hr]; exact isStarProjection_sub_of_mul_eq hpp hp₀proj hp₀p
  have hrM : r ∈ M := by rw [hr]; exact sub_mem hp hp₀M
  have htr' : vecSum Ξ g = vecSum Ξ r := by
    rw [hg, hr, vecSum_sub, vecSum_sub, htr, hp₀, hq, hΞ.mul_comm u huM (star u) (star_mem huM)]
  obtain ⟨w, hwM, hww, hww'⟩ := hequiv g r hgM hrM hgproj hrproj htr'
  have hwg : w * g = w := by
    rw [← hww]; exact mul_star_mul_self_of_isStarProjection (by rw [hww]; exact hgproj)
  have hrw : r * w = w := by rw [← hww', mul_assoc, hww, hwg]
  have hur : star u * r = 0 := by
    have h3 : star u * p₀ = star u := by
      have h2 := congrArg star huq
      rw [star_mul, hqs] at h2
      rw [hp₀, ← mul_assoc, ← hq, h2]
    rw [hr, mul_sub, hup, h3, sub_self]
  have huw : star u * w = 0 := by rw [← hrw, ← mul_assoc, hur, zero_mul]
  have hwu : star w * u = 0 := by
    have h1 := congrArg star huw
    rwa [star_mul, star_star, star_zero] at h1
  have huw' : u * star w = 0 := by
    rw [← hwg, star_mul, hgs, ← mul_assoc, hug, zero_mul]
  have hwu' : w * star u = 0 := by
    have h1 := congrArg star huw'
    rwa [star_mul, star_star, star_zero] at h1
  have hEw : ‖ampApply Ξ w‖ = ‖ampApply Ξ g‖ := by
    have h1 : ‖ampApply Ξ w‖ ^ 2 = ‖ampApply Ξ g‖ ^ 2 := by
      rw [← re_vecSum_star_mul_self, ← re_vecSum_star_mul_self, hww, hgs, hgg]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1
  refine ⟨u + w, add_mem huM hwM, ?_, ?_, ?_⟩
  · rw [star_add, add_mul, mul_add, mul_add, ← hq, huw, hwu, hww, hg]
    abel
  · rw [star_add, add_mul, mul_add, mul_add, ← hp₀, huw', hwu', hww', hr]
    abel
  · have h1 : u + w - f = u - q + w - g := by rw [hg]; abel
    rw [h1, ampApply_sub, ampApply_add]
    calc ‖ampApply Ξ (u - q) + ampApply Ξ w - ampApply Ξ g‖
        ≤ ‖ampApply Ξ (u - q) + ampApply Ξ w‖ + ‖ampApply Ξ g‖ := norm_sub_le _ _
      _ ≤ ‖ampApply Ξ (u - q)‖ + ‖ampApply Ξ w‖ + ‖ampApply Ξ g‖ :=
          add_le_add_left (norm_add_le _ _) _
      _ ≤ 5 * ‖ampApply Ξ (p - f)‖ := by rw [hEw]; linarith

/-- **A partial isometry near a projection.** In a factor `M` with a trace sequence, two
projections `p`, `f` of equal trace are the final and the initial projection of a partial
isometry `v` of `M` with `‖v - f‖₂ ≤ 5 ‖p - f‖₂` in trace norm. -/
theorem IsTraceSeq.exists_partialIsometry_near (hM : M.IsFactorB) (hΞ : M.IsTraceSeq Ξ)
    {p f : H →L[ℂ] H} (hp : p ∈ M) (hf : f ∈ M) (hpp : IsStarProjection p)
    (hff : IsStarProjection f) (htr : vecSum Ξ p = vecSum Ξ f) :
    ∃ v ∈ M, star v * v = f ∧ v * star v = p ∧
      ‖ampApply Ξ (v - f)‖ ≤ 5 * ‖ampApply Ξ (p - f)‖ :=
  hΞ.exists_partialIsometry_near_of_equiv
    (fun _ _ he he' hee hee' h => hΞ.exists_partialIsometry_of_vecSum_eq hM he he' hee hee' h)
    hp hf hpp hff htr

end VonNeumannAlgebra
