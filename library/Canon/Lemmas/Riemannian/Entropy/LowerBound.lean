/-
A lower bound for the entropy of a fixed metric.
-/
import Canon.Lemmas.Riemannian.Entropy.Sobolev
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The logarithmic Sobolev bound for Perelman's entropy

For a fixed metric on a compact manifold of dimension `n ≥ 1` the entropy `W(g, u, τ)` of smooth
positive densities of integral one is bounded below, uniformly in `τ ∈ (0, τmax]`.

* `Riemannian.Global.gradInner_self_div_eq`: `|du|²/u = 4 |d√u|²`.
* `Riemannian.Global.exists_le_entropy`: the bound. The logarithm is compared with its tangent at
  the bound of `∫ w^q` given by the scaled Sobolev inequality, `w = √u`; the powers of `τ` cancel.
-/

open scoped Manifold ContDiff Topology
open Bundle MeasureTheory Set

namespace Riemannian

namespace Entropy

/-- The tangent of the logarithm bounds `u log u` by `|√u|^q` and `u`. -/
theorem mul_log_le_tangent {u q T : ℝ} (hu : 0 < u) (hq : 2 < q) (hT : 0 < T) :
    u * Real.log u ≤ 2 / (q - 2) * (|√u| ^ q / T + (Real.log T - 1) * u) := by
  have hw : 0 < √u := Real.sqrt_pos.2 hu
  have hq2 : 0 < q - 2 := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos (Real.rpow_pos_of_pos hw (q - 2)) hT)
  rw [Real.log_div (Real.rpow_pos_of_pos hw _).ne' hT.ne', Real.log_rpow hw,
    Real.log_sqrt hu.le] at h
  have he : |√u| ^ q = u * √u ^ (q - 2) := by
    rw [abs_of_pos hw]
    calc √u ^ q = √u ^ ((2 : ℝ) + (q - 2)) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hw, Real.rpow_two, Real.sq_sqrt hu.le]
  have h2 := mul_le_mul_of_nonneg_left h hu.le
  rw [he, div_mul_eq_mul_div, le_div_iff₀ hq2, mul_div_assoc]
  linarith

/-- A multiple of `log t` is at most `4 t` plus a constant. -/
theorem mul_log_le_four_mul {k t : ℝ} (hk : 0 < k) (ht : 0 < t) :
    k * Real.log t ≤ 4 * t - k * (1 + Real.log (4 / k)) := by
  have h := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (mul_pos (div_pos four_pos hk) ht)) hk.le
  rw [Real.log_mul (div_pos four_pos hk).ne' ht.ne', mul_sub, ← mul_assoc,
    mul_div_cancel₀ _ hk.ne'] at h
  linarith

/-- The tangent bound for `negMulLog (w²)`. -/
theorem tangent_le_negMulLog_sq {w q T : ℝ} (hq : 2 < q) (hT : 0 < T) :
    -(2 / (q - 2) * (|w| ^ q / T + (Real.log T - 1) * w ^ 2)) ≤ Real.negMulLog (w ^ 2) := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [Real.zero_rpow (show q ≠ 0 by linarith)]
  · have h := mul_log_le_tangent (show 0 < w ^ 2 by positivity) hq hT
    rw [Real.sqrt_sq_eq_abs, abs_abs] at h
    rw [Real.negMulLog]
    linarith

/-- The constant of the logarithmic Sobolev bound obtained from `∫ |w|^q ≤ D (...)^(q/2)` when
`R ≥ -B`, at the scales up to `τmax`. -/
noncomputable def logSobolevBound (n : ℕ) (q D B τmax : ℝ) : ℝ :=
  τmax * B + 2 / (q - 2) * Real.log D - q / (q - 2) * (1 + Real.log (4 / (q / (q - 2)))) + 4
    + (n : ℝ) / 2 * Real.log (4 * Real.pi) + n

end Entropy

namespace Global

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))

omit [IsManifold (𝓡 n) ∞ M] in
/-- The square root of a smooth positive function is smooth. -/
theorem contMDiff_sqrt {u : M → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u) (hpos : ∀ x, 0 < u x) :
    ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => √(u x) := fun x =>
  (Real.contDiffAt_sqrt (hpos x).ne').comp_contMDiffAt (hu x)

/-- For positive `u` one has `|du|²/u = 4 |d√u|²`. -/
theorem gradInner_self_div_eq {u : M → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u)
    (hpos : ∀ x, 0 < u x) (x : M) :
    gradInner g u u x / u x = 4 * gradInner g (fun z => √(u z)) (fun z => √(u z)) x := by
  have h := gradInner_mul_sq_add g (contMDiff_sqrt hu hpos) 1 0 x
  have he : (fun z => 1 * (√(u z) ^ 2 + 0)) = u :=
    funext fun z => by rw [Real.sq_sqrt (hpos z).le, add_zero, one_mul]
  rw [he] at h
  rw [h, div_eq_iff (hpos x).ne', mul_pow, Real.sq_sqrt (hpos x).le]
  ring

variable [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

/-- The logarithmic Sobolev bound for one function, from a bound of its `L^q` norm. -/
theorem neg_logSobolevBound_le {τ τmax q D B : ℝ} {w : M → ℝ}
    (hw : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ w) (hq : 2 < q) (hD : 0 < D) (hB : 0 ≤ B)
    (hτ : τ ∈ Ioc 0 τmax) (hR : ∀ x, w x ≠ 0 → -B ≤ scal g x)
    (hone : ∫ x, w x ^ 2 ∂(Riemannian.volumeMeasure g) = 1)
    (hS : ∫ x, |w x| ^ q ∂(Riemannian.volumeMeasure g) ≤
      D * (τ ^ (-((n : ℝ) * (1 / 2 - 1 / q))) *
        (τ * (∫ x, gradInner g w w x ∂(Riemannian.volumeMeasure g)) + 1)) ^ (q / 2)) :
    -Entropy.logSobolevBound n q D B τmax ≤
      τ * (∫ x, (4 * gradInner g w w x + scal g x * w x ^ 2) ∂(Riemannian.volumeMeasure g))
        + (∫ x, Real.negMulLog (w x ^ 2) ∂(Riemannian.volumeMeasure g))
        - ((n : ℝ) / 2 * Real.log (4 * Real.pi * τ) + n) := by
  have hq0 : 0 < q := by linarith
  have hq2 : 0 < q - 2 := by linarith
  have hqn : 0 < q / (q - 2) := div_pos hq0 hq2
  set μ := Riemannian.volumeMeasure g
  have hI : ∀ {F : M → ℝ}, Continuous F → Integrable F μ := fun hF => integrable_of_continuous g hF
  have hA := hI (contMDiff_gradInner g hw hw).continuous
  have hL : Integrable (fun x => Real.negMulLog (w x ^ 2)) μ :=
    hI (Real.continuous_negMulLog.comp (hw.continuous.pow 2))
  have hU : Integrable (fun x => w x ^ 2) μ := hI (hw.continuous.pow 2)
  have hRU : Integrable (fun x => scal g x * w x ^ 2) μ :=
    hI ((contMDiff_scal g).continuous.mul (hw.continuous.pow 2))
  have hP := hI (hw.continuous.abs.rpow_const fun _ => Or.inr hq0.le)
  set A := ∫ x, gradInner g w w x ∂μ with hAdef
  have hA0 : 0 ≤ A := integral_nonneg (gradInner_self_nonneg g w)
  set X := τ * A + 1 with hXdef
  have hX : 0 < X := by linarith [mul_nonneg hτ.1.le hA0]
  set θ := (n : ℝ) * (1 / 2 - 1 / q) with hθ
  set T := D * (τ ^ (-θ) * X) ^ (q / 2) with hTdef
  have hY : 0 < τ ^ (-θ) * X := mul_pos (Real.rpow_pos_of_pos hτ.1 _) hX
  have hT : 0 < T := mul_pos hD (Real.rpow_pos_of_pos hY _)
  have hlogT : 2 / (q - 2) * Real.log T =
      2 / (q - 2) * Real.log D + q / (q - 2) * Real.log X - (n : ℝ) / 2 * Real.log τ := by
    rw [hTdef, Real.log_mul hD.ne' (Real.rpow_pos_of_pos hY _).ne', Real.log_rpow hY,
      Real.log_mul (Real.rpow_pos_of_pos hτ.1 _).ne' hX.ne', Real.log_rpow hτ.1, hθ]
    field_simp
    ring
  have hlog : -(2 / (q - 2) * Real.log T) ≤ ∫ x, Real.negMulLog (w x ^ 2) ∂μ := by
    calc -(2 / (q - 2) * Real.log T)
        ≤ -(2 / (q - 2) * ((∫ x, |w x| ^ q ∂μ) / T + (Real.log T - 1))) := by
          refine neg_le_neg (mul_le_mul_of_nonneg_left ?_ (div_pos two_pos hq2).le)
          linarith [(div_le_one hT).2 hS]
      _ = ∫ x, -(2 / (q - 2) * (|w x| ^ q / T + (Real.log T - 1) * w x ^ 2)) ∂μ := by
          rw [integral_neg, integral_const_mul, integral_add (hP.div_const T) (hU.const_mul _),
            integral_div, integral_const_mul, hone, mul_one]
      _ ≤ _ := integral_mono (((hP.div_const T).add (hU.const_mul _)).const_mul _).neg hL
          fun x => Entropy.tangent_le_negMulLog_sq hq hT
  have hscal : 4 * A - B ≤ ∫ x, (4 * gradInner g w w x + scal g x * w x ^ 2) ∂μ := by
    rw [integral_add (hA.const_mul 4) hRU, integral_const_mul]
    have : -B ≤ ∫ x, scal g x * w x ^ 2 ∂μ := by
      calc -B = ∫ x, -B * w x ^ 2 ∂μ := by rw [integral_const_mul, hone, mul_one]
        _ ≤ _ := integral_mono (hU.const_mul _) hRU fun x => by
            rcases eq_or_ne (w x) 0 with h0 | h0
            · simp [h0]
            · exact mul_le_mul_of_nonneg_right (hR x h0) (sq_nonneg _)
    linarith
  have hk := Entropy.mul_log_le_four_mul hqn hX
  have h4 : Real.log (4 * Real.pi * τ) = Real.log (4 * Real.pi) + Real.log τ :=
    Real.log_mul (by positivity) hτ.1.ne'
  have h5 := mul_le_mul_of_nonneg_left hscal hτ.1.le
  have h6 : τ * B ≤ τmax * B := mul_le_mul_of_nonneg_right hτ.2 hB
  rw [h4, Entropy.logSobolevBound]
  rw [hXdef] at hk hlogT
  linarith

/-- **The logarithmic Sobolev bound.** On a compact manifold of dimension `n ≥ 1` the entropy of a
fixed metric is bounded below, uniformly over smooth positive densities of integral one and over
the scales `τ ∈ (0, τmax]`. -/
theorem exists_le_entropy (hn : 1 ≤ n) (τmax : ℝ) :
    ∃ C : ℝ, ∀ τ ∈ Ioc 0 τmax, ∀ u : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u → (∀ x, 0 < u x) →
      ∫ x, u x ∂(Riemannian.volumeMeasure g) = 1 → -C ≤ entropy g τ u := by
  obtain ⟨q, hq, hD⟩ := exists_integral_rpow_le g hn
  obtain ⟨D, hD0, hDb⟩ := hD τmax
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    (contMDiff_scal g).continuous.continuousOn
  refine ⟨Entropy.logSobolevBound n q D |B| τmax, fun τ hτ u hu hpos hone => ?_⟩
  set μ := Riemannian.volumeMeasure g
  set w : M → ℝ := fun x => √(u x) with hwdef
  have hw : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ w := contMDiff_sqrt hu hpos
  have hsq : ∀ x, w x ^ 2 = u x := fun x => Real.sq_sqrt (hpos x).le
  have hm : ∫ x, w x ^ 2 ∂μ = 1 := by simpa only [hsq] using hone
  refine (neg_logSobolevBound_le g hw hq hD0 (abs_nonneg B) hτ (fun x _ => neg_le_of_abs_le
    ((hB x (mem_univ x)).trans (le_abs_self B))) hm (by
      have h := hDb τ hτ w hw
      rwa [hm] at h)).trans_eq ?_
  have hA := integrable_of_continuous g (f := fun x => 4 * gradInner g w w x + scal g x * w x ^ 2)
    ((continuous_const.mul (contMDiff_gradInner g hw hw).continuous).add
      ((contMDiff_scal g).continuous.mul (hw.continuous.pow 2)))
  have hB' := integrable_of_continuous g (f := fun x => Real.negMulLog (w x ^ 2))
    (Real.continuous_negMulLog.comp (hw.continuous.pow 2))
  have hC := integrable_of_continuous g (f := fun x => w x ^ 2) (hw.continuous.pow 2)
  have he : ∀ x, entropyDensity g τ u x = τ * (4 * gradInner g w w x + scal g x * w x ^ 2)
      + Real.negMulLog (w x ^ 2) - ((n : ℝ) / 2 * Real.log (4 * Real.pi * τ) + n) * w x ^ 2 :=
    fun x => by
      simp only [entropyDensity, gradInner_self_div_eq g hu hpos, hsq, Real.negMulLog]
      ring
  simp only [entropy, he]
  have hAB : Integrable (fun x => τ * (4 * gradInner g w w x + scal g x * w x ^ 2)
      + Real.negMulLog (w x ^ 2)) μ := (hA.const_mul τ).add hB'
  rw [integral_sub hAB (hC.const_mul _), integral_add (hA.const_mul τ) hB', integral_const_mul,
    integral_const_mul, hm, mul_one]

end Global

end Riemannian
