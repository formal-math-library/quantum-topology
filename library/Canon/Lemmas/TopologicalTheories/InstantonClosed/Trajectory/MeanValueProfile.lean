/-
The radial profile of a supersolution with a pole in dimension four.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# A radial profile for the mean value inequality

Let `q` be nearly the square distance to a point in dimension four, so that the square gradient
`P` of `q` differs from `4 q` by `C q √q` and its Laplacian `T` from `8` by `C √q`.  The profile
`(q + ε²)⁻¹ + (3 C + r⁻¹) (q + ε²)^(-1/2) + B (log (2 r²) - log (q + ε²))`, cut off outside the
ball of radius `r`, has `F'' P + F' T + K F` at most a multiple of `r⁻⁴` less
`r⁻¹ (q + ε²)^(-3/2) / 8` in the ball, and a further `8 ε² / (q + ε²)³` less near the pole.

## Main result

* `FarTopology.InstantonClosed.exists_parametrix_le`: the differential inequality of the profile.
-/

open Real Set Filter Topology
open scoped ContDiff

noncomputable section

namespace FarTopology.InstantonClosed

/-- A smooth function that is one up to a quarter and zero from one on. -/
def radialCutoff (x : ℝ) : ℝ := smoothTransition (4 / 3 * (1 - x))

/-- The singular profile at the square distance `s`. -/
def poleProfile (C B r s : ℝ) : ℝ :=
  s⁻¹ + (3 * C + r⁻¹) * (√s)⁻¹ + B * (log (2 * r ^ 2) - log s)

/-- The profile of the parametrix at the square distance `q`. -/
def parametrix (C K r ε q : ℝ) : ℝ :=
  radialCutoff (q / r ^ 2) * poleProfile C (2 * C ^ 2 + K) r (q + ε ^ 2)

/-- The derivative of the singular profile. -/
theorem hasDerivAt_poleProfile {C B r s : ℝ} (hs : 0 < s) :
    HasDerivAt (poleProfile C B r)
      (-(s ^ 2)⁻¹ - (3 * C + r⁻¹) / (2 * s * √s) - B / s) s := by
  have hw : 0 < √s := sqrt_pos.2 hs
  have h1 : HasDerivAt (fun s : ℝ => (√s)⁻¹) (-(1 / (2 * √s)) / √s ^ 2) s :=
    (hasDerivAt_sqrt hs.ne').fun_inv hw.ne'
  have h2 := ((hasDerivAt_inv hs.ne').add (h1.const_mul (3 * C + r⁻¹))).add
    (((hasDerivAt_log hs.ne').const_sub (log (2 * r ^ 2))).const_mul B)
  refine h2.congr_deriv ?_
  rw [sq_sqrt hs.le]
  field_simp
  ring

/-- The second derivative of the singular profile. -/
theorem hasDerivAt_poleProfile_deriv {C B r s : ℝ} (hs : 0 < s) :
    HasDerivAt (deriv (poleProfile C B r))
      (2 / s ^ 3 + 3 * (3 * C + r⁻¹) / (4 * s ^ 2 * √s) + B / s ^ 2) s := by
  have heq : deriv (poleProfile C B r) =ᶠ[𝓝 s]
      fun s => -(s ^ 2)⁻¹ - (3 * C + r⁻¹) / (2 * s * √s) - B / s :=
    (eventually_gt_nhds hs).mono fun t ht => (hasDerivAt_poleProfile ht).deriv
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have hw : 0 < √s := sqrt_pos.2 hs
  have h1 := ((((hasDerivAt_pow 2 s).fun_inv (by positivity)).neg).sub
    ((hasDerivAt_const s (3 * C + r⁻¹)).fun_div (((hasDerivAt_id' s).const_mul (2 : ℝ)).mul
      (hasDerivAt_sqrt hs.ne')) (mul_ne_zero (mul_ne_zero two_ne_zero hs.ne') hw.ne'))).sub
    ((hasDerivAt_const s B).fun_div (hasDerivAt_id' s) hs.ne')
  refine h1.congr_deriv ?_
  simp only [Pi.mul_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  have hs2 : s = √s ^ 2 := (sq_sqrt hs.le).symm
  generalize √s = w at hs2 hw ⊢
  subst hs2
  field_simp
  ring

/-- The cut-off is smooth. -/
theorem contDiff_radialCutoff : ContDiff ℝ ∞ radialCutoff :=
  smoothTransition.contDiff.comp (by fun_prop)

/-- The cut-off is one near every point below a quarter. -/
theorem radialCutoff_eventuallyEq_one {x : ℝ} (hx : x < 1 / 4) :
    radialCutoff =ᶠ[𝓝 x] fun _ => 1 :=
  (eventually_lt_nhds hx).mono fun _ h => smoothTransition.one_of_one_le (by linarith)

/-- The cut-off is zero near every point above one. -/
theorem radialCutoff_eventuallyEq_zero {x : ℝ} (hx : 1 < x) :
    radialCutoff =ᶠ[𝓝 x] fun _ => 0 :=
  (eventually_gt_nhds hx).mono fun _ h => smoothTransition.zero_of_nonpos (by linarith)

/-- The cut-off vanishes with two derivatives from one on. -/
theorem radialCutoff_eq_zero {x : ℝ} (hx : 1 ≤ x) :
    radialCutoff x = 0 ∧ deriv radialCutoff x = 0 ∧ deriv (deriv radialCutoff) x = 0 := by
  have h1 : Continuous (deriv radialCutoff) := contDiff_radialCutoff.continuous_deriv (by simp)
  have h2 : Continuous (deriv (deriv radialCutoff)) :=
    (contDiff_infty_iff_deriv.1 contDiff_radialCutoff).2.continuous_deriv (by simp)
  have hzero : ∀ {f : ℝ → ℝ}, Continuous f → (∀ y, 1 < y → f y = 0) → f x = 0 := fun hf h =>
    (isClosed_eq hf continuous_const).closure_subset_iff.2 (fun y hy => h y hy)
      (closure_Ioi (1 : ℝ) ▸ hx)
  refine ⟨hzero contDiff_radialCutoff.continuous fun y hy =>
    (radialCutoff_eventuallyEq_zero hy).eq_of_nhds, hzero h1 fun y hy => ?_,
    hzero h2 fun y hy => ?_⟩
  · rw [(radialCutoff_eventuallyEq_zero hy).deriv_eq, deriv_const]
  · rw [((radialCutoff_eventuallyEq_zero hy).deriv).deriv_eq]
    simp

/-- The first two derivatives of the cut-off are bounded. -/
theorem exists_abs_deriv_radialCutoff_le : ∃ a : ℝ, 0 ≤ a ∧ ∀ x,
    |deriv radialCutoff x| ≤ a ∧ |deriv (deriv radialCutoff) x| ≤ a := by
  have h1 : Continuous (deriv radialCutoff) := contDiff_radialCutoff.continuous_deriv (by simp)
  have h2 : Continuous (deriv (deriv radialCutoff)) :=
    (contDiff_infty_iff_deriv.1 contDiff_radialCutoff).2.continuous_deriv (by simp)
  obtain ⟨a₁, ha₁⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    h1.continuousOn
  obtain ⟨a₂, ha₂⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    h2.continuousOn
  refine ⟨max |a₁| |a₂|, by positivity, fun x => ?_⟩
  rcases lt_or_ge x 0 with hx | hx
  · have h := radialCutoff_eventuallyEq_one (show x < 1 / 4 by linarith)
    rw [h.deriv_eq, h.deriv.deriv_eq]
    simp
  rcases lt_or_ge x 1 with hx1 | hx1
  · exact ⟨((ha₁ x ⟨hx, hx1.le⟩).trans (le_abs_self _)).trans (le_max_left _ _),
      ((ha₂ x ⟨hx, hx1.le⟩).trans (le_abs_self _)).trans (le_max_right _ _)⟩
  · simp [(radialCutoff_eq_zero hx1).2.1, (radialCutoff_eq_zero hx1).2.2]

/-- The parametrix is smooth away from the negative axis. -/
theorem contDiffAt_parametrix {C K r ε q : ℝ} (hq : 0 < q + ε ^ 2) :
    ContDiffAt ℝ ∞ (parametrix C K r ε) q := by
  have hs : ContDiffAt ℝ ∞ (fun q : ℝ => q + ε ^ 2) q := contDiffAt_id.add contDiffAt_const
  have hc : ContDiffAt ℝ ∞ (fun q : ℝ => radialCutoff (q / r ^ 2)) q :=
    contDiff_radialCutoff.contDiffAt.comp q (contDiffAt_id.div_const _)
  exact hc.mul (((hs.inv hq.ne').add (contDiffAt_const.mul
    ((hs.sqrt hq.ne').inv (sqrt_pos.2 hq).ne'))).add
      (contDiffAt_const.mul (contDiffAt_const.sub (hs.log hq.ne'))))

/-- Outside the ball the parametrix vanishes with two derivatives. -/
theorem parametrix_eq_zero {C K r ε q : ℝ} (hr : 0 < r) (hq : r ^ 2 ≤ q) :
    parametrix C K r ε q = 0 ∧ deriv (parametrix C K r ε) q = 0 ∧
      deriv (deriv (parametrix C K r ε)) q = 0 := by
  have hz : parametrix C K r ε q = 0 := by
    rw [parametrix, (radialCutoff_eq_zero ((one_le_div (by positivity)).2 hq)).1, zero_mul]
  have hgt : ∀ y, r ^ 2 < y → parametrix C K r ε =ᶠ[𝓝 y] fun _ => 0 := fun y hy =>
    (eventually_gt_nhds hy).mono fun z hz => by
      simp [parametrix, (radialCutoff_eq_zero ((one_le_div (by positivity)).2 hz.le)).1]
  have hpos : 0 < q + ε ^ 2 := by positivity [lt_of_lt_of_le (pow_pos hr 2) hq]
  have hcl : ∀ {f : ℝ → ℝ}, ContinuousAt f q → (∀ y, r ^ 2 < y → f y = 0) → f q = 0 := by
    intro f hf h
    rcases hq.lt_or_eq with hlt | rfl
    · exact h q hlt
    · exact tendsto_nhds_unique (hf.tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy => (h y hy).symm) :
          Tendsto f (𝓝[>] (r ^ 2)) (𝓝 0))
  have hd : ContinuousAt (deriv (parametrix C K r ε)) q ∧
      ContinuousAt (deriv (deriv (parametrix C K r ε))) q := by
    have hU : IsOpen {y : ℝ | 0 < y + ε ^ 2} := isOpen_lt continuous_const (by fun_prop)
    have h : ContDiffOn ℝ ∞ (parametrix C K r ε) {y : ℝ | 0 < y + ε ^ 2} := fun y hy =>
      (contDiffAt_parametrix hy).contDiffWithinAt
    have h1 := h.deriv_of_isOpen (m := ∞) hU le_rfl
    exact ⟨h1.continuousOn.continuousAt (hU.mem_nhds hpos),
      (h1.deriv_of_isOpen (m := ∞) hU le_rfl).continuousOn.continuousAt (hU.mem_nhds hpos)⟩
  refine ⟨hz, hcl hd.1 fun y hy => ?_, hcl hd.2 fun y hy => ?_⟩
  · rw [(hgt y hy).deriv_eq, deriv_const]
  · rw [(hgt y hy).deriv.deriv_eq]
    simp

/-- The parametrix and its derivatives at a point of its domain. -/
theorem deriv_parametrix {C K r ε q : ℝ} (hq : 0 < q + ε ^ 2) :
    deriv (parametrix C K r ε) q =
        deriv radialCutoff (q / r ^ 2) * (r ^ 2)⁻¹ *
            poleProfile C (2 * C ^ 2 + K) r (q + ε ^ 2) +
          radialCutoff (q / r ^ 2) *
            deriv (poleProfile C (2 * C ^ 2 + K) r) (q + ε ^ 2) ∧
      deriv (deriv (parametrix C K r ε)) q =
        deriv (deriv radialCutoff) (q / r ^ 2) * (r ^ 2)⁻¹ ^ 2 *
            poleProfile C (2 * C ^ 2 + K) r (q + ε ^ 2) +
          2 * (deriv radialCutoff (q / r ^ 2) * (r ^ 2)⁻¹ *
            deriv (poleProfile C (2 * C ^ 2 + K) r) (q + ε ^ 2)) +
          radialCutoff (q / r ^ 2) *
            deriv (deriv (poleProfile C (2 * C ^ 2 + K) r)) (q + ε ^ 2) := by
  set B := 2 * C ^ 2 + K
  have hη : ∀ y, HasDerivAt (fun y => radialCutoff (y / r ^ 2))
      (deriv radialCutoff (y / r ^ 2) * (r ^ 2)⁻¹) y := fun y =>
    ((contDiff_radialCutoff.differentiable (by simp)) _).hasDerivAt.comp y
      (by simpa [div_eq_mul_inv] using (hasDerivAt_id y).div_const (r ^ 2))
  have hη' : ∀ y, HasDerivAt (fun y => deriv radialCutoff (y / r ^ 2) * (r ^ 2)⁻¹)
      (deriv (deriv radialCutoff) (y / r ^ 2) * (r ^ 2)⁻¹ * (r ^ 2)⁻¹) y := fun y =>
    (((contDiff_infty_iff_deriv.1 contDiff_radialCutoff).2.differentiable (by simp))
      _).hasDerivAt.comp y
        (by simpa [div_eq_mul_inv] using (hasDerivAt_id y).div_const (r ^ 2)) |>.mul_const _
  have hF : ∀ y, 0 < y + ε ^ 2 → HasDerivAt (fun y => poleProfile C B r (y + ε ^ 2))
      (deriv (poleProfile C B r) (y + ε ^ 2)) y := fun y hy =>
    (hasDerivAt_poleProfile hy).differentiableAt.hasDerivAt.comp_add_const y (ε ^ 2)
  have h1 : ∀ y, 0 < y + ε ^ 2 → HasDerivAt (parametrix C K r ε)
      (deriv radialCutoff (y / r ^ 2) * (r ^ 2)⁻¹ * poleProfile C B r (y + ε ^ 2) +
        radialCutoff (y / r ^ 2) * deriv (poleProfile C B r) (y + ε ^ 2)) y := fun y hy =>
    (hη y).mul (hF y hy)
  refine ⟨(h1 q hq).deriv, ?_⟩
  have heq : deriv (parametrix C K r ε) =ᶠ[𝓝 q] fun y =>
      deriv radialCutoff (y / r ^ 2) * (r ^ 2)⁻¹ * poleProfile C B r (y + ε ^ 2) +
        radialCutoff (y / r ^ 2) * deriv (poleProfile C B r) (y + ε ^ 2) :=
    ((continuous_id.add continuous_const).continuousAt.eventually (lt_mem_nhds hq)).mono
      fun y hy => (h1 y hy).deriv
  rw [heq.deriv_eq]
  refine (((hη' q).mul (hF q hq)).add ((hη q).mul
    ((hasDerivAt_poleProfile_deriv hq).differentiableAt.hasDerivAt.comp_add_const q
      (ε ^ 2)))).deriv.trans ?_
  ring

/-- **Near the pole the profile is a strict supersolution.** -/
theorem poleProfile_le {C K r ε q s P T : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (hr : 0 < r)
    (hCr : C * r ≤ 1 / 8) (hKr : K * r ^ 2 ≤ 1 / 4) (hs : s = q + ε ^ 2)
    (hs0 : 0 < s) (hsr : s ≤ 2 * r ^ 2) (hP : |P - 4 * q| ≤ C * (q * √q))
    (hT : |T - 8| ≤ C * √q) :
    deriv (deriv (poleProfile C (2 * C ^ 2 + K) r)) s * P +
        deriv (poleProfile C (2 * C ^ 2 + K) r) s * T +
        K * poleProfile C (2 * C ^ 2 + K) r s ≤
      -(8 * ε ^ 2 / s ^ 3) - r⁻¹ / 8 / (s * √s) := by
  set B := 2 * C ^ 2 + K with hB
  have hB0 : 0 ≤ B := by positivity
  rw [(hasDerivAt_poleProfile_deriv hs0).deriv, (hasDerivAt_poleProfile hs0).deriv, poleProfile]
  set w := √s with hw_def
  have hw : 0 < w := sqrt_pos.2 hs0
  have hws : s = w ^ 2 := (sq_sqrt hs0.le).symm
  have hqw : √q ≤ w := sqrt_le_sqrt (by rw [hs]; exact le_add_of_nonneg_right (sq_nonneg ε))
  have hqs : q ≤ s := by rw [hs]; exact le_add_of_nonneg_right (sq_nonneg ε)
  have hPu : P ≤ 4 * (w ^ 2 - ε ^ 2) + C * w ^ 3 := by
    have h := mul_le_mul_of_nonneg_left (mul_le_mul hqs hqw (sqrt_nonneg _) hs0.le) hC
    have h' := (le_abs_self _).trans hP
    rw [hws] at h
    have : q = w ^ 2 - ε ^ 2 := by rw [← hws, hs]; ring
    linarith
  have hTl : 8 - C * w ≤ T := by
    have h := (neg_abs_le _).trans' (neg_le_neg (hT.trans (mul_le_mul_of_nonneg_left hqw hC)))
    linarith
  have hwr : w ≤ 2 * r := by
    rw [hw_def]
    exact (sqrt_le_left (by positivity)).2 (by nlinarith)
  have hL : log (2 * r ^ 2) - log s ≤ 2 * r ^ 2 / w ^ 2 := by
    rw [← log_div (by positivity) hs0.ne', ← hws]
    exact (log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  rw [hws] at hs0 ⊢
  rw [hws] at hL
  have hc2 : 0 ≤ 2 / (w ^ 2) ^ 3 + 3 * (3 * C + r⁻¹) / (4 * (w ^ 2) ^ 2 * w) + B / (w ^ 2) ^ 2 := by
    positivity
  have hc1 : -((w ^ 2) ^ 2)⁻¹ - (3 * C + r⁻¹) / (2 * w ^ 2 * w) - B / w ^ 2 ≤ 0 := by
    have : 0 ≤ ((w ^ 2) ^ 2)⁻¹ + (3 * C + r⁻¹) / (2 * w ^ 2 * w) + B / w ^ 2 := by positivity
    linarith
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hPu hc2)
    (mul_le_mul_of_nonpos_left hTl hc1)) (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hL hB0)) hK)).trans ?_
  have hCw : C * w ≤ 1 / 4 := by
    linarith [mul_le_mul_of_nonneg_left hwr hC]
  have key : 15 / 4 * C ^ 2 - 4 * B + 2 * B * (C * w) + K + 3 * K * (C * w)
      + 2 * B * (K * r ^ 2) ≤ 0 := by
    have := mul_le_mul_of_nonneg_left hCw hB0
    have := mul_le_mul_of_nonneg_left hCw hK
    have := mul_le_mul_of_nonneg_left hKr hB0
    nlinarith [sq_nonneg C]
  have hlin : (5 * C / (4 * r)) + K * w / r - 7 / 8 / (r * w) ≤ 0 := by
    rw [show 5 * C / (4 * r) + K * w / r - 7 / 8 / (r * w) =
      (5 / 4 * (C * w) + K * w ^ 2 - 7 / 8) / (r * w) by field_simp]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [mul_le_mul_of_nonneg_left hsr hK,
      hws]) (by positivity)
  have hneg : (15 / 4 * C ^ 2 - 4 * B + 2 * B * (C * w) + K + 3 * K * (C * w)
      + 2 * B * (K * r ^ 2)) / w ^ 2 + (5 * C / (4 * r) + K * w / r - 7 / 8 / (r * w)) / w ^ 2
      - 12 * B * ε ^ 2 / w ^ 4 / 3 - 3 * (3 * C + r⁻¹) * ε ^ 2 / w ^ 5 ≤ 0 := by
    have : 0 ≤ 12 * B * ε ^ 2 / w ^ 4 / 3 + 3 * (3 * C + r⁻¹) * ε ^ 2 / w ^ 5 := by positivity
    linarith [div_nonpos_of_nonpos_of_nonneg key (sq_nonneg w),
      div_nonpos_of_nonpos_of_nonneg hlin (sq_nonneg w)]
  refine le_of_eq_of_le ?_ (add_le_of_nonpos_right hneg)
  field_simp
  ring

/-- Away from the pole the profile and its derivatives are of the order of the radius. -/
theorem poleProfile_bounds {C K r s : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (hr : 0 < r)
    (hCr : C * r ≤ 1 / 8) (hKr : K * r ^ 2 ≤ 1 / 4) (hs1 : r ^ 2 / 4 ≤ s)
    (hs2 : s ≤ 2 * r ^ 2) :
    |poleProfile C (2 * C ^ 2 + K) r s| ≤ 9 / r ^ 2 ∧
      |deriv (poleProfile C (2 * C ^ 2 + K) r) s| ≤ 25 / r ^ 4 ∧
      |deriv (deriv (poleProfile C (2 * C ^ 2 + K) r)) s| ≤ 175 / r ^ 6 := by
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs1
  set B := 2 * C ^ 2 + K with hB
  set w := √s with hw_def
  have hws : s = w ^ 2 := (sq_sqrt hs0.le).symm
  have hw : 0 < w := sqrt_pos.2 hs0
  have hwr : r / 2 ≤ w := by
    rw [hw_def, show r / 2 = √((r / 2) ^ 2) from (sqrt_sq (by positivity)).symm]
    exact sqrt_le_sqrt ((show (r / 2) ^ 2 = r ^ 2 / 4 by ring).trans_le hs1)
  have hBr : B * r ^ 2 ≤ 9 / 32 := by
    have := pow_le_pow_left₀ (mul_nonneg hC hr.le) hCr 2
    rw [hB]; nlinarith
  have hB0 : 0 ≤ B := by positivity
  have hL0 : 0 ≤ log (2 * r ^ 2) - log s := sub_nonneg.2 (log_le_log hs0 hs2)
  have hL : log (2 * r ^ 2) - log s ≤ 8 := by
    rw [← log_div (by positivity) hs0.ne']
    refine (log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ hs0]
    nlinarith
  have hinv : ∀ n : ℕ, 1 / w ^ n ≤ 2 ^ n / r ^ n := fun n => by
    rw [← div_pow, ← one_div_pow]
    exact pow_le_pow_left₀ (by positivity)
      ((div_le_div_iff₀ hw hr).2 (by linarith)) n
  have hF : |poleProfile C B r s| ≤ 9 / r ^ 2 := by
    have h0 : 0 ≤ poleProfile C B r s := by rw [poleProfile]; positivity
    rw [abs_of_nonneg h0, poleProfile, ← hw_def, hws]
    rw [hws] at hL
    calc (w ^ 2)⁻¹ + (3 * C + r⁻¹) * w⁻¹ + B * (log (2 * r ^ 2) - log (w ^ 2))
        ≤ 2 ^ 2 / r ^ 2 + (3 * C + r⁻¹) * (2 ^ 1 / r ^ 1) + B * 8 := by
          gcongr
          · exact (one_div (w ^ 2)) ▸ hinv 2
          · simpa [one_div] using hinv 1
      _ ≤ 9 / r ^ 2 := by
          rw [le_div_iff₀ (by positivity)]
          field_simp
          nlinarith
  have hF1 : |deriv (poleProfile C B r) s| ≤ 25 / r ^ 4 := by
    rw [(hasDerivAt_poleProfile hs0).deriv, ← hw_def, hws, abs_le]
    have h0 : 0 ≤ ((w ^ 2) ^ 2)⁻¹ + (3 * C + r⁻¹) / (2 * w ^ 2 * w) + B / w ^ 2 := by positivity
    have h1 : ((w ^ 2) ^ 2)⁻¹ + (3 * C + r⁻¹) / (2 * w ^ 2 * w) + B / w ^ 2 ≤ 25 / r ^ 4 := by
      calc ((w ^ 2) ^ 2)⁻¹ + (3 * C + r⁻¹) / (2 * w ^ 2 * w) + B / w ^ 2
          = 1 / w ^ 4 + (3 * C + r⁻¹) / 2 * (1 / w ^ 3) + B * (1 / w ^ 2) := by field_simp
        _ ≤ 2 ^ 4 / r ^ 4 + (3 * C + r⁻¹) / 2 * (2 ^ 3 / r ^ 3) + B * (2 ^ 2 / r ^ 2) :=
          add_le_add (add_le_add (hinv 4) (mul_le_mul_of_nonneg_left (hinv 3) (by positivity)))
            (mul_le_mul_of_nonneg_left (hinv 2) hB0)
        _ ≤ 25 / r ^ 4 := by
          rw [le_div_iff₀ (by positivity)]
          field_simp
          nlinarith
    have : (0 : ℝ) ≤ 25 / r ^ 4 := by positivity
    constructor <;> linarith
  have hF2 : |deriv (deriv (poleProfile C B r)) s| ≤ 175 / r ^ 6 := by
    rw [(hasDerivAt_poleProfile_deriv hs0).deriv, ← hw_def, hws, abs_of_nonneg (by positivity)]
    calc 2 / (w ^ 2) ^ 3 + 3 * (3 * C + r⁻¹) / (4 * (w ^ 2) ^ 2 * w) + B / (w ^ 2) ^ 2
        = 2 * (1 / w ^ 6) + 3 * (3 * C + r⁻¹) / 4 * (1 / w ^ 5) + B * (1 / w ^ 4) := by field_simp
      _ ≤ 2 * (2 ^ 6 / r ^ 6) + 3 * (3 * C + r⁻¹) / 4 * (2 ^ 5 / r ^ 5) + B * (2 ^ 4 / r ^ 4) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hinv 6) (by positivity))
          (mul_le_mul_of_nonneg_left (hinv 5) (by positivity)))
          (mul_le_mul_of_nonneg_left (hinv 4) hB0)
      _ ≤ 175 / r ^ 6 := by
        rw [le_div_iff₀ (by positivity)]
        field_simp
        nlinarith
  exact ⟨hF, hF1, hF2⟩

/-- **The differential inequality of the parametrix.** -/
theorem exists_parametrix_le : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ C K r ε q P T : ℝ,
    0 ≤ C → 0 ≤ K → 0 < r → C * r ≤ 1 / 8 → K * r ^ 2 ≤ 1 / 4 → ε ≠ 0 → ε ^ 2 ≤ r ^ 2 →
    0 ≤ q → (q < r ^ 2 → |P - 4 * q| ≤ C * (q * √q) ∧ |T - 8| ≤ C * √q) →
    deriv (deriv (parametrix C K r ε)) q * P + deriv (parametrix C K r ε) q * T +
        K * parametrix C K r ε q ≤
      (if q < r ^ 2 then C₁ / r ^ 4 - r⁻¹ / 8 / ((q + ε ^ 2) * √(q + ε ^ 2)) else 0) -
        (if q < r ^ 2 / 4 then 8 * ε ^ 2 / (q + ε ^ 2) ^ 3 else 0) := by
  obtain ⟨a, ha0, ha⟩ := exists_abs_deriv_radialCutoff_le
  refine ⟨(9 * a + 50 * a + 175) * 5 + (9 * a + 25) * 9 + 4, by positivity,
    fun C K r ε q P T hC hK hr hCr hKr hε hεr hq hPT => ?_⟩
  have hs0 : 0 < q + ε ^ 2 := by positivity
  rcases le_or_gt (r ^ 2) q with h | h
  · obtain ⟨h0, h1, h2⟩ := parametrix_eq_zero (C := C) (K := K) (ε := ε) hr h
    rw [h0, h1, h2, if_neg h.not_gt, if_neg (by nlinarith [pow_pos hr 2])]
    simp
  obtain ⟨hP, hT⟩ := hPT h
  obtain ⟨e1, e2⟩ := deriv_parametrix (C := C) (K := K) (r := r) hs0
  rcases lt_or_ge q (r ^ 2 / 4) with h4 | h4
  · have hη := radialCutoff_eventuallyEq_one
      (show q / r ^ 2 < 1 / 4 by rw [div_lt_iff₀ (by positivity)]; linarith)
    rw [e1, e2, parametrix, hη.eq_of_nhds, hη.deriv_eq, hη.deriv.deriv_eq, if_pos h, if_pos h4]
    have hle := poleProfile_le hC hK hr hCr hKr rfl hs0 (by linarith) hP hT
    simp only [deriv_const, deriv_const', zero_mul, mul_zero, zero_add, one_mul]
    have : 0 ≤ ((9 * a + 50 * a + 175) * 5 + (9 * a + 25) * 9 + 4) / r ^ 4 := by positivity
    linarith
  rw [if_pos h, if_neg h4.not_gt, sub_zero, e1, e2, parametrix]
  obtain ⟨hF, hF1, hF2⟩ := poleProfile_bounds (s := q + ε ^ 2) hC hK hr hCr hKr
    (h4.trans (le_add_of_nonneg_right (sq_nonneg ε))) (by linarith)
  have hη0 : |radialCutoff (q / r ^ 2)| ≤ 1 := by
    rw [radialCutoff, abs_of_nonneg (smoothTransition.nonneg _)]
    exact smoothTransition.le_one _
  obtain ⟨ha1, ha2⟩ := ha (q / r ^ 2)
  have hsq : √q ≤ r := sqrt_le_iff.2 ⟨hr.le, h.le⟩
  have hPb : |P| ≤ 5 * r ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul h.le hsq (sqrt_nonneg _) (sq_nonneg r)) hC
    have h2 := mul_le_mul_of_nonneg_left hCr (sq_nonneg r)
    have := abs_sub_abs_le_abs_sub P (4 * q)
    rw [abs_of_nonneg (by positivity : 0 ≤ 4 * q)] at this
    nlinarith
  have hTb : |T| ≤ 9 := by
    have := abs_sub_abs_le_abs_sub T 8
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)] at this
    nlinarith [mul_le_mul_of_nonneg_left hsq hC]
  set F := poleProfile C (2 * C ^ 2 + K) r (q + ε ^ 2)
  set F₁ := deriv (poleProfile C (2 * C ^ 2 + K) r) (q + ε ^ 2)
  set F₂ := deriv (deriv (poleProfile C (2 * C ^ 2 + K) r)) (q + ε ^ 2)
  set η := radialCutoff (q / r ^ 2)
  set η₁ := deriv radialCutoff (q / r ^ 2)
  set η₂ := deriv (deriv radialCutoff) (q / r ^ 2)
  set ρ := (r ^ 2)⁻¹
  have hρ : 0 ≤ ρ := by positivity
  have mul_le : ∀ {x y b c : ℝ}, |x| ≤ b → |y| ≤ c → |x * y| ≤ b * c := fun hx hy =>
    (abs_mul _ _).trans_le (mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx))
  have hρ1 : |ρ| ≤ ρ := (abs_of_nonneg hρ).le
  have hρ2 : |ρ ^ 2| ≤ ρ ^ 2 := (abs_of_nonneg (sq_nonneg ρ)).le
  have h2 : |(2 : ℝ)| ≤ 2 := (abs_of_pos two_pos).le
  have htail : r⁻¹ / 8 / ((q + ε ^ 2) * √(q + ε ^ 2)) ≤ 1 / r ^ 4 := by
    have hw2 : r / 2 ≤ √(q + ε ^ 2) :=
      (le_of_eq (sqrt_sq (by positivity)).symm).trans (sqrt_le_sqrt (by
        linarith [sq_nonneg ε, show (r / 2) ^ 2 = r ^ 2 / 4 by ring]))
    have h3 : r ^ 2 / 4 * (r / 2) ≤ (q + ε ^ 2) * √(q + ε ^ 2) :=
      mul_le_mul (h4.trans (le_add_of_nonneg_right (sq_nonneg ε))) hw2 (by positivity)
        hs0.le
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) h3).trans_eq ?_
    field_simp
    ring
  rw [le_sub_iff_add_le]
  refine (add_le_add le_rfl htail).trans ?_
  rw [← le_sub_iff_add_le]
  refine (le_abs_self _).trans ((abs_add_three _ _ _).trans ((add_le_add (add_le_add
    (mul_le ((abs_add_three _ _ _).trans (add_le_add (add_le_add (mul_le (mul_le ha2 hρ2) hF)
      (mul_le h2 (mul_le (mul_le ha1 hρ1) hF1))) (mul_le hη0 hF2))) hPb)
    (mul_le ((abs_add_le _ _).trans (add_le_add (mul_le (mul_le ha1 hρ1) hF) (mul_le hη0 hF1)))
      hTb)) (mul_le (abs_of_nonneg hK).le (mul_le hη0 hF))).trans ?_))
  have hK7 : K * (1 * (9 / r ^ 2)) ≤ 3 / r ^ 4 := by
    rw [one_mul, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hKr (sq_nonneg r)]
  refine (add_le_add le_rfl hK7).trans_eq ?_
  simp only [ρ]
  field_simp
  ring

/-- **The size of the parametrix and of its derivative.** -/
theorem exists_parametrix_size_le : ∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∀ C K r ε q : ℝ,
    0 ≤ C → 0 ≤ K → 0 < r → C * r ≤ 1 / 8 → K * r ^ 2 ≤ 1 / 4 → ε ≠ 0 → ε ^ 2 ≤ r ^ 2 →
    0 ≤ q → q < r ^ 2 →
      0 ≤ parametrix C K r ε q ∧
      parametrix C K r ε q ≤ C₃ * (r / ((q + ε ^ 2) * √(q + ε ^ 2))) ∧
      |deriv (parametrix C K r ε) q| * √(q + ε ^ 2) ≤
        C₃ / ((q + ε ^ 2) * √(q + ε ^ 2)) := by
  obtain ⟨a, ha0, ha⟩ := exists_abs_deriv_radialCutoff_le
  refine ⟨4 * 7 * a + 16, by positivity, fun C K r ε q hC hK hr hCr hKr hε hεr hq hqr => ?_⟩
  have hs0 : 0 < q + ε ^ 2 := by positivity
  obtain ⟨e1, -⟩ := deriv_parametrix (C := C) (K := K) (r := r) hs0
  rw [e1, parametrix, (hasDerivAt_poleProfile hs0).deriv, poleProfile]
  set B := 2 * C ^ 2 + K with hB
  set A := 3 * C + r⁻¹ with hA
  set s := q + ε ^ 2 with hs
  set w := √s with hw_def
  set η := radialCutoff (q / r ^ 2)
  set η₁ := deriv radialCutoff (q / r ^ 2)
  have hw : 0 < w := sqrt_pos.2 hs0
  have hws : s = w ^ 2 := (sq_sqrt hs0.le).symm
  have hsr : w ^ 2 ≤ 2 * r ^ 2 := by rw [← hws]; linarith
  have hwr : w ≤ 2 * r := by nlinarith
  have hB0 : 0 ≤ B := by positivity
  have hA0 : 0 ≤ A := by positivity
  have hAw : A * w ≤ 3 := by
    have h1 : A * r ≤ 11 / 8 := by rw [hA, add_mul, inv_mul_cancel₀ hr.ne']; linarith
    nlinarith [mul_le_mul_of_nonneg_left hwr hA0]
  have hBr : B * r ^ 2 ≤ 9 / 32 := by
    have := pow_le_pow_left₀ (mul_nonneg hC hr.le) hCr 2
    rw [hB]; nlinarith
  have hL0 : 0 ≤ log (2 * r ^ 2) - log s := sub_nonneg.2 (log_le_log hs0 (hws ▸ hsr))
  have hL : log (2 * r ^ 2) - log s ≤ 2 * r ^ 2 / w ^ 2 := by
    rw [← log_div (by positivity) hs0.ne', ← hws]
    exact (log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  rw [hws] at hL0 hL ⊢
  have hη0 : 0 ≤ η := smoothTransition.nonneg _
  have hη1 : η ≤ 1 := smoothTransition.le_one _
  have hF0 : 0 ≤ (w ^ 2)⁻¹ + A * w⁻¹ + B * (log (2 * r ^ 2) - log (w ^ 2)) := by positivity
  have hF : (w ^ 2)⁻¹ + A * w⁻¹ + B * (log (2 * r ^ 2) - log (w ^ 2)) ≤ 5 / w ^ 2 := by
    calc _ ≤ (1 + A * w + 2 * (B * r ^ 2)) / w ^ 2 := by
          refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hL hB0)).trans_eq ?_
          field_simp
      _ ≤ _ := by gcongr; linarith
  have hF1 : |(-((w ^ 2) ^ 2)⁻¹ - A / (2 * w ^ 2 * w) - B / w ^ 2)| * w ≤ 4 / w ^ 3 := by
    have h0 : 0 ≤ ((w ^ 2) ^ 2)⁻¹ + A / (2 * w ^ 2 * w) + B / w ^ 2 := by positivity
    rw [show -((w ^ 2) ^ 2)⁻¹ - A / (2 * w ^ 2 * w) - B / w ^ 2 =
      -(((w ^ 2) ^ 2)⁻¹ + A / (2 * w ^ 2 * w) + B / w ^ 2) by ring, abs_neg, abs_of_nonneg h0]
    calc _ = (1 + A * w / 2 + B * w ^ 2) / w ^ 3 := by field_simp
      _ ≤ _ := by
        gcongr
        nlinarith [mul_le_mul_of_nonneg_left hsr hB0]
  refine ⟨mul_nonneg hη0 hF0, ?_, ?_⟩
  · refine ((mul_le_of_le_one_left hF0 hη1).trans hF).trans ?_
    calc 5 / w ^ 2 = 5 * w / (w ^ 2 * w) := by field_simp
      _ ≤ 10 * r / (w ^ 2 * w) := by gcongr ?_ / _; linarith
      _ ≤ _ := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) hw.le).trans ?_
    rw [add_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.2 (sq_nonneg r)),
      abs_of_nonneg hF0, abs_of_nonneg hη0]
    calc _ ≤ a * (r ^ 2)⁻¹ * (5 / w ^ 2) * w + 1 * (4 / w ^ 3) := by
          refine add_le_add ?_ ?_
          · gcongr
            exact (ha _).1
          · rw [mul_assoc]
            exact mul_le_mul hη1 hF1 (by positivity) zero_le_one
      _ = (5 * a * (w ^ 2 / r ^ 2) + 4) / (w ^ 2 * w) := by field_simp
      _ ≤ _ := by
        gcongr ?_ / _
        have : w ^ 2 / r ^ 2 ≤ 2 := (div_le_iff₀ (by positivity)).2 hsr
        nlinarith

end FarTopology.InstantonClosed
