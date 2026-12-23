/-
The regular part of the bidifferential in a coordinate at the origin, on the diagonal.
-/
import Canon.Lemmas.TopologicalRecursion.CoordinateTest
import Canon.Lemmas.TopologicalRecursion.RegularisedDiagonal
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# The bidifferential in a coordinate, on the diagonal

For a coordinate `ρ` at `0` the kernel `1 / (p - z)² - ρ' p ρ' z / (ρ p - ρ z)²` extends
holomorphically to `p = z` with the value `- S ρ z / 6`.  Its expansion in `ρ p` has the
derivatives of the test functions of the coefficients as coefficients, and so the coefficients of
`- S ρ / 6` are the sums over `i + j = m` of those of the bidifferential.

## Main results

* `TopologicalRecursion.regularisedKernel_self`: the value on the diagonal.
* `TopologicalRecursion.coordCoeff_regularisedKernel`: the expansion in one variable.
* `TopologicalRecursion.coordCoeff_schwarzian_eq_sum`: the coefficients on the diagonal.
-/

noncomputable section

namespace TopologicalRecursion

open Filter Metric
open scoped Topology Real

/-- The kernel `1 / (p - z)² - ρ' p ρ' z / (ρ p - ρ z)²`, extended to `p = z`. -/
def regularisedKernel (ρ : ℂ → ℂ) (z p : ℂ) : ℂ :=
  dslope (dslope (fun q => dslope ρ z q ^ 2 - deriv ρ q * deriv ρ z) z) z p / dslope ρ z p ^ 2

variable {ρ : ℂ → ℂ} {z p : ℂ}

/-- The slope of an analytic function is analytic where the function is. -/
theorem analyticAt_dslope {f : ℂ → ℂ} (hz : AnalyticAt ℂ f z) (hp : AnalyticAt ℂ f p) :
    AnalyticAt ℂ (dslope f z) p := by
  rcases eq_or_ne p z with rfl | h
  · exact analyticAt_dslope_self hz
  have he : (fun q => (f q - f z) / (q - z)) =ᶠ[𝓝 p] dslope f z := by
    filter_upwards [eventually_ne_nhds h] with q hq
    rw [dslope_of_ne _ hq, slope_def_field]
  exact ((hp.fun_sub analyticAt_const).fun_div (analyticAt_id.fun_sub analyticAt_const)
    (sub_ne_zero.2 h)).congr he

/-- The numerator of the kernel has a double zero. -/
theorem kernelNumerator_eq (hz : AnalyticAt ℂ ρ z) :
    let N := fun q => dslope ρ z q ^ 2 - deriv ρ q * deriv ρ z
    AnalyticAt ℂ N z ∧ N z = 0 ∧ deriv N z = 0 ∧ deriv (deriv N) z =
      deriv (deriv ρ) z ^ 2 / 2 - deriv ρ z * deriv (deriv (deriv ρ)) z / 3 := by
  intro N
  set d := dslope ρ z with hd
  have hda : AnalyticAt ℂ d z := analyticAt_dslope_self hz
  have hd0 : d z = deriv ρ z := dslope_same _ _
  have hd1 : deriv d z = deriv (deriv ρ) z / 2 := by
    have h := taylorCoeff_dslope hz 1
    simpa [taylorCoeff, iteratedDeriv_succ, Nat.factorial] using h
  have hd2 : deriv (deriv d) z = deriv (deriv (deriv ρ)) z / 3 := by
    have h := taylorCoeff_dslope hz 2
    simp [taylorCoeff, iteratedDeriv_succ, iteratedDeriv_zero, Nat.factorial] at h
    linear_combination 2 * h
  have hN : ∀ q, AnalyticAt ℂ d q → AnalyticAt ℂ ρ q →
      HasDerivAt N (2 * d q * deriv d q - deriv (deriv ρ) q * deriv ρ z) q := fun q h1 h2 =>
    ((h1.differentiableAt.hasDerivAt.fun_pow 2).fun_sub
      (h2.deriv.differentiableAt.hasDerivAt.mul_const _)).congr_deriv (by simp)
  refine ⟨(hda.fun_pow 2).fun_sub (hz.deriv.fun_mul analyticAt_const), ?_, ?_, ?_⟩
  · simp [N, sq]
  · rw [(hN z hda hz).deriv, hd0, hd1]
    ring
  have he : deriv N =ᶠ[𝓝 z] fun q => 2 * d q * deriv d q - deriv (deriv ρ) q * deriv ρ z := by
    filter_upwards [hda.eventually_analyticAt, hz.eventually_analyticAt] with q h1 h2
    exact (hN q h1 h2).deriv
  rw [he.deriv_eq, (((hda.differentiableAt.hasDerivAt.const_mul 2).fun_mul
    hda.deriv.differentiableAt.hasDerivAt).fun_sub
      (hz.deriv.deriv.differentiableAt.hasDerivAt.mul_const _)).deriv, hd0, hd1, hd2]
  ring

/-- The kernel is analytic where the coordinate is injective. -/
theorem analyticAt_regularisedKernel (hz : AnalyticAt ℂ ρ z) (hp : AnalyticAt ℂ ρ p)
    (hd : dslope ρ z p ≠ 0) : AnalyticAt ℂ (regularisedKernel ρ z) p := by
  have hN : ∀ {q}, AnalyticAt ℂ ρ q →
      AnalyticAt ℂ (fun q => dslope ρ z q ^ 2 - deriv ρ q * deriv ρ z) q := fun hq =>
    ((analyticAt_dslope hz hq).fun_pow 2).fun_sub (hq.deriv.fun_mul analyticAt_const)
  exact (analyticAt_dslope (analyticAt_dslope (hN hz) (hN hz))
    (analyticAt_dslope (hN hz) (hN hp))).fun_div ((analyticAt_dslope hz hp).fun_pow 2)
      (pow_ne_zero 2 hd)

/-- Off the diagonal the kernel is the difference of the two bidifferentials. -/
theorem regularisedKernel_of_ne (hz : AnalyticAt ℂ ρ z) (h : p ≠ z) (hρ : ρ p ≠ ρ z) :
    regularisedKernel ρ z p =
      ((p - z) ^ 2)⁻¹ - deriv ρ p * deriv ρ z / (ρ p - ρ z) ^ 2 := by
  obtain ⟨-, hN0, hN1, -⟩ := kernelNumerator_eq hz
  have h1 : p - z ≠ 0 := sub_ne_zero.2 h
  have h2 : ρ p - ρ z ≠ 0 := sub_ne_zero.2 hρ
  simp only [regularisedKernel, dslope_of_ne _ h, slope_def_field, dslope_same, hN1, sub_zero]
  simp only [dslope_same] at hN0
  rw [hN0, sub_zero]
  field_simp

/-- **The value on the diagonal.** -/
theorem regularisedKernel_self (hz : AnalyticAt ℂ ρ z) (hd : deriv ρ z ≠ 0) :
    regularisedKernel ρ z z = -(1 / 6) * schwarzianOf (deriv ρ) z := by
  obtain ⟨hNa, -, -, hN2⟩ := kernelNumerator_eq hz
  have h := taylorCoeff_dslope hNa 1
  simp [taylorCoeff, iteratedDeriv_succ, iteratedDeriv_zero, Nat.factorial, hN2] at h
  rw [regularisedKernel, dslope_same, h, dslope_same, schwarzianOf]
  field_simp
  ring

/-- **The expansion in one variable**: the derivative of a test function less its singular part. -/
theorem coordCoeff_regularisedKernel (hρ : AnalyticAt ℂ ρ 0) (hρ0 : ρ 0 = 0)
    (hρ1 : deriv ρ 0 ≠ 0) (hz : AnalyticAt ℂ ρ z) (hz0 : z ≠ 0) (hρz : ρ z ≠ 0) (a : ℕ) :
    coordCoeff ρ (regularisedKernel ρ z) (a + 1) =
      deriv (coordTest ρ (a + 1)) z - (a + 1) * deriv ρ z / ρ z ^ (a + 2) := by
  have e1 : deriv (coordTest ρ (a + 1)) z =
      residue (fun p => ((p - z) ^ 2)⁻¹ / ρ p ^ (a + 1)) 0 := by
    have h := taylorCoeff_coordTest hρ (a + 1) hz0 1
    simpa [taylorCoeff, coordCoeff] using h
  set F : ℂ → ℂ := fun x => ((ρ z - x) ^ 2)⁻¹ / x ^ (a + 1) with hF
  have hFm : MeromorphicAt F 0 :=
    (((MeromorphicAt.const _ 0).fun_sub (MeromorphicAt.id 0)).fun_pow 2).fun_inv.fun_div
      ((MeromorphicAt.id 0).fun_pow (a + 1))
  have e2 : residue (fun p => F (ρ p) * deriv ρ p) 0 = (a + 1) / ρ z ^ (a + 2) := by
    have hF' : F = fun x => deriv (pointTest (ρ z)) x / (x - 0) ^ (a + 1) := by
      funext x
      simp [hF, deriv_pointTest]
    rw [residue_comp_mul_deriv hρ hρ0 hρ1 hFm, hF',
      residue_div_pow (analyticAt_pointTest hρz).deriv a,
      ← iteratedDeriv_succ']
    have h := taylorCoeff_pointTest hρz (a + 1)
    rw [taylorCoeff, sub_zero, div_eq_iff (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))] at h
    rw [h, Nat.factorial_succ]
    have : (a.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 a.factorial_ne_zero
    push_cast
    field_simp
  have hm1 : MeromorphicAt (fun p => ((p - z) ^ 2)⁻¹ / ρ p ^ (a + 1)) 0 :=
    (((MeromorphicAt.id 0).fun_sub (MeromorphicAt.const _ 0)).fun_pow 2).fun_inv.fun_div
      (hρ.meromorphicAt.fun_pow _)
  have hm2 : MeromorphicAt (fun p => F (ρ p) * deriv ρ p) 0 := by
    have h := MeromorphicAt.comp_analyticAt (f := F) (g := ρ) (x := 0) (by rwa [hρ0]) hρ
    exact h.mul hρ.deriv.meromorphicAt
  rw [coordCoeff, e1, show ((a : ℂ) + 1) * deriv ρ z / ρ z ^ (a + 2) =
    deriv ρ z * ((a + 1) / ρ z ^ (a + 2)) by ring, ← e2, ← residue_const_mul hm2,
    ← residue_sub hm1 ((MeromorphicAt.const _ 0).fun_mul hm2)]
  refine residue_congr ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (eventually_ne_nhds hz0.symm),
    mem_nhdsWithin_of_mem_nhds (hρ.continuousAt.eventually_ne (hρ0 ▸ hρz.symm))] with p hp hp'
  rw [regularisedKernel_of_ne hz hp hp', sub_div, hF]
  simp only [← neg_sub (ρ p) (ρ z), neg_sq]
  field_simp

/-- A disc on which the coordinate is injective. -/
theorem exists_injective_disc (hρ : AnalyticAt ℂ ρ 0) (hρ1 : deriv ρ 0 ≠ 0) :
    ∃ r > 0, (∀ p ∈ closedBall (0 : ℂ) r, AnalyticAt ℂ ρ p ∧ deriv ρ p ≠ 0) ∧
      Set.InjOn ρ (closedBall 0 r) := by
  obtain ⟨ψ, -, -, -, hl, -⟩ := exists_localInverse hρ hρ1
  obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    (hl.and (hρ.eventually_analyticAt.and (hρ.deriv.continuousAt.eventually_ne hρ1)))
  exact ⟨r, hr, fun p hp => (h hp).2, fun p hp q hq e => by
    rw [← (h hp).1, ← (h hq).1, e]⟩

/-- A meromorphic germ that tends to zero has no residue. -/
theorem residue_eq_zero_of_tendsto_zero {F : ℂ → ℂ} {a : ℂ} (hF : MeromorphicAt F a)
    (h : Tendsto F (𝓝[≠] a) (𝓝 0)) : residue F a = 0 := by
  classical
  have ha : AnalyticAt ℂ (Function.update F a 0) a := by
    refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
      (continuousAt_update_same.2 h)
    filter_upwards [hF.eventually_analyticAt, self_mem_nhdsWithin] with z hz (hza : z ≠ a)
    exact hz.differentiableAt.congr_of_eventuallyEq
      ((eventually_ne_nhds hza).mono fun w hw => Function.update_of_ne hw _ _)
  rw [residue_congr (g := Function.update F a 0) ?_, residue_eq_zero_of_analyticAt ha]
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ a) using (Function.update_of_ne hz _ _).symm

/-- **The coefficients on the diagonal**: those of `- S ρ / 6` are the sums over `i + j = m` of
those of the bidifferential. -/
theorem coordCoeff_schwarzian_eq_sum (hρ : AnalyticAt ℂ ρ 0) (hρ0 : ρ 0 = 0)
    (hρ1 : deriv ρ 0 ≠ 0) (m : ℕ) :
    coordCoeff ρ (fun z => -(1 / 6) * schwarzianOf (deriv ρ) z * (ρ z / deriv ρ z)) m =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m, coordCoeff ρ (deriv (coordTest ρ ij.2)) ij.1 := by
  have htest0 : coordTest ρ 0 = fun _ => 0 := by
    funext w
    rw [coordTest, principalPart_eq_sum (N := 0) fun k _ => ?_, Finset.range_zero, Finset.sum_empty,
      neg_zero]
    exact residue_eq_zero_of_analyticAt (by simp only [pow_zero, inv_one]; fun_prop)
  rw [← Finset.Nat.sum_antidiagonal_swap, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [Finset.sum_range_succ', htest0, deriv_const', coordCoeff, coordCoeff]
  simp only [zero_div, residue_eq_zero_of_analyticAt (f := fun _ : ℂ => (0 : ℂ)) analyticAt_const,
    add_zero]
  set L : ℂ → ℂ := fun z => -(1 / 6) * schwarzianOf (deriv ρ) z * (ρ z / deriv ρ z) with hL
  obtain ⟨r, hr, hdisc, hinj⟩ := exists_injective_disc hρ hρ1
  have han : AnalyticAt ℂ L 0 := by
    have := hρ.deriv
    have := hρ.deriv.deriv
    have := hρ.deriv.deriv.deriv
    simp only [hL, schwarzianOf]
    fun_prop (disch := simp [hρ1])
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [pow_zero, div_one, Finset.range_zero, Finset.sum_empty]
    exact residue_eq_zero_of_analyticAt han
  have hdz : ∀ z ∈ closedBall (0 : ℂ) r, ∀ p ∈ closedBall (0 : ℂ) r, dslope ρ z p ≠ 0 := by
    intro z hz p hp
    rcases eq_or_ne p z with rfl | h
    · rw [dslope_same]
      exact (hdisc p hp).2
    · rw [dslope_of_ne _ h, slope_def_field]
      exact div_ne_zero (sub_ne_zero.2 fun e => h (hinj hp hz e)) (sub_ne_zero.2 h)
  have hK : ∀ z ∈ closedBall (0 : ℂ) r, ∀ p ∈ closedBall (0 : ℂ) r,
      AnalyticAt ℂ (regularisedKernel ρ z) p := fun z hz p hp =>
    analyticAt_regularisedKernel (hdisc z hz).1 (hdisc p hp).1 (hdz z hz p hp)
  have hρne : ∀ p ∈ closedBall (0 : ℂ) r, p ≠ 0 → ρ p ≠ 0 := fun p hp h e =>
    h (hinj hp (mem_closedBall_self hr.le) (by rw [e, hρ0]))
  have hdiag : ∀ z ∈ ball (0 : ℂ) (r / 2), z ≠ 0 → L z / ρ z ^ m =
      (∑ a ∈ Finset.range m, (deriv (coordTest ρ (a + 1)) z / ρ z ^ (m - (a + 1)) -
        (a + 1) * (deriv ρ z / ρ z ^ (m + 1)))) +
      ρ z * ((2 * π * Complex.I : ℂ)⁻¹ * ∮ p in C(0, r),
        regularisedKernel ρ z p / (ρ p ^ m * (ρ p - ρ z))) := by
    intro z hz hz0
    have hzr : z ∈ closedBall (0 : ℂ) r := by
      rw [mem_ball, dist_zero_right] at hz
      rw [mem_closedBall, dist_zero_right]
      linarith
    have hzb : z ∈ ball (0 : ℂ) r := by
      rw [mem_ball, dist_zero_right] at hz ⊢
      linarith
    have hsph : ∀ p ∈ sphere (0 : ℂ) r, p ≠ z ∧ p ≠ 0 ∧ ρ p ≠ 0 ∧ ρ p - ρ z ≠ 0 := by
      intro p hp
      have hpc := sphere_subset_closedBall hp
      rw [mem_sphere, dist_zero_right] at hp
      rw [mem_ball, dist_zero_right] at hzb
      have h1 : p ≠ z := fun e => hzb.ne (e ▸ hp)
      have h2 : p ≠ 0 := fun e => hr.ne' (by rw [← hp, e, norm_zero])
      exact ⟨h1, h2, hρne p hpc h2, sub_ne_zero.2 fun e => h1 (hinj hpc hzr e)⟩
    have hcauchy : (2 * π * Complex.I : ℂ)⁻¹ *
        (∮ p in C(0, r), regularisedKernel ρ z p / (ρ p - ρ z)) =
        regularisedKernel ρ z z / deriv ρ z := by
      have hd : DifferentiableOn ℂ (fun p => regularisedKernel ρ z p / dslope ρ z p)
          (closedBall 0 r) := fun p hp =>
        ((hK z hzr p hp).fun_div (analyticAt_dslope (hdisc z hzr).1 (hdisc p hp).1)
          (hdz z hzr p hp)).differentiableAt.differentiableWithinAt
      rw [circleIntegral.integral_congr hr.le (g := fun p => (p - z)⁻¹ •
          (regularisedKernel ρ z p / dslope ρ z p)) fun p hp => ?_,
        (hd.mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_sub_inv_smul hzb,
        dslope_same, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_mul]
      obtain ⟨h1, -, -, h4⟩ := hsph p hp
      simp only [smul_eq_mul, dslope_of_ne _ h1, slope_def_field]
      have := sub_ne_zero.2 h1
      field_simp
    have hterm : ∀ a : ℕ, (2 * π * Complex.I : ℂ)⁻¹ *
        (∮ p in C(0, r), regularisedKernel ρ z p / ρ p ^ (a + 1)) =
        coordCoeff ρ (regularisedKernel ρ z) (a + 1) := by
      intro a
      have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) r := mem_closedBall_self hr.le
      have hmer : MeromorphicAt (fun p => regularisedKernel ρ z p / ρ p ^ (a + 1)) 0 :=
        (hK z hzr 0 h0).meromorphicAt.fun_div (hρ.meromorphicAt.fun_pow _)
      obtain ⟨r', h', hr'⟩ := ((hasCircleResidue_residue hmer).and (Ioo_mem_nhdsGT hr)).exists
      have hdiff : ∀ p ∈ closedBall (0 : ℂ) r \ ball 0 r',
          DifferentiableAt ℂ (fun p => regularisedKernel ρ z p / ρ p ^ (a + 1)) p := fun p hp => by
        have h0' : p ≠ 0 := fun e => hp.2 (e ▸ mem_ball_self hr'.1)
        exact ((hK z hzr p hp.1).fun_div ((hdisc p hp.1).1.fun_pow _)
          (pow_ne_zero _ (hρne p hp.1 h0'))).differentiableAt
      rw [Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable hr'.1 hr'.2.le
        Set.countable_empty (fun p hp => (hdiff p hp).continuousAt.continuousWithinAt)
        (fun p hp => hdiff p ⟨ball_subset_closedBall hp.1.1, fun e => hp.1.2
          (ball_subset_closedBall e)⟩), h'.2, ← mul_assoc,
        inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_mul, coordCoeff]
    have hint : ∀ a : ℕ, CircleIntegrable (fun p => regularisedKernel ρ z p / ρ p ^ (a + 1)) 0 r :=
      fun a => ContinuousOn.circleIntegrable hr.le fun p hp =>
        ((hK z hzr p (sphere_subset_closedBall hp)).fun_div
          ((hdisc p (sphere_subset_closedBall hp)).1.fun_pow _)
          (pow_ne_zero _ (hsph p hp).2.2.1)).continuousAt.continuousWithinAt
    have hint' :
        CircleIntegrable (fun p => regularisedKernel ρ z p / (ρ p ^ m * (ρ p - ρ z))) 0 r :=
      ContinuousOn.circleIntegrable hr.le fun p hp =>
        ((hK z hzr p (sphere_subset_closedBall hp)).fun_div
          (((hdisc p (sphere_subset_closedBall hp)).1.fun_pow _).fun_mul
            ((hdisc p (sphere_subset_closedBall hp)).1.fun_sub analyticAt_const))
          (mul_ne_zero (pow_ne_zero _ (hsph p hp).2.2.1)
            (hsph p hp).2.2.2)).continuousAt.continuousWithinAt
    have hintc : ∀ (a : ℕ) (c : ℂ),
        CircleIntegrable (fun p => c * (regularisedKernel ρ z p / ρ p ^ (a + 1))) 0 r :=
      fun a c => (hint a).const_mul c
    have hexp : (∮ p in C(0, r), regularisedKernel ρ z p / (ρ p - ρ z)) =
        (∑ a ∈ Finset.range m,
          ρ z ^ a * ∮ p in C(0, r), regularisedKernel ρ z p / ρ p ^ (a + 1)) +
        ρ z ^ m * ∮ p in C(0, r), regularisedKernel ρ z p / (ρ p ^ m * (ρ p - ρ z)) := by
      simp only [← circleIntegral.integral_const_mul]
      rw [← circleIntegral.integral_fun_sum (fun a _ => hintc a _),
        ← circleIntegral.integral_add (CircleIntegrable.fun_sum _ fun a _ => hintc a _)
          (show CircleIntegrable (fun p => ρ z ^ m *
            (regularisedKernel ρ z p / (ρ p ^ m * (ρ p - ρ z)))) 0 r from hint'.const_mul _)]
      refine circleIntegral.integral_congr hr.le fun p hp => ?_
      have h := one_div_sub_eq_sum_add (hsph p hp).2.2.1 (hsph p hp).2.2.2 m (u := ρ z)
      rw [div_eq_mul_inv, ← one_div, h, mul_add, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun a _ => by ring
      · ring
    have h := hcauchy
    rw [hexp, mul_add, Finset.mul_sum] at h
    have hρz := hρne z hzr hz0
    have hLz : L z = ρ z * (regularisedKernel ρ z z / deriv ρ z) := by
      rw [regularisedKernel_self (hdisc z hzr).1 (hdisc z hzr).2, hL]
      ring
    rw [hLz, ← h, mul_add, add_div, Finset.mul_sum, Finset.sum_div]
    congr 1
    · refine Finset.sum_congr rfl fun a ha => ?_
      rw [mul_left_comm _ (ρ z ^ a), hterm,
        coordCoeff_regularisedKernel hρ hρ0 hρ1 (hdisc z hzr).1 hz0 hρz]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_range.1 ha : a + 1 ≤ m)
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel_left, pow_add, pow_one]
      field_simp
    · field_simp
  have hρm : ∀ k, MeromorphicAt (fun z => ρ z ^ k) 0 := fun k => hρ.meromorphicAt.fun_pow k
  have hem : ∀ j, MeromorphicAt (deriv (coordTest ρ j)) 0 := fun j => by
    refine MeromorphicAt.deriv ?_
    have hf : MeromorphicAt (fun s => (ρ s ^ j)⁻¹) 0 := (hρm j).fun_inv
    obtain ⟨N, hN⟩ := exists_residue_mul_pow_eq_zero hf
    unfold coordTest
    simp only [principalPart_eq_sum hN]
    exact (MeromorphicAt.fun_sum fun _ _ => (MeromorphicAt.const _ _).div (by fun_prop)).neg
  set S : ℂ → ℂ := fun z => ∑ a ∈ Finset.range m,
    (deriv (coordTest ρ (a + 1)) z / ρ z ^ (m - (a + 1)) -
      (a + 1) * (deriv ρ z / ρ z ^ (m + 1))) with hS
  have hsm : MeromorphicAt (fun z => deriv ρ z / ρ z ^ (m + 1)) 0 :=
    hρ.deriv.meromorphicAt.fun_div (hρm _)
  have hA : ∀ a : ℕ, MeromorphicAt
      (fun z => deriv (coordTest ρ (a + 1)) z / ρ z ^ (m - (a + 1))) 0 := fun a =>
    (hem _).fun_div (hρm _)
  have hSm : MeromorphicAt S 0 := MeromorphicAt.fun_sum fun a _ =>
    (hA a).fun_sub ((MeromorphicAt.const _ 0).fun_mul hsm)
  have hLm : MeromorphicAt (fun z => L z / ρ z ^ m) 0 := han.meromorphicAt.fun_div (hρm m)
  have hzero : residue (fun z => L z / ρ z ^ m - S z) 0 = 0 := by
    refine residue_eq_zero_of_tendsto_zero (hLm.fun_sub hSm) ?_
    have hset : IsCompact (closedBall (0 : ℂ) (r / 2) ×ˢ sphere (0 : ℂ) r) :=
      (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
    have hmem : ∀ x ∈ closedBall (0 : ℂ) (r / 2) ×ˢ sphere (0 : ℂ) r,
        x.1 ∈ closedBall (0 : ℂ) r ∧ x.2 ∈ closedBall (0 : ℂ) r ∧ x.2 ≠ x.1 ∧ x.2 ≠ 0 := by
      rintro ⟨z, p⟩ ⟨hz, hp⟩
      have hpc := sphere_subset_closedBall hp
      simp only [mem_sphere, dist_zero_right, mem_closedBall] at hz hp
      exact ⟨mem_closedBall_zero_iff.2 (by linarith), hpc,
        fun e => by simp only at e; rw [e] at hp; linarith,
        fun e => by simp only at e; rw [e, norm_zero] at hp; linarith⟩
    obtain ⟨C, hC⟩ := hset.exists_bound_of_continuousOn (f := fun x : ℂ × ℂ =>
      (((x.2 - x.1) ^ 2)⁻¹ - deriv ρ x.2 * deriv ρ x.1 / (ρ x.2 - ρ x.1) ^ 2) /
        (ρ x.2 ^ m * (ρ x.2 - ρ x.1))) (fun x hx => by
      obtain ⟨h1, h2, h3, h4⟩ := hmem x hx
      have c1 : ContinuousAt (fun x : ℂ × ℂ => ρ x.1) x :=
        (hdisc _ h1).1.continuousAt.comp continuousAt_fst
      have c2 : ContinuousAt (fun x : ℂ × ℂ => ρ x.2) x :=
        (hdisc _ h2).1.continuousAt.comp continuousAt_snd
      have d1 : ContinuousAt (fun x : ℂ × ℂ => deriv ρ x.1) x :=
        (hdisc _ h1).1.deriv.continuousAt.comp continuousAt_fst
      have d2 : ContinuousAt (fun x : ℂ × ℂ => deriv ρ x.2) x :=
        (hdisc _ h2).1.deriv.continuousAt.comp continuousAt_snd
      have e : ρ x.2 - ρ x.1 ≠ 0 := sub_ne_zero.2 fun e => h3 (hinj h2 h1 e)
      refine ((((continuousAt_snd.sub continuousAt_fst).pow 2).inv₀
        (pow_ne_zero 2 (sub_ne_zero.2 h3))).sub
        ((d2.mul d1).div ((c2.sub c1).pow 2) (pow_ne_zero 2 e))).div
          ((c2.pow m).mul (c2.sub c1))
          (mul_ne_zero (pow_ne_zero _ (hρne _ h2 h4)) e) |>.continuousWithinAt)
    have hlim : Tendsto (fun z => ‖ρ z‖ * (r * C)) (𝓝[≠] 0) (𝓝 0) := by
      have h := (hρ.continuousAt.norm.mul (continuousAt_const (y := r * C))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))
      simpa [hρ0, Pi.mul_def] using h
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) (half_pos hr)),
      self_mem_nhdsWithin] with z hz (hz0 : z ≠ 0)
    rw [hdiag z hz hz0, hS, add_sub_cancel_left, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [← smul_eq_mul]
    refine circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr.le fun p hp => ?_
    have hx : ((z, p) : ℂ × ℂ) ∈ closedBall (0 : ℂ) (r / 2) ×ˢ sphere (0 : ℂ) r :=
      ⟨ball_subset_closedBall hz, hp⟩
    obtain ⟨h1, h2, h3, -⟩ := hmem _ hx
    rw [regularisedKernel_of_ne (hdisc z h1).1 h3 fun e => h3 (hinj h2 h1 e)]
    exact hC _ hx
  rw [residue_sub hLm hSm, sub_eq_zero] at hzero
  rw [hzero, hS, residue_sum _ fun a _ =>
    (hA a).fun_sub ((MeromorphicAt.const _ 0).fun_mul hsm)]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h0 : residue (fun z => deriv ρ z / ρ z ^ (m + 1)) 0 = 0 := by
    have h := residue_comp_mul_deriv hρ hρ0 hρ1
      (f := fun x => (x ^ (m + 1))⁻¹) ((MeromorphicAt.id 0).fun_pow _).fun_inv
    have hp := residue_pow_inv (0 : ℂ) (m + 1)
    simp only [sub_zero] at hp
    rw [hp, if_neg (by omega)] at h
    simpa [div_eq_mul_inv, mul_comm] using h
  rw [residue_sub (hA a) ((MeromorphicAt.const _ 0).fun_mul hsm), residue_const_mul hsm, h0,
    mul_zero, sub_zero]
  rfl

end TopologicalRecursion
