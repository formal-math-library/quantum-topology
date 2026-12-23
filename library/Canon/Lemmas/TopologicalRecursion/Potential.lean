/-
Potentials of multidifferentials that are sums of products, and their series in a coordinate.
-/
import Canon.Lemmas.TopologicalRecursion.PotentialPrimitive
import Canon.Lemmas.TopologicalRecursion.ResidueCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Series of potentials

When a multidifferential is near the origin a finite sum of products of functions of one variable,
its potential is the sum of the products of their primitives.  In a coordinate `S` with `S 0 = 0`
it has the product series, whose coefficients are those of the pulled back differential divided by
the exponents, and summing over the roots of unity keeps the exponents that they fix.

## Main definitions

* `TopologicalRecursion.segmentIntegral f z`: the integral of `f` over the segment from `0`.

## Main results

* `TopologicalRecursion.coeff_taylorSeries_segmentIntegral_comp`: the coefficients in a coordinate.
* `TopologicalRecursion.hasSum_potential_comp`: the series of a potential.
* `TopologicalRecursion.hasSum_sum_nthRoots_potential_comp`: its sum over the roots of unity.
-/

noncomputable section

namespace TopologicalRecursion

open Filter MeasureTheory
open scoped Topology Nat

/-- The integral of `f` along the segment from `0` to `z`. -/
def segmentIntegral (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  z * ∫ t in (0 : ℝ)..1, f ((t : ℂ) * z)

variable {f S : ℂ → ℂ}

/-- The integral over the segment is a primitive. -/
theorem hasDerivAt_segmentIntegral (hf : AnalyticAt ℂ f 0) :
    ∀ᶠ z in 𝓝 0, HasDerivAt (segmentIntegral f) (f z) z := by
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 hf.eventually_analyticAt
  exact eventually_of_mem (Metric.ball_mem_nhds 0 hε) ((forall_eq_mul_integral_iff hε fun z hz =>
    (hb hz).differentiableAt.differentiableWithinAt).1 fun _ _ => rfl).1

/-- The integral over the segment vanishes at the origin. -/
@[simp]
theorem segmentIntegral_zero (f : ℂ → ℂ) : segmentIntegral f 0 = 0 := by
  simp [segmentIntegral]

/-- The integral over the segment is analytic. -/
theorem analyticAt_segmentIntegral (hf : AnalyticAt ℂ f 0) :
    AnalyticAt ℂ (segmentIntegral f) 0 :=
  Complex.analyticAt_iff_eventually_differentiableAt.2
    ((hasDerivAt_segmentIntegral hf).mono fun _ h => h.differentiableAt)

/-- The primitive in a coordinate is analytic. -/
theorem analyticAt_segmentIntegral_comp (hf : AnalyticAt ℂ f 0) (hS : AnalyticAt ℂ S 0)
    (h0 : S 0 = 0) : AnalyticAt ℂ (fun z => segmentIntegral f (S z)) 0 :=
  AnalyticAt.fun_comp (by rw [h0]; exact analyticAt_segmentIntegral hf) hS

/-- In a coordinate the coefficient of order `n + 1` of the primitive is that of order `n` of the
pulled back differential over `n + 1`. -/
theorem coeff_taylorSeries_segmentIntegral_comp (hf : AnalyticAt ℂ f 0) (hS : AnalyticAt ℂ S 0)
    (h0 : S 0 = 0) (n : ℕ) :
    ((n + 1 : ℕ) : ℂ) *
        PowerSeries.coeff (n + 1) (taylorSeries fun z => segmentIntegral f (S z)) =
      PowerSeries.coeff n (taylorSeries fun z => f (S z) * deriv S z) := by
  have hd : deriv (fun z => segmentIntegral f (S z)) =ᶠ[𝓝 0] fun z => f (S z) * deriv S z := by
    have h1 : ∀ᶠ z in 𝓝 0, HasDerivAt (segmentIntegral f) (f (S z)) (S z) :=
      (show Tendsto S (𝓝 0) (𝓝 0) from by simpa [h0] using hS.continuousAt.tendsto).eventually
        (hasDerivAt_segmentIntegral hf)
    filter_upwards [h1, hS.eventually_analyticAt] with z hz hz'
    exact (hz.comp z hz'.differentiableAt.hasDerivAt).deriv
  rw [← taylorSeries_congr hd, taylorSeries_deriv, PowerSeries.coeff_derivative, mul_comm]
  push_cast
  rfl

/-- Near the origin the Taylor series converges absolutely. -/
theorem summable_norm_taylorSeries (hf : AnalyticAt ℂ f 0) :
    ∀ᶠ z in 𝓝 0, Summable fun n => ‖PowerSeries.coeff n (taylorSeries f) * z ^ n‖ := by
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.1 (hasSum_taylorSeries hf)
  have hw : dist ((r / 2 : ℝ) : ℂ) 0 < r := by
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  obtain ⟨C, hC⟩ := (hb hw).summable.tendsto_atTop_zero.norm.bddAbove_range
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (half_pos hr)] with z hz
  have hz' : ‖z‖ < r / 2 := mem_ball_zero_iff.1 hz
  have hq : ‖z‖ / (r / 2) < 1 := (div_lt_one (by linarith)).2 hz'
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    ((summable_geometric_of_lt_one (by positivity) hq).mul_left C)
  have hCn := hC ⟨n, rfl⟩
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (half_pos hr)] at hCn
  rw [norm_mul, norm_pow, div_pow]
  calc ‖PowerSeries.coeff n (taylorSeries f)‖ * ‖z‖ ^ n
      = ‖PowerSeries.coeff n (taylorSeries f)‖ * (r / 2) ^ n * (‖z‖ ^ n / (r / 2) ^ n) := by
        field_simp
    _ ≤ C * (‖z‖ ^ n / (r / 2) ^ n) := by gcongr

/-- The product of absolutely convergent series is the series of the products. -/
theorem hasSum_piProd {n : ℕ} {ι : Type*} {a : Fin n → ι → ℂ} {v : Fin n → ℂ}
    (h : ∀ i, HasSum (a i) (v i)) (hn : ∀ i, Summable fun m => ‖a i m‖) :
    HasSum (fun e : Fin n → ι => ∏ i, a i (e i)) (∏ i, v i) ∧
      Summable fun e : Fin n → ι => ‖∏ i, a i (e i)‖ := by
  induction n with
  | zero => exact ⟨by simp, .of_finite⟩
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun i => h i.succ) fun i => hn i.succ
    set g := fun e : Fin n → ι => ∏ i : Fin n, a i.succ (e i)
    have hs : Summable fun x : ι × (Fin n → ι) => a 0 x.1 * g x.2 :=
      summable_mul_of_summable_norm (hn 0) ih2
    have hnorm : Summable fun x : ι × (Fin n → ι) => ‖a 0 x.1 * g x.2‖ := Summable.mul_norm (hn 0) ih2
    have hmul : HasSum (fun x : ι × (Fin n → ι) => a 0 x.1 * g x.2)
        (v 0 * ∏ i : Fin n, v i.succ) := HasSum.mul (h 0) ih1 hs
    have he : ∀ x : ι × (Fin n → ι),
        ∏ i, a i (Fin.consEquiv (fun _ : Fin (n + 1) => ι) x i) =
          a 0 x.1 * ∏ i : Fin n, a i.succ (x.2 i) := fun x => by
      simp [Fin.prod_univ_succ, Fin.consEquiv]
    constructor
    · rw [← (Fin.consEquiv fun _ : Fin (n + 1) => ι).hasSum_iff, Fin.prod_univ_succ]
      exact hmul.congr_fun he
    · rw [← (Fin.consEquiv fun _ : Fin (n + 1) => ι).summable_iff]
      exact hnorm.congr fun x => by rw [Function.comp_apply, he]

variable {h : ℕ}

/-- A product of germs has the product series. -/
theorem hasSum_prod_taylorSeries {u : Fin h → ℂ → ℂ} (hu : ∀ i, AnalyticAt ℂ (u i) 0) :
    ∀ᶠ ξ in 𝓝 (0 : Fin h → ℂ),
      HasSum (fun e : Fin h → ℕ =>
        (∏ i, PowerSeries.coeff (e i) (taylorSeries (u i))) * ∏ i, ξ i ^ e i)
        (∏ i, u i (ξ i)) := by
  have h1 : ∀ᶠ ξ in 𝓝 (0 : Fin h → ℂ), ∀ i,
      HasSum (fun n => PowerSeries.coeff n (taylorSeries (u i)) * ξ i ^ n) (u i (ξ i)) ∧
        Summable fun n => ‖PowerSeries.coeff n (taylorSeries (u i)) * ξ i ^ n‖ :=
    eventually_all.2 fun i => ((continuous_apply i).tendsto (0 : Fin h → ℂ)).eventually
      ((hasSum_taylorSeries (hu i)).and (summable_norm_taylorSeries (hu i)))
  filter_upwards [h1] with ξ hξ
  exact (hasSum_piProd (fun i => (hξ i).1) fun i => (hξ i).2).1.congr_fun fun e => by
    rw [← Finset.prod_mul_distrib]

/-- Near the origin the potential of a sum of products is the sum of the products of the
primitives. -/
theorem eventually_potential_eq {ι : Type*} (s : Finset ι) {F : (Fin h → ℂ) → ℂ}
    {u : ι → Fin h → ℂ → ℂ} (hu : ∀ j ∈ s, ∀ i, AnalyticAt ℂ (u j i) 0)
    (hF : ∀ᶠ x in 𝓝 0, F x = ∑ j ∈ s, ∏ i, u j i (x i)) :
    ∀ᶠ x in 𝓝 0, potential F x = ∑ j ∈ s, ∏ i, segmentIntegral (u j i) (x i) := by
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 hF
  have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ j ∈ s, ∀ i, AnalyticAt ℂ (u j i) z :=
    (Finset.eventually_all s).2 fun j hj => eventually_all.2 fun i => (hu j hj i).eventually_analyticAt
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.1 h1
  filter_upwards [Metric.ball_mem_nhds (0 : Fin h → ℂ) (lt_min hε hδ)] with x hx
  rw [mem_ball_zero_iff] at hx
  have hmem : ∀ t ∈ Set.Icc (0 : Fin h → ℝ) 1, ∀ i, ‖(t i : ℂ) * x i‖ ≤ ‖x‖ := by
    intro t ht i
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ht.1 i)]
    exact le_trans (mul_le_of_le_one_left (norm_nonneg _) (ht.2 i)) (norm_le_pi_norm x i)
  have hcongr : Set.EqOn (fun t : Fin h → ℝ => F fun i => (t i : ℂ) * x i)
      (fun t => ∑ j ∈ s, ∏ i, u j i ((t i : ℂ) * x i)) (Set.Icc 0 1) := fun t ht => by
    refine hb ?_
    rw [dist_zero_right]
    exact lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 (hmem t ht))
      (lt_of_lt_of_le hx (min_le_left _ _))
  have hcont : ∀ j ∈ s,
      ContinuousOn (fun t : Fin h → ℝ => ∏ i, u j i ((t i : ℂ) * x i)) (Set.Icc 0 1) :=
    fun j hj => continuousOn_finsetProd _ fun i _ t ht => by
      refine ContinuousAt.continuousWithinAt (ContinuousAt.comp' ?_
        ((Complex.continuous_ofReal.comp (continuous_apply i)).mul continuous_const).continuousAt)
      refine (hd ?_ j hj i).continuousAt
      rw [dist_zero_right]
      exact lt_of_le_of_lt (hmem t ht i) (lt_of_lt_of_le hx (min_le_right _ _))
  have hvol : (volume : Measure (Fin h → ℝ)).restrict (Set.Icc 0 1) =
      Measure.pi fun _ => (volume : Measure ℝ).restrict (Set.Icc 0 1) := by
    rw [← Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]
    rfl
  rw [potential, setIntegral_congr_fun measurableSet_Icc hcongr,
    integral_finsetSum _ fun j hj => (hcont j hj).integrableOn_compact isCompact_Icc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hvol, integral_fintype_prod_eq_prod (μ := fun _ => (volume : Measure ℝ).restrict (Set.Icc 0 1))
    (fun i (t : ℝ) => u j i ((t : ℂ) * x i)), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [segmentIntegral, intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

/-- **The series of a potential** in a coordinate `S` with `S 0 = 0`. -/
theorem hasSum_potential_comp {ι : Type*} (s : Finset ι) {F : (Fin h → ℂ) → ℂ}
    {u : ι → Fin h → ℂ → ℂ} (hu : ∀ j ∈ s, ∀ i, AnalyticAt ℂ (u j i) 0)
    (hF : ∀ᶠ x in 𝓝 0, F x = ∑ j ∈ s, ∏ i, u j i (x i))
    (hS : AnalyticAt ℂ S 0) (h0 : S 0 = 0) :
    ∀ᶠ ξ in 𝓝 (0 : Fin h → ℂ),
      HasSum (fun e : Fin h → ℕ =>
        (∑ j ∈ s, ∏ i,
          PowerSeries.coeff (e i) (taylorSeries fun z => segmentIntegral (u j i) (S z))) *
          ∏ i, ξ i ^ e i)
        (potential F fun i => S (ξ i)) := by
  have hx : Tendsto (fun ξ : Fin h → ℂ => fun i => S (ξ i)) (𝓝 0) (𝓝 0) :=
    tendsto_pi_nhds.2 fun i =>
      (show Tendsto S (𝓝 0) (𝓝 0) from by simpa [h0] using hS.continuousAt.tendsto).comp
        ((continuous_apply i).tendsto (0 : Fin h → ℂ))
  have h2 : ∀ᶠ ξ in 𝓝 (0 : Fin h → ℂ), ∀ j ∈ s,
      HasSum (fun e : Fin h → ℕ =>
        (∏ i, PowerSeries.coeff (e i) (taylorSeries fun z => segmentIntegral (u j i) (S z))) *
          ∏ i, ξ i ^ e i) (∏ i, segmentIntegral (u j i) (S (ξ i))) :=
    (Finset.eventually_all s).2 fun j hj => hasSum_prod_taylorSeries fun i =>
      analyticAt_segmentIntegral_comp (hu j hj i) hS h0
  filter_upwards [hx.eventually (eventually_potential_eq s hu hF), h2] with ξ hξ hξ'
  rw [hξ]
  exact (hasSum_sum hξ').congr_fun fun e => Finset.sum_mul _ _ _

/-- Summing over the `P`-th roots of unity keeps the exponents divisible by `P`. -/
theorem hasSum_sum_nthRoots {G : ℂ → ℂ} (hG : AnalyticAt ℂ G 0) (hG0 : G 0 = 0) {P : ℕ}
    (hP : 0 < P) :
    ∀ᶠ z in 𝓝 0,
      HasSum (fun w : ℕ+ =>
        (P : ℂ) * PowerSeries.coeff (P * w) (taylorSeries G) * z ^ (P * (w : ℕ)))
        (∑ ζ ∈ Polynomial.nthRootsFinset P (1 : ℂ), G (ζ * z)) ∧
      Summable fun w : ℕ+ =>
        ‖(P : ℂ) * PowerSeries.coeff (P * w) (taylorSeries G) * z ^ (P * (w : ℕ))‖ := by
  classical
  obtain ⟨η, hη⟩ : ∃ η : ℂ, IsPrimitiveRoot η P :=
    ⟨_, Complex.isPrimitiveRoot_exp P hP.ne'⟩
  have hsum : ∀ m : ℕ, ∑ ζ ∈ Polynomial.nthRootsFinset P (1 : ℂ), ζ ^ m =
      if P ∣ m then (P : ℂ) else 0 := by
    intro m
    split_ifs with hm
    · obtain ⟨k, rfl⟩ := hm
      have h1 : ∀ ζ ∈ Polynomial.nthRootsFinset P (1 : ℂ), ζ ^ (P * k) = 1 := fun ζ hζ => by
        rw [pow_mul, (Polynomial.mem_nthRootsFinset hP (1 : ℂ)).1 hζ, one_pow]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, hη.card_nthRootsFinset, nsmul_eq_mul, mul_one]
    · have hηm : η ^ m ≠ 1 := fun h => hm (hη.dvd_of_pow_eq_one m h)
      have hη0 : η ≠ 0 := hη.ne_zero hP.ne'
      have : η ^ m * ∑ ζ ∈ Polynomial.nthRootsFinset P (1 : ℂ), ζ ^ m =
          ∑ ζ ∈ Polynomial.nthRootsFinset P (1 : ℂ), ζ ^ m := by
        rw [Finset.mul_sum]
        refine Finset.sum_nbij' (η * ·) (η⁻¹ * ·) (fun ζ hζ => ?_) (fun ζ hζ => ?_)
          (fun ζ _ => by simp [hη0]) (fun ζ _ => by simp [hη0]) fun ζ _ => (mul_pow η ζ m).symm
        all_goals
          rw [Polynomial.mem_nthRootsFinset hP] at hζ ⊢
          simp [mul_pow, inv_pow, hη.pow_eq_one, hζ]
      by_contra hne
      exact hηm (mul_right_cancel₀ hne (by rw [this, one_mul]))
  have hev : ∀ ζ : ℂ, ∀ᶠ z in 𝓝 (0 : ℂ),
      HasSum (fun n => PowerSeries.coeff n (taylorSeries G) * (ζ * z) ^ n) (G (ζ * z)) := fun ζ =>
    (show Tendsto (ζ * ·) (𝓝 (0 : ℂ)) (𝓝 0) from by simpa using (continuous_const_mul ζ).tendsto 0
      ).eventually (hasSum_taylorSeries hG)
  filter_upwards [(Finset.eventually_all (Polynomial.nthRootsFinset P (1 : ℂ))).2 fun ζ _ => hev ζ,
    summable_norm_taylorSeries hG] with z hz hz'
  have hinj : Function.Injective fun w : ℕ+ => P * (w : ℕ) := fun a b hab =>
    PNat.coe_injective (Nat.eq_of_mul_eq_mul_left hP hab)
  constructor
  · have h1 : HasSum (fun n => PowerSeries.coeff n (taylorSeries G) *
        (if P ∣ n then (P : ℂ) else 0) * z ^ n)
        (∑ ζ ∈ Polynomial.nthRootsFinset P (1 : ℂ), G (ζ * z)) :=
      (hasSum_sum hz).congr_fun fun n => by
        rw [← hsum n, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun ζ _ => by rw [mul_pow]; ring
    have h2 := (hinj.hasSum_iff ?_).2 h1
    · exact h2.congr_fun fun w => by
        simp [Function.comp_apply, mul_comm (PowerSeries.coeff _ _) (P : ℂ)]
    · intro n hn
      rcases eq_or_ne n 0 with rfl | h0
      · simp [hG0]
      · rw [if_neg fun hd => ?_, mul_zero, zero_mul]
        obtain ⟨k, rfl⟩ := hd
        exact hn ⟨⟨k, Nat.pos_of_ne_zero (right_ne_zero_of_mul h0)⟩, rfl⟩
  · exact ((hz'.comp_injective hinj).mul_left ‖(P : ℂ)‖).congr fun w => by
      simp [Function.comp_apply, mul_assoc]

/-- **The series of the sum of a potential over the roots of unity.** -/
theorem hasSum_sum_nthRoots_potential_comp {ι : Type*} (s : Finset ι) {F : (Fin h → ℂ) → ℂ}
    {u : ι → Fin h → ℂ → ℂ} (hu : ∀ j ∈ s, ∀ i, AnalyticAt ℂ (u j i) 0)
    (hF : ∀ᶠ x in 𝓝 0, F x = ∑ j ∈ s, ∏ i, u j i (x i))
    (hS : AnalyticAt ℂ S 0) (h0 : S 0 = 0) {P : ℕ} (hP : 0 < P) :
    ∀ᶠ ξ in 𝓝 (0 : Fin h → ℂ),
      HasSum (fun w : Fin h → ℕ+ =>
        (P : ℂ) ^ h * (∑ j ∈ s, ∏ i,
          PowerSeries.coeff (P * (w i : ℕ))
            (taylorSeries fun z => segmentIntegral (u j i) (S z))) *
          ∏ i, ξ i ^ (P * (w i : ℕ)))
        (∑ ζ ∈ Fintype.piFinset fun _ : Fin h => Polynomial.nthRootsFinset P (1 : ℂ),
          potential F fun i => S (ζ i * ξ i)) := by
  classical
  have hx : Tendsto (fun ξ : Fin h → ℂ => fun i => S (ξ i)) (𝓝 0) (𝓝 0) :=
    tendsto_pi_nhds.2 fun i =>
      (show Tendsto S (𝓝 0) (𝓝 0) from by simpa [h0] using hS.continuousAt.tendsto).comp
        ((continuous_apply i).tendsto (0 : Fin h → ℂ))
  have hpot : ∀ ζ : Fin h → ℂ, ∀ᶠ ξ in 𝓝 (0 : Fin h → ℂ),
      (potential F fun i => S (ζ i * ξ i)) =
        ∑ j ∈ s, ∏ i, segmentIntegral (u j i) (S (ζ i * ξ i)) := fun ζ =>
    ((show Tendsto (fun ξ : Fin h → ℂ => ζ * ξ) (𝓝 0) (𝓝 0) from by
      simpa using (continuous_const_mul ζ).tendsto 0).eventually
      (hx.eventually (eventually_potential_eq s hu hF)))
  have hroots : ∀ᶠ ξ in 𝓝 (0 : Fin h → ℂ), ∀ j ∈ s, ∀ i,
      HasSum (fun w : ℕ+ => (P : ℂ) *
        PowerSeries.coeff (P * w) (taylorSeries fun z => segmentIntegral (u j i) (S z)) *
          ξ i ^ (P * (w : ℕ)))
        (∑ ζ ∈ Polynomial.nthRootsFinset P (1 : ℂ), segmentIntegral (u j i) (S (ζ * ξ i))) ∧
      Summable fun w : ℕ+ => ‖(P : ℂ) *
        PowerSeries.coeff (P * w) (taylorSeries fun z => segmentIntegral (u j i) (S z)) *
          ξ i ^ (P * (w : ℕ))‖ :=
    (Finset.eventually_all s).2 fun j hj => eventually_all.2 fun i =>
      ((continuous_apply i).tendsto (0 : Fin h → ℂ)).eventually (hasSum_sum_nthRoots
        (analyticAt_segmentIntegral_comp (hu j hj i) hS h0) (by simp [h0]) hP)
  filter_upwards [(Finset.eventually_all
    (Fintype.piFinset fun _ : Fin h => Polynomial.nthRootsFinset P (1 : ℂ))).2 fun ζ _ => hpot ζ,
    hroots] with ξ hξ hξ'
  rw [Finset.sum_congr rfl hξ, Finset.sum_comm,
    Finset.sum_congr rfl fun j _ => (Finset.prod_univ_sum
      (fun _ : Fin h => Polynomial.nthRootsFinset P (1 : ℂ))
      (fun i ζ => segmentIntegral (u j i) (S (ζ * ξ i)))).symm]
  refine (hasSum_sum fun j hj =>
    (hasSum_piProd (fun i => (hξ' j hj i).1) fun i => (hξ' j hj i).2).1).congr_fun fun w => ?_
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.mul_sum, Finset.sum_mul]

end TopologicalRecursion
