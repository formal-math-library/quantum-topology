/-
An alternating sum of Gauss linking integrals whose integrands cancel off a small set.
-/
import Canon.Lemmas.Analysis.GaussLinking.Integrality
import Canon.Lemmas.Analysis.GaussLinking.Symmetry
import Canon.Lemmas.Analysis.GaussLinking.KernelBound
import Canon.Lemmas.Analysis.GaussLinking.JumpFormula

/-!
# Alternating sums of Gauss linking integrals

`SelfLinkingOrder.sum_gaussLinking_eq_zero`: a signed sum of Gauss linking integrals of pairs of
disjoint closed curves vanishes, if the signed sum of the integrands vanishes at every pair of
parameters outside `S × S`, the integrands are bounded by `B` on `S × S`, and `S` is so small that
`card * B * volume S ^ 2 < 4π`.  (The sum is an integer multiple of `4π`.)

Auxiliary results: a bound for the Gauss integrand (`abs_gaussIntegrand_le`), the cancellation in an
alternating sum over a cube (`sum_powerset_neg_one_pow_card_mul_eq_zero`), and the smallness of the
set of parameters where a curve is close to finitely many points
(`exists_pos_volume_preimage_lt`).
-/

open Set Filter MeasureTheory GaussLinking
open scoped Topology

namespace SelfLinkingOrder

/-- A bound for the Gauss integrand in terms of bounds for the two velocities and a lower bound
for the distance. -/
theorem abs_gaussIntegrand_le {a b d : ℝ × ℝ × ℝ} {V₁ V₂ ρ : ℝ} (ha : ‖a‖ ≤ V₁) (hb : ‖b‖ ≤ V₂)
    (hρ : 0 < ρ) (hd : ρ ≤ Real.sqrt (dot3 d d)) :
    |gaussIntegrand a b d| ≤ 6 * V₁ * V₂ / ρ ^ 2 := by
  have hV₁ : 0 ≤ V₁ := (norm_nonneg a).trans ha
  have hV₂ : 0 ≤ V₂ := (norm_nonneg b).trans hb
  set R := Real.sqrt (dot3 d d) with hR
  have hR0 : 0 < R := hρ.trans_le hd
  have h1 : |det3 a b d| ≤ 6 * V₁ * V₂ * R := by
    calc |det3 a b d| ≤ 6 * ‖a‖ * ‖b‖ * ‖d‖ := abs_det3_le a b d
      _ ≤ 6 * V₁ * V₂ * R := by
        have := norm_le_sqrt_dot3 d
        gcongr
  rw [gaussIntegrand, abs_div, abs_of_pos (pow_pos hR0 3), div_le_div_iff₀ (pow_pos hR0 3)
    (pow_pos hρ 2)]
  have h2 : ρ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hρ.le hd 2
  calc |det3 a b d| * ρ ^ 2 ≤ 6 * V₁ * V₂ * R * R ^ 2 := by
        gcongr
    _ = 6 * V₁ * V₂ * R ^ 3 := by ring

/-- An alternating sum over the subsets of `S` vanishes if the summand does not change when a
fixed element of `S` is added to a subset. -/
theorem sum_powerset_neg_one_pow_card_mul_eq_zero {α : Type*} [DecidableEq α] {S : Finset α}
    {a : α} (ha : a ∈ S) (f : Finset α → ℝ) (h : ∀ N ⊆ S.erase a, f (insert a N) = f N) :
    ∑ N ∈ S.powerset, (-1 : ℝ) ^ N.card * f N = 0 := by
  rw [← Finset.insert_erase ha, Finset.sum_powerset_insert (Finset.notMem_erase a S),
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun N hN => ?_
  have hN' : N ⊆ S.erase a := Finset.mem_powerset.1 hN
  rw [h N hN', Finset.card_insert_of_notMem fun haN => Finset.notMem_erase a S (hN' haN), pow_succ]
  ring

/-- If the double integrand `H` vanishes at every pair of parameters of a period square outside
`S × S` and is bounded by `C` on `S × S`, then its integral is bounded by `C * volume S ^ 2`. -/
theorem abs_integral_integral_le {H : ℝ → ℝ → ℝ} {S : Set ℝ} (hS01 : S ⊆ Ioc (0 : ℝ) 1) {C : ℝ}
    (h0 : ∀ a ∈ Ioc (0 : ℝ) 1, ∀ b ∈ Ioc (0 : ℝ) 1, a ∉ S ∨ b ∉ S → H a b = 0)
    (hb : ∀ a ∈ S, ∀ b ∈ S, |H a b| ≤ C) :
    |∫ a in (0 : ℝ)..1, ∫ b in (0 : ℝ)..1, H a b| ≤ C * volume.real S * volume.real S := by
  have hfin : volume S < ⊤ := lt_of_le_of_lt (measure_mono hS01) measure_Ioc_lt_top
  have inner : ∀ a ∈ Ioc (0 : ℝ) 1, ∫ b in (0 : ℝ)..1, H a b = ∫ b in S, H a b := by
    intro a ha
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc hS01
      fun b hb => h0 a ha b hb.1 (Or.inr hb.2)
  have inner0 : ∀ a ∈ Ioc (0 : ℝ) 1 \ S, ∫ b in (0 : ℝ)..1, H a b = 0 := by
    intro a ha
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_eq_zero_of_forall_eq_zero fun b hb => h0 a ha.1 b hb (Or.inl ha.2)
  have innerb : ∀ a ∈ S, ‖∫ b in (0 : ℝ)..1, H a b‖ ≤ C * volume.real S := by
    intro a ha
    rw [inner a (hS01 ha)]
    exact norm_setIntegral_le_of_norm_le_const hfin fun b hb' => hb a ha b hb'
  rw [intervalIntegral.integral_of_le zero_le_one,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc hS01 inner0]
  exact norm_setIntegral_le_of_norm_le_const hfin innerb

/-- The set of parameters in a period where a continuous curve is within `r` of one of finitely
many points, each attained only finitely often in the period, has small measure for small `r`. -/
theorem exists_pos_volume_preimage_lt {E : Type*} [MetricSpace E] {f : ℝ → E} (hf : Continuous f)
    (P : Finset E) (hfin : ∀ p ∈ P, {t ∈ Ioc (0 : ℝ) 1 | f t = p}.Finite) {δ r₀ : ℝ} (hδ : 0 < δ)
    (hr₀ : 0 < r₀) :
    ∃ r, 0 < r ∧ r ≤ r₀ ∧
      volume.real (Ioc (0 : ℝ) 1 ∩ ⋃ p ∈ P, f ⁻¹' Metric.closedBall p r) < δ := by
  set s : ℕ → Set ℝ := fun n =>
    Ioc (0 : ℝ) 1 ∩ ⋃ p ∈ P, f ⁻¹' Metric.closedBall p (r₀ / (n + 1)) with hs
  have hmeas : ∀ n, MeasurableSet (s n) := fun n =>
    measurableSet_Ioc.inter (Finset.measurableSet_biUnion P fun p _ =>
      (Metric.isClosed_closedBall.preimage hf).measurableSet)
  have hanti : Antitone s := by
    intro n m hnm t ht
    refine ⟨ht.1, ?_⟩
    obtain ⟨p, hp, hpt⟩ := mem_iUnion₂.1 ht.2
    refine mem_iUnion₂.2 ⟨p, hp, ?_⟩
    have hle : r₀ / (m + 1) ≤ r₀ / (n + 1) := by
      have : (n : ℝ) ≤ m := by exact_mod_cast hnm
      gcongr
    exact Metric.closedBall_subset_closedBall hle hpt
  have hinter : ⋂ n, s n ⊆ ⋃ p ∈ P, {t ∈ Ioc (0 : ℝ) 1 | f t = p} := by
    intro t ht
    rw [mem_iInter] at ht
    by_contra hcon
    have hpos : ∀ p ∈ P, 0 < dist (f t) p := fun p hp =>
      dist_pos.2 fun h => hcon (mem_iUnion₂.2 ⟨p, hp, (ht 0).1, h⟩)
    obtain ⟨η, hη, hle⟩ := exists_pos_forall_le_of_finset P (fun p => dist (f t) p) hpos
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos hη hr₀)
    obtain ⟨p, hp, hpt⟩ := mem_iUnion₂.1 (ht n).2
    have h1 : dist (f t) p ≤ r₀ / (n + 1) := hpt
    have h2 : r₀ / (n + 1) < η := by
      have h3 : (0 : ℝ) < n + 1 := by positivity
      rw [div_lt_iff₀ h3]
      rw [div_lt_div_iff₀ h3 hr₀] at hn
      linarith
    linarith [hle p hp]
  have hzero : volume (⋂ n, s n) = 0 :=
    measure_mono_null hinter ((measure_biUnion_null_iff P.countable_toSet).2 fun p hp =>
      (hfin p hp).measure_zero volume)
  have htend := tendsto_measure_iInter_atTop (μ := volume) (fun n => (hmeas n).nullMeasurableSet)
    hanti ⟨0, ((measure_mono inter_subset_left).trans_lt measure_Ioc_lt_top).ne⟩
  rw [hzero] at htend
  obtain ⟨n, hn⟩ := ((tendsto_order.1 htend).2 (ENNReal.ofReal δ)
    (ENNReal.ofReal_pos.2 hδ)).exists
  refine ⟨r₀ / (n + 1), by positivity, ?_, ENNReal.toReal_lt_of_lt_ofReal hn⟩
  rw [div_le_iff₀ (by positivity)]
  nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- **A small alternating sum of linking integrals vanishes.**  A signed sum of Gauss linking
integrals of pairs of disjoint closed curves is zero, if at every pair of parameters of a period
square either the signed sum of the integrands vanishes, or both parameters lie in `S` and all
integrands are bounded by `B`, where `card * B * volume S ^ 2 < 4π`. -/
theorem sum_gaussLinking_eq_zero {ι : Type*} (A : Finset ι) (sgn : ι → ℝ)
    (hsgn : ∀ i ∈ A, sgn i = 1 ∨ sgn i = -1) (γ γ' : ι → ℝ → ℝ × ℝ × ℝ)
    (hγ : ∀ i ∈ A, ContDiff ℝ 1 (γ i)) (hγ' : ∀ i ∈ A, ContDiff ℝ 1 (γ' i))
    (hp : ∀ i ∈ A, Function.Periodic (γ i) 1) (hp' : ∀ i ∈ A, Function.Periodic (γ' i) 1)
    (hne : ∀ i ∈ A, ∀ s t, γ i s ≠ γ' i t) {S : Set ℝ} (hS01 : S ⊆ Ioc (0 : ℝ) 1) {B : ℝ}
    (hB0 : 0 ≤ B)
    (hH : ∀ a ∈ Ioc (0 : ℝ) 1, ∀ b ∈ Ioc (0 : ℝ) 1,
      (∑ i ∈ A, sgn i *
        gaussIntegrand (deriv (γ i) a) (deriv (γ' i) b) (γ i a - γ' i b) = 0) ∨
      (a ∈ S ∧ b ∈ S ∧ ∀ i ∈ A,
        |gaussIntegrand (deriv (γ i) a) (deriv (γ' i) b) (γ i a - γ' i b)| ≤ B))
    (hsmall : A.card * B * volume.real S ^ 2 < 4 * Real.pi) :
    ∑ i ∈ A, sgn i * gaussLinking 1 (γ i) (γ' i) = 0 := by
  classical
  -- the sum is an integer multiple of `4π`
  have hint : ∀ i ∈ A, ∃ k : ℤ, sgn i * gaussLinking 1 (γ i) (γ' i) = 4 * Real.pi * k := by
    intro i hi
    obtain ⟨k, hk⟩ := exists_int_gaussLinking (hγ i hi) (hγ' i hi) (hp i hi) (hp' i hi) (hne i hi)
    rcases hsgn i hi with h | h
    · exact ⟨k, by rw [h, hk, one_mul]⟩
    · exact ⟨-k, by rw [h, hk]; push_cast; ring⟩
  choose! k hk using hint
  have hsum : ∑ i ∈ A, sgn i * gaussLinking 1 (γ i) (γ' i) = 4 * Real.pi * (∑ i ∈ A, k i : ℤ) := by
    rw [Finset.sum_congr rfl hk, ← Finset.mul_sum]
    push_cast
    rfl
  -- the sum is the integral of the signed sum of the integrands
  have hcont : ∀ i ∈ A, Continuous fun p : ℝ × ℝ =>
      gaussIntegrand (deriv (γ i) p.1) (deriv (γ' i) p.2) (γ i p.1 - γ' i p.2) := fun i hi =>
    continuous_gaussIntegrand_of_contDiff (hγ i hi) (hγ' i hi) (hne i hi)
  have hexch : ∑ i ∈ A, sgn i * gaussLinking 1 (γ i) (γ' i) =
      ∫ a in (0 : ℝ)..1, ∫ b in (0 : ℝ)..1, ∑ i ∈ A, sgn i *
        gaussIntegrand (deriv (γ i) a) (deriv (γ' i) b) (γ i a - γ' i b) := by
    have hcb : ∀ i ∈ A, ∀ a : ℝ, Continuous fun b : ℝ =>
        gaussIntegrand (deriv (γ i) a) (deriv (γ' i) b) (γ i a - γ' i b) := fun i hi a =>
      (hcont i hi).comp (Continuous.prodMk_right a)
    have h1 : ∀ a : ℝ, ∫ b in (0 : ℝ)..1, ∑ i ∈ A, sgn i *
        gaussIntegrand (deriv (γ i) a) (deriv (γ' i) b) (γ i a - γ' i b) =
        ∑ i ∈ A, sgn i * ∫ b in (0 : ℝ)..1,
          gaussIntegrand (deriv (γ i) a) (deriv (γ' i) b) (γ i a - γ' i b) := by
      intro a
      rw [intervalIntegral.integral_finsetSum fun i hi =>
        ((hcb i hi a).const_mul (sgn i)).intervalIntegrable 0 1]
      exact Finset.sum_congr rfl fun i _ => intervalIntegral.integral_const_mul _ _
    simp only [h1]
    rw [intervalIntegral.integral_finsetSum fun i hi =>
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun a b => gaussIntegrand (deriv (γ i) a) (deriv (γ' i) b) (γ i a - γ' i b))
        (hcont i hi) 0 1).const_mul (sgn i)).intervalIntegrable 0 1]
    exact Finset.sum_congr rfl fun i _ => (intervalIntegral.integral_const_mul _ _).symm
  -- the bound
  have hB : ∀ a ∈ S, ∀ b ∈ S, |∑ i ∈ A, sgn i *
      gaussIntegrand (deriv (γ i) a) (deriv (γ' i) b) (γ i a - γ' i b)| ≤ A.card * B := by
    intro a ha b hb
    rcases hH a (hS01 ha) b (hS01 hb) with h | ⟨-, -, h⟩
    · rw [h, abs_zero]
      positivity
    · calc |∑ i ∈ A, sgn i *
            gaussIntegrand (deriv (γ i) a) (deriv (γ' i) b) (γ i a - γ' i b)|
          ≤ ∑ i ∈ A, |sgn i *
            gaussIntegrand (deriv (γ i) a) (deriv (γ' i) b) (γ i a - γ' i b)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ A, B := Finset.sum_le_sum fun i hi => by
            rw [abs_mul]
            rcases hsgn i hi with h1 | h1 <;> simp [h1, h i hi]
        _ = A.card * B := by rw [Finset.sum_const, nsmul_eq_mul]
  have hbound := abs_integral_integral_le hS01
    (fun a ha b hb hor => by
      rcases hH a ha b hb with h | ⟨h1, h2, -⟩
      · exact h
      · rcases hor with h3 | h3
        · exact absurd h1 h3
        · exact absurd h2 h3) hB
  rw [← hexch, hsum] at hbound
  have hlt : |(4 * Real.pi) * ((∑ i ∈ A, k i : ℤ) : ℝ)| < 4 * Real.pi * 1 := by
    calc |(4 * Real.pi) * ((∑ i ∈ A, k i : ℤ) : ℝ)|
        ≤ A.card * B * volume.real S * volume.real S := hbound
      _ = A.card * B * volume.real S ^ 2 := by ring
      _ < 4 * Real.pi * 1 := by rwa [mul_one]
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi)] at hlt
  have h1 : |((∑ i ∈ A, k i : ℤ) : ℝ)| < 1 := lt_of_mul_lt_mul_left hlt (by positivity)
  have h2 : |∑ i ∈ A, k i| < 1 := by exact_mod_cast h1
  rw [hsum, Int.abs_lt_one_iff.1 h2]
  simp

end SelfLinkingOrder
