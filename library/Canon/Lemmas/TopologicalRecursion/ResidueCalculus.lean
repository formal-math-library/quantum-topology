/-
The residue of a meromorphic germ, its principal part and Taylor series.
-/
import Canon.Analysis.Complex.TopologicalRecursion.Basic
import Canon.Lemmas.TopologicalRecursion.Residue
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Calculus of residues

The residue of a function meromorphic at a point is defined as the limit of circle integrals of
`TopologicalRecursion.HasResidue`; it is linear, sees only the punctured germ, kills derivatives
and is unchanged by an analytic substitution with non-zero derivative.  The principal part of a
germ is given by residues, and a function that is analytic off a finite set and vanishes at
infinity is the sum of its principal parts.

## Main definitions

* `TopologicalRecursion.principalPart f a`: the principal part of `f` at `a`.
* `TopologicalRecursion.taylorSeries f`: the Taylor series of `f` at `0`.

## Main results

* `TopologicalRecursion.residue_comp_mul_deriv`: substitution (Lagrange inversion).
* `TopologicalRecursion.eq_sum_principalPart`: decomposition into principal parts.
-/

noncomputable section

namespace TopologicalRecursion

open Filter Real Metric
open scoped Topology Nat

variable {f g : ℂ → ℂ} {a b v : ℂ}

/-- A function with a residue has it as `residue`. -/
theorem HasResidue.residue_eq (h : HasResidue f a v) : residue f a = v :=
  h.limUnder_eq

/-- A residue given by small circles is `residue`. -/
theorem HasCircleResidue.residue_eq (h : HasCircleResidue f a v) : residue f a = v :=
  h.hasResidue.residue_eq

/-- The residue of `g z / (z - a) ^ (n + 1)` is the `n`th Taylor coefficient of `g` at `a`. -/
theorem hasCircleResidue_div_pow (hg : AnalyticAt ℂ g a) (n : ℕ) :
    HasCircleResidue (fun z => g z / (z - a) ^ (n + 1)) a (iteratedDeriv n g a / n !) := by
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 hg.eventually_analyticAt
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  have hd : DifferentiableOn ℂ g (closedBall a r) := fun z hz =>
    (hb (lt_of_le_of_lt (mem_closedBall.1 hz) hr.2)).differentiableAt.differentiableWithinAt
  have hc : ContinuousOn (fun z => g z / (z - a) ^ (n + 1)) (sphere a r) := by
    refine (hd.continuousOn.mono sphere_subset_closedBall).div (by fun_prop) fun z hz => ?_
    refine pow_ne_zero _ (sub_ne_zero.2 fun hza => ?_)
    rw [hza, mem_sphere, dist_self] at hz
    exact hr.1.ne hz
  refine ⟨hc.circleIntegrable hr.1.le, ?_⟩
  have h := hd.circleIntegral_one_div_sub_center_pow_smul hr.1 n
  simp only [smul_eq_mul, one_div_mul_eq_div] at h
  rw [h]
  ring

/-- A meromorphic germ is a finite principal part and an analytic function. -/
theorem exists_eq_sum_add_analyticAt (hf : MeromorphicAt f a) :
    ∃ (N : ℕ) (c : ℕ → ℂ) (h : ℂ → ℂ), AnalyticAt ℂ h a ∧
      ∀ᶠ z in 𝓝[≠] a, f z = (∑ k ∈ Finset.range N, c k * ((z - a) ^ (k + 1))⁻¹) + h z := by
  obtain ⟨n, hn⟩ := hf
  simp only [smul_eq_mul] at hn
  suffices H : ∀ (n : ℕ) (g : ℂ → ℂ), AnalyticAt ℂ g a → ∃ (c : ℕ → ℂ) (h : ℂ → ℂ),
      AnalyticAt ℂ h a ∧ ∀ z, z ≠ a →
        g z / (z - a) ^ n = (∑ k ∈ Finset.range n, c k * ((z - a) ^ (k + 1))⁻¹) + h z by
    obtain ⟨c, h, hh, he⟩ := H n _ hn
    refine ⟨n, c, h, hh, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ a)
    rw [← he z hz, mul_div_cancel_left₀ _ (pow_ne_zero _ (sub_ne_zero.2 hz))]
  intro n
  induction n with
  | zero => exact fun g hg => ⟨0, g, hg, fun z _ => by simp⟩
  | succ n ih =>
    intro g hg
    have hd : AnalyticAt ℂ (dslope g a) a := by
      obtain ⟨s, hs⟩ := hg
      exact ⟨_, hs.has_fpower_series_dslope_fslope⟩
    obtain ⟨c, h, hh, he⟩ := ih _ hd
    refine ⟨Function.update c n (g a), h, hh, fun z hz => ?_⟩
    have hz' : z - a ≠ 0 := sub_ne_zero.2 hz
    have e : g z = g a + (z - a) * dslope g a z := by
      have := sub_smul_dslope g a z
      rw [smul_eq_mul] at this
      rw [this]
      ring
    rw [Finset.sum_range_succ, Function.update_self,
      Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.mem_range.1 hk).ne],
      e, add_div, pow_succ', mul_div_mul_left _ _ hz', he z hz]
    field_simp
    ring

/-- Finite sums of functions with residues have residues. -/
theorem hasCircleResidue_sum {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ} {v : ι → ℂ}
    (h : ∀ i ∈ s, HasCircleResidue (F i) a (v i)) :
    HasCircleResidue (fun z => ∑ i ∈ s, F i z) a (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasCircleResidue_analytic (a := a) analyticAt_const
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- A meromorphic germ has a residue. -/
theorem hasCircleResidue_residue (hf : MeromorphicAt f a) :
    HasCircleResidue f a (residue f a) := by
  obtain ⟨N, c, h, hh, he⟩ := exists_eq_sum_add_analyticAt hf
  have := ((hasCircleResidue_sum (Finset.range N) fun k _ =>
    (hasCircleResidue_pow_inv a (k + 1)).const_mul (c k)).add
      (hasCircleResidue_analytic hh)).congr he
  rwa [this.residue_eq]

/-- A meromorphic germ has `residue` as its residue. -/
theorem hasResidue_residue (hf : MeromorphicAt f a) : HasResidue f a (residue f a) :=
  (hasCircleResidue_residue hf).hasResidue

/-- The residue sees only the punctured germ. -/
theorem residue_congr (h : f =ᶠ[𝓝[≠] a] g) : residue f a = residue g a := by
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhdsWithin_iff.1 h
  have : (fun r : ℝ => (2 * π * Complex.I)⁻¹ * circleIntegral f a r) =ᶠ[𝓝[>] 0]
      fun r => (2 * π * Complex.I)⁻¹ * circleIntegral g a r := by
    filter_upwards [Ioo_mem_nhdsGT hε] with r hr
    refine congrArg _ (circleIntegral.integral_congr hr.1.le fun z hz => hb ⟨?_, ?_⟩)
    · rw [mem_ball, mem_sphere.1 hz]
      exact hr.2
    · intro hza
      rw [hza, mem_sphere, dist_self] at hz
      exact hr.1.ne hz
  unfold residue limUnder
  rw [Filter.map_congr this]

/-- The residue of a sum. -/
theorem residue_add (hf : MeromorphicAt f a) (hg : MeromorphicAt g a) :
    residue (fun z => f z + g z) a = residue f a + residue g a :=
  ((hasCircleResidue_residue hf).add (hasCircleResidue_residue hg)).residue_eq

/-- A constant factor passes to the residue. -/
theorem residue_const_mul (hf : MeromorphicAt f a) (c : ℂ) :
    residue (fun z => c * f z) a = c * residue f a :=
  ((hasCircleResidue_residue hf).const_mul c).residue_eq

/-- A constant factor on the right passes to the residue. -/
theorem residue_mul_const (hf : MeromorphicAt f a) (c : ℂ) :
    residue (fun z => f z * c) a = residue f a * c := by
  simp_rw [mul_comm _ c]
  exact residue_const_mul hf c

/-- The residue of a difference. -/
theorem residue_sub (hf : MeromorphicAt f a) (hg : MeromorphicAt g a) :
    residue (fun z => f z - g z) a = residue f a - residue g a := by
  have h := ((hasCircleResidue_residue hf).add
    ((hasCircleResidue_residue hg).const_mul (-1))).residue_eq
  simpa [sub_eq_add_neg] using h

/-- The residue of a finite sum. -/
theorem residue_sum {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ}
    (hF : ∀ i ∈ s, MeromorphicAt (F i) a) :
    residue (fun z => ∑ i ∈ s, F i z) a = ∑ i ∈ s, residue (F i) a :=
  (hasCircleResidue_sum s fun i hi => hasCircleResidue_residue (hF i hi)).residue_eq

/-- An analytic germ has residue zero. -/
theorem residue_eq_zero_of_analyticAt (hf : AnalyticAt ℂ f a) : residue f a = 0 :=
  (hasCircleResidue_analytic hf).residue_eq

/-- A pure pole has residue `1` when it is simple and `0` otherwise. -/
theorem residue_pow_inv (a : ℂ) (k : ℕ) :
    residue (fun z => ((z - a) ^ k)⁻¹) a = if k = 1 then 1 else 0 :=
  (hasCircleResidue_pow_inv a k).residue_eq

/-- The residue of `g z / (z - a) ^ (n + 1)` is the `n`th Taylor coefficient of `g` at `a`. -/
theorem residue_div_pow (hg : AnalyticAt ℂ g a) (n : ℕ) :
    residue (fun z => g z / (z - a) ^ (n + 1)) a = iteratedDeriv n g a / n ! :=
  (hasCircleResidue_div_pow hg n).residue_eq

/-- The residue of `g z / (z - a)` is `g a`. -/
theorem residue_div_sub (hg : AnalyticAt ℂ g a) : residue (fun z => g z / (z - a)) a = g a := by
  simpa using residue_div_pow hg 0

/-- The derivative of a meromorphic germ has residue zero. -/
theorem residue_deriv (hf : MeromorphicAt f a) : residue (deriv f) a = 0 := by
  refine HasCircleResidue.residue_eq ?_
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhdsWithin_iff.1 hf.eventually_analyticAt
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  have han : ∀ z ∈ sphere a r, AnalyticAt ℂ f z := fun z hz => hb ⟨by
    rw [mem_ball, mem_sphere.1 hz]; exact hr.2, fun hza => by
    rw [Set.mem_singleton_iff] at hza
    rw [hza, mem_sphere, dist_self] at hz
    exact hr.1.ne hz⟩
  refine ⟨ContinuousOn.circleIntegrable hr.1.le fun z hz =>
    (han z hz).deriv.continuousAt.continuousWithinAt, ?_⟩
  rw [mul_zero]
  exact circleIntegral.integral_eq_zero_of_hasDerivWithinAt hr.1.le fun z hz =>
    (han z hz).differentiableAt.hasDerivAt.hasDerivWithinAt

/-- The principal part of `f` at `a`: for a meromorphic germ a finite sum of the
`c / (p - a) ^ (k + 1)`, the coefficient `c` being the residue of `f z (z - a) ^ k`. -/
def principalPart (f : ℂ → ℂ) (a p : ℂ) : ℂ :=
  ∑ᶠ k : ℕ, residue (fun z => f z * (z - a) ^ k) a / (p - a) ^ (k + 1)

/-- The residues of `f z (z - a) ^ j` are the coefficients of the principal part. -/
theorem residue_mul_pow_of_eq_sum_add {N : ℕ} {c : ℕ → ℂ} {h : ℂ → ℂ} (hh : AnalyticAt ℂ h a)
    (he : ∀ᶠ z in 𝓝[≠] a, f z = (∑ k ∈ Finset.range N, c k * ((z - a) ^ (k + 1))⁻¹) + h z)
    (j : ℕ) : residue (fun z => f z * (z - a) ^ j) a = if j < N then c j else 0 := by
  have key : HasCircleResidue (fun z => f z * (z - a) ^ j) a
      ((∑ k ∈ Finset.range N, c k * (if k = j then 1 else 0)) + 0) := by
    refine HasCircleResidue.congr ((hasCircleResidue_sum (Finset.range N) fun k _ =>
      (?_ : HasCircleResidue (fun z => ((z - a) ^ (k + 1))⁻¹ * (z - a) ^ j) a
        (if k = j then 1 else 0)).const_mul (c k)).add
      (hasCircleResidue_analytic (f := fun z => h z * (z - a) ^ j) (by fun_prop))) ?_
    · rcases le_or_gt j k with hjk | hjk
      · have e : (if k + 1 - j = 1 then (1 : ℂ) else 0) = if k = j then 1 else 0 :=
          if_congr (by omega) rfl rfl
        rw [← e]
        refine (hasCircleResidue_pow_inv a (k + 1 - j)).congr ?_
        filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ a)
        rw [pow_sub₀ _ (sub_ne_zero.2 hz) (by omega : j ≤ k + 1)]
        simp [mul_comm]
      · rw [if_neg (by omega)]
        refine (hasCircleResidue_analytic (f := fun z => (z - a) ^ (j - (k + 1)))
          (by fun_prop)).congr ?_
        filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ a)
        rw [pow_sub₀ _ (sub_ne_zero.2 hz) (by omega : k + 1 ≤ j), mul_comm]
    · filter_upwards [he] with z hz
      rw [hz, add_mul, Finset.sum_mul]
      simp only [mul_assoc]
  rw [key.residue_eq, add_zero]
  simp

/-- **Substitution.**  An analytic change of variable with non-zero derivative keeps the residue
of a differential. -/
theorem residue_comp_mul_deriv {ψ : ℂ → ℂ} (hψ : AnalyticAt ℂ ψ b) (hψb : ψ b = a)
    (hψ' : deriv ψ b ≠ 0) (hf : MeromorphicAt f a) :
    residue (fun w => f (ψ w) * deriv ψ w) b = residue f a := by
  obtain ⟨N, c, h, hh, he⟩ := exists_eq_sum_add_analyticAt hf
  set u := dslope ψ b with hu
  have hu' : AnalyticAt ℂ u b := by
    obtain ⟨s, hs⟩ := hψ
    exact ⟨_, hs.has_fpower_series_dslope_fslope⟩
  have hub : u b ≠ 0 := by rwa [hu, dslope_same]
  have hfac : ∀ w, ψ w - a = (w - b) * u w := fun w => by
    simpa [hψb] using (sub_smul_dslope ψ b w).symm
  have hne : ∀ᶠ w in 𝓝[≠] b, ψ w ≠ a := by
    filter_upwards [nhdsWithin_le_nhds (hu'.continuousAt.eventually_ne hub), self_mem_nhdsWithin]
      with w hw (hwb : w ≠ b)
    exact sub_ne_zero.1 (by rw [hfac]; exact mul_ne_zero (sub_ne_zero.2 hwb) hw)
  have hmap : Tendsto ψ (𝓝[≠] b) (𝓝[≠] a) :=
    tendsto_nhdsWithin_iff.2 ⟨hψb ▸ hψ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, hne⟩
  have hterm : ∀ k ∈ Finset.range N,
      HasCircleResidue (fun w => c k * (((ψ w - a) ^ (k + 1))⁻¹ * deriv ψ w)) b
        (c k * if k = 0 then 1 else 0) := by
    refine fun k _ => HasCircleResidue.const_mul (c k) ?_
    rcases k with _ | k
    · rw [if_pos rfl, show (1 : ℂ) = (fun w => deriv ψ w / u w) b by
        simp [hu, dslope_same, hψ']]
      refine hasCircleResidue_simplePole (hψ.deriv.fun_div hu' hub) ?_
      filter_upwards [self_mem_nhdsWithin] with w (hwb : w ≠ b)
      rw [zero_add, pow_one, hfac, mul_inv]
      field_simp
    · rw [if_neg (by omega)]
      have hm : MeromorphicAt (fun w => -((k + 1 : ℂ))⁻¹ * ((ψ w - a) ^ (k + 1))⁻¹) b :=
        (MeromorphicAt.const _ b).mul (((hψ.sub analyticAt_const).meromorphicAt.pow _).inv)
      have h0 := hasCircleResidue_residue hm.deriv
      rw [residue_deriv hm] at h0
      refine h0.congr ?_
      filter_upwards [hne, nhdsWithin_le_nhds hψ.eventually_analyticAt] with w hw hw'
      have hd := (((hw'.differentiableAt.hasDerivAt.sub_const a).fun_pow (k + 1)).fun_inv
        (pow_ne_zero _ (sub_ne_zero.2 hw))).const_mul (-((k + 1 : ℂ))⁻¹)
      rw [hd.deriv]
      have : (k : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero k
      have : ψ w - a ≠ 0 := sub_ne_zero.2 hw
      simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
      field_simp
      ring
  have hres := ((hasCircleResidue_sum (Finset.range N) hterm).add (hasCircleResidue_analytic
    (f := fun w => h (ψ w) * deriv ψ w) ((AnalyticAt.fun_comp (hψb ▸ hh) hψ).mul hψ.deriv))).congr
    (g := fun w => f (ψ w) * deriv ψ w) (by
      filter_upwards [hmap.eventually he] with w hw
      rw [hw, add_mul, Finset.sum_mul]
      simp only [mul_assoc])
  have := residue_mul_pow_of_eq_sum_add hh he 0
  simp only [pow_zero, mul_one] at this
  rw [hres.residue_eq, this, add_zero]
  simp [Finset.sum_ite_eq']

/-- From some degree on `f z (z - a) ^ k` has residue zero. -/
theorem exists_residue_mul_pow_eq_zero (hf : MeromorphicAt f a) :
    ∃ N : ℕ, ∀ k ≥ N, residue (fun z => f z * (z - a) ^ k) a = 0 := by
  obtain ⟨N, c, h, hh, he⟩ := exists_eq_sum_add_analyticAt hf
  exact ⟨N, fun k hk => by rw [residue_mul_pow_of_eq_sum_add hh he, if_neg (by omega)]⟩

/-- The principal part as a finite sum. -/
theorem principalPart_eq_sum {N : ℕ}
    (hN : ∀ k ≥ N, residue (fun z => f z * (z - a) ^ k) a = 0) (p : ℂ) :
    principalPart f a p =
      ∑ k ∈ Finset.range N, residue (fun z => f z * (z - a) ^ k) a / (p - a) ^ (k + 1) := by
  refine finsum_eq_sum_of_support_subset _ fun k hk => ?_
  simp only [Function.mem_support] at hk
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra hc
  exact hk (by rw [hN k (not_lt.1 hc), zero_div])

/-- Taking away the principal part leaves an analytic germ. -/
theorem exists_eq_principalPart_add (hf : MeromorphicAt f a) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h a ∧ ∀ᶠ z in 𝓝[≠] a, f z = principalPart f a z + h z := by
  obtain ⟨N, c, h, hh, he⟩ := exists_eq_sum_add_analyticAt hf
  refine ⟨h, hh, ?_⟩
  filter_upwards [he] with z hz
  rw [hz, principalPart_eq_sum (N := N)
    (fun k hk => by rw [residue_mul_pow_of_eq_sum_add hh he, if_neg (by omega)])]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [residue_mul_pow_of_eq_sum_add hh he, if_pos (Finset.mem_range.1 hk), div_eq_mul_inv]

/-- The principal part is analytic off its pole. -/
theorem analyticAt_principalPart (hf : MeromorphicAt f a) {p : ℂ} (hp : p ≠ a) :
    AnalyticAt ℂ (principalPart f a) p := by
  obtain ⟨N, hN⟩ := exists_residue_mul_pow_eq_zero hf
  rw [show principalPart f a = _ from funext fun z => principalPart_eq_sum hN z]
  refine Finset.analyticAt_fun_sum _ fun k _ => analyticAt_const.div (by fun_prop) ?_
  exact pow_ne_zero _ (sub_ne_zero.2 hp)

/-- The principal part vanishes at infinity. -/
theorem tendsto_principalPart_cocompact (hf : MeromorphicAt f a) :
    Tendsto (principalPart f a) (cocompact ℂ) (𝓝 0) := by
  obtain ⟨N, hN⟩ := exists_residue_mul_pow_eq_zero hf
  rw [show principalPart f a = _ from funext fun z => principalPart_eq_sum hN z,
    ← Finset.sum_const_zero (s := Finset.range N)]
  refine tendsto_finsetSum _ fun k _ => ?_
  have h1 : Tendsto (fun p : ℂ => (p - a)⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded.comp (tendsto_sub_const_cobounded a)
  simpa [div_eq_mul_inv, inv_pow] using (h1.pow (k + 1)).const_mul
    (residue (fun z => f z * (z - a) ^ k) a)

/-- The geometric expansion of the Cauchy kernel with remainder. -/
theorem one_div_sub_eq_sum_add {q u : ℂ} (hq : q ≠ 0) (hqu : q - u ≠ 0) (m : ℕ) :
    1 / (q - u) = (∑ j ∈ Finset.range m, u ^ j / q ^ (j + 1)) + u ^ m / (q ^ m * (q - u)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, add_assoc]
    congr 1
    rw [pow_succ u, pow_succ q]
    field_simp
    ring

/-- The principal part is the residue of the Cauchy kernel times `f`. -/
theorem residue_div_sub_eq_principalPart (hf : MeromorphicAt f a) {p : ℂ} (hp : p ≠ a) :
    residue (fun z => f z / (p - z)) a = principalPart f a p := by
  obtain ⟨N, c, h, hh, he⟩ := exists_eq_sum_add_analyticAt hf
  have hq : p - a ≠ 0 := sub_ne_zero.2 hp
  have hne : ∀ᶠ z in 𝓝[≠] a, p - z ≠ 0 := nhdsWithin_le_nhds
    ((Continuous.continuousAt (by fun_prop)).eventually_ne hq)
  have hN : ∀ k ≥ N, residue (fun z => f z * (z - a) ^ k) a = 0 := fun k hk => by
    rw [residue_mul_pow_of_eq_sum_add hh he, if_neg (by omega)]
  set B : ℂ → ℂ := fun z => (∑ k ∈ Finset.range N, c k * (z - a) ^ (N - (k + 1))) +
    h z * (z - a) ^ N with hBdef
  have hB : AnalyticAt ℂ (fun z => B z / ((p - a) ^ N * (p - z))) a := by
    refine AnalyticAt.div ?_ (by fun_prop) (mul_ne_zero (pow_ne_zero _ hq) hq)
    exact (Finset.analyticAt_fun_sum _ fun k _ => by fun_prop).add (hh.mul (by fun_prop))
  have hsum : HasCircleResidue (fun z => f z / (p - z)) a ((∑ j ∈ Finset.range N,
      ((p - a) ^ (j + 1))⁻¹ * residue (fun z => f z * (z - a) ^ j) a) + 0) := by
    refine HasCircleResidue.congr ((hasCircleResidue_sum _ fun j _ =>
      (hasCircleResidue_residue (hf.mul (AnalyticAt.meromorphicAt (by fun_prop)))).const_mul
        (((p - a) ^ (j + 1))⁻¹)).add (hasCircleResidue_analytic hB)) ?_
    filter_upwards [he, hne, self_mem_nhdsWithin] with z hz hpz (hza : z ≠ a)
    have hu : z - a ≠ 0 := sub_ne_zero.2 hza
    have hBz : B z = f z * (z - a) ^ N := by
      simp only [hBdef, hz, add_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [pow_sub₀ _ hu (Finset.mem_range.1 hk), Nat.succ_eq_add_one]
      ring
    rw [hBz]
    simp only [Pi.mul_apply]
    have := one_div_sub_eq_sum_add hq (show (p - a) - (z - a) ≠ 0 by simpa using hpz) N (u := z - a)
    simp only [sub_sub_sub_cancel_right] at this
    rw [div_eq_mul_inv, ← one_div, this, mul_add, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · ring
  rw [hsum.residue_eq, add_zero, principalPart_eq_sum hN]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **Decomposition into principal parts.**  A function analytic off a finite set, meromorphic
there and vanishing at infinity is the sum of its principal parts. -/
theorem eq_sum_principalPart {S : Finset ℂ} (hf : ∀ p ∉ S, AnalyticAt ℂ f p)
    (hS : ∀ a ∈ S, MeromorphicAt f a) (h0 : Tendsto f (cocompact ℂ) (𝓝 0)) {p : ℂ} (hp : p ∉ S) :
    f p = ∑ a ∈ S, principalPart f a p := by
  set F : ℂ → ℂ := fun z => f z - ∑ a ∈ S, principalPart f a z with hF
  suffices F p = 0 from sub_eq_zero.1 this
  have hana : ∀ z ∉ S, AnalyticAt ℂ F z := fun z hz => (hf z hz).sub
    (Finset.analyticAt_fun_sum _ fun a ha =>
      analyticAt_principalPart (hS a ha) (ne_of_mem_of_not_mem ha hz).symm)
  have hext : ∀ z, ∃ k : ℂ → ℂ, AnalyticAt ℂ k z ∧ F =ᶠ[𝓝[≠] z] k := by
    intro z
    by_cases hz : z ∈ S
    · obtain ⟨h, hh, he⟩ := exists_eq_principalPart_add (hS z hz)
      refine ⟨fun w => h w - ∑ a ∈ S.erase z, principalPart f a w, hh.sub
        (Finset.analyticAt_fun_sum _ fun a ha => analyticAt_principalPart
          (hS a (Finset.mem_of_mem_erase ha)) (Finset.ne_of_mem_erase ha).symm), ?_⟩
      filter_upwards [he] with w hw
      rw [hF]
      simp only
      rw [← Finset.add_sum_erase S _ hz, hw]
      ring
    · exact ⟨F, hana z hz, EventuallyEq.rfl⟩
  choose k hk hFk using hext
  set G : ℂ → ℂ := fun z => limUnder (𝓝[≠] z) F with hG
  have hGk : ∀ z, G z = k z z := fun z => Tendsto.limUnder_eq
    (((hk z).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (hFk z).symm)
  have hGF : ∀ z ∉ S, G z = F z := fun z hz => Tendsto.limUnder_eq
    ((hana z hz).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hev : ∀ z, ∀ᶠ w in 𝓝[≠] z, w ∉ S := fun z =>
    mem_nhdsWithin.2 ⟨(↑(S.erase z) : Set ℂ)ᶜ, (Finset.finite_toSet _).isClosed.isOpen_compl,
      by simp, fun w hw hwS => hw.1 (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hw.2, hwS⟩))⟩
  have hdiff : Differentiable ℂ G := fun z => by
    have he : G =ᶠ[𝓝[≠] z] k z := by
      filter_upwards [hev z, hFk z] with w hw hw'
      rw [hGF w hw, hw']
    exact ((hk z).congr (EventuallyEq.symm
      (eventually_nhdsWithin_iff.1 he |>.mono fun w hw => by
        rcases eq_or_ne w z with rfl | h
        · exact hGk w
        · exact hw h))).differentiableAt
  have hco : ∀ᶠ z in cocompact ℂ, z ∉ S := S.finite_toSet.isCompact.compl_mem_cocompact
  have hlim : Tendsto G (cocompact ℂ) (𝓝 0) := by
    refine Tendsto.congr' (hco.mono fun z hz => (hGF z hz).symm) ?_
    simpa [hF] using h0.sub (tendsto_finsetSum S fun a ha =>
      tendsto_principalPart_cocompact (hS a ha))
  rw [← hGF p hp]
  exact hdiff.apply_eq_of_tendsto_cocompact p hlim

/-- The same decomposition by residues of the Cauchy kernel. -/
theorem eq_sum_residue_div_sub {S : Finset ℂ} (hf : ∀ p ∉ S, AnalyticAt ℂ f p)
    (hS : ∀ a ∈ S, MeromorphicAt f a) (h0 : Tendsto f (cocompact ℂ) (𝓝 0)) {p : ℂ} (hp : p ∉ S) :
    f p = ∑ a ∈ S, residue (fun z => f z / (p - z)) a := by
  rw [eq_sum_principalPart hf hS h0 hp]
  exact Finset.sum_congr rfl fun a ha =>
    (residue_div_sub_eq_principalPart (hS a ha) (ne_of_mem_of_not_mem ha hp).symm).symm

/-- **Residue theorem.**  When `p f(p)` tends to zero at infinity the residues sum to zero. -/
theorem sum_residue_eq_zero {S : Finset ℂ} (hf : ∀ p ∉ S, AnalyticAt ℂ f p)
    (hS : ∀ a ∈ S, MeromorphicAt f a)
    (h0 : Tendsto (fun p => p * f p) (cocompact ℂ) (𝓝 0)) :
    ∑ a ∈ S, residue f a = 0 := by
  have hf0 : Tendsto f (cocompact ℂ) (𝓝 0) := by
    have h1 : Tendsto (fun p : ℂ => p⁻¹) (cocompact ℂ) (𝓝 0) := by
      rw [← Metric.cobounded_eq_cocompact]
      exact tendsto_inv₀_cobounded
    refine Tendsto.congr' ?_ (by simpa using h1.mul h0)
    filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with p hp
    rw [← mul_assoc, inv_mul_cancel₀ (by simpa using hp), one_mul]
  have key : ∀ a ∈ S, Tendsto (fun p => p * principalPart f a p) (cocompact ℂ)
      (𝓝 (residue f a)) := by
    intro a ha
    obtain ⟨N, hN⟩ := exists_residue_mul_pow_eq_zero (hS a ha)
    have hN' : ∀ k ≥ N + 1, residue (fun z => f z * (z - a) ^ k) a = 0 := fun k hk =>
      hN k (by omega)
    have h1 : Tendsto (fun p : ℂ => (p - a)⁻¹) (cocompact ℂ) (𝓝 0) := by
      rw [← Metric.cobounded_eq_cocompact]
      exact tendsto_inv₀_cobounded.comp (tendsto_sub_const_cobounded a)
    have h2 : Tendsto (fun p => ∑ k ∈ Finset.range (N + 1),
        residue (fun z => f z * (z - a) ^ k) a * ((1 + a * (p - a)⁻¹) * (p - a)⁻¹ ^ k))
        (cocompact ℂ) (𝓝 (∑ k ∈ Finset.range (N + 1),
          residue (fun z => f z * (z - a) ^ k) a * ((1 + a * 0) * 0 ^ k))) :=
      tendsto_finsetSum _ fun k _ =>
        ((tendsto_const_nhds.add (h1.const_mul a)).mul (h1.pow k)).const_mul _
    rw [Finset.sum_eq_single 0 (by intros; simp_all) (by simp)] at h2
    refine Tendsto.congr' ?_ (by simpa using h2)
    filter_upwards [(isCompact_singleton (x := a)).compl_mem_cocompact] with p hp
    have hp' : p - a ≠ 0 := sub_ne_zero.2 (by simpa using hp)
    rw [principalPart_eq_sum hN' p, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_succ]
    field_simp
    ring
  have h3 : Tendsto (fun p => p * f p) (cocompact ℂ) (𝓝 (∑ a ∈ S, residue f a)) := by
    refine Tendsto.congr' ?_ (tendsto_finsetSum S key)
    filter_upwards [S.finite_toSet.isCompact.compl_mem_cocompact] with p hp
    rw [eq_sum_principalPart hf hS hf0 (show p ∉ S from hp), Finset.mul_sum]
  exact tendsto_nhds_unique h3 h0

/-- The Taylor series of `f` at `0`. -/
def taylorSeries (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => iteratedDeriv n f 0 / n !

/-- The coefficients of the Taylor series are the residues of `f z / z ^ (n + 1)`. -/
theorem coeff_taylorSeries (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    PowerSeries.coeff n (taylorSeries f) = residue (fun z => f z / z ^ (n + 1)) 0 := by
  simpa [taylorSeries] using (residue_div_pow hf n).symm

/-- The constant term of the Taylor series. -/
@[simp]
theorem constantCoeff_taylorSeries (f : ℂ → ℂ) :
    PowerSeries.constantCoeff (taylorSeries f) = f 0 := by
  simp [taylorSeries]

/-- Germs have the same Taylor series. -/
theorem taylorSeries_congr (h : f =ᶠ[𝓝 0] g) : taylorSeries f = taylorSeries g := by
  ext n
  simp [taylorSeries, h.iteratedDeriv_eq n]

/-- The Taylor series of a sum. -/
theorem taylorSeries_add (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorSeries (fun z => f z + g z) = taylorSeries f + taylorSeries g := by
  ext n
  rw [map_add, coeff_taylorSeries (hf.fun_add hg), coeff_taylorSeries hf, coeff_taylorSeries hg,
    ← residue_add (hf.meromorphicAt.fun_div (AnalyticAt.meromorphicAt (by fun_prop)))
      (hg.meromorphicAt.fun_div (AnalyticAt.meromorphicAt (by fun_prop)))]
  simp only [add_div]

/-- The Taylor series of a product. -/
theorem taylorSeries_mul (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorSeries (fun z => f z * g z) = taylorSeries f * taylorSeries g := by
  ext n
  simp only [taylorSeries, PowerSeries.coeff_mul, PowerSeries.coeff_mk]
  rw [iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => iteratedDeriv i f 0 / i ! * (iteratedDeriv j g 0 / j !)), Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h0 : ∀ m : ℕ, (m ! : ℂ) ≠ 0 := fun m => Nat.cast_ne_zero.2 m.factorial_ne_zero
  rw [Nat.cast_choose ℂ (by simpa [Nat.lt_succ_iff] using hi : i ≤ n)]
  field_simp [h0]

/-- The Taylor series of a constant. -/
theorem taylorSeries_const (c : ℂ) : taylorSeries (fun _ => c) = PowerSeries.C c := by
  ext n
  simp only [taylorSeries, PowerSeries.coeff_mk, PowerSeries.coeff_C, iteratedDeriv_const]
  rcases n with _ | n <;> simp

/-- The Taylor series of the variable. -/
theorem taylorSeries_id : taylorSeries (fun z => z) = PowerSeries.X := by
  ext n
  simp only [taylorSeries, PowerSeries.coeff_mk, PowerSeries.coeff_X, iteratedDeriv_fun_id_zero]
  split_ifs with h <;> simp [h]

/-- The Taylor series of the derivative. -/
theorem taylorSeries_deriv (f : ℂ → ℂ) :
    taylorSeries (deriv f) = PowerSeries.derivative ℂ (taylorSeries f) := by
  ext n
  rw [PowerSeries.coeff_derivative]
  simp only [taylorSeries, PowerSeries.coeff_mk]
  rw [← iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp

/-- The Taylor series sums to the function. -/
theorem hasSum_taylorSeries (hf : AnalyticAt ℂ f 0) :
    ∀ᶠ z in 𝓝 0, HasSum (fun n => PowerSeries.coeff n (taylorSeries f) * z ^ n) (f z) := by
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 hf.eventually_analyticAt
  filter_upwards [ball_mem_nhds 0 hε] with z hz
  refine (Complex.hasSum_taylorSeries_on_ball (c := 0) (r := ε)
    (fun w hw => (hb hw).differentiableAt.differentiableWithinAt) hz).congr_fun fun n => ?_
  simp [taylorSeries, div_eq_inv_mul]
  ring

/-- A power series that sums to `f` near `0` is its Taylor series. -/
theorem taylorSeries_eq_of_hasSum {c : ℕ → ℂ}
    (h : ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n => c n * z ^ n) (f z)) :
    taylorSeries f = PowerSeries.mk c := by
  have h1 : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ c) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [h] with z hz
    simpa [mul_comm] using hz
  have h2 := h1.eq_formalMultilinearSeries h1.analyticAt.hasFPowerSeriesAt
  ext n
  have := congrArg (fun q => FormalMultilinearSeries.coeff q n) h2
  simpa [taylorSeries] using this.symm

/-- Analytic germs with equal Taylor series are equal. -/
theorem eventuallyEq_of_taylorSeries_eq (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (h : taylorSeries f = taylorSeries g) : f =ᶠ[𝓝 0] g := by
  filter_upwards [hasSum_taylorSeries hf, hasSum_taylorSeries hg] with z hz hz'
  rw [h] at hz
  exact hz.unique hz'

end TopologicalRecursion
