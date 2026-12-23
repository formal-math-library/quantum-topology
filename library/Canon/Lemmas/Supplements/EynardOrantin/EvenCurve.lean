/-
A curve whose equation is even in `m`, in the variables `m`, `ℓ` and in the variables `m²`, `ℓ`.
-/
import Canon.Lemmas.StatementNotions.EynardOrantin.Parabola

/-!
# The curve `m² = (ℓ + 4) (ℓ + 1)²`

The functions `m = s³ - 3 s` and `ℓ = s² - 4` on the sphere separate almost all points, so that the
sphere is the smooth model of this curve.  The points `s` and `-s` have the same `m²` and the same
`ℓ`.  The logarithm of `m` is ramified at `s = 1` and `s = -1`.

In the variables `x = m²` and `ℓ` the equation `x = (ℓ + 4) (ℓ + 1)²` has the sphere with the
coordinate `ℓ` as its smooth model.  The first model is a double cover of the second, by
`s ↦ s² - 4`, and on the second the logarithm of `x` is ramified at `-3`.

## Main definitions

* `Supplements.EvenCurve.m`, `Supplements.EvenCurve.ℓ`: the functions on the first model.
* `Supplements.EvenCurve.x`: the function `m²` on the second one.
* `Supplements.EvenCurve.cover`: the double cover.

## Main results

* `Supplements.EvenCurve.injOn`: the functions `m` and `ℓ` separate almost all points.
* `Supplements.EvenCurve.not_injOn_sq`: the functions `m²` and `ℓ` do not.
* `Supplements.EvenCurve.pos_iff`, `Supplements.EvenCurve.pos_iff_x`: the ramification points.
-/

noncomputable section

open Filter Set TopologicalRecursion EynardOrantin
open scoped Topology Manifold OnePoint

namespace Supplements.EvenCurve

open Canon.Models.RiemannSphereOnePoint FurtherTheory FurtherTheory.SphereForms

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- The function `m = s³ - 3 s`. -/
def m (p : OnePoint ℂ) : ℂ := p.elim 0 fun s => s ^ 3 - 3 * s

/-- The function `ℓ = s² - 4`. -/
def ℓ (p : OnePoint ℂ) : ℂ := p.elim 0 fun s => s ^ 2 - 4

/-- The function `m` is meromorphic. -/
theorem meromorphicAt_m (p : OnePoint ℂ) :
    MeromorphicAt (m ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) := by
  refine Parabola.meromorphicAt_of (fun a => ?_) ?_ p
  · show MeromorphicAt (fun s : ℂ => s ^ 3 - 3 * s) a
    fun_prop
  · show MeromorphicAt (fun s : ℂ => s⁻¹ ^ 3 - 3 * s⁻¹) 0
    fun_prop

/-- So is `ℓ`. -/
theorem meromorphicAt_ℓ (p : OnePoint ℂ) :
    MeromorphicAt (ℓ ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) := by
  refine Parabola.meromorphicAt_of (fun a => ?_) ?_ p
  · show MeromorphicAt (fun s : ℂ => s ^ 2 - 4) a
    fun_prop
  · show MeromorphicAt (fun s : ℂ => s⁻¹ ^ 2 - 4) 0
    fun_prop

/-- The equation of the curve. -/
theorem m_sq (s : ℂ) : m s ^ 2 = (ℓ s + 4) * (ℓ s + 1) ^ 2 := by
  show (s ^ 3 - 3 * s) ^ 2 = (s ^ 2 - 4 + 4) * (s ^ 2 - 4 + 1) ^ 2
  ring

/-- The functions `m` and `ℓ` separate all points but infinity and the two with `ℓ = -1`. -/
theorem injOn : InjOn (fun p => (m p, ℓ p)) ({∞} ∪ ℓ ⁻¹' {-1})ᶜ := fun p hp q hq h => by
  induction p using OnePoint.rec with
  | infty => exact absurd (Or.inl rfl) hp
  | coe s =>
    induction q using OnePoint.rec with
    | infty => exact absurd (Or.inl rfl) hq
    | coe t =>
      have h1 : s ^ 3 - 3 * s = t ^ 3 - 3 * t := congrArg Prod.fst h
      have h2 : s ^ 2 - 4 = t ^ 2 - 4 := congrArg Prod.snd h
      have h3 : s ^ 2 - 4 + 1 ≠ 0 := fun e => hp (Or.inr (eq_neg_of_add_eq_zero_left e))
      have h4 : (s ^ 2 - 4 + 1) * (s - t) = 0 := by linear_combination h1 - t * h2
      rw [sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left h3)]

/-- There are only three such points. -/
theorem finite_compl : ({∞} ∪ ℓ ⁻¹' {-1} : Set (OnePoint ℂ)).Finite := by
  obtain ⟨r, hr⟩ : ∃ r : ℂ, r ^ 2 = 3 :=
    ⟨(√3 : ℝ), by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)⟩
  refine (finite_singleton _).union (((finite_singleton (∞ : OnePoint ℂ)).union
    ((finite_singleton ((r : ℂ) : OnePoint ℂ)).union
      (finite_singleton ((-r : ℂ) : OnePoint ℂ)))).subset fun p hp => ?_)
  induction p using OnePoint.rec with
  | infty => exact Or.inl rfl
  | coe s =>
    have h1 : s ^ 2 - 4 = -1 := hp
    have h2 : (s - r) * (s + r) = 0 := by linear_combination h1 - hr
    rcases mul_eq_zero.1 h2 with h | h
    · exact Or.inr (Or.inl (congrArg _ (sub_eq_zero.1 h)))
    · exact Or.inr (Or.inr (congrArg _ (eq_neg_of_add_eq_zero_left h)))

/-- The functions `m²` and `ℓ` do not separate almost all points: they agree at `s` and `-s`. -/
theorem not_injOn_sq {S : Set (OnePoint ℂ)} (hS : S.Finite) :
    ¬ InjOn (fun p => (m p ^ 2, ℓ p)) Sᶜ := fun hi => by
  have h1 : (((↑) : ℂ → OnePoint ℂ) ⁻¹' S).Finite := hS.preimage OnePoint.coe_injective.injOn
  obtain ⟨z, hz⟩ := ((h1.union (h1.preimage neg_injective.injOn)).union
    (finite_singleton 0)).infinite_compl.nonempty
  simp only [mem_compl_iff, mem_union, mem_preimage, mem_singleton_iff, not_or] at hz
  have h2 : (z : OnePoint ℂ) = (-z : ℂ) := by
    refine hi hz.1.1 hz.1.2 (Prod.ext ?_ ?_)
    · show (z ^ 3 - 3 * z) ^ 2 = ((-z) ^ 3 - 3 * -z) ^ 2
      ring
    · show z ^ 2 - 4 = (-z) ^ 2 - 4
      ring
  exact hz.2 (self_eq_neg.1 (OnePoint.coe_injective h2))

/-- The differential of `u = log m` in the affine coordinate. -/
theorem chartCoeff_dlog_m (a : ℂ) :
    chartCoeff (dlog m) (a : OnePoint ℂ) = fun z : ℂ => (3 * z ^ 2 - 3) / (z ^ 3 - 3 * z) := by
  funext z
  have h1 : HasDerivAt (fun s : ℂ => s ^ 3 - 3 * s) (3 * z ^ 2 - 3) z :=
    ((hasDerivAt_pow 3 z).sub ((hasDerivAt_id z).const_mul 3)).congr_deriv (by simp)
  have h2 : dlog m z = logDeriv (fun s : ℂ => s ^ 3 - 3 * s)
    (extChartAt 𝓘(ℂ) (z : OnePoint ℂ) z) := rfl
  rw [chartCoeff_coe, h2, SphereForms.extChartAt_coe, logDeriv_apply, h1.deriv]

/-- Its zeros are `1` and `-1`. -/
theorem pos_iff (p : OnePoint ℂ) : 0 < meromorphicOrderAt
    (chartCoeff (dlog m) p) (extChartAt 𝓘(ℂ) p p) ↔
      p = (1 : ℂ) ∨ p = (-1 : ℂ) := by
  induction p using OnePoint.rec with
  | infty =>
    refine iff_of_false ?_ (by simp)
    rw [extChartAt_infty]
    refine Parabola.not_pos_of_tendsto continuousAt_id (c := -3) (by norm_num) ?_
    have h1 : Tendsto (fun w : ℂ => -(3 - 3 * w ^ 2) / (1 - 3 * w ^ 2)) (𝓝[≠] 0)
        (𝓝 (-(3 - 3 * 0 ^ 2) / (1 - 3 * 0 ^ 2))) :=
      (ContinuousAt.tendsto (ContinuousAt.div (by fun_prop) (by fun_prop) (by simp))).mono_left
        nhdsWithin_le_nhds
    rw [show -(3 - 3 * (0 : ℂ) ^ 2) / (1 - 3 * 0 ^ 2) = -3 by norm_num] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ 0)
    have h2 := chartCoeff_coe (dlog m) 0 w⁻¹
    rw [chartCoeff_dlog_m] at h2
    rw [chartCoeff_infty _ hw, ← h2, id]
    beta_reduce
    have h3 : 3 * w⁻¹ ^ 2 - 3 = (3 - 3 * w ^ 2) / w ^ 2 := by field_simp
    have h4 : w⁻¹ ^ 3 - 3 * w⁻¹ = (1 - 3 * w ^ 2) / w ^ 3 := by field_simp
    rw [h3, h4]
    rcases eq_or_ne (1 - 3 * w ^ 2) 0 with h | h
    · simp [h]
    · field_simp
  | coe a =>
    rw [chartCoeff_dlog_m, SphereForms.extChartAt_coe, OnePoint.coe_eq_coe, OnePoint.coe_eq_coe]
    rcases eq_or_ne (a ^ 3 - 3 * a) 0 with h | h
    · have h0 : 3 * a ^ 2 - 3 ≠ 0 := fun e => by
        have h1 : a ^ 2 = 1 := by linear_combination e / 3
        have h2 : a = 0 := by linear_combination (a * h1 - h) / 2
        rw [h2] at h1
        norm_num at h1
      refine iff_of_false (Parabola.not_pos_of_tendsto (h := fun z => z ^ 3 - 3 * z) (by fun_prop)
        h0 ?_) ?_
      · refine ((Continuous.tendsto (f := fun z : ℂ => 3 * z ^ 2 - 3) (by fun_prop) a).mono_left
          nhdsWithin_le_nhds).congr' ?_
        have h2 : HasDerivAt (fun z : ℂ => z ^ 3 - 3 * z) (3 * a ^ 2 - 3) a :=
          ((hasDerivAt_pow 3 a).sub ((hasDerivAt_id a).const_mul 3)).congr_deriv (by simp)
        filter_upwards [h2.eventually_ne (c := 0) h0] with z hz using (mul_div_cancel₀ _ hz).symm
      · rintro (rfl | rfl) <;> norm_num at h0
    · rw [meromorphicOrderAt_pos_iff (f := fun z : ℂ => (3 * z ^ 2 - 3) / (z ^ 3 - 3 * z))
        (AnalyticAt.div (by fun_prop) (by fun_prop) h), div_eq_zero_iff, or_iff_left h]
      refine ⟨fun e => ?_, ?_⟩
      · have h1 : (a - 1) * (a + 1) = 0 := by linear_combination e / 3
        exact (mul_eq_zero.1 h1).imp sub_eq_zero.1 eq_neg_of_add_eq_zero_left
      · rintro (rfl | rfl) <;> norm_num

/-- The zeros of `du` are simple, and `ℓ` and its differential are regular and not zero there. -/
theorem deriv_du_ne_zero {p : OnePoint ℂ} (hp : p = (1 : ℂ) ∨ p = (-1 : ℂ)) :
    deriv (chartCoeff (dlog m) p) (extChartAt 𝓘(ℂ) p p) ≠ 0 ∧
      AnalyticAt ℂ (ℓ ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) ∧ ℓ p ≠ 0 ∧
        dlog ℓ p ≠ 0 := by
  have key : ∀ a : ℂ, a ^ 2 = 1 →
      deriv (fun z : ℂ => (3 * z ^ 2 - 3) / (z ^ 3 - 3 * z)) a ≠ 0 ∧
        AnalyticAt ℂ (fun s : ℂ => s ^ 2 - 4) a ∧ a ^ 2 - 4 ≠ 0 ∧
          logDeriv (fun s : ℂ => s ^ 2 - 4) a ≠ 0 := fun a ha => by
    have h0 : a ≠ 0 := fun e => by simp [e] at ha
    have h1 : a ^ 3 - 3 * a = -2 * a := by linear_combination a * ha
    have h2 : HasDerivAt (fun z : ℂ => (3 * z ^ 2 - 3) / (z ^ 3 - 3 * z)) (-3) a := by
      have h3 : HasDerivAt (fun z : ℂ => z ^ 3 - 3 * z) (3 * a ^ 2 - 3) a :=
        ((hasDerivAt_pow 3 a).sub ((hasDerivAt_id a).const_mul 3)).congr_deriv (by simp)
      refine ((((hasDerivAt_pow 2 a).const_mul 3).sub_const 3).fun_div h3
        (by rw [h1]; simp [h0])).congr_deriv ?_
      rw [h1, ha]
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      field_simp
      ring
    have h4 : a ^ 2 - 4 ≠ 0 := by
      rw [ha]
      norm_num
    refine ⟨by rw [h2.deriv]; norm_num, by fun_prop, h4, ?_⟩
    rw [logDeriv_apply, ((hasDerivAt_pow 2 a).sub_const 4).deriv]
    simp [h0, h4]
  rcases hp with rfl | rfl
  · rw [chartCoeff_dlog_m, dlog, SphereForms.extChartAt_coe]
    exact key 1 (by norm_num)
  · rw [chartCoeff_dlog_m, dlog, SphereForms.extChartAt_coe]
    exact key (-1) (by norm_num)

/-- The function `m² = (t + 4) (t + 1)²` of the coordinate `t = ℓ`. -/
def x (p : OnePoint ℂ) : ℂ := p.elim 0 fun t => (t + 4) * (t + 1) ^ 2

/-- The double cover `s ↦ s² - 4`. -/
def cover (p : OnePoint ℂ) : OnePoint ℂ := p.map fun s => s ^ 2 - 4

/-- It carries `m²` to `x`. -/
theorem x_cover (p : OnePoint ℂ) : x (cover p) = m p ^ 2 := by
  induction p using OnePoint.rec with
  | infty => exact (zero_pow two_ne_zero).symm
  | coe s => exact (m_sq s).symm

/-- It carries `ℓ` to the coordinate. -/
theorem ℓ_cover (p : OnePoint ℂ) : Parabola.ℓ (cover p) = ℓ p := by
  induction p using OnePoint.rec with
  | infty => rfl
  | coe s => rfl

/-- It is two to one: it identifies `s` and `-s`. -/
theorem cover_coe_eq_iff (s t : ℂ) : cover s = cover t ↔ t = s ∨ t = -s := by
  refine (OnePoint.coe_eq_coe (x := s ^ 2 - 4) (y := t ^ 2 - 4)).trans ?_
  rw [sub_left_inj, eq_comm, sq_eq_sq_iff_eq_or_eq_neg]

/-- It is surjective. -/
theorem surjective_cover : Function.Surjective cover := fun p => by
  induction p using OnePoint.rec with
  | infty => exact ⟨∞, rfl⟩
  | coe t =>
    have h := Complex.cpow_nat_inv_pow (t + 4) two_ne_zero
    exact ⟨((t + 4) ^ (((2 : ℕ) : ℂ)⁻¹) : ℂ),
      OnePoint.coe_eq_coe.2 ((congrArg (· - 4) h).trans (add_sub_cancel_right t 4))⟩

/-- The function `x` is meromorphic. -/
theorem meromorphicAt_x (p : OnePoint ℂ) :
    MeromorphicAt (x ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) := by
  refine Parabola.meromorphicAt_of (fun a => ?_) ?_ p
  · show MeromorphicAt (fun s : ℂ => (s + 4) * (s + 1) ^ 2) a
    fun_prop
  · show MeromorphicAt (fun s : ℂ => (s⁻¹ + 4) * (s⁻¹ + 1) ^ 2) 0
    fun_prop

/-- The differential of `(log x) / 2` in the affine coordinate. -/
theorem chartCoeff_dlog_x (a : ℂ) : chartCoeff (fun p => dlog x p / 2) (a : OnePoint ℂ) =
    fun z : ℂ => 3 * (z + 3) * (z + 1) / ((z + 4) * (z + 1) ^ 2) / 2 := by
  funext z
  have h1 : HasDerivAt (fun s : ℂ => (s + 4) * (s + 1) ^ 2) (3 * (z + 3) * (z + 1)) z :=
    (((hasDerivAt_id z).add_const 4).mul (((hasDerivAt_id z).add_const 1).fun_pow 2)).congr_deriv
      (by simp; ring)
  have h2 : dlog x z = logDeriv (fun s : ℂ => (s + 4) * (s + 1) ^ 2)
    (extChartAt 𝓘(ℂ) (z : OnePoint ℂ) z) := rfl
  rw [chartCoeff_coe, h2, SphereForms.extChartAt_coe, logDeriv_apply, h1.deriv]

/-- Off `-4` and `-1` it is analytic. -/
theorem eventuallyEq_dlog_x {a : ℂ} (h : (a + 4) * (a + 1) ≠ 0) :
    (fun z : ℂ => 3 * (z + 3) * (z + 1) / ((z + 4) * (z + 1) ^ 2) / 2) =ᶠ[𝓝 a]
      fun z => 3 * (z + 3) / ((z + 4) * (z + 1)) / 2 := by
  have h1 : ContinuousAt (fun z : ℂ => (z + 4) * (z + 1)) a := by fun_prop
  filter_upwards [h1.eventually_ne h] with z hz
  have := left_ne_zero_of_mul hz
  have := right_ne_zero_of_mul hz
  field_simp

/-- Its only zero is at `-3`. -/
theorem pos_iff_x (p : OnePoint ℂ) : 0 < meromorphicOrderAt
    (chartCoeff (fun p => dlog x p / 2) p) (extChartAt 𝓘(ℂ) p p) ↔ p = (-3 : ℂ) := by
  induction p using OnePoint.rec with
  | infty =>
    refine iff_of_false ?_ (by simp)
    rw [extChartAt_infty]
    refine Parabola.not_pos_of_tendsto continuousAt_id (c := -3 / 2) (by norm_num) ?_
    have h1 : Tendsto (fun w : ℂ => -(3 * (1 + 3 * w) / (1 + 4 * w) / (1 + w)) / 2) (𝓝[≠] 0)
        (𝓝 (-(3 * (1 + 3 * 0) / (1 + 4 * 0) / (1 + 0)) / 2)) := by
      refine (ContinuousAt.tendsto ?_).mono_left nhdsWithin_le_nhds
      exact ContinuousAt.div_const (ContinuousAt.neg (ContinuousAt.div (ContinuousAt.div
        (by fun_prop) (by fun_prop) (by simp)) (by fun_prop) (by simp))) _
    rw [show -(3 * (1 + 3 * (0 : ℂ)) / (1 + 4 * 0) / (1 + 0)) / 2 = -3 / 2 by norm_num] at h1
    refine h1.congr' ?_
    have h2 : ∀ᶠ w : ℂ in 𝓝[≠] 0, (1 + 4 * w) * (1 + w) ≠ 0 := by
      have h3 : ContinuousAt (fun w : ℂ => (1 + 4 * w) * (1 + w)) 0 := by fun_prop
      exact mem_nhdsWithin_of_mem_nhds (h3.eventually_ne (by simp))
    filter_upwards [self_mem_nhdsWithin, h2] with w (hw : w ≠ 0) hw'
    have h3 := chartCoeff_coe (fun p => dlog x p / 2) 0 w⁻¹
    rw [chartCoeff_dlog_x] at h3
    rw [chartCoeff_infty _ hw, ← h3, id]
    beta_reduce
    have h4 := left_ne_zero_of_mul hw'
    have h5 := right_ne_zero_of_mul hw'
    have h6 : w⁻¹ + 4 = (1 + 4 * w) / w := by field_simp
    have h7 : w⁻¹ + 1 = (1 + w) / w := by field_simp
    have h8 : w⁻¹ + 3 = (1 + 3 * w) / w := by field_simp
    rw [h6, h7, h8]
    field_simp
  | coe a =>
    rw [chartCoeff_dlog_x, SphereForms.extChartAt_coe, OnePoint.coe_eq_coe]
    by_cases h : (a + 4) * (a + 1) = 0
    · have h0 : 3 * (a + 3) / 2 ≠ 0 := by
        rcases mul_eq_zero.1 h with h | h
        · rw [eq_neg_of_add_eq_zero_left h]
          norm_num
        · rw [eq_neg_of_add_eq_zero_left h]
          norm_num
      refine iff_of_false (Parabola.not_pos_of_tendsto (h := fun z => (z + 4) * (z + 1))
        (by fun_prop) h0 ?_) fun e => h0 (by rw [e]; norm_num)
      refine ((Continuous.tendsto (f := fun z : ℂ => 3 * (z + 3) / 2) (by fun_prop) a).mono_left
        nhdsWithin_le_nhds).congr' ?_
      have h1 : HasDerivAt (fun z : ℂ => (z + 4) * (z + 1)) (2 * a + 5) a :=
        (((hasDerivAt_id a).add_const 4).mul ((hasDerivAt_id a).add_const 1)).congr_deriv
          (by simp; ring)
      have h2 : 2 * a + 5 ≠ 0 := by
        rcases mul_eq_zero.1 h with h | h
        · rw [eq_neg_of_add_eq_zero_left h]
          norm_num
        · rw [eq_neg_of_add_eq_zero_left h]
          norm_num
      filter_upwards [h1.eventually_ne (c := 0) h2] with z hz
      have := left_ne_zero_of_mul hz
      have := right_ne_zero_of_mul hz
      field_simp
    · have h1 : AnalyticAt ℂ (fun z : ℂ => 3 * (z + 3) / ((z + 4) * (z + 1)) / 2) a :=
        (AnalyticAt.div (g := fun z : ℂ => (z + 4) * (z + 1)) (by fun_prop) (by fun_prop)
          h).div_const
      rw [meromorphicOrderAt_pos_iff (h1.congr (eventuallyEq_dlog_x h).symm),
        (eventuallyEq_dlog_x h).eq_of_nhds, div_eq_zero_iff, or_iff_left two_ne_zero,
        div_eq_zero_iff, or_iff_left h, mul_eq_zero, or_iff_right three_ne_zero]
      exact ⟨eq_neg_of_add_eq_zero_left, fun e => by rw [e]; norm_num⟩

end Supplements.EvenCurve

end
