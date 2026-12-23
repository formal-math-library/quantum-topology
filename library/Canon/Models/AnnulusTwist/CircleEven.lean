import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Order.IntermediateValue

noncomputable section

namespace CircleEven

open Complex Topology

/-- A map into the circle has a square root: a continuous map into the circle whose square it
is. -/
def HasSqrt {X : Type*} [TopologicalSpace X] (f : C(X, Circle)) : Prop :=
  ∃ s : C(X, Circle), ∀ x, s x ^ 2 = f x

/-- The point of the circle on the ray of a nonzero complex number: `z / ‖z‖`. -/
def unitOf (z : ℂ) (hz : z ≠ 0) : Circle where
  val := z / (‖z‖ : ℂ)
  property := mem_sphere_zero_iff_norm.2 <| by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hz)]

/-- The complex value of `unitOf z` is `z / ‖z‖`. -/
theorem coe_unitOf (z : ℂ) (hz : z ≠ 0) : (unitOf z hz : ℂ) = z / (‖z‖ : ℂ) := rfl

/-- The normalised sum of two points of the circle is a square root of their product. -/
theorem unitOf_add_sq (a b : Circle) (h : (a : ℂ) + b ≠ 0) :
    unitOf ((a : ℂ) + b) h ^ 2 = a * b := by
  apply Circle.coe_injective
  have ha := Circle.coe_ne_zero a
  have hb := Circle.coe_ne_zero b
  have hn : ((‖(a : ℂ) + b‖ : ℝ) : ℂ) ^ 2 = ((a : ℂ) + b) * ((a : ℂ)⁻¹ + (b : ℂ)⁻¹) := by
    rw [← Circle.coe_inv, ← Circle.coe_inv, Circle.coe_inv_eq_conj, Circle.coe_inv_eq_conj,
      ← map_add, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  have i1 : (a : ℂ)⁻¹ * a = 1 := inv_mul_cancel₀ ha
  have i2 : (b : ℂ)⁻¹ * b = 1 := inv_mul_cancel₀ hb
  have hden : ((a : ℂ) + b) * ((a : ℂ)⁻¹ + (b : ℂ)⁻¹) ≠ 0 := by
    rw [inv_add_inv ha hb]
    exact mul_ne_zero h (div_ne_zero h (mul_ne_zero ha hb))
  rw [Circle.coe_pow, coe_unitOf, div_pow, hn, Circle.coe_mul, div_eq_iff hden]
  linear_combination (-((a : ℂ) + b) * b) * i1 - ((a : ℂ) + b) * a * i2

/-- Two points of the circle at distance less than `2` are not antipodal. -/
theorem ne_neg_of_dist_lt {a b : Circle} (h : dist a b < 2) : a ≠ -b := by
  rintro rfl
  have : dist (-b) b = 2 := by
    change dist (-(b : ℂ)) (b : ℂ) = 2
    rw [Complex.dist_eq, show -(b : ℂ) - b = -2 * b by ring, norm_mul, Circle.norm_coe]
    norm_num
  linarith

/-- (E1) A map nowhere antipodal to a map with a square root has a square root. -/
theorem hasSqrt_of_close {X : Type*} [TopologicalSpace X] {f g : C(X, Circle)}
    (h : ∀ x, f x ≠ - g x) : HasSqrt g → HasSqrt f := by
  rintro ⟨s, hs⟩
  have hm : ∀ x, (s x : ℂ) + ((f x * (s x)⁻¹ : Circle) : ℂ) ≠ 0 := by
    intro x hx
    apply h x
    apply Circle.coe_injective
    have hs' := congrArg (fun z : Circle => (z : ℂ)) (hs x)
    simp only [Circle.coe_pow] at hs'
    have hsx := Circle.coe_ne_zero (s x)
    simp only [Circle.coe_mul, Circle.coe_inv] at hx
    rw [Circle.coe_neg, ← hs']
    field_simp at hx
    linear_combination hx
  refine ⟨⟨fun x => unitOf _ (hm x), ?_⟩, fun x => ?_⟩
  · refine Continuous.subtype_mk ?_ _
    have hc : Continuous fun x => (s x : ℂ) + ((f x * (s x)⁻¹ : Circle) : ℂ) := by fun_prop
    refine hc.div (Complex.continuous_ofReal.comp hc.norm) fun x => ?_
    exact_mod_cast norm_ne_zero_iff.mpr (hm x)
  · change unitOf _ (hm x) ^ 2 = f x
    rw [unitOf_add_sq, mul_left_comm, mul_inv_cancel, mul_one]

/-- (E3) A constant map into the circle has a square root. -/
theorem hasSqrt_const {X : Type*} [TopologicalSpace X] (c : Circle) :
    HasSqrt (ContinuousMap.const X c) := by
  refine ⟨ContinuousMap.const X (Circle.exp (Complex.arg c / 2)), fun x => ?_⟩
  simp only [ContinuousMap.const_apply]
  rw [← Circle.exp_natCast_mul]
  conv_rhs => rw [← Circle.exp_arg c]
  congr 1
  push_cast
  ring

/-- (E5) A map into the circle that misses a point has a square root. -/
theorem hasSqrt_of_not_surjective {X : Type*} [TopologicalSpace X] (f : C(X, Circle)) (w : Circle)
    (h : ∀ x, f x ≠ w) : HasSqrt f :=
  hasSqrt_of_close (g := ContinuousMap.const X (-w)) (fun x => by simpa using h x)
    (hasSqrt_const _)

/-- (E2) On a compact space, a map homotopic to a map with a square root has a square root. -/
theorem hasSqrt_of_homotopic {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {f g : C(X, Circle)} (h : f.Homotopic g) : HasSqrt g → HasSqrt f := by
  obtain ⟨H⟩ := h
  have hnear : ∀ t, ∀ᶠ t' in 𝓝 t, ∀ x, H.curry t' x ≠ - H.curry t x := by
    intro t
    filter_upwards [H.curry.continuous.continuousAt.eventually (Metric.ball_mem_nhds _ two_pos)]
      with t' ht' x
    exact ne_neg_of_dist_lt ((ContinuousMap.dist_apply_le_dist x).trans_lt ht')
  have hloc : IsLocallyConstant fun t => HasSqrt (H.curry t) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    filter_upwards [hnear t] with t' ht'
    refine propext ⟨hasSqrt_of_close fun x hx => ht' x ?_, hasSqrt_of_close ht'⟩
    rw [hx, neg_neg]
  have e := hloc.apply_eq_of_preconnectedSpace 0 1
  have h0 : H.curry 0 = f := by ext x; simp
  have h1 : H.curry 1 = g := by ext x; simp
  simp only [h0, h1] at e
  rw [e]
  exact id

/-- (E4) The identity of the circle has no square root. -/
theorem not_hasSqrt_id : ¬ HasSqrt (ContinuousMap.id Circle) := by
  rintro ⟨s, hs⟩
  let k : ℝ → Circle := fun t => s (Circle.exp t) / Circle.exp (t / 2)
  have hk : Continuous k := by fun_prop
  have hsq : ∀ t, k t ^ 2 = 1 := by
    intro t
    have he : Circle.exp (t / 2) ^ 2 = Circle.exp t := by
      rw [← Circle.exp_natCast_mul]
      congr 1
      push_cast
      ring
    simp only [k, div_pow, hs, he, ContinuousMap.id_apply, div_self']
  have hre : ∀ t, ((k t : ℂ)).re ≠ 0 := by
    intro t h0
    have h2 := congrArg (fun z : Circle => (z : ℂ)) (hsq t)
    simp only [Circle.coe_pow, Circle.coe_one] at h2
    rcases mul_self_eq_one_iff.1 ((sq _).symm.trans h2) with h3 | h3
    · rw [h3] at h0
      simp at h0
    · rw [h3] at h0
      simp at h0
  have hk0 : k 0 = s 1 := by simp [k]
  have hk2 : k (2 * Real.pi) = - s 1 := by
    have e2 : Circle.exp (2 * Real.pi) = 1 := by
      apply Circle.coe_injective
      rw [Circle.coe_exp]
      push_cast
      exact Complex.exp_two_pi_mul_I
    have e1 : Circle.exp (2 * Real.pi / 2) = -1 := by
      apply Circle.coe_injective
      rw [Circle.coe_exp, Circle.coe_neg, Circle.coe_one]
      push_cast
      rw [mul_div_cancel_left₀ _ two_ne_zero]
      exact Complex.exp_pi_mul_I
    simp only [k, e2, e1, div_neg, div_one]
  have hc : Continuous fun t => ((k t : ℂ)).re :=
    Complex.continuous_re.comp (continuous_subtype_val.comp hk)
  have hmem : (0 : ℝ) ∈ Set.uIcc ((k 0 : ℂ).re) ((k (2 * Real.pi) : ℂ).re) := by
    rw [hk2, hk0, Circle.coe_neg, Complex.neg_re, Set.mem_uIcc]
    rcases le_total 0 ((s 1 : ℂ).re) with h | h
    · exact Or.inr ⟨by linarith, h⟩
    · exact Or.inl ⟨h, by linarith⟩
  obtain ⟨t, -, ht⟩ := intermediate_value_uIcc hc.continuousOn hmem
  exact hre t ht

end CircleEven
