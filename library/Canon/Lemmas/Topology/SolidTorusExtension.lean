/-
Extension of homeomorphisms of the torus over the solid torus.
-/
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.ContinuousMap.Algebra
import Canon.Lemmas.Topology.RadialExtension

/-!
# Extending a homeomorphism of the torus over the solid torus

The main result, `SolidTorusExtension.exists_homeomorph_extension`, says: a homeomorphism `ψ` of
the torus `S¹ × S¹` which fixes the meridian `S¹ × {1}` pointwise extends to a homeomorphism of
the solid torus `D² × S¹` (here `D²` is the closed unit disc of `ℂ` and the torus is its
boundary `∂D² × S¹`), and the extension fixes the meridian disc `D² × {1}` pointwise.

This is the fact behind the statement that the result of a Dehn filling depends only on the curve
to which the meridian of the attached solid torus is glued.

## Outline of the proof

* The angular coordinate `(s, u) ↦ (ψ (u, exp (2πs))).2` is lifted through the covering
  `Circle.exp` to a real function `angleLift`, vanishing at `s = 0`.
* By connectedness, `angleLift` maps the open annulus `(0, 1) × S¹` into `(0, 2π)` or into
  `(-2π, 0)`; composing `ψ` with `(u, v) ↦ (u, v⁻¹)` reduces the second case to the first.
* In the first case `angleLift` is `2π` at `s = 1` (otherwise `ψ` would not be surjective), so
  `ψ` lifts to a homeomorphism of the lateral boundary `S¹ × [-1, 1]` of the cylinder
  `D² × [-1, 1]` fixing both boundary circles pointwise; extended by the identity on the two
  caps it is a homeomorphism of the boundary sphere of the cylinder.
* The cylinder is the closed unit ball of `ℂ × ℝ` for the sup norm, so the Alexander trick
  (`Homeomorph.radialExtensionClosedBall`) extends this to a homeomorphism of the cylinder
  fixing the caps pointwise, which descends to the solid torus.
-/

open Metric Set Topology unitInterval
open scoped Classical

noncomputable section

namespace SolidTorusExtension

/-- A continuous real function on a preconnected set which avoids the value `c` stays on
one side of `c`. -/
theorem lt_or_gt_of_isPreconnected {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsPreconnected s) {f : X → ℝ} (hf : ContinuousOn f s) {c : ℝ}
    (hc : ∀ x ∈ s, f x ≠ c) : (∀ x ∈ s, f x < c) ∨ (∀ x ∈ s, c < f x) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨x, hx, hxc⟩, ⟨y, hy, hyc⟩⟩ := hcon
  have hxc' : c < f x := lt_of_le_of_ne hxc (hc x hx).symm
  have hyc' : f y < c := lt_of_le_of_ne hyc (hc y hy)
  have := hs.intermediate_value hy hx hf ⟨hyc'.le, hxc'.le⟩
  obtain ⟨z, hz, hzc⟩ := this
  exact hc z hz hzc

/-- The circle is preconnected, being the continuous image of the real line. -/
theorem isPreconnected_univ_circle : IsPreconnected (univ : Set Circle) := by
  have h : range Circle.exp = univ := by
    rw [eq_univ_iff_forall]
    intro z
    exact ⟨_, Circle.exp_arg z⟩
  rw [← h]
  exact isPreconnected_range Circle.exp.continuous

/-- Every point of the circle is `exp (2πs)` for some `s ∈ [0, 1]`. -/
theorem exists_exp_two_pi_mul (v : Circle) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ Circle.exp (2 * Real.pi * s) = v := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 := Complex.neg_pi_lt_arg (v : ℂ)
  have h2 := Complex.arg_le_pi (v : ℂ)
  by_cases h : 0 ≤ Complex.arg (v : ℂ)
  · refine ⟨Complex.arg (v : ℂ) / (2 * Real.pi), by positivity, ?_, ?_⟩
    · rw [div_le_one (by positivity)]; linarith
    · rw [mul_div_cancel₀ _ (by positivity)]; exact Circle.exp_arg v
  · push Not at h
    refine ⟨(Complex.arg (v : ℂ) + 2 * Real.pi) / (2 * Real.pi), ?_, ?_, ?_⟩
    · apply div_nonneg _ (by positivity); linarith
    · rw [div_le_one (by positivity)]; linarith
    · rw [mul_div_cancel₀ _ (by positivity), Circle.exp_add_two_pi]; exact Circle.exp_arg v

variable (ψ : Circle × Circle ≃ₜ Circle × Circle)

/-- The homotopy `(s, u) ↦ (ψ (u, exp (2πs))).2` of loops in the circle. -/
def secondCoord : C(I × Circle, Circle) :=
  ⟨fun p => (ψ (p.2, Circle.exp (2 * Real.pi * (p.1 : ℝ)))).2, by fun_prop⟩

variable (hψ : ∀ u : Circle, ψ (u, 1) = (u, 1))

include hψ in
/-- At `s = 0` the homotopy `secondCoord` is constant equal to `1 = exp 0`. -/
theorem secondCoord_zero (a : Circle) :
    secondCoord ψ (0, a) = Circle.exp ((ContinuousMap.const Circle (0 : ℝ)) a) := by
  simp [secondCoord, hψ]

/-- The continuous lift `I × Circle → ℝ` of `secondCoord` through `Circle.exp`,
vanishing at `s = 0`. -/
def angleLiftI : C(I × Circle, ℝ) :=
  Circle.isCoveringMap_exp.liftHomotopy (secondCoord ψ) (ContinuousMap.const Circle (0 : ℝ))
    (secondCoord_zero ψ hψ)

/-- The lift, as a function of a real parameter (constant outside `[0, 1]`). -/
def angleLift (p : ℝ × Circle) : ℝ :=
  angleLiftI ψ hψ (projIcc (0 : ℝ) 1 zero_le_one p.1, p.2)

/-- The lift is continuous on `ℝ × S¹`. -/
theorem continuous_angleLift : Continuous (angleLift ψ hψ) := by
  unfold angleLift
  fun_prop

/-- The lift covers the angular coordinate of `ψ`:
`exp (b (s, u)) = (ψ (u, exp (2πs))).2` for `0 ≤ s ≤ 1`. -/
theorem exp_angleLift {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (u : Circle) :
    Circle.exp (angleLift ψ hψ (s, u)) = (ψ (u, Circle.exp (2 * Real.pi * s))).2 := by
  have := congr_fun (Circle.isCoveringMap_exp.liftHomotopy_lifts (secondCoord ψ)
    (ContinuousMap.const Circle (0 : ℝ)) (secondCoord_zero ψ hψ))
    (projIcc (0 : ℝ) 1 zero_le_one s, u)
  simp only [Function.comp_apply] at this
  unfold angleLift angleLiftI
  rw [this]
  simp [secondCoord, projIcc_of_mem zero_le_one (show s ∈ Icc (0:ℝ) 1 from ⟨h0, h1⟩)]

/-- The lift vanishes at `s = 0`. -/
theorem angleLift_zero (u : Circle) : angleLift ψ hψ (0, u) = 0 := by
  have := Circle.isCoveringMap_exp.liftHomotopy_zero (secondCoord ψ)
    (ContinuousMap.const Circle (0 : ℝ)) (secondCoord_zero ψ hψ) u
  unfold angleLift angleLiftI
  simpa using this

include hψ in
/-- `ψ` maps the complement of the meridian `v = 1` to itself. -/
theorem snd_ne_one {u v : Circle} (hv : v ≠ 1) : (ψ (u, v)).2 ≠ 1 := by
  intro h
  have h1 : ψ (u, v) = ψ ((ψ (u, v)).1, 1) := by
    rw [hψ]
    exact Prod.ext rfl h
  have h2 := ψ.injective h1
  exact hv (congrArg Prod.snd h2)

/-- For `0 < s < 1` the point `exp (2πs)` of the circle is not `1`. -/
theorem exp_two_pi_mul_ne_one {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    Circle.exp (2 * Real.pi * s) ≠ 1 := by
  intro h
  rw [Circle.exp_eq_one] at h
  obtain ⟨n, hn⟩ := h
  have hpi : 0 < 2 * Real.pi := by positivity
  have h3 : s = n := by
    have : 2 * Real.pi * s = 2 * Real.pi * n := by linarith
    exact mul_left_cancel₀ hpi.ne' this
  rw [h3] at h0 h1
  have h4 : (0 : ℤ) < n := by exact_mod_cast h0
  have h5 : n < (1 : ℤ) := by exact_mod_cast h1
  omega

/-- For `0 < s < 1` the lift avoids the multiples of `2π`. -/
theorem angleLift_ne {s : ℝ} (h0 : 0 < s) (h1 : s < 1) (u : Circle) (n : ℤ) :
    angleLift ψ hψ (s, u) ≠ n * (2 * Real.pi) := by
  intro h
  have h2 := exp_angleLift ψ hψ h0.le h1.le u
  rw [h, Circle.exp_int_mul_two_pi] at h2
  exact snd_ne_one ψ hψ (exp_two_pi_mul_ne_one h0 h1) h2.symm

/-- The open annulus `(0, 1) × S¹`. -/
def annulus : Set (ℝ × Circle) := Ioo (0 : ℝ) 1 ×ˢ (univ : Set Circle)

/-- The open annulus is preconnected. -/
theorem isPreconnected_annulus : IsPreconnected annulus :=
  isPreconnected_Ioo.prod isPreconnected_univ_circle

/-- The closure of the open annulus is the closed annulus `[0, 1] × S¹`. -/
theorem closure_annulus : closure annulus = Icc (0 : ℝ) 1 ×ˢ (univ : Set Circle) := by
  unfold annulus
  rw [closure_prod_eq, closure_Ioo (zero_ne_one), closure_univ]

/-- Near `s = 0` the lift is small: there is a point of the annulus where `|b| < 2π`. -/
theorem exists_mem_annulus_abs_lt : ∃ p ∈ annulus, |angleLift ψ hψ p| < 2 * Real.pi := by
  have hc : ContinuousAt (fun s : ℝ => angleLift ψ hψ (s, 1)) 0 :=
    ((continuous_angleLift ψ hψ).comp (Continuous.prodMk_left (1 : Circle))).continuousAt
  have hpi : 0 < 2 * Real.pi := by positivity
  have h0 : angleLift ψ hψ (0, 1) = 0 := angleLift_zero ψ hψ 1
  rw [Metric.continuousAt_iff] at hc
  obtain ⟨δ, hδ, hball⟩ := hc (2 * Real.pi) hpi
  refine ⟨(min (δ / 2) (1 / 2), 1), ⟨⟨by positivity, by
    have := min_le_right (δ / 2) (1 / 2 : ℝ); linarith⟩, trivial⟩, ?_⟩
  have hd : dist (min (δ / 2) (1 / 2)) (0 : ℝ) < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    have := min_le_left (δ / 2) (1 / 2 : ℝ); linarith
  have := hball hd
  rw [h0, Real.dist_eq, sub_zero] at this
  exact this

/-- The lift takes the open annulus either into `(0, 2π)` or into `(-2π, 0)`. -/
theorem angleLift_dichotomy :
    (∀ p ∈ annulus, 0 < angleLift ψ hψ p ∧ angleLift ψ hψ p < 2 * Real.pi) ∨
    (∀ p ∈ annulus, -(2 * Real.pi) < angleLift ψ hψ p ∧ angleLift ψ hψ p < 0) := by
  have hcont := (continuous_angleLift ψ hψ).continuousOn (s := annulus)
  have hne : ∀ n : ℤ, ∀ p ∈ annulus, angleLift ψ hψ p ≠ n * (2 * Real.pi) := by
    rintro n ⟨s, u⟩ ⟨⟨h0, h1⟩, -⟩
    exact angleLift_ne ψ hψ h0 h1 u n
  obtain ⟨q, hq, hqlt⟩ := exists_mem_annulus_abs_lt ψ hψ
  rw [abs_lt] at hqlt
  have h0 := lt_or_gt_of_isPreconnected isPreconnected_annulus hcont
    (c := 0) (fun p hp => by simpa using hne 0 p hp)
  rcases h0 with hneg | hpos
  · right
    have h1 := lt_or_gt_of_isPreconnected isPreconnected_annulus hcont
      (c := -(2 * Real.pi)) (fun p hp => by simpa using hne (-1) p hp)
    rcases h1 with hlt | hgt
    · exact absurd (hlt q hq) (not_lt.2 hqlt.1.le)
    · exact fun p hp => ⟨hgt p hp, hneg p hp⟩
  · left
    have h1 := lt_or_gt_of_isPreconnected isPreconnected_annulus hcont
      (c := 2 * Real.pi) (fun p hp => by simpa using hne 1 p hp)
    rcases h1 with hlt | hgt
    · exact fun p hp => ⟨hpos p hp, hlt p hp⟩
    · exact absurd (hgt q hq) (not_lt.2 hqlt.2.le)

/-- At `s = 1` the lift is a multiple of `2π`. -/
theorem angleLift_one_mem (u : Circle) :
    ∃ n : ℤ, angleLift ψ hψ (1, u) = n * (2 * Real.pi) := by
  have h := exp_angleLift ψ hψ zero_le_one le_rfl u
  rw [mul_one, Circle.exp_two_pi, hψ] at h
  exact Circle.exp_eq_one.1 h

/-- In the positive case the lift takes values in `[0, 2π]` on the closed annulus. -/
theorem angleLift_mem_Icc
    (hpos : ∀ p ∈ annulus, 0 < angleLift ψ hψ p ∧ angleLift ψ hψ p < 2 * Real.pi)
    {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (u : Circle) :
    angleLift ψ hψ (s, u) ∈ Icc 0 (2 * Real.pi) := by
  have hcl : IsClosed (angleLift ψ hψ ⁻¹' Icc 0 (2 * Real.pi)) :=
    isClosed_Icc.preimage (continuous_angleLift ψ hψ)
  have hsub : annulus ⊆ angleLift ψ hψ ⁻¹' Icc 0 (2 * Real.pi) :=
    fun p hp => ⟨(hpos p hp).1.le, (hpos p hp).2.le⟩
  have := closure_minimal hsub hcl
  rw [closure_annulus] at this
  exact this ⟨⟨h0, h1⟩, trivial⟩

/-- In the positive case the lift equals `2π` at `s = 1`. -/
theorem angleLift_one
    (hpos : ∀ p ∈ annulus, 0 < angleLift ψ hψ p ∧ angleLift ψ hψ p < 2 * Real.pi)
    (u : Circle) : angleLift ψ hψ (1, u) = 2 * Real.pi := by
  have hpi : 0 < Real.pi := Real.pi_pos
  -- the value at `s = 1` is `0` or `2π`
  have hval : ∀ u, angleLift ψ hψ (1, u) = 0 ∨ angleLift ψ hψ (1, u) = 2 * Real.pi := by
    intro u
    obtain ⟨n, hn⟩ := angleLift_one_mem ψ hψ u
    have hmem := angleLift_mem_Icc ψ hψ hpos zero_le_one le_rfl u
    rw [hn] at hmem
    obtain ⟨hn0, hn1⟩ := hmem
    have h2 : (0 : ℝ) ≤ n := by
      by_contra hneg
      push Not at hneg
      nlinarith
    have h3 : (n : ℝ) ≤ 1 := by
      by_contra hgt
      push Not at hgt
      nlinarith
    have h2' : (0 : ℤ) ≤ n := by exact_mod_cast h2
    have h3' : n ≤ (1 : ℤ) := by exact_mod_cast h3
    have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl | rfl
    · left; rw [hn]; simp
    · right; rw [hn]; simp
  -- it is constant on the circle
  have hconst := lt_or_gt_of_isPreconnected isPreconnected_univ_circle
    (f := fun u => angleLift ψ hψ (1, u))
    ((continuous_angleLift ψ hψ).comp (Continuous.prodMk_right (1 : ℝ))).continuousOn
    (c := Real.pi) (fun u _ => by
      rcases hval u with h | h <;> simp only [h] <;> [exact hpi.ne; linarith])
  rcases hconst with hlt | hgt
  · -- all values are `0`: contradiction with surjectivity of `ψ`
    exfalso
    have hzero : ∀ u, angleLift ψ hψ (1, u) = 0 := by
      intro u
      rcases hval u with h | h
      · exact h
      · have := hlt u trivial
        simp only [h] at this
        linarith
    have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ (univ : Set Circle)) :=
      isCompact_Icc.prod isCompact_univ
    obtain ⟨⟨s₀, u₀⟩, ⟨⟨hs0, hs1⟩, -⟩, hmax⟩ := hK.exists_isMaxOn
      ⟨((0 : ℝ), (1 : Circle)), ⟨⟨le_rfl, zero_le_one⟩, trivial⟩⟩
      (continuous_angleLift ψ hψ).continuousOn
    simp only at hs0 hs1
    set M := angleLift ψ hψ (s₀, u₀) with hM
    have hM2 : M < 2 * Real.pi := by
      rcases eq_or_lt_of_le hs0 with h | h
      · rw [hM, ← h, angleLift_zero]; positivity
      rcases eq_or_lt_of_le hs1 with h' | h'
      · rw [hM, h', hzero]; positivity
      · exact (hpos (s₀, u₀) ⟨⟨h, h'⟩, trivial⟩).2
    have hM0 : 0 ≤ M := (angleLift_mem_Icc ψ hψ hpos hs0 hs1 u₀).1
    set θ := (M + 2 * Real.pi) / 2 with hθ
    obtain ⟨⟨u, v⟩, huv⟩ := ψ.surjective ((1 : Circle), Circle.exp θ)
    obtain ⟨s, hs0', hs1', hsv⟩ := exists_exp_two_pi_mul v
    have hexp := exp_angleLift ψ hψ hs0' hs1' u
    rw [hsv, huv] at hexp
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hexp
    have hle : angleLift ψ hψ (s, u) ≤ M := hmax ⟨⟨hs0', hs1'⟩, trivial⟩
    have hge : 0 ≤ angleLift ψ hψ (s, u) := (angleLift_mem_Icc ψ hψ hpos hs0' hs1' u).1
    -- `m * 2π = b - θ ∈ (-2π, 0)`
    have h1 : (m : ℝ) * (2 * Real.pi) < 0 := by rw [hθ] at hm; linarith
    have h2 : -(2 * Real.pi) < (m : ℝ) * (2 * Real.pi) := by rw [hθ] at hm; linarith
    have h3 : (m : ℝ) < 0 := by
      by_contra hcon
      push Not at hcon
      nlinarith
    have h4 : (-1 : ℝ) < m := by
      by_contra hcon
      push Not at hcon
      nlinarith
    have h3' : m < (0 : ℤ) := by exact_mod_cast h3
    have h4' : (-1 : ℤ) < m := by exact_mod_cast h4
    omega
  · rcases hval u with h | h
    · have := hgt u trivial
      simp only [h] at this
      linarith
    · exact h

/-! ### The cylinder `D² × [-1, 1]` and its quotient, the solid torus -/

/-- The angular coordinate of the solid torus as a function of the height `t ∈ [-1, 1]` of
the cylinder: `t ↦ exp (π (t + 1))`; both ends `t = ±1` go to `1`. -/
def hExp (t : ℝ) : Circle := Circle.exp (Real.pi * (t + 1))

/-- The map `hExp` is continuous. -/
theorem continuous_hExp : Continuous hExp := by
  unfold hExp
  fun_prop

/-- The bottom of the cylinder goes to the angle `1`. -/
@[simp] theorem hExp_neg_one : hExp (-1) = 1 := by simp [hExp]

/-- The top of the cylinder goes to the angle `1`. -/
@[simp] theorem hExp_one : hExp 1 = 1 := by
  unfold hExp
  rw [show Real.pi * (1 + 1) = 2 * Real.pi by ring, Circle.exp_two_pi]

/-- `hExp t = exp (2π (t + 1) / 2)`. -/
theorem hExp_eq (t : ℝ) : hExp t = Circle.exp (2 * Real.pi * ((t + 1) / 2)) := by
  unfold hExp
  congr 1
  ring

/-- On `[-1, 1]` the map `hExp` takes the value `1` exactly at the two ends. -/
theorem hExp_eq_one_iff {t : ℝ} (h0 : -1 ≤ t) (h1 : t ≤ 1) :
    hExp t = 1 ↔ t = -1 ∨ t = 1 := by
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    have h0' : -1 < t := lt_of_le_of_ne h0 (Ne.symm hcon.1)
    have h1' : t < 1 := lt_of_le_of_ne h1 hcon.2
    rw [hExp_eq] at h
    exact exp_two_pi_mul_ne_one (by linarith) (by linarith) h
  · rintro (rfl | rfl) <;> simp

/-- The map `hExp` is injective on the open interval `(-1, 1)`. -/
theorem hExp_injOn {t t' : ℝ} (h0 : -1 < t) (h1 : t < 1) (h0' : -1 < t') (h1' : t' < 1)
    (h : hExp t = hExp t') : t = t' := by
  unfold hExp at h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2 : t - t' = 2 * m := by
    have : Real.pi * (t - t') = Real.pi * (2 * m) := by linarith
    exact mul_left_cancel₀ hpi.ne' this
  have h3 : (-1 : ℝ) < m := by linarith
  have h4 : (m : ℝ) < 1 := by linarith
  have h3' : (-1 : ℤ) < m := by exact_mod_cast h3
  have h4' : m < (1 : ℤ) := by exact_mod_cast h4
  have : m = 0 := by omega
  rw [this] at h2
  simp at h2
  linarith

/-- A section of `hExp`, with values in `(-1, 1]`. -/
def hArg (v : Circle) : ℝ := Complex.arg ((-v : Circle) : ℂ) / Real.pi

/-- The section `hArg` takes values in `(-1, 1]`. -/
theorem hArg_mem (v : Circle) : -1 < hArg v ∧ hArg v ≤ 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 := Complex.neg_pi_lt_arg ((-v : Circle) : ℂ)
  have h2 := Complex.arg_le_pi ((-v : Circle) : ℂ)
  unfold hArg
  constructor
  · rw [lt_div_iff₀ hpi]; linarith
  · rw [div_le_one hpi]; exact h2

/-- `hArg` is a section of `hExp`. -/
theorem hExp_hArg (v : Circle) : hExp (hArg v) = v := by
  have hpi : 0 < Real.pi := Real.pi_pos
  unfold hExp hArg
  rw [mul_add, mul_one, mul_div_cancel₀ _ hpi.ne', Circle.exp_add, Circle.exp_arg]
  have : Circle.exp Real.pi = -1 := by
    apply Circle.ext
    simp [Circle.coe_exp]
  rw [this]
  simp

/-- The height function of the lifted boundary map: `t ↦ b ((t + 1) / 2, u) / π - 1`. -/
def height (p : Circle × ℝ) : ℝ := angleLift ψ hψ ((p.2 + 1) / 2, p.1) / Real.pi - 1

/-- The height function is continuous. -/
theorem continuous_height : Continuous (height ψ hψ) := by
  unfold height
  have := continuous_angleLift ψ hψ
  fun_prop

/-- The height function is `-1` on the bottom circle. -/
theorem height_neg_one (u : Circle) : height ψ hψ (u, -1) = -1 := by
  unfold height
  simp [angleLift_zero]

/-- In the positive case the height function is `1` on the top circle. -/
theorem height_one
    (hpos : ∀ p ∈ annulus, 0 < angleLift ψ hψ p ∧ angleLift ψ hψ p < 2 * Real.pi)
    (u : Circle) : height ψ hψ (u, 1) = 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  unfold height
  simp only
  rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num, angleLift_one ψ hψ hpos u]
  field_simp
  norm_num

/-- In the positive case the height function maps the open interval `(-1, 1)` into itself. -/
theorem height_mem_Ioo
    (hpos : ∀ p ∈ annulus, 0 < angleLift ψ hψ p ∧ angleLift ψ hψ p < 2 * Real.pi)
    (u : Circle) {t : ℝ} (h0 : -1 < t) (h1 : t < 1) :
    -1 < height ψ hψ (u, t) ∧ height ψ hψ (u, t) < 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have := hpos ((t + 1) / 2, u) ⟨⟨by linarith, by linarith⟩, trivial⟩
  unfold height
  simp only
  constructor
  · have : 0 < angleLift ψ hψ ((t + 1) / 2, u) / Real.pi := div_pos this.1 hpi
    linarith
  · have : angleLift ψ hψ ((t + 1) / 2, u) / Real.pi < 2 := by
      rw [div_lt_iff₀ hpi]; exact this.2
    linarith

/-- The height function covers the angular coordinate of `ψ`. -/
theorem hExp_height (u : Circle) {t : ℝ} (h0 : -1 ≤ t) (h1 : t ≤ 1) :
    hExp (height ψ hψ (u, t)) = (ψ (u, hExp t)).2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  unfold hExp height
  simp only
  rw [show Real.pi * (angleLift ψ hψ ((t + 1) / 2, u) / Real.pi - 1 + 1) =
    angleLift ψ hψ ((t + 1) / 2, u) by field_simp; ring]
  rw [exp_angleLift ψ hψ (by linarith) (by linarith) u]
  rw [show 2 * Real.pi * ((t + 1) / 2) = Real.pi * (t + 1) by ring]

/-! ### The boundary sphere of the cylinder -/

/-- A complex number of norm one, as a point of the circle. -/
def toCircle (z : ℂ) (hz : ‖z‖ = 1) : Circle := ⟨z, mem_sphere_zero_iff_norm.2 hz⟩

/-- The underlying complex number of `toCircle z hz` is `z`. -/
@[simp] theorem coe_toCircle (z : ℂ) (hz : ‖z‖ = 1) : (toCircle z hz : ℂ) = z := rfl

/-- `toCircle` applied to a point of the circle gives that point back. -/
@[simp] theorem toCircle_coe (u : Circle) : toCircle (u : ℂ) u.norm_coe = u := rfl

/-- The lateral part `∂D² × [-1, 1]` of the boundary of the cylinder. -/
def lateral : Set (ℂ × ℝ) := {x | ‖x.1‖ = 1 ∧ |x.2| ≤ 1}

/-- The two caps `D² × {±1}` of the boundary of the cylinder. -/
def caps : Set (ℂ × ℝ) := {x | ‖x.1‖ ≤ 1 ∧ |x.2| = 1}

/-- The lateral part of the boundary of the cylinder is closed. -/
theorem isClosed_lateral : IsClosed lateral := by
  unfold lateral
  apply IsClosed.inter
  · exact isClosed_eq (continuous_norm.comp continuous_fst) continuous_const
  · exact isClosed_le (continuous_abs.comp continuous_snd) continuous_const

/-- The union of the two caps of the cylinder is closed. -/
theorem isClosed_caps : IsClosed caps := by
  unfold caps
  apply IsClosed.inter
  · exact isClosed_le (continuous_norm.comp continuous_fst) continuous_const
  · exact isClosed_eq (continuous_abs.comp continuous_snd) continuous_const

/-- The unit sphere of `ℂ × ℝ` for the sup norm is the union of the lateral part and the caps
of the cylinder. -/
theorem mem_sphere_iff (x : ℂ × ℝ) :
    x ∈ sphere (0 : ℂ × ℝ) 1 ↔ x ∈ lateral ∨ x ∈ caps := by
  rw [mem_sphere_zero_iff_norm, Prod.norm_def, Real.norm_eq_abs]
  unfold lateral caps
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h
    rcases le_total ‖x.1‖ |x.2| with h1 | h1
    · right; rw [max_eq_right h1] at h; exact ⟨h ▸ h1, h⟩
    · left; rw [max_eq_left h1] at h; exact ⟨h, h ▸ h1⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rw [h1, max_eq_left h2]
    · rw [h2, max_eq_right h1]

/-- The closed unit ball of `ℂ × ℝ` for the sup norm is the cylinder `D² × [-1, 1]`. -/
theorem mem_closedBall_iff (x : ℂ × ℝ) :
    x ∈ closedBall (0 : ℂ × ℝ) 1 ↔ ‖x.1‖ ≤ 1 ∧ |x.2| ≤ 1 := by
  rw [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs, max_le_iff]

/-- The self-map of the boundary sphere of the cylinder `D² × [-1, 1]` which is the lift of `ψ`
on the lateral part and the identity on the caps (extended by the identity elsewhere). -/
def sphereFun (x : ℂ × ℝ) : ℂ × ℝ :=
  if h : ‖x.1‖ = 1 then
    (((ψ (toCircle x.1 h, hExp x.2)).1 : ℂ), height ψ hψ (toCircle x.1 h, x.2))
  else x

/-- The formula for `sphereFun` on the lateral part. -/
theorem sphereFun_of_norm_eq (x : ℂ × ℝ) (h : ‖x.1‖ = 1) :
    sphereFun ψ hψ x =
      (((ψ (toCircle x.1 h, hExp x.2)).1 : ℂ), height ψ hψ (toCircle x.1 h, x.2)) := by
  unfold sphereFun
  rw [dif_pos h]

/-- Off the lateral cylinder `sphereFun` is the identity. -/
theorem sphereFun_of_norm_ne (x : ℂ × ℝ) (h : ‖x.1‖ ≠ 1) : sphereFun ψ hψ x = x := by
  unfold sphereFun
  rw [dif_neg h]

/-- A real number has absolute value `1` iff it is `-1` or `1`. -/
theorem abs_eq_one_iff {t : ℝ} : |t| = 1 ↔ t = -1 ∨ t = 1 := by
  constructor
  · intro h
    rcases abs_cases t with ⟨h1, -⟩ | ⟨h1, -⟩
    · right; linarith
    · left; linarith
  · rintro (rfl | rfl) <;> simp

/-- On the caps the map is the identity. -/
theorem sphereFun_of_abs_eq
    (hpos : ∀ p ∈ annulus, 0 < angleLift ψ hψ p ∧ angleLift ψ hψ p < 2 * Real.pi)
    (x : ℂ × ℝ) (h : |x.2| = 1) : sphereFun ψ hψ x = x := by
  by_cases h1 : ‖x.1‖ = 1
  · rw [sphereFun_of_norm_eq ψ hψ x h1]
    rcases abs_eq_one_iff.1 h with h2 | h2
    · rw [h2, hExp_neg_one, hψ, height_neg_one]
      exact Prod.ext rfl h2.symm
    · rw [h2, hExp_one, hψ, height_one ψ hψ hpos]
      exact Prod.ext rfl h2.symm
  · exact sphereFun_of_norm_ne ψ hψ x h1

/-- In the positive case the height function maps `[-1, 1]` into itself. -/
theorem abs_height_le
    (hpos : ∀ p ∈ annulus, 0 < angleLift ψ hψ p ∧ angleLift ψ hψ p < 2 * Real.pi)
    (u : Circle) {t : ℝ} (ht : |t| ≤ 1) : |height ψ hψ (u, t)| ≤ 1 := by
  rw [abs_le] at ht ⊢
  rcases eq_or_lt_of_le ht.1 with h | h
  · rw [← h, height_neg_one]; norm_num
  rcases eq_or_lt_of_le ht.2 with h' | h'
  · rw [h', height_one ψ hψ hpos]; norm_num
  · have := height_mem_Ioo ψ hψ hpos u h h'
    exact ⟨this.1.le, this.2.le⟩

/-- In the positive case `sphereFun` maps the lateral part into itself. -/
theorem sphereFun_mem_lateral
    (hpos : ∀ p ∈ annulus, 0 < angleLift ψ hψ p ∧ angleLift ψ hψ p < 2 * Real.pi)
    {x : ℂ × ℝ} (hx : x ∈ lateral) : sphereFun ψ hψ x ∈ lateral := by
  rw [sphereFun_of_norm_eq ψ hψ x hx.1]
  exact ⟨Circle.norm_coe _, abs_height_le ψ hψ hpos _ hx.2⟩

/-- In the positive case `sphereFun` maps the boundary sphere of the cylinder into itself. -/
theorem sphereFun_mapsTo
    (hpos : ∀ p ∈ annulus, 0 < angleLift ψ hψ p ∧ angleLift ψ hψ p < 2 * Real.pi) :
    MapsTo (sphereFun ψ hψ) (sphere (0 : ℂ × ℝ) 1) (sphere (0 : ℂ × ℝ) 1) := by
  intro x hx
  rw [mem_sphere_iff] at hx ⊢
  rcases hx with hx | hx
  · exact Or.inl (sphereFun_mem_lateral ψ hψ hpos hx)
  · rw [sphereFun_of_abs_eq ψ hψ hpos x hx.2]
    exact Or.inr hx

/-- In the positive case `sphereFun` is continuous on the boundary sphere of the cylinder. -/
theorem continuousOn_sphereFun
    (hpos : ∀ p ∈ annulus, 0 < angleLift ψ hψ p ∧ angleLift ψ hψ p < 2 * Real.pi) :
    ContinuousOn (sphereFun ψ hψ) (sphere (0 : ℂ × ℝ) 1) := by
  have hL : ContinuousOn (sphereFun ψ hψ) lateral := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous (fun x : lateral => toCircle (x : ℂ × ℝ).1 x.2.1) := by
      unfold toCircle
      exact Continuous.subtype_mk (by fun_prop) _
    have h1 : Continuous (fun x : lateral =>
        (((ψ (toCircle (x : ℂ × ℝ).1 x.2.1, hExp (x : ℂ × ℝ).2)).1 : ℂ),
          height ψ hψ (toCircle (x : ℂ × ℝ).1 x.2.1, (x : ℂ × ℝ).2))) := by
      have hh := continuous_height ψ hψ
      have he := continuous_hExp
      apply Continuous.prodMk
      · exact continuous_subtype_val.comp (continuous_fst.comp (ψ.continuous.comp
          (hc.prodMk (he.comp (continuous_snd.comp continuous_subtype_val)))))
      · exact hh.comp (hc.prodMk (continuous_snd.comp continuous_subtype_val))
    convert h1 using 1
    ext1 x
    exact sphereFun_of_norm_eq ψ hψ x x.2.1
  have hK : ContinuousOn (sphereFun ψ hψ) caps :=
    continuousOn_id.congr (fun x hx => sphereFun_of_abs_eq ψ hψ hpos x hx.2)
  refine (hL.union_of_isClosed hK isClosed_lateral isClosed_caps).mono ?_
  intro x hx
  exact (mem_sphere_iff x).1 hx

/-- Points of the boundary sphere of the cylinder have height in `[-1, 1]`. -/
theorem abs_le_one_of_mem_sphere {x : ℂ × ℝ} (hx : x ∈ sphere (0 : ℂ × ℝ) 1) :
    |x.2| ≤ 1 := by
  rcases (mem_sphere_iff x).1 hx with h | h
  · exact h.2
  · exact h.2.le

/-- In the positive case `sphereFun` is injective on the boundary sphere of the cylinder. -/
theorem sphereFun_injOn
    (hpos : ∀ p ∈ annulus, 0 < angleLift ψ hψ p ∧ angleLift ψ hψ p < 2 * Real.pi) :
    InjOn (sphereFun ψ hψ) (sphere (0 : ℂ × ℝ) 1) := by
  intro x hx y hy hxy
  have hx2 := abs_le_one_of_mem_sphere hx
  have hy2 := abs_le_one_of_mem_sphere hy
  by_cases h1 : ‖x.1‖ = 1 <;> by_cases h2 : ‖y.1‖ = 1
  · rw [sphereFun_of_norm_eq ψ hψ x h1, sphereFun_of_norm_eq ψ hψ y h2] at hxy
    have ha : (ψ (toCircle x.1 h1, hExp x.2)).1 = (ψ (toCircle y.1 h2, hExp y.2)).1 :=
      Circle.ext (congrArg Prod.fst hxy)
    have hb : height ψ hψ (toCircle x.1 h1, x.2) = height ψ hψ (toCircle y.1 h2, y.2) :=
      congrArg Prod.snd hxy
    have hc : (ψ (toCircle x.1 h1, hExp x.2)).2 = (ψ (toCircle y.1 h2, hExp y.2)).2 := by
      rw [← hExp_height ψ hψ _ (abs_le.1 hx2).1 (abs_le.1 hx2).2,
        ← hExp_height ψ hψ _ (abs_le.1 hy2).1 (abs_le.1 hy2).2, hb]
    have hd := ψ.injective (Prod.ext ha hc)
    have hu : toCircle x.1 h1 = toCircle y.1 h2 := congrArg Prod.fst hd
    have he : hExp x.2 = hExp y.2 := congrArg Prod.snd hd
    have hfst : x.1 = y.1 := congrArg (fun u : Circle => (u : ℂ)) hu
    have hsnd : x.2 = y.2 := by
      by_cases hx1 : |x.2| = 1
      · -- then `hExp y.2 = 1` as well, and the heights give the sign
        have hx1' := abs_eq_one_iff.1 hx1
        have hy1' : y.2 = -1 ∨ y.2 = 1 := by
          rw [← hExp_eq_one_iff (abs_le.1 hy2).1 (abs_le.1 hy2).2, ← he]
          exact (hExp_eq_one_iff (abs_le.1 hx2).1 (abs_le.1 hx2).2).2 hx1'
        rcases hx1' with hx' | hx' <;> rcases hy1' with hy' | hy'
        · rw [hx', hy']
        · rw [hx', hy', height_neg_one, height_one ψ hψ hpos] at hb
          exact absurd hb (by norm_num)
        · rw [hx', hy', height_neg_one, height_one ψ hψ hpos] at hb
          exact absurd hb (by norm_num)
        · rw [hx', hy']
      · have hx1' : ¬ (x.2 = -1 ∨ x.2 = 1) := fun h => hx1 (abs_eq_one_iff.2 h)
        have hy1' : ¬ (y.2 = -1 ∨ y.2 = 1) := by
          rw [← hExp_eq_one_iff (abs_le.1 hy2).1 (abs_le.1 hy2).2, ← he,
            hExp_eq_one_iff (abs_le.1 hx2).1 (abs_le.1 hx2).2]
          exact hx1'
        push Not at hx1' hy1'
        exact hExp_injOn (lt_of_le_of_ne (abs_le.1 hx2).1 (Ne.symm hx1'.1))
          (lt_of_le_of_ne (abs_le.1 hx2).2 hx1'.2)
          (lt_of_le_of_ne (abs_le.1 hy2).1 (Ne.symm hy1'.1))
          (lt_of_le_of_ne (abs_le.1 hy2).2 hy1'.2) he
    exact Prod.ext hfst hsnd
  · rw [sphereFun_of_norm_eq ψ hψ x h1, sphereFun_of_norm_ne ψ hψ y h2] at hxy
    exfalso
    apply h2
    rw [← hxy]
    exact Circle.norm_coe _
  · rw [sphereFun_of_norm_ne ψ hψ x h1, sphereFun_of_norm_eq ψ hψ y h2] at hxy
    exfalso
    apply h1
    rw [hxy]
    exact Circle.norm_coe _
  · rwa [sphereFun_of_norm_ne ψ hψ x h1, sphereFun_of_norm_ne ψ hψ y h2] at hxy

/-- In the positive case `sphereFun` maps the boundary sphere of the cylinder onto itself. -/
theorem sphereFun_surjOn
    (hpos : ∀ p ∈ annulus, 0 < angleLift ψ hψ p ∧ angleLift ψ hψ p < 2 * Real.pi) :
    SurjOn (sphereFun ψ hψ) (sphere (0 : ℂ × ℝ) 1) (sphere (0 : ℂ × ℝ) 1) := by
  intro y hy
  have hy2 := abs_le_one_of_mem_sphere hy
  by_cases h1 : ‖y.1‖ = 1
  · by_cases h2 : |y.2| = 1
    · exact ⟨y, hy, sphereFun_of_abs_eq ψ hψ hpos y h2⟩
    · have h2' : ¬ (y.2 = -1 ∨ y.2 = 1) := fun h => h2 (abs_eq_one_iff.2 h)
      have hne : hExp y.2 ≠ 1 := fun h =>
        h2' ((hExp_eq_one_iff (abs_le.1 hy2).1 (abs_le.1 hy2).2).1 h)
      push Not at h2'
      have hy0 : -1 < y.2 := lt_of_le_of_ne (abs_le.1 hy2).1 (Ne.symm h2'.1)
      have hy1 : y.2 < 1 := lt_of_le_of_ne (abs_le.1 hy2).2 h2'.2
      obtain ⟨⟨u, v⟩, huv⟩ := ψ.surjective (toCircle y.1 h1, hExp y.2)
      have hv : v ≠ 1 := by
        rintro rfl
        rw [hψ] at huv
        exact hne (congrArg Prod.snd huv).symm
      have ht := hArg_mem v
      have ht1 : hArg v < 1 := by
        apply lt_of_le_of_ne ht.2
        intro h
        apply hv
        rw [← hExp_hArg v, h, hExp_one]
      have hxl : ((u : ℂ), hArg v) ∈ lateral :=
        ⟨Circle.norm_coe u, abs_le.2 ⟨ht.1.le, ht.2⟩⟩
      refine ⟨((u : ℂ), hArg v), (mem_sphere_iff _).2 (Or.inl hxl), ?_⟩
      rw [sphereFun_of_norm_eq ψ hψ _ (Circle.norm_coe u)]
      simp only [toCircle_coe, hExp_hArg, huv]
      refine Prod.ext rfl ?_
      simp only
      have h3 := hExp_height ψ hψ u ht.1.le ht.2
      rw [hExp_hArg, huv] at h3
      have h4 := height_mem_Ioo ψ hψ hpos u ht.1 ht1
      exact hExp_injOn h4.1 h4.2 hy0 hy1 h3
  · exact ⟨y, hy, sphereFun_of_norm_ne ψ hψ y h1⟩

/-- The self-map of the unit sphere of `ℂ × ℝ` (sup norm) given by `sphereFun`. -/
def sphereMap
    (hpos : ∀ p ∈ annulus, 0 < angleLift ψ hψ p ∧ angleLift ψ hψ p < 2 * Real.pi)
    (x : sphere (0 : ℂ × ℝ) 1) : sphere (0 : ℂ × ℝ) 1 :=
  ⟨sphereFun ψ hψ x, sphereFun_mapsTo ψ hψ hpos x.2⟩

/-- In the positive case `sphereMap` is a bijection. -/
theorem sphereMap_bijective
    (hpos : ∀ p ∈ annulus, 0 < angleLift ψ hψ p ∧ angleLift ψ hψ p < 2 * Real.pi) :
    Function.Bijective (sphereMap ψ hψ hpos) := by
  constructor
  · intro x y h
    exact Subtype.ext (sphereFun_injOn ψ hψ hpos x.2 y.2 (congrArg Subtype.val h))
  · intro y
    obtain ⟨x, hx, hxy⟩ := sphereFun_surjOn ψ hψ hpos y.2
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩

/-- In the positive case `sphereMap` is continuous. -/
theorem continuous_sphereMap
    (hpos : ∀ p ∈ annulus, 0 < angleLift ψ hψ p ∧ angleLift ψ hψ p < 2 * Real.pi) :
    Continuous (sphereMap ψ hψ hpos) :=
  Continuous.subtype_mk
    (continuousOn_iff_continuous_domRestrict.1 (continuousOn_sphereFun ψ hψ hpos)) _

/-- The homeomorphism of the boundary sphere of the cylinder `D² × [-1, 1]` (the unit sphere of
`ℂ × ℝ` for the sup norm) induced by `ψ` in the positive case. -/
def sphereHomeo
    (hpos : ∀ p ∈ annulus, 0 < angleLift ψ hψ p ∧ angleLift ψ hψ p < 2 * Real.pi) :
    sphere (0 : ℂ × ℝ) 1 ≃ₜ sphere (0 : ℂ × ℝ) 1 :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (sphereMap_bijective ψ hψ hpos))
    (continuous_sphereMap ψ hψ hpos)

/-! ### The extension to the solid cylinder and its descent to the solid torus -/

/-- The cone extension of `sphereHomeo` to the closed cylinder `D² × [-1, 1]`, the closed unit
ball of `ℂ × ℝ`. -/
def cylHomeo
    (hpos : ∀ p ∈ annulus, 0 < angleLift ψ hψ p ∧ angleLift ψ hψ p < 2 * Real.pi) :
    closedBall (0 : ℂ × ℝ) 1 ≃ₜ closedBall (0 : ℂ × ℝ) 1 :=
  Homeomorph.radialExtensionClosedBall (sphereHomeo ψ hψ hpos)

/-- On the boundary sphere the cone extension is given by `sphereFun`. -/
theorem cylHomeo_of_mem_sphere
    (hpos : ∀ p ∈ annulus, 0 < angleLift ψ hψ p ∧ angleLift ψ hψ p < 2 * Real.pi)
    (x : closedBall (0 : ℂ × ℝ) 1) (hx : (x : ℂ × ℝ) ∈ sphere (0 : ℂ × ℝ) 1) :
    (cylHomeo ψ hψ hpos x : ℂ × ℝ) = sphereFun ψ hψ x := by
  unfold cylHomeo
  rw [Homeomorph.coe_radialExtensionClosedBall]
  exact Homeomorph.radialExtension_of_mem_sphere (sphereHomeo ψ hψ hpos) ⟨x, hx⟩

/-- The cone extension fixes the two caps `D² × {±1}` pointwise. -/
theorem cylHomeo_of_abs_eq
    (hpos : ∀ p ∈ annulus, 0 < angleLift ψ hψ p ∧ angleLift ψ hψ p < 2 * Real.pi)
    (x : closedBall (0 : ℂ × ℝ) 1) (hx : |(x : ℂ × ℝ).2| = 1) :
    cylHomeo ψ hψ hpos x = x := by
  apply Subtype.ext
  have hmem : (x : ℂ × ℝ) ∈ sphere (0 : ℂ × ℝ) 1 :=
    (mem_sphere_iff _).2 (Or.inr ⟨((mem_closedBall_iff _).1 x.2).1, hx⟩)
  rw [cylHomeo_of_mem_sphere ψ hψ hpos x hmem]
  exact sphereFun_of_abs_eq ψ hψ hpos x hx

/-- The inverse of the cone extension fixes the two caps `D² × {±1}` pointwise. -/
theorem cylHomeo_symm_of_abs_eq
    (hpos : ∀ p ∈ annulus, 0 < angleLift ψ hψ p ∧ angleLift ψ hψ p < 2 * Real.pi)
    (x : closedBall (0 : ℂ × ℝ) 1) (hx : |(x : ℂ × ℝ).2| = 1) :
    (cylHomeo ψ hψ hpos).symm x = x := by
  rw [Homeomorph.symm_apply_eq]
  exact (cylHomeo_of_abs_eq ψ hψ hpos x hx).symm

/-- The quotient map from the cylinder `D² × [-1, 1]` onto the solid torus `D² × S¹`. -/
def toSolidTorus (x : closedBall (0 : ℂ × ℝ) 1) : closedBall (0 : ℂ) 1 × Circle :=
  (⟨(x : ℂ × ℝ).1, mem_closedBall_zero_iff.2 ((mem_closedBall_iff _).1 x.2).1⟩,
    hExp (x : ℂ × ℝ).2)

/-- The quotient map from the cylinder to the solid torus is continuous. -/
theorem continuous_toSolidTorus : Continuous toSolidTorus := by
  unfold toSolidTorus
  apply Continuous.prodMk
  · exact Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _
  · exact continuous_hExp.comp (continuous_snd.comp continuous_subtype_val)

/-- A section of `toSolidTorus`. -/
def ofSolidTorus (p : closedBall (0 : ℂ) 1 × Circle) : closedBall (0 : ℂ × ℝ) 1 :=
  ⟨((p.1 : ℂ), hArg p.2), (mem_closedBall_iff _).2
    ⟨mem_closedBall_zero_iff.1 p.1.2, abs_le.2 ⟨(hArg_mem p.2).1.le, (hArg_mem p.2).2⟩⟩⟩

/-- `ofSolidTorus` is a section of `toSolidTorus`. -/
@[simp] theorem toSolidTorus_ofSolidTorus (p : closedBall (0 : ℂ) 1 × Circle) :
    toSolidTorus (ofSolidTorus p) = p := by
  unfold toSolidTorus ofSolidTorus
  simp [hExp_hArg]

/-- The map from the cylinder to the solid torus is surjective. -/
theorem surjective_toSolidTorus : Function.Surjective toSolidTorus :=
  fun p => ⟨ofSolidTorus p, toSolidTorus_ofSolidTorus p⟩

/-- The map from the cylinder to the solid torus is a quotient map (a continuous surjection from a
compact space to a Hausdorff space). -/
theorem isQuotientMap_toSolidTorus : IsQuotientMap toSolidTorus :=
  (continuous_toSolidTorus.isClosedMap).isQuotientMap continuous_toSolidTorus
    surjective_toSolidTorus

/-- Two points of the cylinder with the same image in the solid torus are equal or lie on
the caps. -/
theorem eq_or_abs_eq_of_toSolidTorus_eq {x y : closedBall (0 : ℂ × ℝ) 1}
    (h : toSolidTorus x = toSolidTorus y) :
    x = y ∨ (|(x : ℂ × ℝ).2| = 1 ∧ |(y : ℂ × ℝ).2| = 1) := by
  have h1 : (x : ℂ × ℝ).1 = (y : ℂ × ℝ).1 := congrArg (fun p => (p.1 : ℂ)) h
  have h2 : hExp (x : ℂ × ℝ).2 = hExp (y : ℂ × ℝ).2 := congrArg Prod.snd h
  have hx := abs_le.1 ((mem_closedBall_iff _).1 x.2).2
  have hy := abs_le.1 ((mem_closedBall_iff _).1 y.2).2
  by_cases hx1 : |(x : ℂ × ℝ).2| = 1
  · right
    refine ⟨hx1, abs_eq_one_iff.2 ?_⟩
    rw [← hExp_eq_one_iff hy.1 hy.2, ← h2]
    exact (hExp_eq_one_iff hx.1 hx.2).2 (abs_eq_one_iff.1 hx1)
  · left
    have hx1' : ¬ ((x : ℂ × ℝ).2 = -1 ∨ (x : ℂ × ℝ).2 = 1) :=
      fun h => hx1 (abs_eq_one_iff.2 h)
    have hy1' : ¬ ((y : ℂ × ℝ).2 = -1 ∨ (y : ℂ × ℝ).2 = 1) := by
      rw [← hExp_eq_one_iff hy.1 hy.2, ← h2, hExp_eq_one_iff hx.1 hx.2]
      exact hx1'
    push Not at hx1' hy1'
    have h3 := hExp_injOn (lt_of_le_of_ne hx.1 (Ne.symm hx1'.1)) (lt_of_le_of_ne hx.2 hx1'.2)
      (lt_of_le_of_ne hy.1 (Ne.symm hy1'.1)) (lt_of_le_of_ne hy.2 hy1'.2) h2
    exact Subtype.ext (Prod.ext h1 h3)

/-- A self-map of the cylinder which fixes the caps pointwise is compatible with the quotient
map to the solid torus. -/
theorem toSolidTorus_congr {G : closedBall (0 : ℂ × ℝ) 1 → closedBall (0 : ℂ × ℝ) 1}
    (hG : ∀ x : closedBall (0 : ℂ × ℝ) 1, |(x : ℂ × ℝ).2| = 1 → G x = x)
    {x y : closedBall (0 : ℂ × ℝ) 1} (h : toSolidTorus x = toSolidTorus y) :
    toSolidTorus (G x) = toSolidTorus (G y) := by
  rcases eq_or_abs_eq_of_toSolidTorus_eq h with rfl | ⟨hx, hy⟩
  · rfl
  · rw [hG x hx, hG y hy, h]

/-- The map of the solid torus induced by a self-map of the cylinder. -/
def descend (G : closedBall (0 : ℂ × ℝ) 1 → closedBall (0 : ℂ × ℝ) 1)
    (p : closedBall (0 : ℂ) 1 × Circle) : closedBall (0 : ℂ) 1 × Circle :=
  toSolidTorus (G (ofSolidTorus p))

/-- The induced map of the solid torus is compatible with the quotient map. -/
theorem descend_toSolidTorus {G : closedBall (0 : ℂ × ℝ) 1 → closedBall (0 : ℂ × ℝ) 1}
    (hG : ∀ x : closedBall (0 : ℂ × ℝ) 1, |(x : ℂ × ℝ).2| = 1 → G x = x)
    (x : closedBall (0 : ℂ × ℝ) 1) : descend G (toSolidTorus x) = toSolidTorus (G x) :=
  toSolidTorus_congr hG (toSolidTorus_ofSolidTorus _)

/-- The map of the solid torus induced by a continuous self-map of the cylinder fixing the caps is
continuous. -/
theorem continuous_descend {G : closedBall (0 : ℂ × ℝ) 1 → closedBall (0 : ℂ × ℝ) 1}
    (hG : ∀ x : closedBall (0 : ℂ × ℝ) 1, |(x : ℂ × ℝ).2| = 1 → G x = x)
    (hc : Continuous G) : Continuous (descend G) := by
  rw [isQuotientMap_toSolidTorus.continuous_iff]
  have : descend G ∘ toSolidTorus = toSolidTorus ∘ G := funext (descend_toSolidTorus hG)
  rw [this]
  exact continuous_toSolidTorus.comp hc

/-- In the positive case, the homeomorphism of the solid torus extending `ψ`. -/
def extendPos
    (hpos : ∀ p ∈ annulus, 0 < angleLift ψ hψ p ∧ angleLift ψ hψ p < 2 * Real.pi) :
    closedBall (0 : ℂ) 1 × Circle ≃ₜ closedBall (0 : ℂ) 1 × Circle where
  toFun := descend (cylHomeo ψ hψ hpos)
  invFun := descend (cylHomeo ψ hψ hpos).symm
  left_inv p := by
    unfold descend
    have := descend_toSolidTorus (cylHomeo_symm_of_abs_eq ψ hψ hpos)
      (cylHomeo ψ hψ hpos (ofSolidTorus p))
    unfold descend at this
    rw [this]
    simp
  right_inv p := by
    unfold descend
    have := descend_toSolidTorus (cylHomeo_of_abs_eq ψ hψ hpos)
      ((cylHomeo ψ hψ hpos).symm (ofSolidTorus p))
    unfold descend at this
    rw [this]
    simp
  continuous_toFun :=
    continuous_descend (cylHomeo_of_abs_eq ψ hψ hpos) (cylHomeo ψ hψ hpos).continuous
  continuous_invFun :=
    continuous_descend (cylHomeo_symm_of_abs_eq ψ hψ hpos) (cylHomeo ψ hψ hpos).symm.continuous

/-- A point of the circle, as a point of the closed unit disc. -/
def circleToDisc (u : Circle) : closedBall (0 : ℂ) 1 :=
  ⟨(u : ℂ), mem_closedBall_zero_iff.2 u.norm_coe.le⟩

/-- In the positive case the extension restricts to `ψ` on the boundary torus. -/
theorem extendPos_apply
    (hpos : ∀ p ∈ annulus, 0 < angleLift ψ hψ p ∧ angleLift ψ hψ p < 2 * Real.pi)
    (u v : Circle) :
    extendPos ψ hψ hpos (circleToDisc u, v) = (circleToDisc (ψ (u, v)).1, (ψ (u, v)).2) := by
  have ht := hArg_mem v
  have hxl : ((u : ℂ), hArg v) ∈ lateral :=
    ⟨Circle.norm_coe u, abs_le.2 ⟨ht.1.le, ht.2⟩⟩
  have hmem : ((ofSolidTorus (circleToDisc u, v) : closedBall (0 : ℂ × ℝ) 1) : ℂ × ℝ) ∈
      sphere (0 : ℂ × ℝ) 1 := (mem_sphere_iff _).2 (Or.inl hxl)
  have h1 := cylHomeo_of_mem_sphere ψ hψ hpos (ofSolidTorus (circleToDisc u, v)) hmem
  have h2 : sphereFun ψ hψ ((u : ℂ), hArg v) =
      (((ψ (u, v)).1 : ℂ), height ψ hψ (u, hArg v)) := by
    rw [sphereFun_of_norm_eq ψ hψ _ (Circle.norm_coe u)]
    simp [hExp_hArg]
  have h3 : ((ofSolidTorus (circleToDisc u, v) : closedBall (0 : ℂ × ℝ) 1) : ℂ × ℝ) =
      ((u : ℂ), hArg v) := rfl
  rw [h3, h2] at h1
  show toSolidTorus (cylHomeo ψ hψ hpos (ofSolidTorus (circleToDisc u, v))) = _
  unfold toSolidTorus
  refine Prod.ext (Subtype.ext ?_) ?_
  · simp only [h1]
    rfl
  · simp only [h1]
    rw [hExp_height ψ hψ u ht.1.le ht.2, hExp_hArg]

/-- The section `hArg` sends `1` to the top of the cylinder. -/
theorem hArg_one : hArg 1 = 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  unfold hArg
  rw [div_eq_one_iff_eq hpi.ne']
  simp [Circle.coe_neg, Complex.arg_neg_one]

/-- In the positive case the extension fixes the meridian disc `D² × {1}` pointwise. -/
theorem extendPos_apply_one
    (hpos : ∀ p ∈ annulus, 0 < angleLift ψ hψ p ∧ angleLift ψ hψ p < 2 * Real.pi)
    (w : closedBall (0 : ℂ) 1) : extendPos ψ hψ hpos (w, 1) = (w, 1) := by
  show toSolidTorus (cylHomeo ψ hψ hpos (ofSolidTorus (w, 1))) = _
  have h : |((ofSolidTorus (w, 1) : closedBall (0 : ℂ × ℝ) 1) : ℂ × ℝ).2| = 1 := by
    show |hArg 1| = 1
    rw [hArg_one]; simp
  rw [cylHomeo_of_abs_eq ψ hψ hpos _ h, toSolidTorus_ofSolidTorus]

/-! ### The negative case, by inverting the angular coordinate -/

/-- The involution `(u, v) ↦ (u, v⁻¹)` of the torus. -/
def torusInv : Circle × Circle ≃ₜ Circle × Circle :=
  (Homeomorph.refl Circle).prodCongr (Homeomorph.inv Circle)

/-- The involution `(w, v) ↦ (w, v⁻¹)` of the solid torus. -/
def solidTorusInv : closedBall (0 : ℂ) 1 × Circle ≃ₜ closedBall (0 : ℂ) 1 × Circle :=
  (Homeomorph.refl (closedBall (0 : ℂ) 1)).prodCongr (Homeomorph.inv Circle)

include hψ in
/-- The composite of `ψ` with the involution of the torus still fixes the meridian pointwise. -/
theorem trans_torusInv_apply_one (u : Circle) : (ψ.trans torusInv) (u, 1) = (u, 1) := by
  simp [torusInv, hψ]

/-- Inverting the angular coordinate changes the sign of the lift. -/
theorem angleLiftI_trans_torusInv :
    angleLiftI (ψ.trans torusInv) (trans_torusInv_apply_one ψ hψ) = -angleLiftI ψ hψ := by
  symm
  unfold angleLiftI
  rw [Circle.isCoveringMap_exp.eq_liftHomotopy_iff']
  constructor
  · funext ⟨s, u⟩
    have h := congr_fun (Circle.isCoveringMap_exp.liftHomotopy_lifts (secondCoord ψ)
      (ContinuousMap.const Circle (0 : ℝ)) (secondCoord_zero ψ hψ)) (s, u)
    simp only [Function.comp_apply] at h
    simp only [Function.comp_apply, ContinuousMap.coe_neg, Pi.neg_apply]
    rw [Circle.exp_neg, h]
    simp [secondCoord, torusInv]
  · intro a
    have h := Circle.isCoveringMap_exp.liftHomotopy_zero (secondCoord ψ)
      (ContinuousMap.const Circle (0 : ℝ)) (secondCoord_zero ψ hψ) a
    simp only [ContinuousMap.coe_neg, Pi.neg_apply, h]
    simp

/-- Inverting the angular coordinate changes the sign of the lift (real parameter). -/
theorem angleLift_trans_torusInv (p : ℝ × Circle) :
    angleLift (ψ.trans torusInv) (trans_torusInv_apply_one ψ hψ) p = -angleLift ψ hψ p := by
  unfold angleLift
  rw [angleLiftI_trans_torusInv]
  rfl

include hψ in
/-- **Extension over the solid torus.** A homeomorphism `ψ` of the torus `S¹ × S¹` which fixes
the meridian `S¹ × {1}` pointwise extends to a homeomorphism of the solid torus `D² × S¹`,
which moreover fixes the meridian disc `D² × {1}` pointwise. -/
theorem exists_homeomorph_extension :
    ∃ Ψ : closedBall (0 : ℂ) 1 × Circle ≃ₜ closedBall (0 : ℂ) 1 × Circle,
      (∀ u v : Circle, Ψ (circleToDisc u, v) = (circleToDisc (ψ (u, v)).1, (ψ (u, v)).2)) ∧
      ∀ w : closedBall (0 : ℂ) 1, Ψ (w, 1) = (w, 1) := by
  rcases angleLift_dichotomy ψ hψ with hpos | hneg
  · exact ⟨extendPos ψ hψ hpos, extendPos_apply ψ hψ hpos, extendPos_apply_one ψ hψ hpos⟩
  · have hpos' : ∀ p ∈ annulus,
        0 < angleLift (ψ.trans torusInv) (trans_torusInv_apply_one ψ hψ) p ∧
        angleLift (ψ.trans torusInv) (trans_torusInv_apply_one ψ hψ) p < 2 * Real.pi := by
      intro p hp
      rw [angleLift_trans_torusInv ψ hψ]
      have := hneg p hp
      constructor <;> linarith [this.1, this.2]
    refine ⟨(extendPos (ψ.trans torusInv) (trans_torusInv_apply_one ψ hψ) hpos').trans
      solidTorusInv, ?_, ?_⟩
    · intro u v
      rw [Homeomorph.trans_apply, extendPos_apply]
      simp [solidTorusInv, torusInv]
    · intro w
      rw [Homeomorph.trans_apply, extendPos_apply_one]
      simp [solidTorusInv]

end SolidTorusExtension
