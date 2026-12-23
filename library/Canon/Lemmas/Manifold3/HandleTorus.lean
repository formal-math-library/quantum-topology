/-
A thickened annulus with its two boundary tori glued as a handle is the three-torus.
-/
import Canon.Lemmas.Manifold3.TwoHoleFilling
import Canon.Lemmas.Topology.CompactQuotient
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# A handle without boundary

The Möbius map carries the sphere with two holes, about `s` and `-s`, onto the round annulus
`r ≤ |w| ≤ 1/r`, `r = 8 (s - focus)`. When the point `s + v/8` of the first hole's circle is
glued to the point `-s + v⁻¹/8` of the second, the product with the circle becomes the
three-torus: the Möbius transformations of the circle with real parameter join the two
parametrisations.

* `Manifold3.TwoHoleFilling.handleMap`: the homeomorphism `[0, 1] × S¹ → RoundAnn r`.
* `Manifold3.TwoHoleFilling.nonempty_homeomorph_threeTorus`: the glued space is the three-torus.
-/

namespace Manifold3.TwoHoleFilling

open Set Metric Topology unitInterval

variable {s : ℝ} (hs : 0 < s) (hs2 : s ^ 2 = 33 / 64)

/-- The Möbius transformation `z ↦ (z + d) / (1 + d z)` with real parameter `d`. -/
noncomputable def realMoebius (d : ℝ) (z : ℂ) : ℂ := (z + d) / (1 + d * z)

/-- The denominator of `realMoebius d` does not vanish on the circle for `|d| < 1`. -/
theorem one_add_mul_ne_zero {d : ℝ} (hd : |d| < 1) (v : Circle) : (1 : ℂ) + d * v ≠ 0 := by
  intro h
  have h1 : ‖(d : ℂ) * v‖ = 1 := by
    rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one]
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs] at h1
  linarith

/-- For `|d| < 1` the map `realMoebius d` carries the circle to itself. -/
theorem norm_realMoebius {d : ℝ} (hd : |d| < 1) (v : Circle) : ‖realMoebius d v‖ = 1 := by
  have h : (starRingEnd ℂ) ((v : ℂ) + d) * v = 1 + d * v := by
    rw [map_add, Complex.conj_ofReal, add_mul, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul,
      inv_mul_cancel, Circle.coe_one]
  have h2 : ‖(v : ℂ) + d‖ = ‖(1 : ℂ) + d * v‖ := by
    rw [← h, norm_mul, Complex.norm_conj, Circle.norm_coe, mul_one]
  rw [realMoebius, norm_div, h2, div_self (norm_ne_zero_iff.2 (one_add_mul_ne_zero hd v))]

/-- `realMoebius d` undoes `realMoebius (-d)` on the circle. -/
theorem realMoebius_realMoebius_neg {d : ℝ} (hd : |d| < 1) (z : Circle) :
    realMoebius d (realMoebius (-d) z) = z := by
  have hden : (1 : ℂ) + -(d : ℂ) * z ≠ 0 := by
    have := one_add_mul_ne_zero (d := -d) (by rwa [abs_neg]) z
    rwa [Complex.ofReal_neg] at this
  have h6 : (1 : ℂ) - (d : ℂ) * d ≠ 0 := by
    intro h0
    have h7 : (1 : ℝ) - d * d = 0 := by exact_mod_cast h0
    have h8 := abs_lt.1 hd
    nlinarith
  rw [realMoebius, realMoebius, Complex.ofReal_neg]
  generalize (z : ℂ) = w at hden ⊢
  have e1 : (w + -(d : ℂ)) / (1 + -(d : ℂ) * w) + d =
      w * (1 - (d : ℂ) * d) / (1 + -(d : ℂ) * w) := by
    rw [eq_div_iff hden, add_mul, div_mul_cancel₀ _ hden]
    ring
  have e2 : (1 : ℂ) + d * ((w + -(d : ℂ)) / (1 + -(d : ℂ) * w)) =
      (1 - (d : ℂ) * d) / (1 + -(d : ℂ) * w) := by
    rw [eq_div_iff hden, add_mul, mul_assoc, div_mul_cancel₀ _ hden]
    ring
  rw [e1, e2, div_div_div_cancel_right₀ hden, mul_div_cancel_right₀ _ h6]

include hs hs2 in
/-- The parameter `r (1 - 2 τ)` of the interpolation lies in the open interval `(-1, 1)`. -/
theorem abs_param_lt (τ : I) : |8 * (s - focus) * (1 - 2 * (τ : ℝ))| < 1 := by
  obtain ⟨h1, h2⟩ := radius_pos_lt hs hs2
  obtain ⟨h3, h4⟩ := τ.2
  rw [abs_lt]
  constructor <;> nlinarith

/-- The point of the plane over `(τ, v)`: the norm is `(1 - τ) r + τ / r`, the direction is the
image of `v` under an interpolating Möbius transformation, turned by the angle `π τ`. -/
noncomputable def handlePoint (r : ℝ) (x : I × Circle) : ℂ :=
  (((1 - (x.1 : ℝ)) * r + (x.1 : ℝ) / r : ℝ) : ℂ) *
    ((Circle.exp (Real.pi * x.1) : Circle) : ℂ) * realMoebius (r * (1 - 2 * (x.1 : ℝ))) x.2

include hs hs2 in
/-- The norm of `handlePoint`. -/
theorem norm_handlePoint (x : I × Circle) :
    ‖handlePoint (8 * (s - focus)) x‖ =
      (1 - (x.1 : ℝ)) * (8 * (s - focus)) + (x.1 : ℝ) / (8 * (s - focus)) := by
  obtain ⟨h1, h2⟩ := radius_pos_lt hs hs2
  obtain ⟨h3, h4⟩ := x.1.2
  have h5 : 0 ≤ (1 - (x.1 : ℝ)) * (8 * (s - focus)) := mul_nonneg (by linarith) h1.le
  have h6 : 0 ≤ (x.1 : ℝ) / (8 * (s - focus)) := div_nonneg h3 h1.le
  rw [handlePoint, norm_mul, norm_mul, norm_realMoebius (abs_param_lt hs hs2 x.1),
    Circle.norm_coe, mul_one, mul_one, Complex.norm_real, Real.norm_of_nonneg (add_nonneg h5 h6)]

include hs hs2 in
/-- `handlePoint` lands in the round annulus. -/
theorem handlePoint_mem (x : I × Circle) :
    handlePoint (8 * (s - focus)) x ∈ RoundAnn (8 * (s - focus)) := by
  obtain ⟨h1, h2⟩ := radius_pos_lt hs hs2
  obtain ⟨h3, h4⟩ := x.1.2
  rw [mem_roundAnn h1, norm_handlePoint hs hs2]
  set r := 8 * (s - focus) with hr
  have hr1 : r ≤ 1 / r := by rw [le_div_iff₀ h1]; nlinarith
  refine ⟨?_, ?_⟩
  · have : (x.1 : ℝ) * r ≤ (x.1 : ℝ) / r := by
      rw [← mul_one_div (x.1 : ℝ) r]
      exact mul_le_mul_of_nonneg_left hr1 h3
    nlinarith
  · have e : r * ((x.1 : ℝ) / r) = x.1 := mul_div_cancel₀ _ h1.ne'
    have h5 : r * ((1 - (x.1 : ℝ)) * r) ≤ 1 - x.1 := by
      have : r * r ≤ 1 := by nlinarith
      nlinarith
    rw [mul_add, e]
    linarith

/-- The homeomorphism from `[0, 1] × S¹` onto the round annulus that matches the two glued
circles. -/
noncomputable def handleMap (x : I × Circle) : RoundAnn (8 * (s - focus)) :=
  ⟨handlePoint (8 * (s - focus)) x, handlePoint_mem hs hs2 x⟩

/-- `handleMap` is continuous. -/
theorem continuous_handleMap : Continuous (handleMap hs hs2) := by
  refine Continuous.subtype_mk ?_ _
  refine Continuous.mul (Continuous.mul ?_ ?_) ?_
  · exact Complex.continuous_ofReal.comp (by fun_prop)
  · exact continuous_subtype_val.comp (Circle.exp.continuous.comp (by fun_prop))
  · refine Continuous.div ?_ ?_ fun x => one_add_mul_ne_zero (abs_param_lt hs hs2 x.1) x.2
    · exact (continuous_subtype_val.comp continuous_snd).add
        (Complex.continuous_ofReal.comp (by fun_prop))
    · exact continuous_const.add ((Complex.continuous_ofReal.comp (by fun_prop)).mul
        (continuous_subtype_val.comp continuous_snd))

/-- `handleMap` is injective. -/
theorem handleMap_injective : Function.Injective (handleMap hs hs2) := by
  obtain ⟨h1, h2⟩ := radius_pos_lt hs hs2
  rintro ⟨τ, v⟩ ⟨τ', v'⟩ h
  have hp : handlePoint (8 * (s - focus)) (τ, v) = handlePoint (8 * (s - focus)) (τ', v') :=
    congrArg Subtype.val h
  have hn := congrArg norm hp
  rw [norm_handlePoint hs hs2, norm_handlePoint hs hs2] at hn
  set r := 8 * (s - focus) with hr
  have hne : 1 / r - r ≠ 0 := by
    have : 1 < 1 / r := by rw [lt_div_iff₀ h1]; linarith
    linarith
  have hττ : (τ : ℝ) = τ' := by
    have e : ∀ t : ℝ, (1 - t) * r + t / r = r + t * (1 / r - r) := fun t => by ring
    rw [e, e] at hn
    exact mul_right_cancel₀ hne (add_left_cancel hn)
  obtain rfl : τ = τ' := Subtype.ext hττ
  have hd := abs_param_lt hs hs2 τ
  rw [← hr] at hd
  have hpos : 0 < (1 - (τ : ℝ)) * r + (τ : ℝ) / r := by
    obtain ⟨h3, h4⟩ := τ.2
    rcases h3.eq_or_lt with h0 | h0
    · rw [← h0]
      simpa using h1
    · have : 0 < (τ : ℝ) / r := div_pos h0 h1
      nlinarith
  have hfac : (((1 - (τ : ℝ)) * r + (τ : ℝ) / r : ℝ) : ℂ) *
      ((Circle.exp (Real.pi * τ) : Circle) : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 hpos.ne') (Circle.coe_ne_zero _)
  have hm := mul_left_cancel₀ hfac hp
  set d := r * (1 - 2 * (τ : ℝ)) with hdef
  rw [realMoebius, realMoebius, div_eq_div_iff (one_add_mul_ne_zero hd v)
    (one_add_mul_ne_zero hd v')] at hm
  have h5 : ((1 : ℂ) - (d : ℂ) * d) * ((v : ℂ) - v') = 0 := by linear_combination hm
  have h6 : (1 : ℂ) - (d : ℂ) * d ≠ 0 := by
    intro h0
    have h7 : (1 : ℝ) - d * d = 0 := by exact_mod_cast h0
    have h8 := abs_lt.1 hd
    nlinarith
  have hv : v = v' := Circle.ext (sub_eq_zero.1 ((mul_eq_zero.1 h5).resolve_left h6))
  rw [hv]

/-- `handleMap` is surjective. -/
theorem handleMap_surjective : Function.Surjective (handleMap hs hs2) := by
  obtain ⟨h1, h2⟩ := radius_pos_lt hs hs2
  rintro ⟨w, hw⟩
  rw [mem_roundAnn h1] at hw
  set r := 8 * (s - focus) with hr
  have hlt : 0 < 1 / r - r := by
    have : 1 < 1 / r := by rw [lt_div_iff₀ h1]; linarith
    linarith
  have hn : ‖w‖ ≤ 1 / r := by rw [le_div_iff₀ h1]; linarith
  let τ : I := ⟨(‖w‖ - r) / (1 / r - r),
    div_nonneg (by linarith) hlt.le, by rw [div_le_one hlt]; linarith⟩
  have hτ : (1 - (τ : ℝ)) * r + (τ : ℝ) / r = ‖w‖ := by
    have e : (1 - (τ : ℝ)) * r + (τ : ℝ) / r = r + (τ : ℝ) * (1 / r - r) := by ring
    rw [e]
    show r + (‖w‖ - r) / (1 / r - r) * (1 / r - r) = ‖w‖
    rw [div_mul_cancel₀ _ hlt.ne']
    ring
  have hd := abs_param_lt hs hs2 τ
  rw [← hr] at hd
  set d := r * (1 - 2 * (τ : ℝ)) with hdef
  have hw0 : w ≠ 0 := fun h0 => by rw [h0, norm_zero] at hw; linarith
  have hW : ‖w / (‖w‖ : ℂ) / ((Circle.exp (Real.pi * τ) : Circle) : ℂ)‖ = 1 := by
    rw [norm_div, norm_div, Circle.norm_coe, div_one, Complex.norm_real, norm_norm,
      div_self (norm_ne_zero_iff.2 hw0)]
  let W : Circle := ⟨_, mem_sphere_zero_iff_norm.2 hW⟩
  have hd' : |-d| < 1 := by rwa [abs_neg]
  let v : Circle := ⟨realMoebius (-d) W, mem_sphere_zero_iff_norm.2 (norm_realMoebius hd' W)⟩
  refine ⟨(τ, v), Subtype.ext ?_⟩
  have hden : (1 : ℂ) + (-(d : ℂ)) * W ≠ 0 := by
    have := one_add_mul_ne_zero hd' W
    rwa [Complex.ofReal_neg] at this
  have hv : realMoebius d v = W := realMoebius_realMoebius_neg hd W
  show handlePoint r (τ, v) = w
  rw [handlePoint, ← hdef, hv, hτ]
  show (‖w‖ : ℂ) * ((Circle.exp (Real.pi * τ) : Circle) : ℂ) *
    (w / (‖w‖ : ℂ) / ((Circle.exp (Real.pi * τ) : Circle) : ℂ)) = w
  have hne : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw0)
  field_simp

/-- At `τ = 0` the map `handleMap` is the Möbius map on the circle about `s`. -/
theorem coe_handleMap_zero (v : Circle) :
    (handleMap hs hs2 (0, v) : ℂ) = mob focus ((s : ℂ) + (1 / 8 : ℂ) * v) := by
  obtain ⟨h1, h2⟩ := radius_pos_lt hs hs2
  have hk : (8 * (s - focus)) * (8 * (s + focus)) = 1 := by nlinarith [focus_sq]
  have hr1 : |8 * (s - focus)| < 1 := by rw [abs_of_pos h1]; linarith
  have hden := one_add_mul_ne_zero hr1 v
  show handlePoint _ (0, v) = _
  simp only [handlePoint, Set.Icc.coe_zero, sub_zero, one_mul, zero_div, add_zero, mul_zero,
    Circle.exp_zero, Circle.coe_one, mul_one, realMoebius]
  generalize hr : 8 * (s - focus) = r at hk h1 hden
  generalize hR : 8 * (s + focus) = R at hk
  have hkc : (r : ℂ) * R = 1 := by exact_mod_cast hk
  have hr' : (8 : ℂ) * ((s : ℂ) - focus) = r := by exact_mod_cast hr
  have hR' : (8 : ℂ) * ((s : ℂ) + focus) = R := by exact_mod_cast hR
  have e1 : (s : ℂ) + 1 / 8 * v - focus = ((r : ℂ) + v) / 8 := by rw [← hr']; ring
  have e2 : (s : ℂ) + 1 / 8 * v + focus = ((R : ℂ) + v) / 8 := by rw [← hR']; ring
  have e3 : (1 : ℂ) + r * v = r * ((R : ℂ) + v) := by linear_combination -hkc
  rw [mob, e1, e2, e3, div_div_div_cancel_right₀ (by norm_num), mul_div_assoc',
    mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 h1.ne'), add_comm (v : ℂ)]

/-- At `τ = 1` the map `handleMap` is the Möbius map on the circle about `-s`, run backwards. -/
theorem coe_handleMap_one (v : Circle) :
    (handleMap hs hs2 (1, v) : ℂ) =
      mob focus (-(s : ℂ) + (1 / 8 : ℂ) * ((v⁻¹ : Circle) : ℂ)) := by
  obtain ⟨h1, h2⟩ := radius_pos_lt hs hs2
  have hk : (8 * (s - focus)) * (8 * (s + focus)) = 1 := by nlinarith [focus_sq]
  have hr1 : |-(8 * (s - focus))| < 1 := by rw [abs_neg, abs_of_pos h1]; linarith
  have hden := one_add_mul_ne_zero hr1 v
  have hpi : ((Circle.exp (Real.pi * 1) : Circle) : ℂ) = -1 := by
    rw [mul_one, Circle.coe_exp, Complex.exp_pi_mul_I]
  show handlePoint _ (1, v) = _
  simp only [handlePoint, Set.Icc.coe_one, sub_self, zero_mul, zero_add, hpi, realMoebius]
  rw [show (8 * (s - focus)) * (1 - 2 * 1) = -(8 * (s - focus)) by ring]
  generalize hr : 8 * (s - focus) = r at hk h1 hden
  generalize hR : 8 * (s + focus) = R at hk
  have hkc : (r : ℂ) * R = 1 := by exact_mod_cast hk
  have hr' : (8 : ℂ) * ((s : ℂ) - focus) = r := by exact_mod_cast hr
  have hR' : (8 : ℂ) * ((s : ℂ) + focus) = R := by exact_mod_cast hR
  have hv : (v : ℂ) ≠ 0 := Circle.coe_ne_zero v
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h1.ne'
  have e1 : -(s : ℂ) + 1 / 8 * (v : ℂ)⁻¹ - focus = (1 - (R : ℂ) * v) / (8 * v) := by
    rw [← hR']; field_simp; ring
  have e2 : -(s : ℂ) + 1 / 8 * (v : ℂ)⁻¹ + focus = (1 - (r : ℂ) * v) / (8 * v) := by
    rw [← hr']; field_simp; ring
  rw [mob, Circle.coe_inv, e1, e2,
    div_div_div_cancel_right₀ (mul_ne_zero (by norm_num) hv)]
  push_cast at hden ⊢
  rw [show (1 : ℂ) + -(r : ℂ) * v = 1 - r * v by ring] at hden ⊢
  rw [mul_div_assoc', div_eq_div_iff hden hden]
  field_simp
  linear_combination (v : ℂ) * hkc

include hs hs2 in
/-- A space obtained from `RoundAnn r × S¹`, `r = 8 (s - focus)`, by identifying the images of
`(s + v/8, t)` and `(-s + v⁻¹/8, t)` under the Möbius map is the three-torus. -/
theorem nonempty_homeomorph_threeTorus {Z : Type*} [TopologicalSpace Z]
    {f : RoundAnn (8 * (s - focus)) × Circle → Z} (hf : IsQuotientMap f)
    (hker : ∀ y y', f y = f y' ↔ y = y' ∨ ∃ v t : Circle,
      (y = (handleMap hs hs2 (0, v), t) ∧ y' = (handleMap hs hs2 (1, v), t)) ∨
        (y = (handleMap hs hs2 (1, v), t) ∧ y' = (handleMap hs hs2 (0, v), t))) :
    Nonempty (Circle × Circle × Circle ≃ₜ Z) := by
  have : CompactSpace (RoundAnn (8 * (s - focus))) :=
    isCompact_iff_compactSpace.mp ((isCompact_closedBall (0 : ℂ) _).diff isOpen_ball)
  let Φ : (I × Circle) × Circle ≃ₜ RoundAnn (8 * (s - focus)) × Circle :=
    (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective (handleMap hs hs2)
      ⟨handleMap_injective hs hs2, handleMap_surjective hs hs2⟩)
        (continuous_handleMap hs hs2)).prodCongr (Homeomorph.refl Circle)
  have hΦ : ∀ x, Φ x = (handleMap hs hs2 x.1, x.2) := fun x => rfl
  let q : (I × Circle) × Circle → Circle × Circle × Circle :=
    fun x => (Circle.exp (2 * Real.pi * x.1.1), x.1.2, x.2)
  have hqc : Continuous q := by fun_prop
  have hqs : Function.Surjective q := by
    rintro ⟨a, b, c⟩
    obtain ⟨θ, hθ, rfl⟩ : ∃ θ : ℝ, θ ∈ Ico (0 : ℝ) (0 + 2 * Real.pi) ∧ Circle.exp θ = a := by
      refine ⟨toIcoMod Real.two_pi_pos 0 (Complex.arg a), toIcoMod_mem_Ico _ _ _, ?_⟩
      rw [toIcoMod, Circle.periodic_exp.sub_zsmul_eq, Circle.exp_arg]
    refine ⟨((⟨θ / (2 * Real.pi), div_nonneg hθ.1 (by positivity), ?_⟩, b), c), ?_⟩
    · rw [div_le_one (by positivity)]
      linarith [hθ.2]
    · show (Circle.exp (2 * Real.pi * (θ / (2 * Real.pi))), b, c) = _
      rw [mul_div_cancel₀ _ (by positivity)]
  have hq : IsQuotientMap q := IsQuotientMap.of_compact_t2 hqc hqs
  have hexp : ∀ τ τ' : I, Circle.exp (2 * Real.pi * τ) = Circle.exp (2 * Real.pi * τ') ↔
      τ = τ' ∨ (τ = 0 ∧ τ' = 1) ∨ (τ = 1 ∧ τ' = 0) := by
    intro τ τ'
    constructor
    · intro h
      rw [Circle.exp_eq_exp] at h
      obtain ⟨m, hm⟩ := h
      have hm' : (τ : ℝ) = τ' + m := by
        have : (2 * Real.pi) * (τ : ℝ) = (2 * Real.pi) * ((τ' : ℝ) + m) := by linarith
        exact mul_left_cancel₀ (by positivity) this
      obtain ⟨h1, h2⟩ := τ.2
      obtain ⟨h3, h4⟩ := τ'.2
      have hm1 : ((-1 : ℤ) : ℝ) ≤ m := by push_cast; linarith
      have hm2 : (m : ℝ) ≤ ((1 : ℤ) : ℝ) := by push_cast; linarith
      have hm1' : -1 ≤ m := by exact_mod_cast hm1
      have hm2' : m ≤ 1 := by exact_mod_cast hm2
      interval_cases m
      · push_cast at hm'
        exact Or.inr (Or.inl ⟨Subtype.ext (by push_cast; linarith),
          Subtype.ext (by push_cast; linarith)⟩)
      · push_cast at hm'
        exact Or.inl (Subtype.ext (by linarith))
      · push_cast at hm'
        exact Or.inr (Or.inr ⟨Subtype.ext (by push_cast; linarith),
          Subtype.ext (by push_cast; linarith)⟩)
    · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  refine ⟨(IsQuotientMap.homeomorphOfKerEq (f := q) (g := f ∘ Φ) hq (hf.comp Φ.isQuotientMap)
    fun x x' => ?_)⟩
  obtain ⟨⟨τ, v⟩, t⟩ := x
  obtain ⟨⟨τ', v'⟩, t'⟩ := x'
  show q _ = q _ ↔ f (Φ _) = f (Φ _)
  rw [hker, hΦ, hΦ]
  simp only [q, Prod.mk.injEq, (handleMap_injective hs hs2).eq_iff, hexp]
  constructor
  · rintro ⟨h | ⟨h, h'⟩ | ⟨h, h'⟩, rfl, rfl⟩
    · exact Or.inl ⟨⟨h, rfl⟩, rfl⟩
    · exact Or.inr ⟨v, t, Or.inl ⟨⟨⟨h, rfl⟩, rfl⟩, ⟨h', rfl⟩, rfl⟩⟩
    · exact Or.inr ⟨v, t, Or.inr ⟨⟨⟨h, rfl⟩, rfl⟩, ⟨h', rfl⟩, rfl⟩⟩
  · rintro (⟨⟨h, rfl⟩, rfl⟩ | ⟨w, u, ⟨⟨⟨h, rfl⟩, rfl⟩, ⟨h', rfl⟩, rfl⟩ |
      ⟨⟨⟨h, rfl⟩, rfl⟩, ⟨h', rfl⟩, rfl⟩⟩)
    · exact ⟨Or.inl h, rfl, rfl⟩
    · exact ⟨Or.inr (Or.inl ⟨h, h'⟩), rfl, rfl⟩
    · exact ⟨Or.inr (Or.inr ⟨h, h'⟩), rfl, rfl⟩

end Manifold3.TwoHoleFilling
