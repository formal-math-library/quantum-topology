/-
A longitude of the thickened torus under meridians: coherently over-linked when the meridians run
the same way, and not when two of them run in opposite directions.
-/
import Canon.Lemmas.Virtual.Winding
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# A longitude under meridians of the torus

Two computations with the property `Virtual.IsCoherentlyOverLinked` on the thickened torus
`(S¹ × S¹) × [0, 1]`.  The longitude `t ↦ (1, e^{it})` lies at the level one third, and meridians
`t ↦ (e^{±it}, c)` lie at the level two thirds, so each meridian passes once over the longitude.

## Main results

* `Virtual.windsAlong_one_sub_two_exp`: the function `1 - 2 e^{it}` turns once around the origin.
* `Virtual.isCoherentlyOverLinked_of_meridians_over_longitude`: if all the meridians run in the
  positive direction, the family is coherently over-linked; the map is `1 - 3 s z` at the point
  `((z, w), s)`.
* `Virtual.not_isCoherentlyOverLinked_of_opposite_meridians`: if one meridian runs in the positive
  direction and another in the negative direction, the family is not coherently over-linked: the
  two meridians are homotopic in the complement of the longitude, and the longitude can be lowered
  to the lower boundary under any other curve.
-/

open Set

namespace Virtual

/-- A function which is `1 - 2 e^{it}` at the point of parameter `t` of a curve turns once around
the origin along the curve. -/
theorem windsAlong_one_sub_two_exp {X : Type*} {f : X → ℂ} {γ : ℝ → X}
    (h : ∀ t : ℝ, f (γ t) = 1 - 2 * Complex.exp (t * Complex.I)) : WindsAlong f γ 1 := by
  have hre : ∀ t : ℝ, (2 - Complex.exp (-(t * Complex.I))).re = 2 - Real.cos t := by
    intro t
    have h9 : -(↑t * Complex.I) = ((-t : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [Complex.sub_re, h9, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    simp
  have hslit : ∀ t : ℝ, 2 - Complex.exp (-(t * Complex.I)) ∈ Complex.slitPlane := by
    intro t
    refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
    rw [hre]
    linarith [Real.cos_le_one t]
  refine ⟨fun t => (t + Real.pi) * Complex.I + Complex.log (2 - Complex.exp (-(t * Complex.I))),
    ?_, fun t => ?_, ?_⟩
  · refine Continuous.add (by fun_prop) ?_
    exact Continuous.clog (by fun_prop) hslit
  · rw [h t, Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero (hslit t))]
    have h1 : Complex.exp ((↑t + ↑Real.pi) * Complex.I) = -Complex.exp (t * Complex.I) := by
      rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
      ring
    have hE : Complex.exp (t * Complex.I) * Complex.exp (-(t * Complex.I)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rw [h1]
    linear_combination (-1 : ℂ) * hE
  · have h2 : Complex.exp (-(((2 * Real.pi : ℝ) : ℂ) * Complex.I)) = 1 := by
      rw [← neg_mul]
      have : -((2 * Real.pi : ℝ) : ℂ) * Complex.I = ((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    simp only
    rw [h2]
    simp
    ring

/-- On the thickened torus, a longitude at the level one third under meridians at the level two
thirds which all run in the positive direction is coherently over-linked: the map `1 - 3 s z` of
the point `((z, w), s)` vanishes on the longitude only, is `1` on the lower boundary, and turns
once along each meridian. -/
theorem isCoherentlyOverLinked_of_meridians_over_longitude {ι : Type*}
    {L : ι → ℝ → (Circle × Circle) × unitInterval} {a b : unitInterval} (ha : (a : ℝ) = 1 / 3)
    (hb : (b : ℝ) = 2 / 3) (i₀ : ι) (h₀ : ∀ t, L i₀ t = ((1, Circle.exp t), a))
    (h : ∀ j, j ≠ i₀ → ∃ c : Circle, ∀ t, L j t = ((Circle.exp t, c), b)) :
    IsCoherentlyOverLinked L := by
  refine ⟨i₀, fun p => 1 - 3 * ((p.2 : ℝ) : ℂ) * (p.1.1 : ℂ), ?_, ?_, ?_, ?_⟩
  · exact Continuous.continuousOn (by fun_prop)
  · intro p hp h0
    apply hp
    have h1 : 3 * ((p.2 : ℝ) : ℂ) * (p.1.1 : ℂ) = 1 := by linear_combination -h0
    have h2 : ‖(3 : ℂ) * ((p.2 : ℝ) : ℂ) * (p.1.1 : ℂ)‖ = 1 := by rw [h1, norm_one]
    have h3 : (0 : ℝ) ≤ p.2 := p.2.2.1
    have h5 : (p.2 : ℝ) = 1 / 3 := by
      rw [norm_mul, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg h3] at h2
      simp at h2
      linarith
    have h6 : (p.1.1 : ℂ) = 1 := by
      rw [h5] at h1
      push_cast at h1
      linear_combination h1
    refine ⟨Complex.arg (p.1.2 : ℂ), ?_⟩
    rw [h₀]
    refine Prod.ext (Prod.ext (Circle.ext h6.symm) (Circle.exp_arg p.1.2)) (Subtype.ext ?_)
    rw [h5]
    exact ha
  · intro x
    simp
  · intro j hj
    obtain ⟨c, hc⟩ := h j hj
    refine windsAlong_one_sub_two_exp fun t => ?_
    rw [hc]
    simp only [hb, Circle.coe_exp]
    push_cast
    ring

/-- On the thickened torus, a longitude at a level `a` under curves above that level, of which
one is a meridian run in the positive direction and another a meridian run in the negative
direction, both at a level `b`, is not coherently over-linked.  If the chosen curve is the
longitude, the two meridians are homotopic in its complement, so a map turns once along the one
and minus once along the other; if it is another curve, the longitude can be lowered to the lower
boundary without meeting it, so a map turns zero times along the longitude. -/
theorem not_isCoherentlyOverLinked_of_opposite_meridians {ι : Type*}
    {L : ι → ℝ → (Circle × Circle) × unitInterval} {a b : unitInterval} (hab : a < b)
    {i₀ j₁ j₂ : ι} (h01 : j₁ ≠ i₀) (h02 : j₂ ≠ i₀) {c₁ c₂ : Circle}
    (h₀ : ∀ t, L i₀ t = ((1, Circle.exp t), a)) (habove : ∀ j, j ≠ i₀ → ∀ t, a < (L j t).2)
    (h₁ : ∀ t, L j₁ t = ((Circle.exp t, c₁), b))
    (h₂ : ∀ t, L j₂ t = ((Circle.exp (-t), c₂), b)) : ¬ IsCoherentlyOverLinked L := by
  rintro ⟨i, f, hf, hf0, hf1, hw⟩
  by_cases hi : i = i₀
  · subst hi
    -- the two meridians are homotopic at the level `b`
    have hw₁ := hw j₁ h01
    have hw₂ := hw j₂ h02
    set θ : ℝ := Complex.arg ((c₁⁻¹ * c₂ : Circle) : ℂ) with hθ
    set m : unitInterval × ℝ → (Circle × Circle) × unitInterval :=
      fun p => ((Circle.exp p.2, c₁ * Circle.exp ((p.1 : ℝ) * θ)), b) with hm
    have hmc : Continuous m := by
      refine Continuous.prodMk (Continuous.prodMk ?_ ?_) continuous_const
      · exact Circle.exp.continuous.comp continuous_snd
      · exact continuous_const.mul (Circle.exp.continuous.comp
          ((continuous_subtype_val.comp continuous_fst).mul continuous_const))
    have hmU : ∀ p, m p ∈ (Set.range (L i))ᶜ := by
      rintro p ⟨t, ht⟩
      rw [h₀] at ht
      exact hab.ne (congrArg Prod.snd ht)
    have hper : ∀ u, f (m (u, 2 * Real.pi)) = f (m (u, 0)) := by
      intro u
      simp only [hm]
      rw [Circle.exp_two_pi, Circle.exp_zero]
    have h0 : (fun t => m (0, t)) = L j₁ := by
      funext t
      simp only [hm]
      rw [h₁]
      simp
    have h1 : (fun t => m (1, t)) = fun t => L j₂ (-t) := by
      funext t
      simp only [hm]
      rw [h₂, neg_neg]
      have : c₁ * Circle.exp ((((1 : unitInterval) : ℝ)) * θ) = c₂ := by
        rw [Set.Icc.coe_one, one_mul, hθ, Circle.exp_arg]
        simp
      rw [this]
    have h3 : WindsAlong f (fun t => m (1, t)) 1 :=
      WindsAlong.of_homotopy (f := f) (m := m) (hf.comp_continuous hmc hmU)
        (fun q => hf0 _ (hmU q)) hper (h0 ▸ hw₁)
    have hper₂ : Function.Periodic (L j₂) (2 * Real.pi) := by
      intro t
      rw [h₂, h₂, neg_add, Circle.exp_add, Circle.exp_neg (2 * Real.pi), Circle.exp_two_pi]
      simp
    have h4 : WindsAlong f (fun t => L j₂ (-t)) (-1) := hw₂.comp_neg hper₂
    rw [h1] at h3
    exact absurd (h3.unique h4) (by norm_num)
  · -- the longitude is lowered to the lower boundary
    have hw₀ := hw i₀ (Ne.symm hi)
    have hγ : Continuous (L i₀) := by
      have : L i₀ = fun t => (((1 : Circle), Circle.exp t), a) := funext h₀
      rw [this]
      exact (continuous_const.prodMk Circle.exp.continuous).prodMk continuous_const
    have hper₀ : Function.Periodic (L i₀) (2 * Real.pi) := by
      intro t
      rw [h₀, h₀, Circle.exp_add, Circle.exp_two_pi, mul_one]
    have h3 : WindsAlong f (L i₀) 0 := by
      refine windsAlong_zero_of_lowered hf hf0 hf1 hγ hper₀ fun t s hs => ?_
      rintro ⟨t', ht'⟩
      have h5 : (L i t').2 = s := congrArg Prod.snd ht'
      have h6 := habove i hi t'
      rw [h5] at h6
      rw [h₀] at hs
      exact absurd hs (not_le.2 h6)
    exact absurd (hw₀.unique h3) (by norm_num)

end Virtual
