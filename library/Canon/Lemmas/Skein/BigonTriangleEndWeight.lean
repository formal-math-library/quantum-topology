/-
The bigon without a point of its right edge: a gauge of the ends over its three boundary edges,
and the gauged end weights of two parallel arcs and of the right cap.
-/
import Canon.Lemmas.Skein.BigonTriangleExchange
import Canon.Lemmas.Skein.ThreeEdges

/-!
# A gauge of the ends of the bigon without a point of its right edge

The strip `[0, 1] × ℝ` without the point `(1, 1/2)` has three boundary edges: the left edge
`x = 0`, the lower right edge `x = 1`, `y < 1/2` and the upper right edge `x = 1`, `y > 1/2`.
The gauge `Skein.BigonTriangle.gauge s s₀ s₁` places the ends over the lower right edge below the
ends over the left edge and these below the ends over the upper right edge, keeping the order of
the heights over each edge, and gives the signs `s`, `s₀`, `s₁` to the left, the lower right and
the upper right edge.

For this gauge the gauged end weight of two parallel arcs across the strip, one ending on each
right edge, changes its sign when the heights of the two left ends are exchanged, and for
suitable signs of the edges it is a unit; so is the gauged end weight of the right cap.  Over a
ring with `3 = 0` and for a unit `r` with `r² = -1` the gauged end weight is a linear form on the
stated skein module, so none of these classes vanishes and the two orders of the left ends give
different classes.

## Main definitions and statements

* `Skein.BigonTriangle.gauge s s₀ s₁`: the gauge.
* `Skein.BigonTriangle.gaugedEndWeight_pairTangle`,
  `Skein.BigonTriangle.gaugedEndWeight_rightCapTangle`: the gauged end weights of two parallel
  arcs and of the right cap.
* `Skein.BigonTriangle.edgeWeight s s₀ s₁`: the linear form on the stated skein module;
  `Skein.BigonTriangle.edgeWeight_mk_pairTangle`,
  `Skein.BigonTriangle.edgeWeight_mk_rightCapTangle`: its values.
* `Skein.BigonTriangle.mk_pairTangle_ne_zero`, `Skein.BigonTriangle.mk_rightCapTangle_ne_zero`:
  the classes of two parallel arcs and of the right cap are not zero, whatever the states.
* `Skein.BigonTriangle.mk_pairTangle_flat_ne_twist`: two parallel arcs whose left ends are in
  the order of the levels and two parallel arcs whose left ends are in the opposite order have
  different classes.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

namespace BigonTriangle

open PuncturedHalfPlane (signRoot signRoot_sq_mul)

/-! ### The three boundary edges as level sets of a continuous function -/

/-- The function `x (y - 1/2) / √((1 - x)² + (y - 1/2)²)` of a point `(x, y)` of the surface.
The denominator vanishes only at the removed point `(1, 1/2)`. -/
def side (z : surface) : ℝ :=
  ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) * ((z : Icc (0 : ℝ) 1 × ℝ).2 - 1 / 2) /
    Real.sqrt ((1 - ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ)) ^ 2 +
      ((z : Icc (0 : ℝ) 1 × ℝ).2 - 1 / 2) ^ 2)

/-- The function `side` is continuous on the surface. -/
theorem continuous_side : Continuous side := by
  have hx : Continuous fun z : surface => ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  have hy : Continuous fun z : surface => (z : Icc (0 : ℝ) 1 × ℝ).2 :=
    continuous_snd.comp continuous_subtype_val
  refine Continuous.div (hx.mul (hy.sub continuous_const)) (Real.continuous_sqrt.comp
    (((continuous_const.sub hx).pow 2).add ((hy.sub continuous_const).pow 2))) fun z => ?_
  refine (Real.sqrt_pos.2 ?_).ne'
  by_cases h1 : ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1
  · have h2 : (z : Icc (0 : ℝ) 1 × ℝ).2 - 1 / 2 ≠ 0 :=
      sub_ne_zero.2 ((mem_surface_iff _).1 z.2 h1)
    positivity
  · have h2 : 1 - ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
    positivity

/-- The function `side` vanishes on the left edge. -/
theorem side_of_left {z : surface} (h : ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 0) : side z = 0 := by
  rw [side, h, zero_mul, zero_div]

/-- The function `side` is `1` on the upper right edge and `-1` on the lower right edge. -/
theorem side_of_right {z : surface} (h : ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1) :
    side z = if 1 / 2 < (z : Icc (0 : ℝ) 1 × ℝ).2 then 1 else -1 := by
  have hne : (z : Icc (0 : ℝ) 1 × ℝ).2 - 1 / 2 ≠ 0 :=
    sub_ne_zero.2 ((mem_surface_iff _).1 z.2 h)
  rw [side, h, sub_self, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs, one_mul,
    ThreeEdges.div_abs_eq_ite hne, if_congr sub_pos rfl rfl]

/-! ### The gauge -/

/-- **A gauge of the ends of the bigon without a point of its right edge.**  The gauged height of
a point at the height `t` is `arctan t` over the left edge, `-4 + arctan t` over the lower right
edge and `4 + arctan t` over the upper right edge.  The signs of the left, the lower right and
the upper right edge are `s`, `s₀` and `s₁`. -/
def gauge (s s₀ s₁ : ℤˣ) : EndGauge (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) where
  height p := 4 * side p.1 + Real.arctan p.2
  sign z := if ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 then
    (if 1 / 2 < (z : Icc (0 : ℝ) 1 × ℝ).2 then s₁ else s₀) else s
  continuousOn_height :=
    ((continuous_const.mul (continuous_side.comp continuous_fst)).add
      (Real.continuous_arctan.comp continuous_snd)).continuousOn
  height_lt_iff := by
    intro x hx y hy hcc t u
    obtain ⟨h1, h2⟩ := (connectedComponentIn_eq_iff hx hy).1 hcc
    have hside : side x = side y := by
      rcases (mem_boundary_iff x).1 hx with h0 | h0
      · rw [side_of_left h0, side_of_left (h1.symm.trans h0)]
      · rw [side_of_right h0, side_of_right (h1.symm.trans h0), if_congr (h2 h0) rfl rfl]
    change 4 * side x + Real.arctan t < 4 * side y + Real.arctan u ↔ t < u
    rw [hside, add_lt_add_iff_left, Real.arctan_lt_arctan_iff]
  height_ne := by
    intro x hx y hy hcc t u
    change 4 * side x + Real.arctan t ≠ 4 * side y + Real.arctan u
    have b1 := Real.neg_pi_div_two_lt_arctan t
    have b2 := Real.arctan_lt_pi_div_two t
    have b3 := Real.neg_pi_div_two_lt_arctan u
    have b4 := Real.arctan_lt_pi_div_two u
    have b5 := Real.pi_le_four
    intro e
    apply hcc
    rw [connectedComponentIn_eq_iff hx hy]
    rcases (mem_boundary_iff x).1 hx with hx0 | hx1 <;>
      rcases (mem_boundary_iff y).1 hy with hy0 | hy1
    · exact ⟨hx0.trans hy0.symm, fun h => absurd (hx0.symm.trans h) zero_ne_one⟩
    · exfalso
      rw [side_of_left hx0, side_of_right hy1] at e
      split_ifs at e <;> linarith
    · exfalso
      rw [side_of_right hx1, side_of_left hy0] at e
      split_ifs at e <;> linarith
    · refine ⟨hx1.trans hy1.symm, fun _ => ?_⟩
      rw [side_of_right hx1, side_of_right hy1] at e
      by_cases ha : 1 / 2 < (x : Icc (0 : ℝ) 1 × ℝ).2 <;>
        by_cases hb : 1 / 2 < (y : Icc (0 : ℝ) 1 × ℝ).2
      · exact ⟨fun _ => hb, fun _ => ha⟩
      · rw [if_pos ha, if_neg hb] at e
        exfalso
        linarith
      · rw [if_neg ha, if_pos hb] at e
        exfalso
        linarith
      · exact ⟨fun h => absurd h ha, fun h => absurd h hb⟩
  sign_eq := by
    intro x hx y hy hcc
    obtain ⟨h1, h2⟩ := (connectedComponentIn_eq_iff hx hy).1 hcc
    by_cases hx1 : ((x : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1
    · rw [if_pos hx1, if_pos (h1.symm.trans hx1), if_congr (h2 hx1) rfl rfl]
    · rw [if_neg hx1, if_neg fun h => hx1 (h1.trans h)]

/-- The sign of a point of the left edge. -/
theorem gauge_sign_of_left (s s₀ s₁ : ℤˣ) {z : surface}
    (h : ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 0) : (gauge s s₀ s₁).sign z = s :=
  if_neg (by rw [h]; exact zero_ne_one)

/-- The sign of a point of the lower right edge. -/
theorem gauge_sign_of_lower (s s₀ s₁ : ℤˣ) {z : surface}
    (h : ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1) (hy : (z : Icc (0 : ℝ) 1 × ℝ).2 < 1 / 2) :
    (gauge s s₀ s₁).sign z = s₀ := by
  change (if ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 then
    (if 1 / 2 < (z : Icc (0 : ℝ) 1 × ℝ).2 then s₁ else s₀) else s) = s₀
  rw [if_pos h, if_neg (not_lt.2 hy.le)]

/-- The sign of a point of the upper right edge. -/
theorem gauge_sign_of_upper (s s₀ s₁ : ℤˣ) {z : surface}
    (h : ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1) (hy : 1 / 2 < (z : Icc (0 : ℝ) 1 × ℝ).2) :
    (gauge s s₀ s₁).sign z = s₁ := by
  change (if ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 then
    (if 1 / 2 < (z : Icc (0 : ℝ) 1 × ℝ).2 then s₁ else s₀) else s) = s₁
  rw [if_pos h, if_pos hy]

/-- The gauged height over a point of the left edge. -/
theorem gauge_height_of_left (s s₀ s₁ : ℤˣ) {z : surface}
    (h : ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 0) (t : ℝ) :
    (gauge s s₀ s₁).height (z, t) = Real.arctan t := by
  change 4 * side z + Real.arctan t = _
  rw [side_of_left h, mul_zero, zero_add]

/-- The gauged height over a point of the lower right edge. -/
theorem gauge_height_of_lower (s s₀ s₁ : ℤˣ) {z : surface}
    (h : ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1) (hy : (z : Icc (0 : ℝ) 1 × ℝ).2 < 1 / 2) (t : ℝ) :
    (gauge s s₀ s₁).height (z, t) = -4 + Real.arctan t := by
  change 4 * side z + Real.arctan t = _
  rw [side_of_right h, if_neg (not_lt.2 hy.le)]
  ring

/-- The gauged height over a point of the upper right edge. -/
theorem gauge_height_of_upper (s s₀ s₁ : ℤˣ) {z : surface}
    (h : ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1) (hy : 1 / 2 < (z : Icc (0 : ℝ) 1 × ℝ).2) (t : ℝ) :
    (gauge s s₀ s₁).height (z, t) = 4 + Real.arctan t := by
  change 4 * side z + Real.arctan t = _
  rw [side_of_right h, if_pos hy, mul_one]

/-! ### The gauged end weights -/

variable {R : Type*} [CommRing R]

/-- The gauged end weight of a tangle of ribbons of the surface is the gauged weight of the
system of its ribbons. -/
theorem gaugedEndWeight_ribbonTangle (G : EndGauge (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface))
    (ρ : ℤˣ → R) (c₀ : R) {m : ℕ} {X Y H : Fin m → ℝ → ℝ} (h : IsRibbonFamily X Y H)
    (σ : Fin m → Bool → ℤˣ) :
    (ribbonTangle X Y H h σ).gaugedEndWeight G ρ c₀ =
      G.paramWeight ρ c₀ (fun j => ribbonBand (X j) (Y j) (H j)) σ :=
  StatedTangle.gaugedEndWeight_eq G ρ c₀ _ (h.isTangleParam _) rfl rfl

/-- The sign of the difference of two values of the arc tangent is the sign of the difference of
the arguments. -/
theorem sign_arctan_sub (a b : ℝ) :
    SignType.sign (Real.arctan a - Real.arctan b) = SignType.sign (a - b) := by
  rcases lt_trichotomy a b with h | h | h
  · rw [sign_neg (sub_neg.2 h), sign_neg (sub_neg.2 (Real.arctan_lt_arctan_iff.2 h))]
  · rw [h, sub_self, sub_self]
  · rw [sign_pos (sub_pos.2 h), sign_pos (sub_pos.2 (Real.arctan_lt_arctan_iff.2 h))]

/-- **The gauged end weight of two parallel arcs.**  For two parallel arcs across the strip at
the levels `0` and `1`, with the heights `hl` of their left ends, the four ends are, in the order
of their gauged heights, the right end of the first arc, the two left ends in the order of their
heights, and the right end of the second arc: the weight changes its sign with the order of the
heights of the two left ends. -/
theorem gaugedEndWeight_pairTangle (s s₀ s₁ : ℤˣ) (ρ : ℤˣ → R) (c₀ : R) {hl : Fin 2 → ℝ}
    (hL : ∀ i j, i ≠ j → 1 ≤ |hl i - hl j|) (hr : Fin 2 → ℝ) (σ : Fin 2 → Bool → ℤˣ) :
    (pairTangle hl hL hr σ).gaugedEndWeight (gauge s s₀ s₁) ρ c₀ =
      -(ρ s * ρ s₀ * (ρ s * ρ s₁) *
        (c₀ ^ 2 * ((((s * σ 0 false : ℤˣ) : ℤ) : R) - (((s₀ * σ 0 true : ℤˣ) : ℤ) : R)) *
          ((((s * σ 1 false : ℤˣ) : ℤ) : R) - (((s₁ * σ 1 true : ℤˣ) : ℤ) : R))) *
        ((SignType.sign (hl 1 - hl 0) : ℤ) : R)) := by
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hfam := isRibbonFamily_pair hL hr
  rw [pairTangle, gaugedEndWeight_ribbonTangle]
  -- the four end points
  have x0 : ∀ j : Fin 2, ((curve (fun t => t) (fun _ => (![0, 1] : Fin 2 → ℝ) j) 0 :
      Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 0 := fun j => hfam.curve_fst j hI0
  have x1 : ∀ j : Fin 2, ((curve (fun t => t) (fun _ => (![0, 1] : Fin 2 → ℝ) j) 1 :
      Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 := fun j => hfam.curve_fst j hI1
  have y1 : ∀ j : Fin 2, (curve (fun t => t) (fun _ => (![0, 1] : Fin 2 → ℝ) j) 1 :
      Icc (0 : ℝ) 1 × ℝ).2 = (![0, 1] : Fin 2 → ℝ) j := fun j => hfam.curve_snd j hI1
  have sL : ∀ j : Fin 2, (gauge s s₀ s₁).sign
      (curve (fun t => t) (fun _ => (![0, 1] : Fin 2 → ℝ) j) 0) = s := fun j =>
    gauge_sign_of_left s s₀ s₁ (x0 j)
  have sR0 : (gauge s s₀ s₁).sign
      (curve (fun t => t) (fun _ => (![0, 1] : Fin 2 → ℝ) 0) 1) = s₀ :=
    gauge_sign_of_lower s s₀ s₁ (x1 0) (by rw [y1 0]; norm_num)
  have sR1 : (gauge s s₀ s₁).sign
      (curve (fun t => t) (fun _ => (![0, 1] : Fin 2 → ℝ) 1) 1) = s₁ :=
    gauge_sign_of_upper s s₀ s₁ (x1 1) (by rw [y1 1]; norm_num)
  have hL' : ∀ (j : Fin 2) (t : ℝ), (gauge s s₀ s₁).height
      (curve (fun t => t) (fun _ => (![0, 1] : Fin 2 → ℝ) j) 0, t) = Real.arctan t := fun j t =>
    gauge_height_of_left s s₀ s₁ (x0 j) t
  have hR0 : ∀ t : ℝ, (gauge s s₀ s₁).height
      (curve (fun t => t) (fun _ => (![0, 1] : Fin 2 → ℝ) 0) 1, t) = -4 + Real.arctan t :=
    fun t => gauge_height_of_lower s s₀ s₁ (x1 0) (by rw [y1 0]; norm_num) t
  have hR1 : ∀ t : ℝ, (gauge s s₀ s₁).height
      (curve (fun t => t) (fun _ => (![0, 1] : Fin 2 → ℝ) 1) 1, t) = 4 + Real.arctan t :=
    fun t => gauge_height_of_upper s s₀ s₁ (x1 1) (by rw [y1 1]; norm_num) t
  rw [EndGauge.paramWeight, EndGauge.endFactor, EndWeight.weight_two,
    Fintype.prod_prod_type, Fin.prod_univ_two, Fintype.prod_bool, Fintype.prod_bool]
  simp only [EndGauge.endHeight, EndGauge.endLabel, ribbonBand, verticalBand, endParam,
    cond_true, cond_false, mul_zero, add_zero, mul_one, sL, sR0, sR1, hL', hR0, hR1]
  have b1 := Real.arctan_lt_pi_div_two (hl 0)
  have b2 := Real.neg_pi_div_two_lt_arctan (hl 0)
  have b3 := Real.arctan_lt_pi_div_two (hl 1)
  have b4 := Real.neg_pi_div_two_lt_arctan (hl 1)
  have b5 := Real.arctan_lt_pi_div_two (hl 0 + (hr 0 - hl 0))
  have b6 := Real.neg_pi_div_two_lt_arctan (hl 0 + (hr 0 - hl 0))
  have b7 := Real.arctan_lt_pi_div_two (hl 1 + (hr 1 - hl 1))
  have b8 := Real.neg_pi_div_two_lt_arctan (hl 1 + (hr 1 - hl 1))
  have b9 := Real.pi_le_four
  have e1 : SignType.sign (-4 + Real.arctan (hl 0 + (hr 0 - hl 0)) - Real.arctan (hl 0)) = -1 :=
    sign_neg (by linarith)
  have e2 : SignType.sign (4 + Real.arctan (hl 1 + (hr 1 - hl 1)) - Real.arctan (hl 0)) = 1 :=
    sign_pos (by linarith)
  have e3 : SignType.sign
      (Real.arctan (hl 1) - (-4 + Real.arctan (hl 0 + (hr 0 - hl 0)))) = 1 :=
    sign_pos (by linarith)
  have e4 : SignType.sign (4 + Real.arctan (hl 1 + (hr 1 - hl 1)) -
      (-4 + Real.arctan (hl 0 + (hr 0 - hl 0)))) = 1 := sign_pos (by linarith)
  have e5 : SignType.sign (4 + Real.arctan (hl 1 + (hr 1 - hl 1)) - Real.arctan (hl 1)) = 1 :=
    sign_pos (by linarith)
  rw [e1, e2, e3, e4, e5, sign_arctan_sub]
  simp only [SignType.coe_one, SignType.coe_neg_one, mul_one, Int.cast_neg, Int.cast_one,
    Int.cast_mul]
  ring

/-- **The gauged end weight of the right cap.**  The right cap runs from the lower right edge to
the upper right edge around the removed point; the gauged height of its second end is the
larger one. -/
theorem gaugedEndWeight_rightCapTangle (s s₀ s₁ : ℤˣ) (ρ : ℤˣ → R) (c₀ : R) (τ : Bool → ℤˣ) :
    (rightCapTangle τ).gaugedEndWeight (gauge s s₀ s₁) ρ c₀ =
      ρ s₀ * ρ s₁ *
        (c₀ * ((((s₀ * τ false : ℤˣ) : ℤ) : R) - (((s₁ * τ true : ℤˣ) : ℤ) : R))) := by
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hfam : IsRibbonFamily (fun _ : Fin 1 => Bigon.capX 1) (fun _ => Bigon.capY 1)
      (fun _ => Bigon.capH 1) :=
    (Bigon.isRibbonFamily_cap.comp_injective (e := fun _ : Fin 1 => (1 : Fin 2))
      (Function.injective_of_subsingleton _)).triangle fun _ t ht h => ne_notch_cap 1 t ht h
  rw [rightCapTangle, gaugedEndWeight_ribbonTangle]
  have x0 : ((curve (Bigon.capX 1) (Bigon.capY 1) 0 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 := by
    rw [hfam.curve_fst 0 hI0, Bigon.capX_one]
    norm_num
  have y0 : (curve (Bigon.capX 1) (Bigon.capY 1) 0 : Icc (0 : ℝ) 1 × ℝ).2 = -8 := by
    rw [hfam.curve_snd 0 hI0, Bigon.capY_apply]
    norm_num
  have x1 : ((curve (Bigon.capX 1) (Bigon.capY 1) 1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 := by
    rw [hfam.curve_fst 0 hI1, Bigon.capX_one]
    norm_num
  have y1 : (curve (Bigon.capX 1) (Bigon.capY 1) 1 : Icc (0 : ℝ) 1 × ℝ).2 = 8 := by
    rw [hfam.curve_snd 0 hI1, Bigon.capY_apply]
    norm_num
  have sg0 : (gauge s s₀ s₁).sign (curve (Bigon.capX 1) (Bigon.capY 1) 0) = s₀ :=
    gauge_sign_of_lower s s₀ s₁ x0 (by rw [y0]; norm_num)
  have sg1 : (gauge s s₀ s₁).sign (curve (Bigon.capX 1) (Bigon.capY 1) 1) = s₁ :=
    gauge_sign_of_upper s s₀ s₁ x1 (by rw [y1]; norm_num)
  have h0 : ∀ t : ℝ, (gauge s s₀ s₁).height (curve (Bigon.capX 1) (Bigon.capY 1) 0, t) =
      -4 + Real.arctan t := fun t => gauge_height_of_lower s s₀ s₁ x0 (by rw [y0]; norm_num) t
  have h1 : ∀ t : ℝ, (gauge s s₀ s₁).height (curve (Bigon.capX 1) (Bigon.capY 1) 1, t) =
      4 + Real.arctan t := fun t => gauge_height_of_upper s s₀ s₁ x1 (by rw [y1]; norm_num) t
  rw [EndGauge.paramWeight, EndGauge.endFactor, Fintype.prod_prod_type, Fin.prod_univ_one,
    Fintype.prod_bool, EndWeight.weight_succ _ _ _ (fun e => e.1.elim0), EndWeight.weight_zero]
  simp only [EndGauge.endHeight, EndGauge.endLabel, ribbonBand, verticalBand, endParam,
    cond_true, cond_false, mul_zero, add_zero, mul_one, sg0, sg1, h0, h1]
  have b1 := Real.arctan_lt_pi_div_two (Bigon.capH 1 0)
  have b2 := Real.neg_pi_div_two_lt_arctan (Bigon.capH 1 1)
  have b3 := Real.pi_le_four
  have e1 : SignType.sign (4 + Real.arctan (Bigon.capH 1 1) -
      (-4 + Real.arctan (Bigon.capH 1 0))) = 1 := sign_pos (by linarith)
  rw [e1]
  simp only [SignType.coe_one, Int.cast_one, mul_one]
  ring

/-! ### The linear form on the stated skein module -/

variable {r : Rˣ}

/-- **The linear forms on the stated skein module of the bigon without a point of its right
edge**, over a ring with `3 = 0` and for a unit `r` with `r² = -1`: the gauged end weight for the
gauge `Skein.BigonTriangle.gauge s s₀ s₁`. -/
def edgeWeight (s s₀ s₁ : ℤˣ) (h3 : (3 : R) = 0) (hr : (r : R) ^ 2 = -1) :
    StatedSkein orientation R r →ₗ[R] R :=
  StatedSkein.gaugedEndWeightFunctional _ (gauge s s₀ s₁) (signRoot r) (signRoot_sq_mul hr) r
    h3 hr

/-- The value of the linear forms on the class of two parallel arcs. -/
theorem edgeWeight_mk_pairTangle (s s₀ s₁ : ℤˣ) (h3 : (3 : R) = 0) (hr : (r : R) ^ 2 = -1)
    {hl : Fin 2 → ℝ} (hL : ∀ i j, i ≠ j → 1 ≤ |hl i - hl j|) (hr' : Fin 2 → ℝ)
    (σ : Fin 2 → Bool → ℤˣ) :
    edgeWeight s s₀ s₁ h3 hr (StatedSkein.mk orientation R r (pairTangle hl hL hr' σ)) =
      -(signRoot r s * signRoot r s₀ * (signRoot r s * signRoot r s₁) *
        (((r⁻¹ : Rˣ) : R) ^ 2 *
          ((((s * σ 0 false : ℤˣ) : ℤ) : R) - (((s₀ * σ 0 true : ℤˣ) : ℤ) : R)) *
          ((((s * σ 1 false : ℤˣ) : ℤ) : R) - (((s₁ * σ 1 true : ℤˣ) : ℤ) : R))) *
        ((SignType.sign (hl 1 - hl 0) : ℤ) : R)) := by
  rw [edgeWeight, StatedSkein.gaugedEndWeightFunctional_mk, gaugedEndWeight_pairTangle]

/-- The value of the linear forms on the class of the right cap. -/
theorem edgeWeight_mk_rightCapTangle (s s₀ s₁ : ℤˣ) (h3 : (3 : R) = 0)
    (hr : (r : R) ^ 2 = -1) (τ : Bool → ℤˣ) :
    edgeWeight s s₀ s₁ h3 hr (StatedSkein.mk orientation R r (rightCapTangle τ)) =
      signRoot r s₀ * signRoot r s₁ * (((r⁻¹ : Rˣ) : R) *
        ((((s₀ * τ false : ℤˣ) : ℤ) : R) - (((s₁ * τ true : ℤˣ) : ℤ) : R))) := by
  rw [edgeWeight, StatedSkein.gaugedEndWeightFunctional_mk, gaugedEndWeight_rightCapTangle]

/-- The values of the function `signRoot r` are units. -/
theorem isUnit_signRoot (hr : (r : R) ^ 2 = -1) (s : ℤˣ) : IsUnit (signRoot r s) :=
  IsUnit.of_mul_eq_one (signRoot r s * ((s : ℤ) : R))
    (by linear_combination signRoot_sq_mul hr s)

/-- In a ring with `3 = 0`, the difference of a sign and of its opposite is a unit. -/
theorem isUnit_sub_neg (h3 : (3 : R) = 0) (μ : ℤˣ) :
    IsUnit (((μ : ℤ) : R) - (((-μ : ℤˣ) : ℤ) : R)) := by
  have hsq : ((μ : ℤ) : R) * ((μ : ℤ) : R) = 1 := by
    rcases Int.units_eq_one_or μ with rfl | rfl <;> simp
  refine IsUnit.of_mul_eq_one (((μ : ℤ) : R) - (((-μ : ℤˣ) : ℤ) : R)) ?_
  rw [Units.val_neg, Int.cast_neg]
  linear_combination 4 * hsq + h3

/-- For two heights at distance at least `1`, the sign of their difference is a unit. -/
theorem isUnit_sign_sub {hl : Fin 2 → ℝ} (hL : ∀ i j, i ≠ j → 1 ≤ |hl i - hl j|) :
    IsUnit (((SignType.sign (hl 1 - hl 0) : ℤ) : R)) := by
  have h := hL 1 0 (by decide)
  rcases lt_trichotomy (hl 1 - hl 0) 0 with h0 | h0 | h0
  · rw [sign_neg h0]
    simp
  · rw [h0, abs_zero] at h
    exact absurd h (by norm_num)
  · rw [sign_pos h0]
    simp

/-- **Two parallel arcs are not zero.**  In the stated skein module of the bigon without a point
of its right edge, over a non-trivial ring with `3 = 0` and for a unit `r` with `r² = -1`, the
class of two parallel arcs across the strip, one ending on each right edge, is not zero,
whatever the heights and the states of the four ends. -/
theorem mk_pairTangle_ne_zero [Nontrivial R] (h3 : (3 : R) = 0) (hr : (r : R) ^ 2 = -1)
    {hl : Fin 2 → ℝ} (hL : ∀ i j, i ≠ j → 1 ≤ |hl i - hl j|) (hr' : Fin 2 → ℝ)
    (σ : Fin 2 → Bool → ℤˣ) :
    StatedSkein.mk orientation R r (pairTangle hl hL hr' σ) ≠ 0 := by
  intro h
  have h1 := congrArg
    (edgeWeight 1 (-(σ 0 false * σ 0 true)) (-(σ 1 false * σ 1 true)) h3 hr) h
  rw [edgeWeight_mk_pairTangle, map_zero] at h1
  have e0 : -(σ 0 false * σ 0 true) * σ 0 true = -σ 0 false := by
    rcases Int.units_eq_one_or (σ 0 true) with e | e <;> rw [e] <;> simp
  have e1 : -(σ 1 false * σ 1 true) * σ 1 true = -σ 1 false := by
    rcases Int.units_eq_one_or (σ 1 true) with e | e <;> rw [e] <;> simp
  rw [e0, e1, one_mul, one_mul] at h1
  have hK := ((((isUnit_signRoot hr 1).mul (isUnit_signRoot hr (-(σ 0 false * σ 0 true)))).mul
    ((isUnit_signRoot hr 1).mul (isUnit_signRoot hr (-(σ 1 false * σ 1 true))))).mul
    ((((r⁻¹).isUnit.pow 2).mul (isUnit_sub_neg h3 (σ 0 false))).mul
      (isUnit_sub_neg h3 (σ 1 false)))).mul (isUnit_sign_sub (R := R) hL)
  exact hK.ne_zero (neg_eq_zero.1 h1)

/-- **The order of the heights of the two left ends matters.**  In the stated skein module of
the bigon without a point of its right edge, over a non-trivial ring with `3 = 0` and for a unit
`r` with `r² = -1`, two parallel arcs whose left ends are in the order of the levels and two
parallel arcs whose left ends are in the opposite order have different classes, whatever the
states of the four ends: their values under the linear forms are opposite. -/
theorem mk_pairTangle_flat_ne_twist [Nontrivial R] (h3 : (3 : R) = 0) (hr : (r : R) ^ 2 = -1)
    (hr' : Fin 2 → ℝ) (σ : Fin 2 → Bool → ℤˣ) :
    StatedSkein.mk orientation R r (pairTangle ![0, 1] Bigon.separated_flat₂ hr' σ) ≠
      StatedSkein.mk orientation R r (pairTangle ![1, 0] Bigon.separated_twist₂ hr' σ) := by
  intro h
  have h1 := congrArg
    (edgeWeight 1 (-(σ 0 false * σ 0 true)) (-(σ 1 false * σ 1 true)) h3 hr) h
  rw [edgeWeight_mk_pairTangle, edgeWeight_mk_pairTangle] at h1
  have e0 : -(σ 0 false * σ 0 true) * σ 0 true = -σ 0 false := by
    rcases Int.units_eq_one_or (σ 0 true) with e | e <;> rw [e] <;> simp
  have e1 : -(σ 1 false * σ 1 true) * σ 1 true = -σ 1 false := by
    rcases Int.units_eq_one_or (σ 1 true) with e | e <;> rw [e] <;> simp
  have f1 : SignType.sign ((![0, 1] : Fin 2 → ℝ) 1 - (![0, 1] : Fin 2 → ℝ) 0) = 1 :=
    sign_pos (by norm_num)
  have f2 : SignType.sign ((![1, 0] : Fin 2 → ℝ) 1 - (![1, 0] : Fin 2 → ℝ) 0) = -1 :=
    sign_neg (by norm_num)
  rw [e0, e1, one_mul, one_mul, f1, f2] at h1
  simp only [SignType.coe_one, SignType.coe_neg_one, Int.cast_one, Int.cast_neg, mul_one,
    mul_neg, neg_neg] at h1
  have hK := (((isUnit_signRoot hr 1).mul (isUnit_signRoot hr (-(σ 0 false * σ 0 true)))).mul
    ((isUnit_signRoot hr 1).mul (isUnit_signRoot hr (-(σ 1 false * σ 1 true))))).mul
    ((((r⁻¹).isUnit.pow 2).mul (isUnit_sub_neg h3 (σ 0 false))).mul
      (isUnit_sub_neg h3 (σ 1 false)))
  have h2 : (2 : R) = 0 := (hK.mul_left_eq_zero).1 (by linear_combination (-1 : R) * h1)
  exact one_ne_zero (by linear_combination h3 - h2 : (1 : R) = 0)

/-- **The right cap is not zero.**  In the stated skein module of the bigon without a point of
its right edge, over a non-trivial ring with `3 = 0` and for a unit `r` with `r² = -1`, the class
of the right cap is not zero, whatever the states of its two ends. -/
theorem mk_rightCapTangle_ne_zero [Nontrivial R] (h3 : (3 : R) = 0) (hr : (r : R) ^ 2 = -1)
    (τ : Bool → ℤˣ) : StatedSkein.mk orientation R r (rightCapTangle τ) ≠ 0 := by
  intro h
  have h1 := congrArg (edgeWeight 1 1 (-(τ false * τ true)) h3 hr) h
  rw [edgeWeight_mk_rightCapTangle, map_zero] at h1
  have e0 : -(τ false * τ true) * τ true = -τ false := by
    rcases Int.units_eq_one_or (τ true) with e | e <;> rw [e] <;> simp
  rw [e0, one_mul] at h1
  exact (((isUnit_signRoot hr 1).mul (isUnit_signRoot hr (-(τ false * τ true)))).mul
    ((r⁻¹).isUnit.mul (isUnit_sub_neg h3 (τ false)))).ne_zero h1

end BigonTriangle

end Skein
