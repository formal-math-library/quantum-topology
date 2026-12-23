/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Teichmuller.Penner.PantsAxes
import Canon.Lemmas.Teichmuller.Penner.RegionBoundary
import Canon.Lemmas.Teichmuller.Penner.WPSideLine

/-!
# The two sides of a lift in a coordinate of its axis

In a coordinate of its axis a lift of a curve stays in a cone and separates the part right of
the cone from the part left of it.  So the side of a region with respect to a lift tells on which
side of the axis the ends of the region's cusps and boundary lifts are.

## Main definitions and statements

* `Teichmuller.IsAxisFrame`, `IsRightOf`, `HasTail`.
* `Teichmuller.IsAxisFrame.exists_sides`: **the two cones are on different sides**.
* `Teichmuller.IsRightOf.mul_pos_of_hasTail`: the ends of a region are on its side.
-/

open UpperHalfPlane Topology Filter Set
open scoped MatrixGroups

noncomputable section

namespace Teichmuller

variable {S : Type*} [TopologicalSpace S] {Δ : Subgroup SL(2, ℝ)} {p : ℍ → S} {κ : Type*}
  {c : κ → C(Circle, S)} {R L M : Set ℍ} {g g' : SL(2, ℝ)}

/-- `L` is a lift of a curve, in a cone about the axis in the coordinate `g`. -/
def IsAxisFrame (p : ℍ → S) (c : κ → C(Circle, S)) (L : Set ℍ) (g : SL(2, ℝ)) : Prop :=
  ∃ (i : κ) (l : C(ℝ, ℍ)), (∀ s, p (l s) = turns (c i) s) ∧ range l = L ∧
    ∃ k : ℝ, ∀ z ∈ L, |(g⁻¹ • z).re| ≤ k * (g⁻¹ • z).im

/-- `R` is on the side of the lift `L` that holds the right cone of the coordinate `g`. -/
def IsRightOf (p : ℍ → S) (c : κ → C(Circle, S)) (R L : Set ℍ) (g : SL(2, ℝ)) : Prop :=
  IsAxisFrame p c L g ∧ ∃ (V W : Set ℍ) (k : ℝ), IsOpen V ∧ IsOpen W ∧ IsPreconnected V ∧
    IsPreconnected W ∧ Disjoint V W ∧ V ∪ W = Lᶜ ∧ R ⊆ V ∧
    (∀ z : ℍ, k * (g⁻¹ • z).im < (g⁻¹ • z).re → z ∈ V) ∧
    ∀ z : ℍ, (g⁻¹ • z).re < -(k * (g⁻¹ • z).im) → z ∈ W

/-- The closure of `R` has points arbitrarily far up in the coordinate `g`, along one dilation
orbit. -/
def HasTail (R : Set ℍ) (g : SL(2, ℝ)) : Prop :=
  ∃ w₀ : ℍ, ∀ B : ℝ, ∃ s, B < s ∧ g • dil s • w₀ ∈ closure R

/-- **Far up in one coordinate is far out in another.** -/
theorem tendsto_re_div_im_dil (h : SL(2, ℝ)) (w : ℍ) :
    (0 < h 0 0 * h 1 0 →
      Tendsto (fun s => (h • dil s • w).re / (h • dil s • w).im) atTop atTop) ∧
    (h 0 0 * h 1 0 < 0 →
      Tendsto (fun s => (h • dil s • w).re / (h • dil s • w).im) atTop atBot) := by
  have e : (fun s => (h • dil s • w).re / (h • dil s • w).im) = fun s =>
      h 0 0 * h 1 0 * ((w.re ^ 2 + w.im ^ 2) / w.im) * Real.exp (2 * s) +
        ((h 0 0 * h 1 1 + h 0 1 * h 1 0) * w.re / w.im +
          h 0 1 * h 1 1 / w.im * (Real.exp (2 * s))⁻¹) := by
    funext s
    rw [re_div_im_smul, dil_smul_re, dil_smul_im]
    have := w.im_ne_zero
    have := Real.exp_ne_zero (2 * s)
    field_simp
    ring
  have hμ : Tendsto (fun s : ℝ => Real.exp (2 * s)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop two_pos)
  have hrest : Tendsto (fun s : ℝ => (h 0 0 * h 1 1 + h 0 1 * h 1 0) * w.re / w.im +
      h 0 1 * h 1 1 / w.im * (Real.exp (2 * s))⁻¹) atTop
      (𝓝 ((h 0 0 * h 1 1 + h 0 1 * h 1 0) * w.re / w.im + h 0 1 * h 1 1 / w.im * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hμ))
  have hpos : 0 < (w.re ^ 2 + w.im ^ 2) / w.im :=
    div_pos (by nlinarith [w.im_pos, sq_nonneg w.re]) w.im_pos
  rw [e]
  exact ⟨fun h' => (hμ.const_mul_atTop (mul_pos h' hpos)).atTop_add hrest,
    fun h' => (hμ.const_mul_atTop_of_neg (mul_neg_of_neg_of_pos h' hpos)).atBot_add hrest⟩

/-- The half-turn exchanges left and right. -/
theorem axisFlip_smul_re (w : ℍ) :
    (axisFlip • w).re = -w.re / (w.re ^ 2 + w.im ^ 2) ∧
      (axisFlip • w).im = w.im / (w.re ^ 2 + w.im ^ 2) := by
  have h := axisFlip_smul_coe w
  constructor
  · rw [← UpperHalfPlane.coe_re, h]
    simp [Complex.normSq_apply, sq, neg_div]
  · rw [← UpperHalfPlane.coe_im, h]
    simp [Complex.normSq_apply, sq, neg_div]

/-- The coordinate turned about `i`. -/
theorem mul_axisFlip_inv_smul (g : SL(2, ℝ)) (z : ℍ) :
    (g * axisFlip)⁻¹ • z = axisFlip • g⁻¹ • z := by
  rw [inv_smul_eq_iff, mul_smul, axisFlip_smul_axisFlip, smul_inv_smul]

/-- A frame turned about `i` is a frame. -/
theorem IsAxisFrame.flip (h : IsAxisFrame p c L g) : IsAxisFrame p c L (g * axisFlip) := by
  obtain ⟨i, l, hl, hlL, k, hk⟩ := h
  exact ⟨i, l, hl, hlL, k, fun z hz => by
    rw [mul_axisFlip_inv_smul]; exact abs_re_axisFlip_le (hk z hz)⟩

/-- Frames are carried by the deck group. -/
theorem IsAxisFrame.smul (hp : IsUniformization Δ p) (h : IsAxisFrame p c L g) {δ : SL(2, ℝ)}
    (hδ : δ ∈ Δ) : IsAxisFrame p c ((fun z => δ • z) '' L) (δ * g) := by
  obtain ⟨i, l, hl, hlL, k, hk⟩ := h
  obtain ⟨m, hm, hml⟩ := exists_lift_smul hp hl hδ
  refine ⟨i, m, hm, ?_, k, ?_⟩
  · rw [← hlL, ← range_comp]
    exact congrArg range (funext hml)
  · rintro _ ⟨z, hz, rfl⟩
    rw [mul_inv_rev, mul_smul, inv_smul_smul]
    exact hk z hz

/-- A region keeps its side under the deck group. -/
theorem IsRightOf.smul (hp : IsUniformization Δ p) (h : IsRightOf p c R L g) {δ : SL(2, ℝ)}
    (hδ : δ ∈ Δ) :
    IsRightOf p c ((fun z => δ • z) '' R) ((fun z => δ • z) '' L) (δ * g) := by
  obtain ⟨hF, V, W, k, hV, hW, hVp, hWp, hd, hVW, hRV, hr, hl⟩ := h
  have hinj : Function.Injective fun z : ℍ => δ • z := MulAction.injective δ
  have hbij : Function.Bijective fun z : ℍ => δ • z := MulAction.bijective δ
  refine ⟨hF.smul hp hδ, (fun z => δ • z) '' V, (fun z => δ • z) '' W, k,
    isOpenMap_smul δ V hV, isOpenMap_smul δ W hW,
    hVp.image _ (continuous_const_smul δ).continuousOn,
    hWp.image _ (continuous_const_smul δ).continuousOn, disjoint_image_of_injective hinj hd, ?_,
    image_mono hRV, fun z hz => ⟨δ⁻¹ • z, hr _ ?_, smul_inv_smul δ z⟩,
    fun z hz => ⟨δ⁻¹ • z, hl _ ?_, smul_inv_smul δ z⟩⟩
  · rw [← image_union, hVW, image_compl_eq hbij]
  all_goals rwa [mul_inv_rev, mul_smul] at hz

variable [T2Space S] [Finite κ]

/-- The deck element of a frame is a dilation in it. -/
theorem IsAxisFrame.exists_dil (hp : IsUniformization Δ p) (hc : IsPantsSystem c)
    (h : IsAxisFrame p c L g) : ∃ (i : κ) (l : C(ℝ, ℍ)) (N : SL(2, ℝ)) (s k : ℝ),
      (∀ u, p (l u) = turns (c i) u) ∧ range l = L ∧ N ∈ Δ ∧
      (∀ (n : ℤ) (u : ℝ), l (u + n) = N ^ n • l u) ∧ s ≠ 0 ∧
      (∀ w : ℍ, N • g • w = g • dil s • w) ∧
      ∀ z ∈ L, |(g⁻¹ • z).re| ≤ k * (g⁻¹ • z).im := by
  obtain ⟨i, l, hl, hlL, k, hk⟩ := h
  obtain ⟨N, hN, hNl⟩ := exists_deck_lift hp hl
  obtain ⟨s, hs, hNs⟩ := isConeCoordinate_smul Δ g N hN (deck_smul_ne hp hc hl hN hNl) (l 0) k
    fun n => hk _ (hlL ▸ ⟨0 + n, hNl n 0⟩)
  refine ⟨i, l, N, s, k, hl, hlL, hN, hNl, hs, fun w => ?_, hk⟩
  have e := hNs (g • w)
  simp only [Homeomorph.smul_apply, inv_smul_smul] at e
  rw [← e, smul_inv_smul]

/-- Every lift has a frame. -/
theorem exists_isAxisFrame (hp : IsUniformization Δ p) (hc : IsPantsSystem c) {i : κ}
    {l : C(ℝ, ℍ)} (hl : ∀ s, p (l s) = turns (c i) s) : ∃ g, IsAxisFrame p c (range l) g := by
  obtain ⟨N, hN, hNl⟩ := exists_deck_lift hp hl
  obtain ⟨-, g, t, -, -, k, hk⟩ := exists_axis_coordinate hp hc hl hN hNl
  exact ⟨g, i, l, hl, rfl, k, hk⟩

/-- Frames of different lifts have unlinked axes without common ends. -/
theorem IsAxisFrame.unlinked (hp : IsUniformization Δ p) (hc : IsPantsSystem c)
    (h : IsAxisFrame p c L g) (h' : IsAxisFrame p c M g') (hne : L ≠ M) :
    0 < (g⁻¹ * g') 0 0 * (g⁻¹ * g') 0 1 * (g⁻¹ * g') 1 0 * (g⁻¹ * g') 1 1 := by
  obtain ⟨i, l, N, s, k, hl, rfl, hN, -, hs, hNg, hk⟩ := h.exists_dil hp hc
  obtain ⟨j, m, N', s', k', hm, rfl, hN', -, hs', hNg', hk'⟩ := h'.exists_dil hp hc
  exact axes_unlinked hp hc hl hm hne hN hN' hs hs' hNg hNg' hk hk'

/-- Two frames of one lift have the same axis. -/
theorem IsAxisFrame.diagonal_or (hp : IsUniformization Δ p) (hc : IsPantsSystem c)
    (h : IsAxisFrame p c L g) (h' : IsAxisFrame p c L g') :
    ((g⁻¹ * g') 0 1 = 0 ∧ (g⁻¹ * g') 1 0 = 0) ∨ ((g⁻¹ * g') 0 0 = 0 ∧ (g⁻¹ * g') 1 1 = 0) := by
  obtain ⟨i, l, N, s, k, hl, hlL, hN, hNl, hs, hNg, hk⟩ := h.exists_dil hp hc
  obtain ⟨j, m, hm, hmL, k', hk'⟩ := h'
  obtain ⟨s', hs', hN'⟩ := isConeCoordinate_smul Δ g' N hN (deck_smul_ne hp hc hl hN hNl) (l 0) k'
    fun n => hk' _ (hlL ▸ ⟨0 + n, hNl n 0⟩)
  set M := g⁻¹ * g'
  have hcomm : ∀ w : ℍ, ((dil s * M)⁻¹ * (M * dil s')) • w = w := fun w => by
    rw [mul_smul, inv_smul_eq_iff, mul_smul, mul_smul]
    have e := hN' (g' • w)
    simp only [Homeomorph.smul_apply, inv_smul_smul] at e
    simp only [M, mul_smul]
    rw [← e, smul_inv_smul, inv_smul_eq_iff, ← hNg, smul_inv_smul]
  have hmat : ∀ σ : ℝ, (∀ a b, (M * dil s') a b = σ * (dil s * M) a b) → σ * σ = 1 →
      ((M 0 1 = 0 ∧ M 1 0 = 0) ∨ (M 0 0 = 0 ∧ M 1 1 = 0)) := by
    intro σ hσ hσ2
    have e00 := hσ 0 0
    have e01 := hσ 0 1
    have e10 := hσ 1 0
    have e11 := hσ 1 1
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, dil_apply]
      at e00 e01 e10 e11
    have hσ1 : σ = 1 ∨ σ = -1 := mul_self_eq_one_iff.1 hσ2
    have hp1 := Real.exp_pos s
    have hp2 := Real.exp_pos (-s)
    have hp3 := Real.exp_pos s'
    have hp4 := Real.exp_pos (-s')
    by_cases h00 : M 0 0 = 0
    · refine Or.inr ⟨h00, ?_⟩
      have hd := sl2_det M
      rw [h00, zero_mul, zero_sub] at hd
      have h10 : M 1 0 ≠ 0 := fun e => by rw [e, mul_zero, neg_zero] at hd; exact zero_ne_one hd
      have e1 : Real.exp s' = σ * Real.exp (-s) := mul_right_cancel₀ h10 (by linarith)
      rcases hσ1 with rfl | rfl
      · by_contra h11
        have e2 : Real.exp (-s') = Real.exp (-s) := mul_right_cancel₀ h11 (by linarith)
        rw [one_mul, Real.exp_eq_exp] at e1
        rw [Real.exp_eq_exp] at e2
        exact hs (by linarith)
      · linarith
    · have e1 : Real.exp s' = σ * Real.exp s := mul_right_cancel₀ h00 (by linarith)
      rcases hσ1 with rfl | rfl
      · rw [one_mul, Real.exp_eq_exp] at e1
        subst e1
        refine Or.inl ⟨?_, ?_⟩
        · by_contra h01
          have e2 : Real.exp (-s') = Real.exp s' := mul_right_cancel₀ h01 (by linarith)
          rw [Real.exp_eq_exp] at e2
          exact hs (by linarith)
        · by_contra h10
          have e2 : Real.exp s' = Real.exp (-s') := mul_right_cancel₀ h10 (by linarith)
          rw [Real.exp_eq_exp] at e2
          exact hs (by linarith)
      · linarith
  rcases sl2_eq_one_or_neg_one_of_eventually_fix _ UpperHalfPlane.I (Eventually.of_forall hcomm)
    with e | e
  · rw [inv_mul_eq_one] at e
    exact hmat 1 (fun a b => by rw [one_mul, e]) (one_mul 1)
  · rw [inv_mul_eq_iff_eq_mul, mul_neg, mul_one] at e
    refine hmat (-1) (fun a b => ?_) (by norm_num)
    rw [e, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, neg_one_mul]

/-- **The two cones are on different sides.** A lift separates the part right of its cone from
the part left of it. -/
theorem IsAxisFrame.exists_sides (hp : IsUniformization Δ p) (hc : IsPantsSystem c)
    (h : IsAxisFrame p c L g) :
    ∃ (V W : Set ℍ) (k : ℝ), IsOpen V ∧ IsOpen W ∧ IsPreconnected V ∧ IsPreconnected W ∧
      Disjoint V W ∧ V ∪ W = Lᶜ ∧
      (∀ z : ℍ, k * (g⁻¹ • z).im < (g⁻¹ • z).re → z ∈ V) ∧
      ∀ z : ℍ, (g⁻¹ • z).re < -(k * (g⁻¹ • z).im) → z ∈ W := by
  obtain ⟨i, l, hl, rfl, k₀, hk₀⟩ := h
  set k := max k₀ 1
  have hk0 : (0 : ℝ) < k := lt_max_of_lt_right one_pos
  have hk : ∀ z ∈ range l, |(g⁻¹ • z).re| ≤ k * (g⁻¹ • z).im := fun z hz =>
    (hk₀ z hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (g⁻¹ • z).im_pos.le)
  obtain ⟨W, V, hW, hV, hd, hWV, -, -, hends⟩ := exists_sides_of_cone hp hc hl hk
  have hline : IsLine (range l) :=
    isLine_range_of_cone hp hc (isConeCoordinate_smul Δ g) hl (k := k) (by simpa using hk)
  -- the right and the left cone are connected and off the lift
  set Rc := {z : ℍ | k * (g⁻¹ • z).im < (g⁻¹ • z).re}
  set Lc := {z : ℍ | (g⁻¹ • z).re < -(k * (g⁻¹ • z).im)}
  have hconv : ∀ σ : ℝ, IsPreconnected {z : ℍ | k * (g⁻¹ • z).im < σ * (g⁻¹ • z).re} := by
    intro σ
    have e : {z : ℍ | k * (g⁻¹ • z).im < σ * (g⁻¹ • z).re} =
        (fun w => g • w) '' (UpperHalfPlane.coe ⁻¹' {w : ℂ | 0 < w.im ∧ k * w.im < σ * w.re}) := by
      ext z
      constructor
      · exact fun hz => ⟨g⁻¹ • z, ⟨(g⁻¹ • z).im_pos, hz⟩, smul_inv_smul g z⟩
      · rintro ⟨w, hw, rfl⟩
        show k * (g⁻¹ • g • w).im < σ * (g⁻¹ • g • w).re
        rw [inv_smul_smul]
        exact hw.2
    rw [e]
    refine (isPreconnected_preimage_coe ?_ fun z hz => hz.1).image _
      (continuous_const_smul g).continuousOn
    rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ a b ha hb hab
    refine ⟨?_, ?_⟩ <;> simp only [Complex.add_im, Complex.add_re, Complex.smul_im, Complex.smul_re,
      smul_eq_mul] <;> rcases ha.lt_or_eq with ha' | ha'
    · nlinarith [mul_pos ha' hx1, mul_nonneg hb hy1.le]
    · subst ha'; simp at hab; subst hab; simpa using hy1
    · nlinarith [mul_pos ha' (sub_pos.2 hx2), mul_nonneg hb (sub_pos.2 hy2).le]
    · subst ha'; simp at hab; subst hab; simpa using hy2
  have hRc : IsPreconnected Rc := by simpa using hconv 1
  have hLc : IsPreconnected Lc := by
    have e : Lc = {z : ℍ | k * (g⁻¹ • z).im < -1 * (g⁻¹ • z).re} := by
      ext z; simp only [Lc, mem_ofPred_eq]; constructor <;> intro h <;> linarith
    exact e ▸ hconv (-1)
  have hoff : ∀ z ∈ range l, z ∉ Rc ∧ z ∉ Lc := fun z hz => by
    have := abs_le.1 (hk z hz)
    exact ⟨fun h : k * _ < _ => by linarith, fun h : _ < -(k * _) => by linarith⟩
  -- each side is preconnected, and each cone meets the side at its ends
  obtain ⟨V', W', hV', hW', hV'p, hW'p, hd', hVW', -⟩ := hline.exists_sides
  have hRl : Disjoint Rc (range l) := disjoint_left.2 fun z hz hzl => (hoff z hzl).1 hz
  have hLl : Disjoint Lc (range l) := disjoint_left.2 fun z hz hzl => (hoff z hzl).2 hz
  have hpt : ∀ σ : ℝ, ∃ u : ℕ → ℍ, (∀ n, (g⁻¹ • u n).re = σ ∧ (g⁻¹ • u n).im ≤ 1 / (2 * k)) ∧
      Tendsto (fun n => ((g⁻¹ • u n : ℍ) : ℂ)) atTop (𝓝 (σ : ℂ)) := by
    intro σ
    have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / (2 * k) * (1 / (n + 1)) := fun n => by positivity
    refine ⟨fun n => g • UpperHalfPlane.mk ⟨σ, 1 / (2 * k) * (1 / (n + 1))⟩ (hpos n), fun n => ?_,
      ?_⟩
    · rw [inv_smul_smul]
      exact ⟨rfl, mul_le_of_le_one_right (by positivity)
        ((div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)]))⟩
    · simp only [inv_smul_smul]
      have e : ∀ n : ℕ, (⟨σ, 1 / (2 * k) * (1 / (n + 1))⟩ : ℂ) =
          (σ : ℂ) + ((1 / (2 * k) * (1 / (n + 1)) : ℝ) : ℂ) * Complex.I := fun n =>
        Complex.ext (by simp [-Complex.ofReal_mul, -Complex.ofReal_div])
          (by simp [-Complex.ofReal_mul, -Complex.ofReal_div])
      refine Tendsto.congr (fun n => (e n).symm) ?_
      have h0 : Tendsto (fun n : ℕ => 1 / (2 * k) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 / (2 * k))
      simpa using ((Complex.continuous_ofReal.tendsto 0).comp h0).mul_const Complex.I
        |>.const_add (σ : ℂ)
  have hhalf : k * (1 / (2 * k)) < 1 := by field_simp; norm_num
  obtain ⟨u, hu, hulim⟩ := hpt 1
  obtain ⟨v, hv, hvlim⟩ := hpt (-1)
  obtain ⟨n, hn⟩ := ((hends u 1 hulim).2 one_pos).exists
  obtain ⟨m, hm⟩ := ((hends v (-1) hvlim).1 (by norm_num)).exists
  have hun : u n ∈ Rc := by
    show k * (g⁻¹ • u n).im < (g⁻¹ • u n).re
    rw [(hu n).1]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hu n).2 hk0.le) hhalf
  have hvm : v m ∈ Lc := by
    show (g⁻¹ • v m).re < -(k * (g⁻¹ • v m).im)
    rw [(hv m).1]
    linarith [mul_le_mul_of_nonneg_left (hv m).2 hk0.le]
  have hRV : Rc ⊆ V := (subset_or_subset_of_sides hV hW hd.symm (union_comm W V ▸ hWV) hRc
    hRl).resolve_right fun h => disjoint_left.1 hd (h hun) hn
  have hLW : Lc ⊆ W := (subset_or_subset_of_sides hV hW hd.symm (union_comm W V ▸ hWV) hLc
    hLl).resolve_left fun h => disjoint_left.1 hd hm (h hvm)
  -- the two pairs of sides are the same
  have hoff' : ∀ {O : Set ℍ}, O ⊆ V' ∪ W' → Disjoint O (range l) := fun hO =>
    disjoint_left.2 fun z hz hzl => (hVW' ▸ hO hz : z ∈ (range l)ᶜ) hzl
  have hsplit : ∀ {O : Set ℍ}, IsPreconnected O → O ⊆ V' ∪ W' → O ⊆ V ∨ O ⊆ W :=
    fun hO hO' => subset_or_subset_of_sides hV hW hd.symm (union_comm W V ▸ hWV) hO (hoff' hO')
  have hU : V' ∪ W' = V ∪ W := hVW'.trans (union_comm V W ▸ hWV.symm)
  have same : ∀ {A B : Set ℍ}, A ∪ B = V ∪ W → A ⊆ V → B ⊆ W → A = V ∧ B = W :=
    fun {A B} hAB hA hB =>
      ⟨hA.antisymm fun z hz => ((hAB ▸ Or.inl hz : z ∈ A ∪ B)).resolve_right fun h =>
          disjoint_left.1 hd (hB h) hz,
        hB.antisymm fun z hz => ((hAB ▸ Or.inr hz : z ∈ A ∪ B)).resolve_left fun h =>
          disjoint_left.1 hd hz (hA h)⟩
  have hVne : ∀ {A B : Set ℍ}, A ∪ B = V ∪ W → ¬ (A ⊆ W ∧ B ⊆ W) ∧ ¬ (A ⊆ V ∧ B ⊆ V) :=
    fun {A B} hAB => ⟨fun h => disjoint_left.1 hd
        ((union_subset h.1 h.2) (hAB ▸ Or.inl (hRV hun))) (hRV hun),
      fun h => disjoint_left.1 hd (hLW hvm)
        ((union_subset h.1 h.2) (hAB ▸ Or.inr (hLW hvm)))⟩
  rcases hsplit hV'p subset_union_left with h1 | h1 <;>
    rcases hsplit hW'p subset_union_right with h2 | h2
  · exact absurd ⟨h1, h2⟩ (hVne hU).2
  · obtain ⟨rfl, rfl⟩ := same hU h1 h2
    exact ⟨V', W', k, hV, hW, hV'p, hW'p, hd', hVW', hRV, hLW⟩
  · obtain ⟨rfl, rfl⟩ := same (by rwa [union_comm]) h2 h1
    exact ⟨W', V', k, hV, hW, hW'p, hV'p, hd'.symm, union_comm V' W' ▸ hVW', hRV, hLW⟩
  · exact absurd ⟨h1, h2⟩ (hVne hU).1

omit [T2Space S] [Finite κ] in
/-- A set on the left of a frame is on the right of the frame turned about `i`. -/
theorem IsAxisFrame.isRightOf_flip (h : IsAxisFrame p c L g) {V W : Set ℍ} {k : ℝ} (hV : IsOpen V)
    (hW : IsOpen W) (hVp : IsPreconnected V) (hWp : IsPreconnected W) (hd : Disjoint V W)
    (hVW : V ∪ W = Lᶜ) (hr : ∀ z : ℍ, k * (g⁻¹ • z).im < (g⁻¹ • z).re → z ∈ V)
    (hl : ∀ z : ℍ, (g⁻¹ • z).re < -(k * (g⁻¹ • z).im) → z ∈ W) (hRW : R ⊆ W) :
    IsRightOf p c R L (g * axisFlip) := by
  have hflip : ∀ z : ℍ, ((g * axisFlip)⁻¹ • z).re =
      -(g⁻¹ • z).re / ((g⁻¹ • z).re ^ 2 + (g⁻¹ • z).im ^ 2) ∧
    ((g * axisFlip)⁻¹ • z).im = (g⁻¹ • z).im / ((g⁻¹ • z).re ^ 2 + (g⁻¹ • z).im ^ 2) :=
    fun z => by rw [mul_axisFlip_inv_smul]; exact axisFlip_smul_re _
  refine ⟨h.flip, W, V, k, hW, hV, hWp, hVp, hd.symm, union_comm W V ▸ hVW, hRW,
    fun z hz => hl z ?_, fun z hz => hr z ?_⟩ <;>
    (have hD : 0 < (g⁻¹ • z).re ^ 2 + (g⁻¹ • z).im ^ 2 := by
      nlinarith [(g⁻¹ • z).im_pos, sq_nonneg (g⁻¹ • z).re]) <;>
    rw [(hflip z).1, (hflip z).2, ← mul_div_assoc] at hz
  · rw [div_lt_div_iff_of_pos_right hD] at hz
    linarith
  · rw [← neg_div, div_lt_div_iff_of_pos_right hD] at hz
    linarith

/-- A connected set off a lift is on the right in one of a frame and the frame turned about
`i`. -/
theorem IsAxisFrame.isRightOf_or (hp : IsUniformization Δ p) (hc : IsPantsSystem c)
    (h : IsAxisFrame p c L g) (hR : IsPreconnected R) (hRL : Disjoint R L) :
    IsRightOf p c R L g ∨ IsRightOf p c R L (g * axisFlip) := by
  obtain ⟨V, W, k, hV, hW, hVp, hWp, hd, hVW, hr, hl⟩ := h.exists_sides hp hc
  rcases subset_or_subset_of_sides hV hW hd hVW hR hRL with hRV | hRW
  · exact Or.inl ⟨h, V, W, k, hV, hW, hVp, hWp, hd, hVW, hRV, hr, hl⟩
  · exact Or.inr (h.isRightOf_flip hV hW hVp hWp hd hVW hr hl hRW)

omit [T2Space S] [Finite κ] in
/-- **The ends of a region are on its side.** -/
theorem IsRightOf.mul_pos_of_hasTail (h : IsRightOf p c R L g) (ht : HasTail R g')
    (hne : (g⁻¹ * g') 0 0 * (g⁻¹ * g') 1 0 ≠ 0) :
    0 < (g⁻¹ * g') 0 0 * (g⁻¹ * g') 1 0 := by
  obtain ⟨-, V, W, k, hV, hW, -, -, hd, -, hRV, -, hl⟩ := h
  obtain ⟨w₀, hw₀⟩ := ht
  by_contra hle
  have hneg := lt_of_le_of_ne (not_lt.1 hle) hne
  obtain ⟨B, hB⟩ := eventually_atTop.1
    (((tendsto_re_div_im_dil (g⁻¹ * g') w₀).2 hneg).eventually_lt_atBot (-k))
  obtain ⟨s, hs, hmem⟩ := hw₀ B
  have hlt := hB s hs.le
  rw [mul_smul, div_lt_iff₀ (g⁻¹ • g' • dil s • w₀).im_pos, neg_mul] at hlt
  exact disjoint_left.1 (hd.closure_left hW) (closure_mono hRV hmem) (hl _ hlt)

/-- In two frames of one lift with a region on the right of both, the axis is not turned. -/
theorem IsRightOf.diagonal (hp : IsUniformization Δ p) (hc : IsPantsSystem c) (hR : R.Nonempty)
    (h : IsRightOf p c R L g) (h' : IsRightOf p c R L g') :
    (g⁻¹ * g') 0 1 = 0 ∧ (g⁻¹ * g') 1 0 = 0 := by
  refine (h.1.diagonal_or hp hc h'.1).resolve_right fun ⟨h00, h11⟩ => ?_
  obtain ⟨-, V, W, k, hV, hW, -, -, hd, hVW, hRV, -, hl⟩ := h
  obtain ⟨-, V', W', k', hV', hW', hV'p, -, hd', hVW', hRV', hr', -⟩ := h'
  obtain ⟨z₀, hz₀⟩ := hR
  have hVV : V' ⊆ V := (subset_or_subset_of_sides hV hW hd hVW hV'p
    (disjoint_left.2 fun z hz hzL => (hVW' ▸ Or.inl hz : z ∈ Lᶜ) hzL)).resolve_right
      fun hsub => disjoint_left.1 hd (hRV hz₀) (hsub (hRV' hz₀))
  set z : ℍ := g' • UpperHalfPlane.mk ⟨max (max k k') 0 + 1, 1⟩ one_pos with hz
  have hzV : z ∈ V' := hr' z (by
    rw [hz, inv_smul_smul]
    show k' * 1 < max (max k k') 0 + 1
    linarith [le_max_right k k', le_max_left (max k k') 0])
  refine disjoint_left.1 hd (hVV hzV) (hl z ?_)
  have hd2 := sl2_det (g⁻¹ * g')
  rw [h00, h11] at hd2
  have hratio := re_div_im_smul (g⁻¹ * g') (UpperHalfPlane.mk ⟨max (max k k') 0 + 1, 1⟩ one_pos)
  rw [mul_smul, h00, h11, div_eq_iff (UpperHalfPlane.im_ne_zero _)] at hratio
  rw [hz, hratio, ← neg_mul]
  refine mul_lt_mul_of_pos_right ?_ (UpperHalfPlane.im_pos _)
  show ((0 * (max (max k k') 0 + 1) + (g⁻¹ * g') 0 1) *
    ((g⁻¹ * g') 1 0 * (max (max k k') 0 + 1) + 0) + 0 * (g⁻¹ * g') 1 0 * 1 ^ 2) / 1 < -k
  have e : (g⁻¹ * g') 0 1 * ((g⁻¹ * g') 1 0 * (max (max k k') 0 + 1)) =
      -(max (max k k') 0 + 1) := by linear_combination -(max (max k k') 0 + 1) * hd2
  simp only [zero_mul, zero_add, add_zero, div_one, e]
  linarith [le_max_left k k', le_max_left (max k k') 0]

/-- A lift in the closure of a region is a tail of it in each of its frames. -/
theorem IsAxisFrame.hasTail (hp : IsUniformization Δ p) (hc : IsPantsSystem c)
    (h : IsAxisFrame p c L g) (hsub : L ⊆ closure R) : HasTail R g := by
  obtain ⟨i, l, N, s, k, hl, rfl, hN, hNl, hs, hNg, -⟩ := h.exists_dil hp hc
  refine ⟨g⁻¹ • l 0, fun B => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n : ℤ, B < n * s := by
    rcases lt_or_gt_of_ne hs with h | h
    · obtain ⟨n, hn⟩ := exists_nat_gt (B / -s)
      refine ⟨-n, ?_⟩
      rw [div_lt_iff₀ (neg_pos.2 h)] at hn
      push_cast
      linarith
    · obtain ⟨n, hn⟩ := exists_nat_gt (B / s)
      exact ⟨n, by rw [div_lt_iff₀ h] at hn; exact_mod_cast hn⟩
  refine ⟨n * s, hn, ?_⟩
  rw [← dil_zpow, ← zpow_smul_of_smul hNg, smul_inv_smul, ← hNl]
  exact hsub (mem_range_self _)

end Teichmuller
