/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Teichmuller.Penner.PantsSeamPingPong

/-!
# Two boundary elements next to an axis

The coordinate `q` has the imaginary axis over a curve of a union `U` of closed geodesics, and
the dilation by `t` is a period.  A seam pair is a period `h` such that the ends of `h` and of
`k = dil t * h` on the right are ends of boundary elements: ends of outermost lines over `U`, or
single points that go to punctures.  Then, with `p = -d/c` and `q = -b/a` the ends of the line
that `h` moves to the axis, the ends of `h`, `p`, `q` and the ends of `k` follow each other in
this order.

## Main definitions and statements

* `Teichmuller.LineIn`, `IsSeamChart`, `IsBoundaryEnds`, `IsSeamPair`.
* `Teichmuller.IsBoundaryEnds.eq_or_lt_or_gt`: two boundary elements.
* `Teichmuller.IsSeamPair.order`: the order.
* `Teichmuller.IsSeamPair.next`: the pair after a half turn of the pants.
* `Teichmuller.IsSeamPair.exists_hexagon`: the three circles.
-/

open UpperHalfPlane Topology Filter Set
open scoped MatrixGroups

noncomputable section

namespace Teichmuller

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar}
  {q : ℍ → S} {U : Set S} {t : ℝ}

/-- The semicircle over `[u, v]` lies over `U`. -/
def LineIn (q : ℍ → S) (U : Set S) (u v : ℝ) : Prop :=
  ∀ z, lineForm u v z = 0 → q z ∈ U

omit [TopologicalSpace S] in
/-- The ends of a line may be exchanged. -/
theorem LineIn.symm {u v : ℝ} (h : LineIn q U u v) : LineIn q U v u := fun z hz =>
  h z (by rw [← hz, lineForm, lineForm]; ring)

omit [TopologicalSpace S] in
/-- A period carries lines over `U` to lines over `U`. -/
theorem LineIn.smul {g : SL(2, ℝ)} (hg : ∀ z, q (g • z) = q z) {u v : ℝ} (h : LineIn q U u v)
    (hu : g 1 0 * u + g 1 1 ≠ 0) (hv : g 1 0 * v + g 1 1 ≠ 0) :
    LineIn q U (boundaryMob g u) (boundaryMob g v) := by
  intro z hz
  have e := lineForm_smul g hu hv (g⁻¹ • z)
  rw [smul_inv_smul, hz, zero_mul] at e
  rw [← smul_inv_smul g z, hg]
  exact h _ e.symm

/-- The radial arc at height `R` goes to a puncture. -/
def TendsPuncture (ι : S → Sbar) (q : ℍ → S) (R : {R : ℝ // 0 < R}) : Prop :=
  ∃ w, w ∉ range ι ∧ Tendsto (fun s => ι (q (radialPoint R s))) atTop (𝓝 w)

/-- What is needed of a coordinate along an axis over `U`: on the right, the points over `U` lie
on lines that are disjoint or nested with different ends, and no arc into a puncture ends at an
end of a line. -/
structure IsSeamChart (ι : S → Sbar) (q : ℍ → S) (U : Set S) (t : ℝ) : Prop where
  t_pos : 0 < t
  covering : IsCoveringMap q
  periodic : ∀ z, q (dil t • z) = q z
  axis : ∀ z : ℍ, z.re = 0 → q z ∈ U
  lines : ∀ z : ℍ, 0 < z.re → q z ∈ U →
    ∃ u v, 0 < u ∧ u < v ∧ lineForm u v z = 0 ∧ LineIn q U u v
  trichotomy : ∀ u v u' v', 0 < u → u < v → 0 < u' → u' < v' → LineIn q U u v →
    LineIn q U u' v' → (u = u' ∧ v = v') ∨ v < u' ∨ v' < u ∨ (u < u' ∧ v' < v) ∨
      (u' < u ∧ v < v')
  cusp : ∀ (R : {R : ℝ // 0 < R}) u v, 0 < u → u < v → LineIn q U u v →
    TendsPuncture ι q R → (R : ℝ) ≠ u ∧ (R : ℝ) ≠ v

/-- The ends on the right of a boundary element: an outermost line over `U` or a puncture. -/
structure IsBoundaryEnds (ι : S → Sbar) (q : ℍ → S) (U : Set S) (x₁ x₂ : ℝ) : Prop where
  pos : 0 < x₁
  le : x₁ ≤ x₂
  line : x₁ < x₂ → LineIn q U x₁ x₂
  puncture : x₁ = x₂ → TendsPuncture ι q ⟨x₁, pos⟩
  outermost : ∀ u v, 0 < u → u < x₁ → x₂ < v → ¬ LineIn q U u v

/-- A line and a boundary element. -/
theorem IsBoundaryEnds.line_cases (hC : IsSeamChart ι q U t) {x₁ x₂ : ℝ}
    (hx : IsBoundaryEnds ι q U x₁ x₂) {u v : ℝ} (hu : 0 < u) (huv : u < v)
    (h : LineIn q U u v) :
    (u = x₁ ∧ v = x₂) ∨ v < x₁ ∨ x₂ < u ∨ (x₁ < u ∧ v < x₂) := by
  rcases eq_or_lt_of_le hx.le with e | e
  · obtain ⟨h1, h2⟩ := hC.cusp ⟨x₁, hx.pos⟩ u v hu huv h (hx.puncture e)
    simp only at h1 h2
    rcases lt_or_gt_of_ne h2 with h2' | h2'
    · rcases lt_or_gt_of_ne h1 with h1' | h1'
      · exact Or.inr (Or.inr (Or.inl (e ▸ h1')))
      · exact absurd h (hx.outermost u v hu h1' (e ▸ h2'))
    · exact Or.inr (Or.inl h2')
  · rcases hC.trichotomy u v x₁ x₂ hu huv hx.pos e h (hx.line e) with
      h' | h' | h' | ⟨h1, h2⟩ | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (Or.inl h'))
    · exact absurd h (hx.outermost u v hu h1 h2)
    · exact Or.inr (Or.inr (Or.inr h'))

/-- **Two boundary elements** are equal or side by side. -/
theorem IsBoundaryEnds.eq_or_lt_or_gt (hC : IsSeamChart ι q U t) {x₁ x₂ y₁ y₂ : ℝ}
    (hx : IsBoundaryEnds ι q U x₁ x₂) (hy : IsBoundaryEnds ι q U y₁ y₂) :
    (x₁ = y₁ ∧ x₂ = y₂) ∨ x₂ < y₁ ∨ y₂ < x₁ := by
  rcases eq_or_lt_of_le hx.le with e | e
  · rcases eq_or_lt_of_le hy.le with e' | e'
    · rcases lt_trichotomy x₁ y₁ with h | h | h
      · exact Or.inr (Or.inl (e ▸ h))
      · exact Or.inl ⟨h, by rw [← e, ← e', h]⟩
      · exact Or.inr (Or.inr (e' ▸ h))
    · rcases hx.line_cases hC hy.pos e' (hy.line e') with h | h | h | h
      · exact absurd (h.1.trans (e.trans h.2.symm)) e'.ne
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
      · exact absurd (h.1.trans (e'.trans h.2)) e.not_lt
  · rcases hy.line_cases hC hx.pos e (hx.line e) with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact absurd (hy.line (h.1.trans (e.trans h.2)))
        (hx.outermost y₁ y₂ hy.pos h.1 h.2)

/-- A dilation moves boundary elements to boundary elements. -/
theorem IsBoundaryEnds.dil_mul (hC : IsSeamChart ι q U t) {w₁ w₂ : ℝ}
    (hw : IsBoundaryEnds ι q U w₁ w₂) :
    IsBoundaryEnds ι q U (Real.exp (2 * t) * w₁) (Real.exp (2 * t) * w₂) := by
  set μ := Real.exp (2 * t) with hμdef
  have hμ : 0 < μ := Real.exp_pos _
  have hinv : ∀ z, q ((dil t)⁻¹ • z) = q z := fun z => by
    conv_rhs => rw [← smul_inv_smul (dil t) z, hC.periodic]
  have hmob : ∀ w, boundaryMob (dil t) w = μ * w ∧ dil t 1 0 * w + dil t 1 1 ≠ 0 := fun w => by
    refine ⟨?_, by simp [dil_apply, Real.exp_ne_zero]⟩
    simp only [boundaryMob, dil_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    rw [hμdef, two_mul, Real.exp_add, Real.exp_neg]
    field_simp
    ring
  refine ⟨mul_pos hμ hw.pos, mul_le_mul_of_nonneg_left hw.le hμ.le, fun h' => ?_, fun e => ?_,
    fun u v hu hu1 hv hl => ?_⟩
  · rw [← (hmob w₁).1, ← (hmob w₂).1]
    exact (hw.line (lt_of_mul_lt_mul_left h' hμ.le)).smul hC.periodic (hmob _).2 (hmob _).2
  · obtain ⟨v, hv, hl⟩ := hw.puncture (mul_left_cancel₀ hμ.ne' e)
    refine ⟨v, hv, hl.congr fun s => ?_⟩
    rw [← hC.periodic (radialPoint _ s), dil_smul_radialPoint]
  · refine hw.outermost (u / μ) (v / μ) (div_pos hu hμ) ((div_lt_iff₀ hμ).2 (by linarith))
      ((lt_div_iff₀ hμ).2 (by linarith)) fun z hz => ?_
    rw [← hC.periodic z]
    refine hl _ ?_
    have e := lineForm_smul (dil t) (hmob (u / μ)).2 (hmob (v / μ)).2 z
    rw [(hmob _).1, (hmob _).1, mul_div_cancel₀ _ hμ.ne', mul_div_cancel₀ _ hμ.ne', hz] at e
    exact (mul_eq_zero.1 e).resolve_right
      (mul_ne_zero (denom_sq_pos _ z).ne' (mul_ne_zero (hmob _).2 (hmob _).2))

/-- The entries of the inverse of the second map. -/
theorem coe_dil_mul_inv (t : ℝ) (h : SL(2, ℝ)) : (((dil t * h)⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
    !![Real.exp (-t) * h 1 1, -(Real.exp t * h 0 1);
      -(Real.exp (-t) * h 1 0), Real.exp t * h 0 0] := by
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.SpecialLinearGroup.coe_mul, dil_apply,
    Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- A period `h` such that `h` and `dil t * h` have the ends `x₁, x₂` and `y₁, y₂` of boundary
elements, with the axis not linked to its image. -/
structure IsSeamPair (ι : S → Sbar) (q : ℍ → S) (U : Set S) (t : ℝ) (h : SL(2, ℝ))
    (x₁ x₂ y₁ y₂ : ℝ) : Prop where
  periodic : ∀ z, q (h • z) = q z
  first : IsBoundaryEnds ι q U x₁ x₂
  second : IsBoundaryEnds ι q U y₁ y₂
  sum₁ : h 1 0 * (x₁ + x₂) = h 0 0 - h 1 1
  prod₁ : h 1 0 * (x₁ * x₂) = -h 0 1
  sum₂ : h 1 0 * (y₁ + y₂) = Real.exp (2 * t) * h 0 0 - h 1 1
  prod₂ : h 1 0 * (y₁ * y₂) = -(Real.exp (2 * t) * h 0 1)
  unlinked : 0 < h 0 0 * h 0 1 * h 1 0 * h 1 1

namespace IsSeamPair

variable {h : SL(2, ℝ)} {x₁ x₂ y₁ y₂ : ℝ}

/-- The point that `h` sends to infinity. -/
def pole (h : SL(2, ℝ)) : ℝ := -h 1 1 / h 1 0

/-- The point that `h` sends to zero. -/
def root (h : SL(2, ℝ)) : ℝ := -h 0 1 / h 0 0

/-- The image of infinity. -/
def top (h : SL(2, ℝ)) : ℝ := h 0 0 / h 1 0

section

variable (hP : IsSeamPair ι q U t h x₁ x₂ y₁ y₂)
include hP

omit [TopologicalSpace S] in
/-- The entries do not vanish. -/
theorem entries : h 0 0 ≠ 0 ∧ h 0 1 ≠ 0 ∧ h 1 0 ≠ 0 ∧ h 1 1 ≠ 0 := by
  have := hP.unlinked.ne'
  simp only [ne_eq, mul_eq_zero, not_or] at this
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := this
  exact ⟨h1, h2, h3, h4⟩

omit [TopologicalSpace S] in
/-- The relations in the normalised entries `α = a / c`, `β = b / c`, `δ = d / c`. -/
theorem normalised : ∃ β δ : ℝ, h 0 1 = β * h 1 0 ∧ h 1 1 = δ * h 1 0 ∧
    pole h = -δ ∧ top h * root h = -β ∧ x₁ + x₂ = top h - δ ∧ x₁ * x₂ = -β ∧
    y₁ + y₂ = Real.exp (2 * t) * top h - δ ∧ y₁ * y₂ = -(Real.exp (2 * t) * β) ∧
    0 < top h * δ - β ∧ β < 0 ∧ δ < 0 ∧ 0 < top h ∧ h 0 0 = top h * h 1 0 := by
  obtain ⟨ha, hb, hc, hd⟩ := hP.entries
  have hdet := sl2_det h
  have hu := hP.unlinked
  have hs₁ := hP.sum₁
  have hp₁ := hP.prod₁
  have hs₂ := hP.sum₂
  have hp₂ := hP.prod₂
  simp only [pole, root, top]
  set a := h 0 0
  set b := h 0 1
  set c := h 1 0
  set d := h 1 1
  have es : x₁ + x₂ = a / c - d / c := by rw [← sub_div, eq_div_iff hc]; linarith
  have ep : x₁ * x₂ = -(b / c) := by rw [← neg_div, eq_div_iff hc]; linarith
  have hx : 0 < x₁ * x₂ := mul_pos hP.first.pos (hP.first.pos.trans_le hP.first.le)
  have hβ : b / c < 0 := by linarith
  have hαδ : a / c * (d / c) < 0 := by
    by_contra hnn
    have : a * b * c * d = b / c * (a / c * (d / c)) * c ^ 4 := by field_simp
    rw [this] at hu
    have : b / c * (a / c * (d / c)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hβ.le (not_lt.1 hnn)
    have hc4 : 0 < c ^ 4 := by positivity
    nlinarith
  have hsum : 0 < a / c - d / c := by
    rw [← es]; linarith [hP.first.pos, hP.first.le]
  have hpos : 0 < a / c ∧ d / c < 0 := by
    rcases mul_neg_iff.1 hαδ with h' | h'
    · exact h'
    · linarith [h'.1, h'.2]
  refine ⟨b / c, d / c, (div_mul_cancel₀ b hc).symm, (div_mul_cancel₀ d hc).symm, neg_div c d,
    by field_simp, es, ep, ?_, ?_, ?_, hβ, hpos.2, hpos.1, (div_mul_cancel₀ a hc).symm⟩
  · rw [← mul_div_assoc, ← sub_div, eq_div_iff hc]; linarith
  · rw [← mul_div_assoc, ← neg_div, eq_div_iff hc]; linarith
  · have : a / c * (d / c) - b / c = 1 / c ^ 2 := by
      field_simp
      linarith
    rw [this]
    positivity

/-- The line that `h` moves to the axis lies over `U`. -/
theorem lineIn_pole (hC : IsSeamChart ι q U t) : LineIn q U (pole h) (root h) := by
  intro z hz
  obtain ⟨β, δ, hb, hd, hp, hq, -, -, -, -, -, -, -, -, hta⟩ := hP.normalised
  have key : (h • z).re = 0 := by
    rw [re_smul_eq, div_eq_zero_iff]
    refine Or.inl ?_
    rw [lineForm, hp] at hz
    rw [hb, hd, hta]
    linear_combination (h 1 0 ^ 2 * top h) * hz + (h 1 0 ^ 2 * z.re + h 1 0 ^ 2 * δ) * hq
  have := hC.axis _ key
  rwa [hP.periodic] at this

/-- **The order** of the ends: those of `h`, the line that `h` moves to the axis, those of the
second element. -/
theorem order (hC : IsSeamChart ι q U t) :
    0 < top h ∧ top h < x₁ ∧ x₂ < pole h ∧ pole h < root h ∧ root h < y₁ ∧
      y₂ < Real.exp (2 * t) * top h := by
  obtain ⟨β, δ, -, -, hp, hq, hs, hx, hs', hy, hκ, hβ, hδ, hα, -⟩ := hP.normalised
  have hM := hP.lineIn_pole hC
  rw [hp] at hM ⊢
  set μ := Real.exp (2 * t)
  have hμ : 1 < μ := Real.one_lt_exp_iff.2 (by linarith [hC.t_pos])
  set α := top h
  set r := root h
  have hr : r = -β / α := by rw [eq_div_iff hα.ne', mul_comm, hq]
  have hr0 : 0 < r := hr ▸ div_pos (by linarith) hα
  have hpr : -δ < r := by rw [hr, lt_div_iff₀ hα]; linarith
  have hrα : α * r = -β := hq
  -- the ends against the two ends of the line
  have out : ∀ {w₁ w₂ m : ℝ}, 0 < (m - w₁) * (m - w₂) → w₁ ≤ w₂ → m < w₁ ∨ w₂ < m := by
    intro w₁ w₂ m h hw
    rcases mul_pos_iff.1 h with h | h
    · exact Or.inr (by linarith [h.2])
    · exact Or.inl (by linarith [h.1])
  have hp₁ : 0 < (-δ - x₁) * (-δ - x₂) := by
    have : (-δ - x₁) * (-δ - x₂) = α * δ - β := by linear_combination δ * hs + hx
    linarith
  have hq₁ : 0 < (r - x₁) * (r - x₂) := by
    have : α * ((r - x₁) * (r - x₂)) = r * (α * δ - β) := by
      linear_combination (-α * r) * hs + α * hx + (r - α) * hrα
    nlinarith [mul_pos hr0 hκ]
  have hp₂ : 0 < (-δ - y₁) * (-δ - y₂) := by
    have : (-δ - y₁) * (-δ - y₂) = μ * (α * δ - β) := by linear_combination δ * hs' + hy
    nlinarith [mul_pos (zero_lt_one.trans hμ) hκ]
  have hq₂ : 0 < (r - y₁) * (r - y₂) := by
    have : α * ((r - y₁) * (r - y₂)) = r * (α * δ - β) := by
      linear_combination (-α * r) * hs' + α * hy + (r - μ * α) * hrα
    nlinarith [mul_pos hr0 hκ]
  have side : ∀ {w₁ w₂ : ℝ}, IsBoundaryEnds ι q U w₁ w₂ → 0 < (-δ - w₁) * (-δ - w₂) →
      0 < (r - w₁) * (r - w₂) → r < w₁ ∨ w₂ < -δ := by
    intro w₁ w₂ hw h1 h2
    rcases out h1 hw.le with h1 | h1
    · rcases out h2 hw.le with h2 | h2
      · exact Or.inl h2
      · exact absurd hM (hw.outermost _ _ (by linarith) h1 h2)
    · exact Or.inr h1
  have hx₂ := hP.first.le
  have hy₂ := hP.second.le
  rcases side hP.first hp₁ hq₁ with hX | hX <;> rcases side hP.second hp₂ hq₂ with hY | hY
  · -- both after the line
    exfalso
    have inside : ∀ w, (w = x₁ ∨ w = x₂) → y₁ < w ∧ w < y₂ := by
      intro w hw
      have hwr : r < w := by rcases hw with rfl | rfl <;> linarith
      have e0 : w ^ 2 + (δ - α) * w - β = 0 := by
        rcases hw with rfl | rfl <;> linear_combination w * hs - hx
      have e : (w - y₁) * (w - y₂) = (1 - μ) * (α * w + β) := by
        linear_combination e0 + (-w) * hs' + hy
      have : (w - y₁) * (w - y₂) < 0 := by
        rw [e]
        exact mul_neg_of_neg_of_pos (by linarith) (by nlinarith)
      rcases mul_neg_iff.1 this with h' | h' <;> constructor <;> linarith [h'.1, h'.2]
    obtain ⟨h1, -⟩ := inside x₁ (Or.inl rfl)
    obtain ⟨-, h2⟩ := inside x₂ (Or.inr rfl)
    exact hP.first.outermost y₁ y₂ hP.second.pos h1 h2
      (hP.second.line (by linarith))
  · -- the second element before, the first after
    exfalso
    have := mul_lt_mul_of_pos_right hμ hα
    linarith
  · refine ⟨hα, ?_, hX, hpr, hY, ?_⟩
    · have h1 : 0 < (α - x₁) * (α - x₂) := by
        have : (α - x₁) * (α - x₂) = α * δ - β := by linear_combination (-α) * hs + hx
        linarith
      rcases out h1 hx₂ with h' | h'
      · exact h'
      · linarith
    · have h1 : 0 < (μ * α - y₁) * (μ * α - y₂) := by
        have : (μ * α - y₁) * (μ * α - y₂) = μ * (α * δ - β) := by
          linear_combination (-(μ * α)) * hs' + hy
        nlinarith [mul_pos (zero_lt_one.trans hμ) hκ]
      rcases out h1 hy₂ with h' | h'
      · linarith
      · exact h'
  · -- both before the line
    exfalso
    have inside : ∀ w, (w = y₁ ∨ w = y₂) → x₁ < w ∧ w < x₂ := by
      intro w hw
      have hwr : w < -δ := by rcases hw with rfl | rfl <;> linarith
      have e0 : w ^ 2 + (δ - μ * α) * w - μ * β = 0 := by
        rcases hw with rfl | rfl <;> linear_combination w * hs' - hy
      have e : (w - x₁) * (w - x₂) = (μ - 1) * (α * w + β) := by
        linear_combination e0 + (-w) * hs + hx
      have : (w - x₁) * (w - x₂) < 0 := by
        rw [e]
        exact mul_neg_of_pos_of_neg (by linarith) (by nlinarith)
      rcases mul_neg_iff.1 this with h' | h' <;> constructor <;> linarith [h'.1, h'.2]
    obtain ⟨h1, -⟩ := inside y₁ (Or.inl rfl)
    obtain ⟨-, h2⟩ := inside y₂ (Or.inr rfl)
    exact hP.second.outermost x₁ x₂ hP.first.pos h1 h2
      (hP.first.line (by linarith))

omit [TopologicalSpace S] in
/-- The map `h` has no fixed point. -/
theorem smul_ne (z : ℍ) : h • z ≠ z := by
  intro e
  obtain ⟨β, δ, hb, hd, -, -, hs, hx, -, -, -, -, -, -, hta⟩ := hP.normalised
  obtain ⟨-, -, hc, -⟩ := hP.entries
  have e' := sl2_smul_coe h z
  rw [e] at e'
  have hden : (h 1 0 : ℂ) * z + h 1 1 ≠ 0 := fun e'' => by
    have := congrArg Complex.im e''
    simp at this
    exact this.elim hc z.im_ne_zero
  rw [eq_div_iff hden] at e'
  have him := congrArg Complex.im e'
  have hre := congrArg Complex.re e'
  simp at him hre
  rw [hb, hd, hta] at hre
  rw [hd, hta] at him
  have h2 : z.re * 2 = x₁ + x₂ := by
    have : (z.re * 2 - (top h - δ)) * (h 1 0 * z.im) = 0 := by linear_combination him
    rw [hs]
    linarith [(mul_eq_zero.1 this).resolve_right (mul_ne_zero hc z.im_ne_zero)]
  have h3 : z.re ^ 2 - z.im ^ 2 - (x₁ + x₂) * z.re + x₁ * x₂ = 0 := by
    rw [hs, hx]
    refine mul_left_cancel₀ hc ?_
    linear_combination hre
  nlinarith [z.im_pos, sq_nonneg (x₁ - x₂), mul_pos z.im_pos z.im_pos]

/-- The three circles of a pair of pants. -/
theorem exists_hexagon (hC : IsSeamChart ι q U t) :
    IsHexagon t h √(x₁ * x₂) √(y₁ * y₂) (pole h) (root h) := by
  obtain ⟨β, δ, hb, hd, hp, hq, hs, hx, hs', hy, -, hβ, hδ, hα, hta⟩ := hP.normalised
  obtain ⟨ha, -, hc, -⟩ := hP.entries
  obtain ⟨-, -, h2, h3, h4, -⟩ := hP.order hC
  set μ := Real.exp (2 * t)
  have hμ : 1 < μ := Real.one_lt_exp_iff.2 (by linarith [hC.t_pos])
  have hx0 : 0 < x₁ * x₂ := by linarith
  have hy0 : 0 < y₁ * y₂ := by nlinarith
  have mean : ∀ {u v : ℝ}, 0 < u → u ≤ v → 2 * √(u * v) ≤ u + v ∧ √(u * v) ≤ v ∧ u ≤ √(u * v) :=
    fun {u v} hu huv => by
      have h0 := Real.sqrt_nonneg (u * v)
      have h1 := Real.sq_sqrt (mul_nonneg hu.le (hu.le.trans huv))
      refine ⟨?_, ?_, ?_⟩
      · nlinarith [sq_nonneg (u - v)]
      · nlinarith
      · nlinarith
  obtain ⟨m1, m2, -⟩ := mean hP.first.pos hP.first.le
  obtain ⟨n1, -, n3⟩ := mean hP.second.pos hP.second.le
  have hr0 : 0 < root h := by linarith [hP.first.pos, hP.first.le]
  constructor
  · exact Real.sqrt_pos.2 hx0
  · exact Real.sqrt_lt_sqrt hx0.le (by rw [hx, hy]; nlinarith)
  · rw [Real.sq_sqrt hy0.le, Real.sq_sqrt hx0.le, hx, hy, mul_neg]
  · exact h3
  · linarith [hP.first.pos, hP.first.le]
  · linarith
  · linarith
  · rw [Real.sq_sqrt hx0.le, hp]
    have h5 := mul_le_mul_of_nonneg_left m1 hr0.le
    rw [hs] at h5
    nlinarith
  · rw [Real.sq_sqrt hy0.le, hp]
    have h5 := mul_le_mul_of_nonneg_left n1 hr0.le
    rw [hs'] at h5
    nlinarith
  · exact ⟨ha, hc⟩
  · simp only [pole]
    field_simp
  · simp only [root]
    field_simp
  · rw [Real.sq_sqrt hx0.le]
    exact hP.prod₁

/-- The inverse of the second map of the pair is a period. -/
theorem periodic_next (hC : IsSeamChart ι q U t) (z : ℍ) : q ((dil t * h)⁻¹ • z) = q z := by
  conv_rhs => rw [← smul_inv_smul (dil t * h) z, mul_smul, hC.periodic, hP.periodic]

/-- **The next pair**: half a turn of the pants further along the axis. -/
theorem next (hC : IsSeamChart ι q U t) :
    IsSeamPair ι q U t (dil t * h)⁻¹ y₁ y₂ (Real.exp (2 * t) * x₁) (Real.exp (2 * t) * x₂) := by
  have e := fun i j => congrFun (congrFun (coe_dil_mul_inv t h) i) j
  have hexp : Real.exp (2 * t) * Real.exp (-t) = Real.exp t := by
    rw [← Real.exp_add]; ring_nf
  constructor
  · exact hP.periodic_next hC
  · exact hP.second
  · exact hP.first.dil_mul hC
  all_goals
    simp only [e, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
  · linear_combination -Real.exp (-t) * hP.sum₂ - h 0 0 * hexp
  · linear_combination -Real.exp (-t) * hP.prod₂ + h 0 1 * hexp
  · linear_combination -(Real.exp (-t) * Real.exp (2 * t)) * hP.sum₁ - h 0 0 * hexp
  · linear_combination -(Real.exp (-t) * Real.exp (2 * t) * Real.exp (2 * t)) * hP.prod₁ +
      (Real.exp (2 * t) * h 0 1) * hexp
  · have hu := hP.unlinked
    have : Real.exp (-t) * h 1 1 * -(Real.exp t * h 0 1) * -(Real.exp (-t) * h 1 0) *
        (Real.exp t * h 0 0) = (Real.exp (-t) * Real.exp t) ^ 2 *
          (h 0 0 * h 0 1 * h 1 0 * h 1 1) := by ring
    rw [this, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_pow, one_mul]
    exact hu

end

end IsSeamPair

end Teichmuller
