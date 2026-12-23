/-
The tail of a coupon with the rows of its ruled part turned about the core inside the foot.
-/
import Canon.Lemmas.RibbonGraph.TailIndep.Ruled
import Canon.Lemmas.RibbonGraph.TailIndep.SpunOfDiagram

/-!
# Turning the foot of a ruled tail

Near its foot the band of a tail is the vertical band of the plane `x = 1 / 2` of the cube over
a segment of the centre line: a ruled tail has there the constant core `(1 / 2, shift + column)`
and the constant rows `(0, 1)`. If the rows are turned about the core by a phase `φ`, a function
of the height that vanishes near the bottom and is a whole number of full turns from a height
inside the foot, the result is again a tail, ruled by the turned rows along the same core. Inside
the foot its chart is the chart of the tail followed by `RibbonGraphB.spinBand`, the turn of the
vertical band about the vertical axis over the foot of the middle column, and the normal vector
of its chart is `RibbonGraphB.spinNormal`.

## Main definitions and results

* `RibbonGraphB.Diagram.Tail.turn`: the tail with the rows turned inside the foot.
* `RibbonGraphB.Diagram.Tail.turn_chart_of_ge`, `turn_chart_of_lt`: its chart above the turned
  part, and inside the foot.
* `RibbonGraphB.Diagram.Tail.chartNormal_turn_of_lt`: the normal vector of its chart inside the
  foot.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {D : Diagram A B}

namespace Tail

variable {c : Fin D.graph.coupons} {T : D.Tail c} {t₁ : ℝ} {K w : ℝ → ℝ × ℝ}

/-- Inside the foot the rows of a ruled tail turned by the phase `φ` are the unit vectors
`(-sin φ, cos φ)`. -/
theorem IsRuled.turn_row_eq (h : T.IsRuled t₁ K w) (φ : ℝ → ℝ) {z : ℝ} (hz : z < T.margin)
    (hz' : z ≤ t₁ + T.depth) :
    ((Real.cos (φ z) * (w z).1 - Real.sin (φ z) * (w z).2,
      Real.sin (φ z) * (w z).1 + Real.cos (φ z) * (w z).2) : ℝ × ℝ) =
      (-Real.sin (φ z), Real.cos (φ z)) := by
  rw [(h.foot hz hz').2]
  simp

/-- Inside the foot the rows of a ruled tail turned by a phase do not vanish. -/
theorem IsRuled.turn_row_ne_zero (h : T.IsRuled t₁ K w) (φ : ℝ → ℝ) {z : ℝ} (hz : z < T.margin)
    (hz' : z ≤ t₁ + T.depth) :
    ((Real.cos (φ z) * (w z).1 - Real.sin (φ z) * (w z).2,
      Real.sin (φ z) * (w z).1 + Real.cos (φ z) * (w z).2) : ℝ × ℝ) ≠ 0 := by
  rw [h.turn_row_eq φ hz hz']
  intro h0
  have h1 : Real.sin (φ z) = 0 := by simpa using congrArg Prod.fst h0
  have h2 : Real.cos (φ z) = 0 := congrArg Prod.snd h0
  have h3 := Real.sin_sq_add_cos_sq (φ z)
  rw [h1, h2] at h3
  norm_num at h3

/-- Inside the foot the band of a ruled tail with its rows turned by a phase lies over the open
square. -/
theorem IsRuled.turn_mem_openSquare (h : T.IsRuled t₁ K w) (φ : ℝ → ℝ) {z : ℝ}
    (hz : z < T.margin) (hz' : z ≤ t₁ + T.depth) {ξ : ℝ} (hξ : ξ ∈ Icc (-T.halfWidth) T.halfWidth) :
    K z + ξ • ((Real.cos (φ z) * (w z).1 - Real.sin (φ z) * (w z).2,
      Real.sin (φ z) * (w z).1 + Real.cos (φ z) * (w z).2) : ℝ × ℝ) ∈ openSquare := by
  rw [h.turn_row_eq φ hz hz', (h.foot hz hz').1]
  have hs : |ξ * Real.sin (φ z)| ≤ T.halfWidth := by
    rw [abs_mul]
    calc |ξ| * |Real.sin (φ z)| ≤ T.halfWidth * 1 :=
          mul_le_mul (abs_le.2 hξ) (Real.abs_sin_le_one _) (abs_nonneg _) T.halfWidth_pos.le
      _ = T.halfWidth := mul_one _
  have hc : |ξ * Real.cos (φ z)| ≤ T.halfWidth := by
    rw [abs_mul]
    calc |ξ| * |Real.cos (φ z)| ≤ T.halfWidth * 1 :=
          mul_le_mul (abs_le.2 hξ) (Real.abs_cos_le_one _) (abs_nonneg _) T.halfWidth_pos.le
      _ = T.halfWidth := mul_one _
  have h1 := T.foot_pos
  have h2 := T.foot_lt
  obtain ⟨hs1, hs2⟩ := abs_le.1 hs
  obtain ⟨hc1, hc2⟩ := abs_le.1 hc
  simp only [openSquare, mem_prod, mem_Ioo, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, mul_neg]
  refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- The ruled tail with its rows turned about the core by the phase `φ`, a function of the
height that vanishes up to a height `ε > 0` and is a whole number `k` of full turns from a
height `ζ₀` inside the foot of the tail, where the band is vertical. The columns, the width, the
depth and the foot of the tail are not changed. -/
def turn (h : T.IsRuled t₁ K w) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {ε ζ₀ : ℝ} {k : ℤ}
    (hε : 0 < ε) (hζm : ζ₀ < T.margin) (hζt : ζ₀ < t₁ + T.depth) (hφ0 : ∀ z ≤ ε, φ z = 0)
    (hφ1 : ∀ z, ζ₀ ≤ z → φ z = k * (2 * Real.pi)) : D.Tail c :=
  T.rule h K (fun z => (Real.cos (φ z) * (w z).1 - Real.sin (φ z) * (w z).2,
      Real.sin (φ z) * (w z).1 + Real.cos (φ z) * (w z).2))
    h.contDiff_core
    (by
      have hw := h.contDiff_row
      fun_prop)
    hζt
    (fun z hz => ⟨rfl, by
      rw [hφ1 z hz, Real.cos_int_mul_two_pi,
        Real.sin_eq_zero_iff_cos_eq.2 (Or.inl (Real.cos_int_mul_two_pi k))]
      simp⟩)
    hε
    (fun z hz => ⟨rfl, by
      rw [hφ0 z hz.le]
      simp⟩)
    (fun z hz => h.turn_row_ne_zero φ (hz.2.trans_lt hζm) (hz.2.trans hζt.le))
    (fun z hz _ hξ => h.turn_mem_openSquare φ (hz.2.trans_lt hζm) (hz.2.trans hζt.le) hξ)

section Turn

variable (h : T.IsRuled t₁ K w) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {ε ζ₀ : ℝ} {k : ℤ}
  (hε : 0 < ε) (hζm : ζ₀ < T.margin) (hζt : ζ₀ < t₁ + T.depth) (hφ0 : ∀ z ≤ ε, φ z = 0)
  (hφ1 : ∀ z, ζ₀ ≤ z → φ z = k * (2 * Real.pi))

/-- Turning the rows of a ruled tail does not change its column. -/
@[simp] theorem turn_column : (T.turn h hφ hε hζm hζt hφ0 hφ1).column = T.column := rfl

/-- Turning the rows of a ruled tail does not change its half-width. -/
@[simp] theorem turn_halfWidth : (T.turn h hφ hε hζm hζt hφ0 hφ1).halfWidth = T.halfWidth := rfl

/-- Turning the rows of a ruled tail does not change its depth. -/
@[simp] theorem turn_depth : (T.turn h hφ hε hζm hζt hφ0 hφ1).depth = T.depth := rfl

/-- Turning the rows of a ruled tail does not change its shift. -/
@[simp] theorem turn_shift : (T.turn h hφ hε hζm hζt hφ0 hφ1).shift = T.shift := rfl

/-- From the height `ζ₀`, where the phase is a whole number of full turns, the chart of the tail
is not changed. -/
theorem turn_chart_of_ge {q : ℝ × ℝ} (hq : ζ₀ ≤ q.2 + T.depth) :
    (T.turn h hφ hε hζm hζt hφ0 hφ1).chart q = T.chart q :=
  rule_chart_of_ge h _ _ _ _ _ _ _ _ hq

/-- Inside the foot the chart of the tail with its rows turned is the chart of the tail followed
by the turn of the vertical band about the vertical axis over the foot of the middle column. -/
theorem turn_chart_of_lt {q : ℝ × ℝ} (hq : q.2 + T.depth < T.margin) (hq' : q.2 ≤ t₁) :
    (T.turn h hφ hε hζm hζt hφ0 hφ1).chart q =
      spinBand (T.shift + T.column) φ (T.chart q) := by
  have hz' : q.2 + T.depth ≤ t₁ + T.depth := by linarith
  unfold turn
  rw [rule_chart, ruleChart_of_le h hq', T.chart_foot q (by linarith)]
  unfold ruledChart spinBand atHeight
  beta_reduce
  rw [h.turn_row_eq φ hq hz', (h.foot hq hz').1]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_neg]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · simp only
    ring
  · simp only
    ring

/-- Inside the foot the normal vector of the chart of the tail with its rows turned is the
normal vector of the turned band. -/
theorem chartNormal_turn_of_lt {q : ℝ × ℝ} (hq : q.2 + T.depth < T.margin) (hq' : q.2 < t₁) :
    chartNormal (T.turn h hφ hε hζm hζt hφ0 hφ1).chart q =
      spinNormal (T.shift + T.column) φ (T.chart q) := by
  -- near `q` the chart is given by one formula
  set G : ℝ × ℝ → ℝ × ℝ × ℝ := fun p =>
    (1 / 2 - (p.1 - T.column) * Real.sin (φ (p.2 + T.depth)),
      T.shift + T.column + (p.1 - T.column) * Real.cos (φ (p.2 + T.depth)), p.2 + T.depth) with hG
  have ho : IsOpen {p : ℝ × ℝ | p.2 + T.depth < T.margin ∧ p.2 < t₁} :=
    (isOpen_lt (continuous_snd.add continuous_const) continuous_const).inter
      (isOpen_lt continuous_snd continuous_const)
  have he : (T.turn h hφ hε hζm hζt hφ0 hφ1).chart =ᶠ[𝓝 q] G := by
    filter_upwards [ho.mem_nhds ⟨hq, hq'⟩] with p hp
    rw [turn_chart_of_lt h hφ hε hζm hζt hφ0 hφ1 hp.1 hp.2.le, T.chart_foot p (by linarith [hp.1])]
    simp only [hG, spinBand]
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · simp only
      ring
    · simp only
      ring
  have hGs : ContDiff ℝ ∞ G := by
    simp only [hG]
    fun_prop
  have hd : DifferentiableAt ℝ G (q.1, q.2) := hGs.differentiable (by simp) _
  have hφd : HasDerivAt (fun s : ℝ => φ (s + T.depth)) (deriv φ (q.2 + T.depth)) q.2 := by
    have h1 : HasDerivAt φ (deriv φ (q.2 + T.depth)) (q.2 + T.depth) :=
      (hφ.differentiable (by simp) _).hasDerivAt
    have h2 := h1.comp q.2 ((hasDerivAt_id q.2).add_const T.depth)
    rw [mul_one] at h2
    exact h2
  have h1 : HasDerivAt (fun s : ℝ => G (s, q.2))
      (-Real.sin (φ (q.2 + T.depth)), Real.cos (φ (q.2 + T.depth)), 0) q.1 := by
    refine HasDerivAt.prodMk ?_ (HasDerivAt.prodMk ?_ (hasDerivAt_const q.1 (q.2 + T.depth)))
    · have := (((hasDerivAt_id q.1).sub_const T.column).mul_const
        (Real.sin (φ (q.2 + T.depth)))).const_sub (1 / 2)
      simpa using this
    · have := (((hasDerivAt_id q.1).sub_const T.column).mul_const
        (Real.cos (φ (q.2 + T.depth)))).const_add (T.shift + T.column)
      simpa using this
  have h2 : HasDerivAt (fun s : ℝ => G (q.1, s))
      (-((q.1 - T.column) * (Real.cos (φ (q.2 + T.depth)) * deriv φ (q.2 + T.depth))),
        (q.1 - T.column) * (-Real.sin (φ (q.2 + T.depth)) * deriv φ (q.2 + T.depth)), 1) q.2 := by
    refine HasDerivAt.prodMk ?_ (HasDerivAt.prodMk ?_ ?_)
    · exact (hφd.sin.const_mul (q.1 - T.column)).const_sub (1 / 2)
    · exact (hφd.cos.const_mul (q.1 - T.column)).const_add (T.shift + T.column)
    · simpa using (hasDerivAt_id q.2).add_const T.depth
  have hc := Real.sin_sq_add_cos_sq (φ (q.2 + T.depth))
  unfold chartNormal
  rw [he.fderiv_eq, fderiv_apply_one_zero hd h1, fderiv_apply_zero_one hd h2,
    T.chart_foot q (by linarith)]
  simp only [cross3, spinNormal]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only
    ring
  · simp only
    ring
  · simp only
    linear_combination ((q.1 - T.column) * deriv φ (q.2 + T.depth)) * hc

end Turn

end Tail

end Diagram

end RibbonGraphB

end
