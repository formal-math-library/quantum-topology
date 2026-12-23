/-
The family of framed curves that straightens an arc whose projection to a plane is injective.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.Secant
import Canon.Lemmas.RibbonGraph.SmoothStep
import Canon.RibbonGraph.Boundary
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Straightening an arc with injective planar projection

Points of space are triples `(x, y, t)` with depth `x` and height `t`. Let `γ` be an arc of the
cube from a point of the bottom face to a point of the top face, both of depth `x₀`, which is
vertical near its two ends and whose projection `(x, y, t) ↦ (y, t)` is an injective immersion
(`RibbonGraphB.IsPlanarArc`). This file builds one smooth family of framed curves
(`RibbonGraphB.PlanarArc.famCurve`, `RibbonGraphB.PlanarArc.famFrame`) which starts at the
monotone arc `τ ↦ (x₀, slideY τ, τ)` with the constant framing `(κ, 0, 0)`, ends at `γ` with the
same framing, does not move near the two ends, and is at every time of `[0, 1]` an embedded arc
of the cube with framing vectors independent of the velocity.

The family runs through six stages, governed by the parameters `par 0, …, par 5`:

* the framing of the monotone arc is tilted and then turned, inside the planes `x + κ t = const`,
  first to the secants of the projection of `γ` from its bottom end and to its top end, which
  point upwards, and then along the secants between nearer and nearer parameters to minus the
  velocity of the projection of `γ` (this is the homotopy of Hopf's Umlaufsatz);
* the monotone arc is moved along straight segments to the lift of `γ` of depth
  `x₀ + κ (σ - t(σ))`; the function `x + κ t` is strictly increasing along all these arcs, so
  they are embedded, and the framing vectors lie in its level planes;
* the framing is turned back to `(κ, 0, 0)`, and the depth of the lift is changed to the depth
  of `γ`, which keeps the projection and hence the arc embedded.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace RibbonGraphB

/-- The curve `γ` is an arc of the cube from the point `(x₀, yP)` of the bottom face to the
point `(x₀, yQ)` of the top face, vertical at unit speed for parameters within `δ` of `0` and
of `1`, whose projection `(x, y, t) ↦ (y, t)` is an injective immersion on `[0, 1]`. -/
structure IsPlanarArc (γ : ℝ → ℝ × ℝ × ℝ) (x₀ yP yQ δ : ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ γ
  δ_pos : 0 < δ
  δ_lt : δ < 1 / 2
  x₀_mem : x₀ ∈ Ioo (0 : ℝ) 1
  yP_mem : yP ∈ Ioo (0 : ℝ) 1
  yQ_mem : yQ ∈ Ioo (0 : ℝ) 1
  bot : ∀ σ, |σ| < δ → γ σ = (x₀, yP, σ)
  top : ∀ σ, |σ - 1| < δ → γ σ = (x₀, yQ, σ)
  inj : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ σ' ∈ Icc (0 : ℝ) 1, (γ σ).2 = (γ σ').2 → σ = σ'
  imm : ∀ σ ∈ Icc (0 : ℝ) 1, (deriv γ σ).2 ≠ 0
  mem : ∀ σ ∈ Ioo (0 : ℝ) 1, γ σ ∈ openCube

namespace PlanarArc

/-! ### The pieces of the family -/

/-- The depth scale of the family: half the distance of `x₀` to the walls of the cube. -/
def kap (x₀ : ℝ) : ℝ := min x₀ (1 - x₀) / 2

/-- A cut-off function of the parameter: `1` on `[δ / 2, 1 - δ / 2]` and `0` outside
`[δ / 4, 1 - δ / 4]`. -/
def bump (δ τ : ℝ) : ℝ :=
  smoothStep (δ / 4) (δ / 2) τ * (1 - smoothStep (1 - δ / 2) (1 - δ / 4) τ)

/-- The second coordinate of the monotone arc: `yP` up to the height `δ`, and `yQ` from the
height `1 - δ` on. -/
def slideY (yP yQ δ τ : ℝ) : ℝ := yP + smoothStep δ (1 - δ) τ * (yQ - yP)

/-- The monotone arc, parametrised by the height. -/
def line (x₀ yP yQ δ τ : ℝ) : ℝ × ℝ × ℝ := (x₀, slideY yP yQ δ τ, τ)

/-- The lift of the arc `γ`: the same projection, with the depth `x₀ + κ (σ - t(σ))`. -/
def lift (γ : ℝ → ℝ × ℝ × ℝ) (x₀ σ : ℝ) : ℝ × ℝ × ℝ :=
  (x₀ + kap x₀ * (σ - (γ σ).2.2), (γ σ).2.1, (γ σ).2.2)

/-- The first parameter of the secants of the last stage of the turning: `0` up to `1 / 2`. -/
def lo (δ σ : ℝ) : ℝ := smoothStep (1 / 2) (1 - δ / 2) σ

/-- The second parameter of the secants of the last stage of the turning: `1` from `1 / 2`
on. -/
def hi (δ σ : ℝ) : ℝ := smoothStep (δ / 2) (1 / 2) σ

/-- The projection of the arc to the plane of the last two coordinates. -/
def planar (γ : ℝ → ℝ × ℝ × ℝ) (σ : ℝ) : ℝ × ℝ := (γ σ).2

/-- The planar vector that directs the framing: for `b = 0` the velocity of the projection of
the monotone arc, for `b = 1` the secant of the projection of `γ` between the parameters
`c σ + (1 - c) lo σ` and `c σ + (1 - c) hi σ`. -/
def turn (γ : ℝ → ℝ × ℝ × ℝ) (yP yQ δ b c σ : ℝ) : ℝ × ℝ :=
  (1 - b) • (deriv (slideY yP yQ δ) σ, (1 : ℝ)) +
    b • secant (planar γ) (c * σ + (1 - c) * lo δ σ) (c * σ + (1 - c) * hi δ σ)

/-- The framing vectors: `(κ, 0, 0)` for `w = 0`, and for `w = 1`, where the cut-off is `1`,
the vector `(κ T₂, -T₁, -T₂)` of the plane `x + κ t = 0` given by the planar vector
`T = turn b c σ`. -/
def frame (γ : ℝ → ℝ × ℝ × ℝ) (x₀ yP yQ δ w b c σ : ℝ) : ℝ × ℝ × ℝ :=
  (kap x₀ * (1 + bump δ σ * w * ((turn γ yP yQ δ b c σ).2 - 1)),
    -(bump δ σ * w * (turn γ yP yQ δ b c σ).1), -(bump δ σ * w * (turn γ yP yQ δ b c σ).2))

/-- The curves: the monotone arc for `d = f = 0`, the lift of `γ` for `d = 1`, `f = 0`, and
`γ` for `d = f = 1`, on `[0, 1]`. -/
def curve (γ : ℝ → ℝ × ℝ × ℝ) (x₀ yP yQ δ d f σ : ℝ) : ℝ × ℝ × ℝ :=
  line x₀ yP yQ δ σ + (d * bump δ σ) • (lift γ x₀ σ - line x₀ yP yQ δ σ) +
    (f * bump δ σ) • (γ σ - lift γ x₀ σ)

/-- The parameter of the `k`-th stage at the time `u`: it grows from `0` to `1` while the
time runs from `k / 6` to `(k + 1) / 6`. -/
def par (k : ℕ) (u : ℝ) : ℝ := smoothStep (k / 6) ((k + 1) / 6) u

/-- The curve of the family at the time `u`. -/
def famCurve (γ : ℝ → ℝ × ℝ × ℝ) (x₀ yP yQ δ u σ : ℝ) : ℝ × ℝ × ℝ :=
  curve γ x₀ yP yQ δ (par 3 u) (par 5 u) σ

/-- The framing of the family at the time `u`. -/
def famFrame (γ : ℝ → ℝ × ℝ × ℝ) (x₀ yP yQ δ u σ : ℝ) : ℝ × ℝ × ℝ :=
  frame γ x₀ yP yQ δ (par 0 u * (1 - par 4 u)) (par 1 u) (par 2 u) σ

/-! ### The cut-off functions -/

/-- For `δ > 0`, the cut-off `bump δ` is `1` on `[δ / 2, 1 - δ / 2]`. -/
theorem bump_eq_one {δ τ : ℝ} (hδ : 0 < δ) (h1 : δ / 2 ≤ τ) (h2 : τ ≤ 1 - δ / 2) :
    bump δ τ = 1 := by
  unfold bump
  rw [smoothStep_of_ge (by linarith) h1, smoothStep_of_le (by linarith) h2]
  norm_num

/-- For `δ > 0`, the cut-off `bump δ` is `0` at the parameters `τ ≤ δ / 4` and at the parameters `τ
≥ 1 - δ / 4`. -/
theorem bump_eq_zero {δ τ : ℝ} (hδ : 0 < δ) (h : τ ≤ δ / 4 ∨ 1 - δ / 4 ≤ τ) : bump δ τ = 0 := by
  unfold bump
  rcases h with h | h
  · rw [smoothStep_of_le (by linarith) h, zero_mul]
  · rw [smoothStep_of_ge (by linarith) h, sub_self, mul_zero]

/-- The cut-off `bump δ` is nonnegative. -/
theorem bump_nonneg (δ τ : ℝ) : 0 ≤ bump δ τ :=
  mul_nonneg (smoothStep_nonneg _ _ _) (sub_nonneg.2 (smoothStep_le_one _ _ _))

/-- The cut-off `bump δ` is at most `1`. -/
theorem bump_le_one (δ τ : ℝ) : bump δ τ ≤ 1 := by
  unfold bump
  have h1 := smoothStep_nonneg (δ / 4) (δ / 2) τ
  have h2 := smoothStep_le_one (δ / 4) (δ / 2) τ
  have h3 := smoothStep_nonneg (1 - δ / 2) (1 - δ / 4) τ
  nlinarith

/-- The cut-off `bump δ` is smooth. -/
theorem contDiff_bump (δ : ℝ) : ContDiff ℝ ∞ (bump δ) :=
  (contDiff_smoothStep _ _).mul (contDiff_const.sub (contDiff_smoothStep _ _))

/-- For `δ > 0`, the cut-off `bump δ` is `1` on a neighbourhood of each point of the open interval
`(δ / 2, 1 - δ / 2)`. -/
theorem bump_eventually_one {δ τ : ℝ} (hδ : 0 < δ) (h1 : δ / 2 < τ) (h2 : τ < 1 - δ / 2) :
    ∀ᶠ s in 𝓝 τ, bump δ s = 1 := by
  filter_upwards [Ioo_mem_nhds h1 h2] with s hs
  exact bump_eq_one hδ hs.1.le hs.2.le

/-- For `δ < 1 / 2`, the parameter `lo δ σ` is `0` when `σ ≤ 1 / 2`. -/
theorem lo_of_le {δ σ : ℝ} (hδ : δ < 1 / 2) (h : σ ≤ 1 / 2) : lo δ σ = 0 :=
  smoothStep_of_le (by linarith) h

/-- For `δ < 1 / 2`, the parameter `lo δ σ` is `1` when `1 - δ / 2 ≤ σ`. -/
theorem lo_of_ge {δ σ : ℝ} (hδ : δ < 1 / 2) (h : 1 - δ / 2 ≤ σ) : lo δ σ = 1 :=
  smoothStep_of_ge (by linarith) h

/-- For `δ < 1 / 2`, the parameter `hi δ σ` is `0` when `σ ≤ δ / 2`. -/
theorem hi_of_le {δ σ : ℝ} (hδ : δ < 1 / 2) (h : σ ≤ δ / 2) : hi δ σ = 0 :=
  smoothStep_of_le (by linarith) h

/-- For `δ < 1 / 2`, the parameter `hi δ σ` is `1` when `1 / 2 ≤ σ`. -/
theorem hi_of_ge {δ σ : ℝ} (hδ : δ < 1 / 2) (h : 1 / 2 ≤ σ) : hi δ σ = 1 :=
  smoothStep_of_ge (by linarith) h

/-- The parameter `lo δ σ` lies in `[0, 1]`. -/
theorem lo_mem (δ σ : ℝ) : lo δ σ ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩

/-- The parameter `hi δ σ` lies in `[0, 1]`. -/
theorem hi_mem (δ σ : ℝ) : hi δ σ ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩

/-- For `δ < 1 / 2`, the second coordinate `slideY yP yQ δ τ` of the monotone arc is `yP` when `τ ≤
δ`. -/
theorem slideY_of_le {yP yQ δ τ : ℝ} (hδ : δ < 1 / 2) (h : τ ≤ δ) : slideY yP yQ δ τ = yP := by
  unfold slideY
  rw [smoothStep_of_le (by linarith) h]
  ring

/-- For `δ < 1 / 2`, the second coordinate `slideY yP yQ δ τ` of the monotone arc is `yQ` when `1 -
δ ≤ τ`. -/
theorem slideY_of_ge {yP yQ δ τ : ℝ} (hδ : δ < 1 / 2) (h : 1 - δ ≤ τ) :
    slideY yP yQ δ τ = yQ := by
  unfold slideY
  rw [smoothStep_of_ge (by linarith) h]
  ring

/-- If `yP` and `yQ` lie in the open interval `(0, 1)`, then so does `slideY yP yQ δ τ`. -/
theorem slideY_mem {yP yQ : ℝ} (hP : yP ∈ Ioo (0 : ℝ) 1) (hQ : yQ ∈ Ioo (0 : ℝ) 1) (δ τ : ℝ) :
    slideY yP yQ δ τ ∈ Ioo (0 : ℝ) 1 := by
  unfold slideY
  have h1 := smoothStep_nonneg δ (1 - δ) τ
  have h2 := smoothStep_le_one δ (1 - δ) τ
  have h3 : 0 < min yP yQ := lt_min hP.1 hQ.1
  have h4 : max yP yQ < 1 := max_lt hP.2 hQ.2
  have h5 := mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 (min_le_left yP yQ))
  have h6 := mul_nonneg h1 (sub_nonneg.2 (min_le_right yP yQ))
  have h7 := mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 (le_max_left yP yQ))
  have h8 := mul_nonneg h1 (sub_nonneg.2 (le_max_right yP yQ))
  constructor
  · nlinarith
  · nlinarith

/-- If `yP` and `yQ` are positive, then so is `slideY yP yQ δ τ`. -/
theorem slideY_pos {yP yQ : ℝ} (hP : 0 < yP) (hQ : 0 < yQ) (δ τ : ℝ) :
    0 < slideY yP yQ δ τ := by
  unfold slideY
  have h1 := smoothStep_nonneg δ (1 - δ) τ
  have h2 := smoothStep_le_one δ (1 - δ) τ
  have h3 : 0 < min yP yQ := lt_min hP hQ
  have h5 := mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 (min_le_left yP yQ))
  have h6 := mul_nonneg h1 (sub_nonneg.2 (min_le_right yP yQ))
  nlinarith

/-- The function `slideY yP yQ δ` is smooth. -/
theorem contDiff_slideY (yP yQ δ : ℝ) : ContDiff ℝ ∞ (slideY yP yQ δ) :=
  contDiff_const.add ((contDiff_smoothStep _ _).mul contDiff_const)

/-- The stage parameter `par k u` lies in `[0, 1]`. -/
theorem par_mem (k : ℕ) (u : ℝ) : par k u ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩

/-- The stage parameter `par k u` is `0` when `u ≤ k / 6`. -/
theorem par_of_le {k : ℕ} {u : ℝ} (h : u ≤ k / 6) : par k u = 0 :=
  smoothStep_of_le (by linarith) h

/-- The stage parameter `par k u` is `1` when `(k + 1) / 6 ≤ u`. -/
theorem par_of_ge {k : ℕ} {u : ℝ} (h : (k + 1) / 6 ≤ u) : par k u = 1 :=
  smoothStep_of_ge (by linarith) h

/-- The stage parameter `par k` is smooth. -/
theorem contDiff_par (k : ℕ) : ContDiff ℝ ∞ (par k) :=
  contDiff_smoothStep _ _

/-! ### The arc and its secants -/

variable {γ : ℝ → ℝ × ℝ × ℝ} {x₀ yP yQ δ : ℝ}

/-- For a planar arc with ends of depth `x₀`, the depth scale `kap x₀` is positive. -/
theorem kap_pos (h : IsPlanarArc γ x₀ yP yQ δ) : 0 < kap x₀ :=
  div_pos (lt_min h.x₀_mem.1 (by linarith [h.x₀_mem.2])) two_pos

/-- For a planar arc with ends of depth `x₀`, the depth scale `kap x₀` is less than `x₀` and less
than `1 - x₀`. -/
theorem kap_lt (h : IsPlanarArc γ x₀ yP yQ δ) : kap x₀ < x₀ ∧ kap x₀ < 1 - x₀ := by
  have h1 := min_le_left x₀ (1 - x₀)
  have h2 := min_le_right x₀ (1 - x₀)
  have h3 : 0 < min x₀ (1 - x₀) := lt_min h.x₀_mem.1 (by linarith [h.x₀_mem.2])
  unfold kap
  constructor <;> linarith

/-- A planar arc `γ` has the derivative `deriv γ σ` at every parameter `σ`. -/
theorem hasDerivAt (h : IsPlanarArc γ x₀ yP yQ δ) (σ : ℝ) : HasDerivAt γ (deriv γ σ) σ :=
  (h.contDiff.differentiable (by simp) σ).hasDerivAt

/-- A planar arc has the velocity `(0, 0, 1)` at the parameters within `δ` of `0`. -/
theorem deriv_bot (h : IsPlanarArc γ x₀ yP yQ δ) {σ : ℝ} (hσ : |σ| < δ) :
    deriv γ σ = (0, 0, 1) := by
  have h1 : γ =ᶠ[𝓝 σ] fun s => (x₀, yP, s) := by
    have ho : IsOpen {s : ℝ | |s| < δ} := isOpen_lt continuous_abs continuous_const
    filter_upwards [ho.mem_nhds hσ] with s hs
    exact h.bot s hs
  rw [h1.deriv_eq]
  exact ((hasDerivAt_const σ x₀).prodMk ((hasDerivAt_const σ yP).prodMk (hasDerivAt_id σ))).deriv

/-- A planar arc has the velocity `(0, 0, 1)` at the parameters within `δ` of `1`. -/
theorem deriv_top (h : IsPlanarArc γ x₀ yP yQ δ) {σ : ℝ} (hσ : |σ - 1| < δ) :
    deriv γ σ = (0, 0, 1) := by
  have h1 : γ =ᶠ[𝓝 σ] fun s => (x₀, yQ, s) := by
    have ho : IsOpen {s : ℝ | |s - 1| < δ} :=
      isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
    filter_upwards [ho.mem_nhds hσ] with s hs
    exact h.top s hs
  rw [h1.deriv_eq]
  exact ((hasDerivAt_const σ x₀).prodMk ((hasDerivAt_const σ yQ).prodMk (hasDerivAt_id σ))).deriv

/-- A planar arc starts at the point `(x₀, yP, 0)`. -/
theorem apply_zero (h : IsPlanarArc γ x₀ yP yQ δ) : γ 0 = (x₀, yP, 0) :=
  h.bot 0 (by simpa using h.δ_pos)

/-- A planar arc ends at the point `(x₀, yQ, 1)`. -/
theorem apply_one (h : IsPlanarArc γ x₀ yP yQ δ) : γ 1 = (x₀, yQ, 1) :=
  h.top 1 (by simpa using h.δ_pos)

/-- The height of a planar arc is positive at the parameters of `(0, 1]`. -/
theorem height_pos (h : IsPlanarArc γ x₀ yP yQ δ) {σ : ℝ} (hσ : σ ∈ Ioc (0 : ℝ) 1) :
    0 < (γ σ).2.2 := by
  rcases eq_or_lt_of_le hσ.2 with h1 | h1
  · rw [h1, apply_one h]
    exact one_pos
  · exact (h.mem σ ⟨hσ.1, h1⟩).2.1

/-- The height of a planar arc is less than `1` at the parameters of `[0, 1)`. -/
theorem height_lt_one (h : IsPlanarArc γ x₀ yP yQ δ) {σ : ℝ} (hσ : σ ∈ Ico (0 : ℝ) 1) :
    (γ σ).2.2 < 1 := by
  rcases eq_or_lt_of_le hσ.1 with h1 | h1
  · rw [← h1, apply_zero h]
    exact one_pos
  · exact (h.mem σ ⟨h1, hσ.2⟩).2.2

/-- The projection `planar γ` of a planar arc `γ` is smooth. -/
theorem contDiff_planar (h : IsPlanarArc γ x₀ yP yQ δ) : ContDiff ℝ ∞ (planar γ) :=
  contDiff_snd.comp h.contDiff

/-- The derivative of the projection `planar γ` of a planar arc is the projection of the derivative
of `γ`. -/
theorem deriv_planar (h : IsPlanarArc γ x₀ yP yQ δ) (σ : ℝ) :
    deriv (planar γ) σ = (deriv γ σ).2 := by
  have h1 : HasDerivAt (fun σ => (γ σ).2) (deriv γ σ).2 σ := (hasDerivAt h σ).snd
  exact h1.deriv

/-- The secant of the projection of a planar arc between two parameters of `[0, 1]` does not vanish.
-/
theorem secant_ne_zero (h : IsPlanarArc γ x₀ yP yQ δ) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) : secant (planar γ) a b ≠ 0 := by
  intro h0
  by_cases hab : a = b
  · subst hab
    rw [secant_self, deriv_planar h] at h0
    exact h.imm a ha h0
  · have h1 := sub_smul_secant (contDiff_planar h) a b
    rw [h0, smul_zero] at h1
    exact hab (h.inj a ha b hb (sub_eq_zero.1 h1.symm).symm)

/-- The secant of the projection of a planar arc from the parameter `0` to a parameter of `[0, 1]`
has positive second coordinate. -/
theorem secant_bot_pos (h : IsPlanarArc γ x₀ yP yQ δ) {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) :
    0 < (secant (planar γ) 0 b).2 := by
  rcases eq_or_lt_of_le hb.1 with h1 | h1
  · rw [← h1, secant_self, deriv_planar h, deriv_bot h (by simpa using h.δ_pos)]
    exact one_pos
  · have h2 := congrArg Prod.snd (sub_smul_secant (contDiff_planar h) 0 b)
    simp only [sub_zero, Prod.smul_snd, smul_eq_mul, Prod.snd_sub, planar] at h2
    rw [apply_zero h] at h2
    have h3 := height_pos h ⟨h1, hb.2⟩
    have h4 : 0 < b * (secant (planar γ) 0 b).2 := by
      rw [h2]
      simpa using h3
    exact (mul_pos_iff_of_pos_left h1).1 h4

/-- The secant of the projection of a planar arc from a parameter of `[0, 1]` to the parameter `1`
has positive second coordinate. -/
theorem secant_top_pos (h : IsPlanarArc γ x₀ yP yQ δ) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    0 < (secant (planar γ) a 1).2 := by
  rcases eq_or_lt_of_le ha.2 with h1 | h1
  · rw [h1, secant_self, deriv_planar h, deriv_top h (by simpa using h.δ_pos)]
    exact one_pos
  · have h2 := congrArg Prod.snd (sub_smul_secant (contDiff_planar h) a 1)
    simp only [Prod.smul_snd, smul_eq_mul, Prod.snd_sub, planar] at h2
    rw [apply_one h] at h2
    have h3 := height_lt_one h ⟨ha.1, h1⟩
    have h4 : 0 < (1 - a) * (secant (planar γ) a 1).2 := by
      rw [h2]
      simpa using h3
    exact (mul_pos_iff_of_pos_left (sub_pos.2 h1)).1 h4

/-- The secant of the projection of a planar arc between two parameters within `δ` of `0` is `(0,
1)`. -/
theorem secant_bot (h : IsPlanarArc γ x₀ yP yQ δ) {a b : ℝ} (ha : |a| < δ) (hb : |b| < δ) :
    secant (planar γ) a b = (0, 1) := by
  refine secant_eq_of_deriv_eq fun x hx => ?_
  have hx' : |x| < δ := by
    rw [abs_lt] at ha hb ⊢
    rcases le_total a b with hab | hab
    · rw [uIcc_of_le hab] at hx
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · rw [uIcc_of_ge hab] at hx
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [deriv_planar h, deriv_bot h hx']

/-- The secant of the projection of a planar arc between two parameters within `δ` of `1` is `(0,
1)`. -/
theorem secant_top (h : IsPlanarArc γ x₀ yP yQ δ) {a b : ℝ} (ha : |a - 1| < δ)
    (hb : |b - 1| < δ) : secant (planar γ) a b = (0, 1) := by
  refine secant_eq_of_deriv_eq fun x hx => ?_
  have hx' : |x - 1| < δ := by
    rw [abs_lt] at ha hb ⊢
    rcases le_total a b with hab | hab
    · rw [uIcc_of_le hab] at hx
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · rw [uIcc_of_ge hab] at hx
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [deriv_planar h, deriv_top h hx']

/-! ### Smoothness -/

/-- The monotone arc `line x₀ yP yQ δ` is smooth. -/
theorem contDiff_line (x₀ yP yQ δ : ℝ) : ContDiff ℝ ∞ (line x₀ yP yQ δ) :=
  contDiff_const.prodMk ((contDiff_slideY yP yQ δ).prodMk contDiff_id)

/-- The lift `lift γ x₀` of a planar arc `γ` is smooth. -/
theorem contDiff_lift (h : IsPlanarArc γ x₀ yP yQ δ) : ContDiff ℝ ∞ (lift γ x₀) := by
  have h1 : ContDiff ℝ ∞ fun σ => (γ σ).2.2 := contDiff_snd.comp (contDiff_snd.comp h.contDiff)
  have h2 : ContDiff ℝ ∞ fun σ => (γ σ).2.1 := contDiff_fst.comp (contDiff_snd.comp h.contDiff)
  exact (contDiff_const.add (contDiff_const.mul (contDiff_id.sub h1))).prodMk (h2.prodMk h1)

/-- The curve `famCurve γ x₀ yP yQ δ u` of the family of a planar arc depends smoothly on the time
`u` and the parameter jointly. -/
theorem contDiff_famCurve (h : IsPlanarArc γ x₀ yP yQ δ) :
    ContDiff ℝ ∞ fun z : ℝ × ℝ => famCurve γ x₀ yP yQ δ z.1 z.2 := by
  have hb : ContDiff ℝ ∞ fun z : ℝ × ℝ => bump δ z.2 := (contDiff_bump δ).comp contDiff_snd
  have hl : ContDiff ℝ ∞ fun z : ℝ × ℝ => line x₀ yP yQ δ z.2 :=
    (contDiff_line x₀ yP yQ δ).comp contDiff_snd
  have hg : ContDiff ℝ ∞ fun z : ℝ × ℝ => lift γ x₀ z.2 := (contDiff_lift h).comp contDiff_snd
  have hγ : ContDiff ℝ ∞ fun z : ℝ × ℝ => γ z.2 := h.contDiff.comp contDiff_snd
  have h3 : ContDiff ℝ ∞ fun z : ℝ × ℝ => par 3 z.1 := (contDiff_par 3).comp contDiff_fst
  have h5 : ContDiff ℝ ∞ fun z : ℝ × ℝ => par 5 z.1 := (contDiff_par 5).comp contDiff_fst
  exact (hl.add ((h3.mul hb).smul (hg.sub hl))).add ((h5.mul hb).smul (hγ.sub hg))

/-- For a planar arc, the planar vector `turn γ yP yQ δ (par 1 u) (par 2 u) σ` depends smoothly on
the pair `(u, σ)`. -/
theorem contDiff_turn (h : IsPlanarArc γ x₀ yP yQ δ) :
    ContDiff ℝ ∞ fun z : ℝ × ℝ =>
      turn γ yP yQ δ (par 1 z.1) (par 2 z.1) z.2 := by
  have h1 : ContDiff ℝ ∞ fun z : ℝ × ℝ => par 1 z.1 := (contDiff_par 1).comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun z : ℝ × ℝ => par 2 z.1 := (contDiff_par 2).comp contDiff_fst
  have hd : ContDiff ℝ ∞ fun z : ℝ × ℝ => deriv (slideY yP yQ δ) z.2 :=
    ((contDiff_infty_iff_deriv.1 (contDiff_slideY yP yQ δ)).2).comp contDiff_snd
  have hlo : ContDiff ℝ ∞ fun z : ℝ × ℝ => lo δ z.2 := (contDiff_smoothStep _ _).comp contDiff_snd
  have hhi : ContDiff ℝ ∞ fun z : ℝ × ℝ => hi δ z.2 := (contDiff_smoothStep _ _).comp contDiff_snd
  have ha : ContDiff ℝ ∞ fun z : ℝ × ℝ => par 2 z.1 * z.2 + (1 - par 2 z.1) * lo δ z.2 :=
    (h2.mul contDiff_snd).add ((contDiff_const.sub h2).mul hlo)
  have hb : ContDiff ℝ ∞ fun z : ℝ × ℝ => par 2 z.1 * z.2 + (1 - par 2 z.1) * hi δ z.2 :=
    (h2.mul contDiff_snd).add ((contDiff_const.sub h2).mul hhi)
  have hs : ContDiff ℝ ∞ fun z : ℝ × ℝ => secant (planar γ)
      (par 2 z.1 * z.2 + (1 - par 2 z.1) * lo δ z.2)
      (par 2 z.1 * z.2 + (1 - par 2 z.1) * hi δ z.2) :=
    (contDiff_secant (contDiff_planar h)).comp (ha.prodMk hb)
  exact ((contDiff_const.sub h1).smul (hd.prodMk contDiff_const)).add (h1.smul hs)

/-- The framing vector `famFrame γ x₀ yP yQ δ u σ` of the family of a planar arc depends smoothly on
the pair `(u, σ)`. -/
theorem contDiff_famFrame (h : IsPlanarArc γ x₀ yP yQ δ) :
    ContDiff ℝ ∞ fun z : ℝ × ℝ => famFrame γ x₀ yP yQ δ z.1 z.2 := by
  have hb : ContDiff ℝ ∞ fun z : ℝ × ℝ => bump δ z.2 := (contDiff_bump δ).comp contDiff_snd
  have hw : ContDiff ℝ ∞ fun z : ℝ × ℝ => par 0 z.1 * (1 - par 4 z.1) :=
    ((contDiff_par 0).comp contDiff_fst).mul
      (contDiff_const.sub ((contDiff_par 4).comp contDiff_fst))
  have ht := contDiff_turn h
  have ht1 : ContDiff ℝ ∞ fun z : ℝ × ℝ => (turn γ yP yQ δ (par 1 z.1) (par 2 z.1) z.2).1 :=
    contDiff_fst.comp ht
  have ht2 : ContDiff ℝ ∞ fun z : ℝ × ℝ => (turn γ yP yQ δ (par 1 z.1) (par 2 z.1) z.2).2 :=
    contDiff_snd.comp ht
  exact (contDiff_const.mul (contDiff_const.add ((hb.mul hw).mul (ht2.sub contDiff_const)))).prodMk
    (((hb.mul hw).mul ht1).neg.prodMk ((hb.mul hw).mul ht2).neg)

/-! ### The curves of the family -/

/-- The monotone arc `line x₀ yP yQ δ` has the derivative `(0, deriv (slideY yP yQ δ) τ, 1)` at `τ`.
-/
theorem hasDerivAt_line (x₀ yP yQ δ τ : ℝ) :
    HasDerivAt (line x₀ yP yQ δ) (0, deriv (slideY yP yQ δ) τ, 1) τ :=
  (hasDerivAt_const τ x₀).prodMk
    ((((contDiff_slideY yP yQ δ).differentiable (by simp) τ).hasDerivAt).prodMk (hasDerivAt_id τ))

/-- The lift of a planar arc `γ` has at `τ` the derivative `(κ (1 - t'), y', t')`, where `(x', y',
t')` is the derivative of `γ` at `τ` and `κ = kap x₀`. -/
theorem hasDerivAt_lift (h : IsPlanarArc γ x₀ yP yQ δ) (τ : ℝ) :
    HasDerivAt (lift γ x₀)
      (kap x₀ * (1 - (deriv γ τ).2.2), (deriv γ τ).2.1, (deriv γ τ).2.2) τ := by
  have h1 : HasDerivAt (fun σ => (γ σ).2.2) (deriv γ τ).2.2 τ := (hasDerivAt h τ).snd.snd
  have h2 : HasDerivAt (fun σ => (γ σ).2.1) (deriv γ τ).2.1 τ := (hasDerivAt h τ).snd.fst
  have h3 : HasDerivAt (fun σ => x₀ + kap x₀ * (σ - (γ σ).2.2))
      (kap x₀ * (1 - (deriv γ τ).2.2)) τ :=
    (((hasDerivAt_id τ).sub h1).const_mul (kap x₀)).const_add x₀
  exact h3.prodMk (h2.prodMk h1)

/-- Where the cut-off is `1` the curve is the combination of the monotone arc, the lift and
the arc itself, and its velocity is the combination of their velocities. -/
theorem hasDerivAt_curve_mid (h : IsPlanarArc γ x₀ yP yQ δ) {τ : ℝ} (h1 : δ / 2 < τ)
    (h2 : τ < 1 - δ / 2) (d f : ℝ) :
    HasDerivAt (curve γ x₀ yP yQ δ d f)
      (d * (kap x₀ * (1 - (deriv γ τ).2.2)) +
          f * ((deriv γ τ).1 - kap x₀ * (1 - (deriv γ τ).2.2)),
        deriv (slideY yP yQ δ) τ + d * ((deriv γ τ).2.1 - deriv (slideY yP yQ δ) τ),
        1 + d * ((deriv γ τ).2.2 - 1)) τ := by
  have hL := hasDerivAt_line x₀ yP yQ δ τ
  have hG := hasDerivAt_lift h τ
  have hγ := hasDerivAt h τ
  have h3 := (hL.add ((hG.sub hL).const_smul d)).add ((hγ.sub hG).const_smul f)
  have h4 : curve γ x₀ yP yQ δ d f =ᶠ[𝓝 τ] fun σ =>
      line x₀ yP yQ δ σ + d • (lift γ x₀ σ - line x₀ yP yQ δ σ) + f • (γ σ - lift γ x₀ σ) := by
    filter_upwards [bump_eventually_one h.δ_pos h1 h2] with σ hσ
    simp only [curve, hσ, mul_one]
  refine (h3.congr_of_eventuallyEq h4).congr_deriv ?_
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
    ring
  · simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, Prod.snd_sub,
      Prod.fst_sub, smul_eq_mul]
    ring
  · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
    ring

/-- For a planar arc, every curve `curve γ x₀ yP yQ δ d f` takes the value `(x₀, yP, σ)` at the
parameters `σ` within `δ` of `0`. -/
theorem curve_bot (h : IsPlanarArc γ x₀ yP yQ δ) {σ : ℝ} (hσ : |σ| < δ) (d f : ℝ) :
    curve γ x₀ yP yQ δ d f σ = (x₀, yP, σ) := by
  have h1 : line x₀ yP yQ δ σ = (x₀, yP, σ) := by
    rw [line, slideY_of_le h.δ_lt (le_of_lt (lt_of_abs_lt hσ))]
  have h2 : lift γ x₀ σ = (x₀, yP, σ) := by
    rw [lift, h.bot σ hσ]
    simp
  rw [curve, h1, h2, h.bot σ hσ]
  simp

/-- For a planar arc, every curve `curve γ x₀ yP yQ δ d f` takes the value `(x₀, yQ, σ)` at the
parameters `σ` within `δ` of `1`. -/
theorem curve_top (h : IsPlanarArc γ x₀ yP yQ δ) {σ : ℝ} (hσ : |σ - 1| < δ) (d f : ℝ) :
    curve γ x₀ yP yQ δ d f σ = (x₀, yQ, σ) := by
  have h1 : line x₀ yP yQ δ σ = (x₀, yQ, σ) := by
    rw [line, slideY_of_ge h.δ_lt (by linarith [(abs_lt.1 hσ).1])]
  have h2 : lift γ x₀ σ = (x₀, yQ, σ) := by
    rw [lift, h.top σ hσ]
    simp
  rw [curve, h1, h2, h.top σ hσ]
  simp

/-- For a planar arc, every curve `curve γ x₀ yP yQ δ d f` has the velocity `(0, 0, 1)` at the
parameters within `δ` of `0`. -/
theorem deriv_curve_bot (h : IsPlanarArc γ x₀ yP yQ δ) {τ : ℝ} (hτ : |τ| < δ) (d f : ℝ) :
    deriv (curve γ x₀ yP yQ δ d f) τ = (0, 0, 1) := by
  have h1 : curve γ x₀ yP yQ δ d f =ᶠ[𝓝 τ] fun s => (x₀, yP, s) := by
    have ho : IsOpen {s : ℝ | |s| < δ} := isOpen_lt continuous_abs continuous_const
    filter_upwards [ho.mem_nhds hτ] with s hs
    exact curve_bot h hs d f
  rw [h1.deriv_eq]
  exact ((hasDerivAt_const τ x₀).prodMk ((hasDerivAt_const τ yP).prodMk (hasDerivAt_id τ))).deriv

/-- For a planar arc, every curve `curve γ x₀ yP yQ δ d f` has the velocity `(0, 0, 1)` at the
parameters within `δ` of `1`. -/
theorem deriv_curve_top (h : IsPlanarArc γ x₀ yP yQ δ) {τ : ℝ} (hτ : |τ - 1| < δ) (d f : ℝ) :
    deriv (curve γ x₀ yP yQ δ d f) τ = (0, 0, 1) := by
  have h1 : curve γ x₀ yP yQ δ d f =ᶠ[𝓝 τ] fun s => (x₀, yQ, s) := by
    have ho : IsOpen {s : ℝ | |s - 1| < δ} :=
      isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
    filter_upwards [ho.mem_nhds hτ] with s hs
    exact curve_top h hs d f
  rw [h1.deriv_eq]
  exact ((hasDerivAt_const τ x₀).prodMk ((hasDerivAt_const τ yQ).prodMk (hasDerivAt_id τ))).deriv

/-- For `d = f = 0` the curve `curve γ x₀ yP yQ δ d f` is the monotone arc `line x₀ yP yQ δ`. -/
theorem curve_zero_zero (γ : ℝ → ℝ × ℝ × ℝ) (x₀ yP yQ δ : ℝ) :
    curve γ x₀ yP yQ δ 0 0 = line x₀ yP yQ δ := by
  funext σ
  simp [curve]

/-- Where the cut-off `bump δ` vanishes, every curve `curve γ x₀ yP yQ δ d f` agrees with the
monotone arc. -/
theorem curve_of_bump_eq_zero {τ : ℝ} (hb : bump δ τ = 0) (γ : ℝ → ℝ × ℝ × ℝ) (x₀ yP yQ d f : ℝ) :
    curve γ x₀ yP yQ δ d f τ = line x₀ yP yQ δ τ := by
  simp [curve, hb]

/-- Where the cut-off `bump δ` vanishes, every framing vector `frame γ x₀ yP yQ δ w b c τ` is `(kap
x₀, 0, 0)`. -/
theorem frame_of_bump_eq_zero {τ : ℝ} (hb : bump δ τ = 0) (γ : ℝ → ℝ × ℝ × ℝ)
    (x₀ yP yQ w b c : ℝ) : frame γ x₀ yP yQ δ w b c τ = (kap x₀, 0, 0) := by
  simp [frame, hb]

/-- For `w = 0` the framing vector `frame γ x₀ yP yQ δ w b c τ` is `(kap x₀, 0, 0)`. -/
theorem frame_zero (γ : ℝ → ℝ × ℝ × ℝ) (x₀ yP yQ δ b c τ : ℝ) :
    frame γ x₀ yP yQ δ 0 b c τ = (kap x₀, 0, 0) := by
  simp [frame]

/-- The function `x + κ t` takes the value `x₀ + κ τ` at the point of parameter `τ` of every
curve between the monotone arc and the lift. -/
theorem curve_level (γ : ℝ → ℝ × ℝ × ℝ) (x₀ yP yQ δ d τ : ℝ) :
    (curve γ x₀ yP yQ δ d 0 τ).1 + kap x₀ * (curve γ x₀ yP yQ δ d 0 τ).2.2 = x₀ + kap x₀ * τ := by
  simp only [curve, line, lift, zero_mul, zero_smul, add_zero, Prod.fst_add, Prod.smul_fst,
    Prod.fst_sub, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
  ring

/-- The projection of the curves between the lift and the arc is the projection of the arc. -/
theorem curve_one_snd (h : IsPlanarArc γ x₀ yP yQ δ) (f : ℝ) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    (curve γ x₀ yP yQ δ 1 f τ).2 = (γ τ).2 := by
  by_cases h1 : τ < δ
  · rw [curve_bot h (abs_lt.2 ⟨by linarith [hτ.1, h.δ_pos], h1⟩), h.bot τ
      (abs_lt.2 ⟨by linarith [hτ.1, h.δ_pos], h1⟩)]
  by_cases h2 : 1 - δ < τ
  · rw [curve_top h (abs_lt.2 ⟨by linarith, by linarith [hτ.2, h.δ_pos]⟩), h.top τ
      (abs_lt.2 ⟨by linarith, by linarith [hτ.2, h.δ_pos]⟩)]
  · have hb : bump δ τ = 1 :=
      bump_eq_one h.δ_pos (by linarith [h.δ_pos]) (by linarith [h.δ_pos])
    refine Prod.ext ?_ ?_
    · simp only [curve, line, lift, hb, mul_one, one_smul, Prod.snd_add, Prod.fst_add,
        Prod.smul_snd, Prod.smul_fst, Prod.snd_sub, Prod.fst_sub, smul_eq_mul]
      ring
    · simp only [curve, line, lift, hb, mul_one, one_smul, Prod.snd_add, Prod.smul_snd,
        Prod.snd_sub, smul_eq_mul]
      ring

/-! ### Independence of the framing vectors from the velocity -/

/-- A vector without depth that is not horizontal is independent of a vector with depth. -/
theorem linearIndependent_of_fst {v n : ℝ × ℝ × ℝ} (hv1 : v.1 = 0) (hv : v.2.2 ≠ 0)
    (hn : n.1 ≠ 0) : LinearIndependent ℝ ![v, n] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have e1 := congrArg Prod.fst hst
  have e3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hst
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero, hv1, mul_zero,
    zero_add] at e1
  simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_zero] at e3
  have ht : t = 0 := by
    rcases mul_eq_zero.1 e1 with h | h
    · exact h
    · exact absurd h hn
  rw [ht, zero_mul, add_zero] at e3
  rcases mul_eq_zero.1 e3 with h | h
  · exact ⟨h, ht⟩
  · exact absurd h hv

/-- A vector on which the linear function `x + κ t` does not vanish is independent of a
non-zero vector on which it vanishes. -/
theorem linearIndependent_of_level {κ : ℝ} {v n : ℝ × ℝ × ℝ} (hv : v.1 + κ * v.2.2 ≠ 0)
    (hn : n.1 + κ * n.2.2 = 0) (hn0 : n ≠ 0) : LinearIndependent ℝ ![v, n] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have e1 := congrArg Prod.fst hst
  have e3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hst
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero] at e1
  simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_zero] at e3
  have h1 : s * (v.1 + κ * v.2.2) = 0 := by linear_combination e1 + κ * e3 - t * hn
  have hs : s = 0 := by
    rcases mul_eq_zero.1 h1 with h | h
    · exact h
    · exact absurd h hv
  rw [hs, zero_smul, zero_add] at hst
  rcases smul_eq_zero.1 hst with h | h
  · exact ⟨hs, h⟩
  · exact absurd h hn0

/-- A vector with non-zero projection is independent of every vector whose projection is a
multiple of its projection with another depth. -/
theorem linearIndependent_of_snd {v n : ℝ × ℝ × ℝ} {c : ℝ} (hv : v.2 ≠ 0) (hn : n.2 = c • v.2)
    (hn1 : n.1 ≠ c * v.1) : LinearIndependent ℝ ![v, n] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have e1 := congrArg Prod.fst hst
  have e2 := congrArg Prod.snd hst
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero] at e1
  simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_zero, hn] at e2
  have h1 : (s + t * c) • v.2 = 0 := by
    rw [← e2, add_smul, mul_smul]
  have h2 : s + t * c = 0 := by
    rcases smul_eq_zero.1 h1 with h | h
    · exact h
    · exact absurd h hv
  have h3 : t * (n.1 - c * v.1) = 0 := by linear_combination e1 - v.1 * h2
  have ht : t = 0 := by
    rcases mul_eq_zero.1 h3 with h | h
    · exact h
    · exact absurd (sub_eq_zero.1 h) hn1
  rw [ht, zero_mul, add_zero] at h2
  exact ⟨h2, ht⟩

/-- A parameter of `[0, 1]` lies in the lower vertical part of the arc, in the upper one, or
where the cut-off function is locally `1`. -/
theorem mem_cases (h : IsPlanarArc γ x₀ yP yQ δ) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    (τ ≤ δ / 2 ∧ |τ| < δ) ∨ (1 - δ / 2 ≤ τ ∧ |τ - 1| < δ) ∨ (δ / 2 < τ ∧ τ < 1 - δ / 2) := by
  have := h.δ_pos
  by_cases h1 : τ ≤ δ / 2
  · exact Or.inl ⟨h1, abs_lt.2 ⟨by linarith [hτ.1], by linarith⟩⟩
  by_cases h2 : 1 - δ / 2 ≤ τ
  · exact Or.inr (Or.inl ⟨h2, abs_lt.2 ⟨by linarith, by linarith [hτ.2]⟩⟩)
  · exact Or.inr (Or.inr ⟨lt_of_not_ge h1, lt_of_not_ge h2⟩)

/-- Stages one and two: on the monotone arc, a framing directed by a planar vector that points
upwards is independent of the velocity. -/
theorem linearIndependent_line (h : IsPlanarArc γ x₀ yP yQ δ) {w b c τ : ℝ}
    (hw : w ∈ Icc (0 : ℝ) 1) (ht : 0 < (turn γ yP yQ δ b c τ).2) :
    LinearIndependent ℝ ![deriv (curve γ x₀ yP yQ δ 0 0) τ, frame γ x₀ yP yQ δ w b c τ] := by
  rw [curve_zero_zero, (hasDerivAt_line x₀ yP yQ δ τ).deriv]
  refine linearIndependent_of_fst rfl one_ne_zero ?_
  have hq0 : 0 ≤ bump δ τ * w := mul_nonneg (bump_nonneg δ τ) hw.1
  have hq1 : bump δ τ * w ≤ 1 := mul_le_one₀ (bump_le_one δ τ) hw.1 hw.2
  have hpos : 0 < 1 + bump δ τ * w * ((turn γ yP yQ δ b c τ).2 - 1) := by
    rcases le_total 1 (turn γ yP yQ δ b c τ).2 with h1 | h1
    · have := mul_nonneg hq0 (sub_nonneg.2 h1)
      linarith
    · have := mul_nonneg (sub_nonneg.2 hq1) (sub_nonneg.2 h1)
      nlinarith
  exact (mul_pos (kap_pos h) hpos).ne'

/-- The planar vector of the second stage points upwards. -/
theorem turn_snd_pos (h : IsPlanarArc γ x₀ yP yQ δ) {b τ : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) :
    0 < (turn γ yP yQ δ b 0 τ).2 := by
  have h1 : 0 < (secant (planar γ) (lo δ τ) (hi δ τ)).2 := by
    rcases le_total τ (1 / 2) with h2 | h2
    · rw [lo_of_le h.δ_lt h2]
      exact secant_bot_pos h (hi_mem δ τ)
    · rw [hi_of_ge h.δ_lt h2]
      exact secant_top_pos h (lo_mem δ τ)
  simp only [turn, zero_mul, sub_zero, one_mul, zero_add, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul, mul_one]
  rcases eq_or_lt_of_le hb.1 with h3 | h3
  · rw [← h3]
    simp
  · have := mul_pos h3 h1
    linarith [hb.2]

/-- The planar vector of the third stage, where the cut-off function is not `1`. -/
theorem turn_one_bot (h : IsPlanarArc γ x₀ yP yQ δ) {c τ : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ δ / 2) : turn γ yP yQ δ 1 c τ = (0, 1) := by
  have h1 : |c * τ| < δ := by
    rw [abs_lt]
    have := mul_nonneg hc.1 hτ0
    have := mul_le_of_le_one_left hτ0 hc.2
    constructor <;> linarith [h.δ_pos]
  simp only [turn, sub_self, zero_smul, zero_add, one_smul]
  rw [lo_of_le h.δ_lt (by linarith [h.δ_lt]), hi_of_le h.δ_lt hτ, mul_zero, add_zero]
  exact secant_bot h h1 h1

/-- For a planar arc and `c` in `[0, 1]`, the planar vector `turn γ yP yQ δ 1 c τ` is `(0, 1)` at
the parameters `τ` of `[1 - δ / 2, 1]`. -/
theorem turn_one_top (h : IsPlanarArc γ x₀ yP yQ δ) {c τ : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (hτ1 : τ ≤ 1) (hτ : 1 - δ / 2 ≤ τ) : turn γ yP yQ δ 1 c τ = (0, 1) := by
  have h1 : |c * τ + (1 - c) - 1| < δ := by
    rw [abs_lt]
    have := mul_nonneg hc.1 (sub_nonneg.2 hτ1)
    have h3 : c * (1 - τ) ≤ 1 * (1 - τ) := mul_le_mul_of_nonneg_right hc.2 (sub_nonneg.2 hτ1)
    constructor <;> nlinarith [h.δ_pos]
  simp only [turn, sub_self, zero_smul, zero_add, one_smul]
  rw [lo_of_ge h.δ_lt hτ, hi_of_ge h.δ_lt (by linarith [h.δ_lt]), mul_one]
  exact secant_top h h1 h1

/-- For a planar arc, `c` in `[0, 1]` and `τ` in `[0, 1]`, the planar vector `turn γ yP yQ δ 1 c τ`
does not vanish. -/
theorem turn_one_ne_zero (h : IsPlanarArc γ x₀ yP yQ δ) {c τ : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (hτ : τ ∈ Icc (0 : ℝ) 1) : turn γ yP yQ δ 1 c τ ≠ 0 := by
  simp only [turn, sub_self, zero_smul, zero_add, one_smul]
  have hmem : ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) 1 → c * τ + (1 - c) * x ∈ Icc (0 : ℝ) 1 := by
    intro x hx
    have h1 := mul_nonneg hc.1 hτ.1
    have h2 := mul_nonneg (sub_nonneg.2 hc.2) hx.1
    have h3 : c * τ ≤ c * 1 := mul_le_mul_of_nonneg_left hτ.2 hc.1
    have h4 : (1 - c) * x ≤ (1 - c) * 1 := mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.2 hc.2)
    exact ⟨by linarith, by linarith⟩
  exact secant_ne_zero h (hmem (lo_mem δ τ)) (hmem (hi_mem δ τ))

/-- For a planar arc `γ`, the planar vector `turn γ yP yQ δ 1 1 τ` is the projection of the velocity
of `γ` at `τ`. -/
theorem turn_one_one (h : IsPlanarArc γ x₀ yP yQ δ) (τ : ℝ) :
    turn γ yP yQ δ 1 1 τ = (deriv γ τ).2 := by
  simp only [turn, sub_self, zero_smul, zero_add, one_smul, one_mul, zero_mul, add_zero]
  rw [secant_self, deriv_planar h]

/-- Stage three: on the monotone arc, the framing directed by the secants of the projection of
the arc is independent of the velocity. -/
theorem linearIndependent_turn (h : IsPlanarArc γ x₀ yP yQ δ) {c τ : ℝ}
    (hc : c ∈ Icc (0 : ℝ) 1) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![deriv (curve γ x₀ yP yQ δ 0 0) τ, frame γ x₀ yP yQ δ 1 1 c τ] := by
  rw [curve_zero_zero, (hasDerivAt_line x₀ yP yQ δ τ).deriv]
  have hκ := kap_pos h
  rcases mem_cases h hτ with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, h2⟩
  · refine linearIndependent_of_fst rfl one_ne_zero ?_
    simp only [frame, turn_one_bot h hc hτ.1 h1]
    simpa using hκ.ne'
  · refine linearIndependent_of_fst rfl one_ne_zero ?_
    simp only [frame, turn_one_top h hc hτ.2 h1]
    simpa using hκ.ne'
  · have hb : bump δ τ = 1 := bump_eq_one h.δ_pos h1.le h2.le
    have hne := turn_one_ne_zero h hc hτ
    refine linearIndependent_of_level (κ := kap x₀) ?_ ?_ ?_
    · simpa using hκ.ne'
    · simp only [frame, hb]
      ring
    · intro h0
      apply hne
      have e2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h0
      have e3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h0
      simp only [frame, hb, one_mul, Prod.snd_zero, Prod.fst_zero, neg_eq_zero] at e2 e3
      exact Prod.ext e2 e3

/-- Stage four: on the arcs between the monotone arc and the lift, the framing directed by the
velocity of the projection of the arc is independent of the velocity. -/
theorem linearIndependent_lift (h : IsPlanarArc γ x₀ yP yQ δ) (d : ℝ) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![deriv (curve γ x₀ yP yQ δ d 0) τ, frame γ x₀ yP yQ δ 1 1 1 τ] := by
  have hκ := kap_pos h
  rcases mem_cases h hτ with ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨h1, h2⟩
  · rw [deriv_curve_bot h h1]
    refine linearIndependent_of_fst rfl one_ne_zero ?_
    simp only [frame, turn_one_one h, deriv_bot h h1]
    simpa using hκ.ne'
  · rw [deriv_curve_top h h1]
    refine linearIndependent_of_fst rfl one_ne_zero ?_
    simp only [frame, turn_one_one h, deriv_top h h1]
    simpa using hκ.ne'
  · have hb : bump δ τ = 1 := bump_eq_one h.δ_pos h1.le h2.le
    rw [(hasDerivAt_curve_mid h h1 h2 d 0).deriv]
    refine linearIndependent_of_level (κ := kap x₀) ?_ ?_ ?_
    · have e : d * (kap x₀ * (1 - (deriv γ τ).2.2)) +
          0 * ((deriv γ τ).1 - kap x₀ * (1 - (deriv γ τ).2.2)) +
          kap x₀ * (1 + d * ((deriv γ τ).2.2 - 1)) = kap x₀ := by ring
      rw [e]
      exact hκ.ne'
    · simp only [frame, hb, turn_one_one h]
      ring
    · intro h0
      apply h.imm τ hτ
      have e2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h0
      have e3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h0
      simp only [frame, hb, one_mul, turn_one_one h, Prod.snd_zero, Prod.fst_zero,
        neg_eq_zero] at e2 e3
      exact Prod.ext e2 e3

/-- Stage five: on the lift, the framings between the one directed by the velocity of the
projection and `(κ, 0, 0)` are independent of the velocity. -/
theorem linearIndependent_back (h : IsPlanarArc γ x₀ yP yQ δ) (w : ℝ) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![deriv (curve γ x₀ yP yQ δ 1 0) τ, frame γ x₀ yP yQ δ w 1 1 τ] := by
  have hκ := kap_pos h
  rcases mem_cases h hτ with ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨h1, h2⟩
  · rw [deriv_curve_bot h h1]
    refine linearIndependent_of_fst rfl one_ne_zero ?_
    simp only [frame, turn_one_one h, deriv_bot h h1]
    simpa using hκ.ne'
  · rw [deriv_curve_top h h1]
    refine linearIndependent_of_fst rfl one_ne_zero ?_
    simp only [frame, turn_one_one h, deriv_top h h1]
    simpa using hκ.ne'
  · have hb : bump δ τ = 1 := bump_eq_one h.δ_pos h1.le h2.le
    rw [(hasDerivAt_curve_mid h h1 h2 1 0).deriv]
    refine linearIndependent_of_snd (c := -w) ?_ ?_ ?_
    · intro h0
      apply h.imm τ hτ
      have e2 := congrArg Prod.fst h0
      have e3 := congrArg Prod.snd h0
      simp only [Prod.fst_zero, Prod.snd_zero] at e2 e3
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_zero]
        linarith
      · simp only [Prod.snd_zero]
        linarith
    · refine Prod.ext ?_ ?_
      · simp only [frame, hb, turn_one_one h, Prod.smul_fst, smul_eq_mul]
        ring
      · simp only [frame, hb, turn_one_one h, Prod.smul_snd, smul_eq_mul]
        ring
    · simp only [frame, hb, turn_one_one h]
      intro h0
      apply hκ.ne'
      linear_combination h0

/-- Stage six: on the arcs between the lift and the arc, the framing `(κ, 0, 0)` is independent
of the velocity. -/
theorem linearIndependent_depth (h : IsPlanarArc γ x₀ yP yQ δ) (f b c : ℝ) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![deriv (curve γ x₀ yP yQ δ 1 f) τ, frame γ x₀ yP yQ δ 0 b c τ] := by
  have hκ := kap_pos h
  rw [frame_zero]
  rcases mem_cases h hτ with ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨h1, h2⟩
  · rw [deriv_curve_bot h h1]
    exact linearIndependent_of_fst rfl one_ne_zero hκ.ne'
  · rw [deriv_curve_top h h1]
    exact linearIndependent_of_fst rfl one_ne_zero hκ.ne'
  · rw [(hasDerivAt_curve_mid h h1 h2 1 f).deriv]
    refine linearIndependent_of_snd (c := 0) ?_ ?_ ?_
    · intro h0
      apply h.imm τ hτ
      have e2 := congrArg Prod.fst h0
      have e3 := congrArg Prod.snd h0
      simp only [Prod.fst_zero, Prod.snd_zero] at e2 e3
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_zero]
        linarith
      · simp only [Prod.snd_zero]
        linarith
    · simp
    · simpa using hκ.ne'

/-! ### The six stages -/

/-- At every time of `[0, 1]` the family is in one of its six stages: the parameters of the
earlier stages are `1` and those of the later stages are `0`. -/
theorem par_cases (u : ℝ) :
    (par 1 u = 0 ∧ par 2 u = 0 ∧ par 3 u = 0 ∧ par 4 u = 0 ∧ par 5 u = 0) ∨
    (par 0 u = 1 ∧ par 2 u = 0 ∧ par 3 u = 0 ∧ par 4 u = 0 ∧ par 5 u = 0) ∨
    (par 0 u = 1 ∧ par 1 u = 1 ∧ par 3 u = 0 ∧ par 4 u = 0 ∧ par 5 u = 0) ∨
    (par 0 u = 1 ∧ par 1 u = 1 ∧ par 2 u = 1 ∧ par 4 u = 0 ∧ par 5 u = 0) ∨
    (par 0 u = 1 ∧ par 1 u = 1 ∧ par 2 u = 1 ∧ par 3 u = 1 ∧ par 5 u = 0) ∨
    (par 0 u = 1 ∧ par 1 u = 1 ∧ par 2 u = 1 ∧ par 3 u = 1 ∧ par 4 u = 1) := by
  have lo : ∀ k : ℕ, u ≤ k / 6 → par k u = 0 := fun k => par_of_le
  have hi : ∀ k : ℕ, ((k : ℝ) + 1) / 6 ≤ u → par k u = 1 := fun k => par_of_ge
  by_cases h1 : u ≤ 1 / 6
  · exact Or.inl ⟨lo 1 (by norm_num; linarith), lo 2 (by norm_num; linarith),
      lo 3 (by norm_num; linarith), lo 4 (by norm_num; linarith), lo 5 (by norm_num; linarith)⟩
  by_cases h2 : u ≤ 2 / 6
  · exact Or.inr (Or.inl ⟨hi 0 (by norm_num; linarith), lo 2 (by norm_num; linarith),
      lo 3 (by norm_num; linarith), lo 4 (by norm_num; linarith), lo 5 (by norm_num; linarith)⟩)
  by_cases h3 : u ≤ 3 / 6
  · exact Or.inr (Or.inr (Or.inl ⟨hi 0 (by norm_num; linarith), hi 1 (by norm_num; linarith),
      lo 3 (by norm_num; linarith), lo 4 (by norm_num; linarith), lo 5 (by norm_num; linarith)⟩))
  by_cases h4 : u ≤ 4 / 6
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hi 0 (by norm_num; linarith),
      hi 1 (by norm_num; linarith), hi 2 (by norm_num; linarith), lo 4 (by norm_num; linarith),
      lo 5 (by norm_num; linarith)⟩)))
  by_cases h5 : u ≤ 5 / 6
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hi 0 (by norm_num; linarith),
      hi 1 (by norm_num; linarith), hi 2 (by norm_num; linarith), hi 3 (by norm_num; linarith),
      lo 5 (by norm_num; linarith)⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hi 0 (by norm_num; linarith),
      hi 1 (by norm_num; linarith), hi 2 (by norm_num; linarith), hi 3 (by norm_num; linarith),
      hi 4 (by norm_num; linarith)⟩))))

/-- At every time the framing vectors of the family are independent of the velocity. -/
theorem linearIndependent_fam (h : IsPlanarArc γ x₀ yP yQ δ) (u : ℝ) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![deriv (famCurve γ x₀ yP yQ δ u) τ, famFrame γ x₀ yP yQ δ u τ] := by
  have e : famCurve γ x₀ yP yQ δ u = curve γ x₀ yP yQ δ (par 3 u) (par 5 u) := rfl
  rw [e, famFrame]
  rcases par_cases u with ⟨h1, h2, h3, h4, h5⟩ | ⟨h0, h2, h3, h4, h5⟩ | ⟨h0, h1, h3, h4, h5⟩ |
    ⟨h0, h1, h2, h4, h5⟩ | ⟨h0, h1, h2, h3, h5⟩ | ⟨h0, h1, h2, h3, h4⟩
  · rw [h1, h2, h3, h4, h5, sub_zero, mul_one]
    refine linearIndependent_line h (par_mem 0 u) ?_
    simp [turn]
  · rw [h0, h2, h3, h4, h5, sub_zero, mul_one]
    exact linearIndependent_line h ⟨zero_le_one, le_rfl⟩ (turn_snd_pos h (par_mem 1 u))
  · rw [h0, h1, h3, h4, h5, sub_zero, mul_one]
    exact linearIndependent_turn h (par_mem 2 u) hτ
  · rw [h0, h1, h2, h4, h5, sub_zero, mul_one]
    exact linearIndependent_lift h _ hτ
  · rw [h0, h1, h2, h3, h5, one_mul]
    exact linearIndependent_back h _ hτ
  · rw [h0, h1, h2, h3, h4, sub_self, mul_zero]
    exact linearIndependent_depth h _ _ _ hτ

/-- At every time the curve of the family is injective on `[0, 1]`. -/
theorem famCurve_injective (h : IsPlanarArc γ x₀ yP yQ δ) (u : ℝ) {τ τ' : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) (hτ' : τ' ∈ Icc (0 : ℝ) 1)
    (e : famCurve γ x₀ yP yQ δ u τ = famCurve γ x₀ yP yQ δ u τ') : τ = τ' := by
  have hκ := kap_pos h
  simp only [famCurve] at e
  have key : par 5 u = 0 ∨ par 3 u = 1 := by
    rcases par_cases u with ⟨-, -, -, -, h5⟩ | ⟨-, -, -, -, h5⟩ | ⟨-, -, -, -, h5⟩ |
      ⟨-, -, -, -, h5⟩ | ⟨-, -, -, -, h5⟩ | ⟨-, -, -, h3, -⟩
    · exact Or.inl h5
    · exact Or.inl h5
    · exact Or.inl h5
    · exact Or.inl h5
    · exact Or.inl h5
    · exact Or.inr h3
  rcases key with h5 | h3
  · rw [h5] at e
    have h1 := curve_level γ x₀ yP yQ δ (par 3 u) τ
    have h2 := curve_level γ x₀ yP yQ δ (par 3 u) τ'
    rw [e, h2] at h1
    have h3 : kap x₀ * τ' = kap x₀ * τ := by linarith
    exact (mul_left_cancel₀ hκ.ne' h3).symm
  · rw [h3] at e
    have h1 := curve_one_snd h (par 5 u) hτ
    have h2 := curve_one_snd h (par 5 u) hτ'
    rw [e, h2] at h1
    exact (h.inj τ' hτ' τ hτ h1).symm

/-- A combination of three numbers of `(0, 1)` with non-negative coefficients of sum `1` lies
in `(0, 1)`. -/
theorem combo_mem_Ioo {c₁ c₂ c₃ a₁ a₂ a₃ : ℝ} (h1 : 0 ≤ c₁) (h2 : 0 ≤ c₂) (h3 : 0 ≤ c₃)
    (hs : c₁ + c₂ + c₃ = 1) (ha₁ : a₁ ∈ Ioo (0 : ℝ) 1) (ha₂ : a₂ ∈ Ioo (0 : ℝ) 1)
    (ha₃ : a₃ ∈ Ioo (0 : ℝ) 1) : c₁ * a₁ + c₂ * a₂ + c₃ * a₃ ∈ Ioo (0 : ℝ) 1 := by
  have hm : 0 < min a₁ (min a₂ a₃) := lt_min ha₁.1 (lt_min ha₂.1 ha₃.1)
  have hM : max a₁ (max a₂ a₃) < 1 := max_lt ha₁.2 (max_lt ha₂.2 ha₃.2)
  have l1 : min a₁ (min a₂ a₃) ≤ a₁ := min_le_left _ _
  have l2 : min a₁ (min a₂ a₃) ≤ a₂ := (min_le_right _ _).trans (min_le_left _ _)
  have l3 : min a₁ (min a₂ a₃) ≤ a₃ := (min_le_right _ _).trans (min_le_right _ _)
  have u1 : a₁ ≤ max a₁ (max a₂ a₃) := le_max_left _ _
  have u2 : a₂ ≤ max a₁ (max a₂ a₃) := (le_max_left _ _).trans (le_max_right _ _)
  have u3 : a₃ ≤ max a₁ (max a₂ a₃) := (le_max_right _ _).trans (le_max_right _ _)
  have p1 := mul_nonneg h1 (sub_nonneg.2 l1)
  have p2 := mul_nonneg h2 (sub_nonneg.2 l2)
  have p3 := mul_nonneg h3 (sub_nonneg.2 l3)
  have q1 := mul_nonneg h1 (sub_nonneg.2 u1)
  have q2 := mul_nonneg h2 (sub_nonneg.2 u2)
  have q3 := mul_nonneg h3 (sub_nonneg.2 u3)
  constructor
  · nlinarith
  · nlinarith

/-- For a planar arc, the monotone arc `line x₀ yP yQ δ` lies in the open cube at the parameters of
the open interval `(0, 1)`. -/
theorem line_mem_openCube (h : IsPlanarArc γ x₀ yP yQ δ) {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    line x₀ yP yQ δ τ ∈ openCube :=
  ⟨⟨h.x₀_mem, slideY_mem h.yP_mem h.yQ_mem δ τ⟩, hτ⟩

/-- The lift of a planar arc lies in the open cube at the parameters of the open interval `(0, 1)`.
-/
theorem lift_mem_openCube (h : IsPlanarArc γ x₀ yP yQ δ) {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    lift γ x₀ τ ∈ openCube := by
  have hm := h.mem τ hτ
  have hκ := kap_pos h
  have hk := kap_lt h
  refine ⟨⟨?_, hm.1.2⟩, hm.2⟩
  have h1 : -1 < τ - (γ τ).2.2 := by linarith [hτ.1, hm.2.2]
  have h2 : τ - (γ τ).2.2 < 1 := by linarith [hτ.2, hm.2.1]
  show x₀ + kap x₀ * (τ - (γ τ).2.2) ∈ Ioo (0 : ℝ) 1
  constructor
  · nlinarith
  · nlinarith

/-- The curves of the family lie in the open cube for parameters of `(0, 1)`. -/
theorem curve_mem_openCube (h : IsPlanarArc γ x₀ yP yQ δ) {d f : ℝ} (hd : d ≤ 1) (hf : 0 ≤ f)
    (hfd : f ≤ d) {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) : curve γ x₀ yP yQ δ d f τ ∈ openCube := by
  have hL := line_mem_openCube h hτ
  have hG := lift_mem_openCube h hτ
  have hγ := h.mem τ hτ
  have hb0 := bump_nonneg δ τ
  have hb1 := bump_le_one δ τ
  have c1 : 0 ≤ 1 - d * bump δ τ := by nlinarith
  have c2 : 0 ≤ d * bump δ τ - f * bump δ τ := by nlinarith
  have c3 : 0 ≤ f * bump δ τ := mul_nonneg hf hb0
  have cs : (1 - d * bump δ τ) + (d * bump δ τ - f * bump δ τ) + f * bump δ τ = 1 := by ring
  have e1 : (curve γ x₀ yP yQ δ d f τ).1 = (1 - d * bump δ τ) * (line x₀ yP yQ δ τ).1 +
      (d * bump δ τ - f * bump δ τ) * (lift γ x₀ τ).1 + f * bump δ τ * (γ τ).1 := by
    simp only [curve, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
    ring
  have e2 : (curve γ x₀ yP yQ δ d f τ).2.1 = (1 - d * bump δ τ) * (line x₀ yP yQ δ τ).2.1 +
      (d * bump δ τ - f * bump δ τ) * (lift γ x₀ τ).2.1 + f * bump δ τ * (γ τ).2.1 := by
    simp only [curve, Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, Prod.snd_sub,
      Prod.fst_sub, smul_eq_mul]
    ring
  have e3 : (curve γ x₀ yP yQ δ d f τ).2.2 = (1 - d * bump δ τ) * (line x₀ yP yQ δ τ).2.2 +
      (d * bump δ τ - f * bump δ τ) * (lift γ x₀ τ).2.2 + f * bump δ τ * (γ τ).2.2 := by
    simp only [curve, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
    ring
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · show (curve γ x₀ yP yQ δ d f τ).1 ∈ Ioo (0 : ℝ) 1
    rw [e1]
    exact combo_mem_Ioo c1 c2 c3 cs hL.1.1 hG.1.1 hγ.1.1
  · show (curve γ x₀ yP yQ δ d f τ).2.1 ∈ Ioo (0 : ℝ) 1
    rw [e2]
    exact combo_mem_Ioo c1 c2 c3 cs hL.1.2 hG.1.2 hγ.1.2
  · show (curve γ x₀ yP yQ δ d f τ).2.2 ∈ Ioo (0 : ℝ) 1
    rw [e3]
    exact combo_mem_Ioo c1 c2 c3 cs hL.2 hG.2 hγ.2

/-- Every curve of the family of a planar arc lies in the open cube at the parameters of the open
interval `(0, 1)`. -/
theorem famCurve_mem_openCube (h : IsPlanarArc γ x₀ yP yQ δ) (u : ℝ) {τ : ℝ}
    (hτ : τ ∈ Ioo (0 : ℝ) 1) : famCurve γ x₀ yP yQ δ u τ ∈ openCube := by
  refine curve_mem_openCube h (par_mem 3 u).2 (par_mem 5 u).1 ?_ hτ
  rcases par_cases u with ⟨-, -, -, -, h5⟩ | ⟨-, -, -, -, h5⟩ | ⟨-, -, -, -, h5⟩ |
    ⟨-, -, -, -, h5⟩ | ⟨-, -, -, -, h5⟩ | ⟨-, -, -, h3, -⟩
  · rw [h5]; exact (par_mem 3 u).1
  · rw [h5]; exact (par_mem 3 u).1
  · rw [h5]; exact (par_mem 3 u).1
  · rw [h5]; exact (par_mem 3 u).1
  · rw [h5]; exact (par_mem 3 u).1
  · rw [h3]; exact (par_mem 5 u).2

/-! ### The two ends of the family, in time and along the arc -/

/-- The stage parameter `par k` vanishes at the time `0`. -/
theorem par_zero {k : ℕ} : par k 0 = 0 :=
  par_of_le (by positivity)

/-- For `k ≤ 5` the stage parameter `par k` is `1` at the time `1`. -/
theorem par_one {k : ℕ} (hk : k ≤ 5) : par k 1 = 1 := by
  refine par_of_ge ?_
  have : (k : ℝ) ≤ 5 := by exact_mod_cast hk
  linarith

/-- The family starts at the monotone arc. -/
theorem famCurve_zero (γ : ℝ → ℝ × ℝ × ℝ) (x₀ yP yQ δ : ℝ) :
    famCurve γ x₀ yP yQ δ 0 = line x₀ yP yQ δ := by
  funext τ
  rw [famCurve, par_zero, par_zero, curve_zero_zero]

/-- The family starts with the constant framing `(κ, 0, 0)`. -/
theorem famFrame_zero (γ : ℝ → ℝ × ℝ × ℝ) (x₀ yP yQ δ τ : ℝ) :
    famFrame γ x₀ yP yQ δ 0 τ = (kap x₀, 0, 0) := by
  rw [famFrame, par_zero, zero_mul, frame_zero]

/-- The family ends with the constant framing `(κ, 0, 0)`. -/
theorem famFrame_one (γ : ℝ → ℝ × ℝ × ℝ) (x₀ yP yQ δ τ : ℝ) :
    famFrame γ x₀ yP yQ δ 1 τ = (kap x₀, 0, 0) := by
  rw [famFrame, par_one (k := 4) (by norm_num), sub_self, mul_zero, frame_zero]

/-- The family ends at the arc, also a little beyond its two ends. -/
theorem famCurve_one (h : IsPlanarArc γ x₀ yP yQ δ) {τ : ℝ} (h1 : -δ < τ) (h2 : τ < 1 + δ) :
    famCurve γ x₀ yP yQ δ 1 τ = γ τ := by
  rw [famCurve, par_one (k := 3) (by norm_num), par_one (k := 5) (by norm_num)]
  by_cases h3 : τ < δ
  · rw [curve_bot h (abs_lt.2 ⟨h1, h3⟩), h.bot τ (abs_lt.2 ⟨h1, h3⟩)]
  by_cases h4 : 1 - δ < τ
  · rw [curve_top h (abs_lt.2 ⟨by linarith, by linarith⟩),
      h.top τ (abs_lt.2 ⟨by linarith, by linarith⟩)]
  · have hb : bump δ τ = 1 :=
      bump_eq_one h.δ_pos (by linarith [h.δ_pos]) (by linarith [h.δ_pos])
    simp only [curve, hb, mul_one, one_smul]
    abel

/-- Near the two ends, and beyond them, the family does not move. -/
theorem fam_of_le_or_ge (h : IsPlanarArc γ x₀ yP yQ δ) (u : ℝ) {τ : ℝ}
    (hτ : τ ≤ δ / 4 ∨ 1 - δ / 4 ≤ τ) :
    famCurve γ x₀ yP yQ δ u τ = famCurve γ x₀ yP yQ δ 0 τ ∧
      famFrame γ x₀ yP yQ δ u τ = famFrame γ x₀ yP yQ δ 0 τ := by
  have hb := bump_eq_zero h.δ_pos hτ
  rw [famFrame_zero, famCurve_zero]
  exact ⟨curve_of_bump_eq_zero hb _ _ _ _ _ _, frame_of_bump_eq_zero hb _ _ _ _ _ _ _⟩

end PlanarArc

end RibbonGraphB

end
