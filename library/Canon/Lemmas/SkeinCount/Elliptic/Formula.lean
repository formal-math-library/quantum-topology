/-
The formulas of the discs and annuli about an elliptic crossing.
-/
import Canon.Lemmas.SkeinCount.DiscPiece
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Discs and annuli about an elliptic crossing

In the coordinates `p = (z₁ + i z₂) / 2` and `q = (z₁ - i z₂) / 2` of the first two factors of `ℂ³`
the plane `ℝ²` is `q = conj p`. The maps here are graphs `p = v`, `q = n conj v`, where the factor
`n` depends on `|v|²` alone. It is zero near the centre of the disc and `1` on the circle, and it is
not `1` in between. For the annuli the smoothing `q = r² / v` is added near the centre.

## Main definitions

* `SkeinsOnBranes.Elliptic.graph`: the graph.
* `SkeinsOnBranes.Elliptic.discMap`, `SkeinsOnBranes.Elliptic.ringMap`: the maps.
-/

noncomputable section

open Set Filter Topology Module
open scoped Manifold ContDiff ComplexConjugate

namespace SkeinsOnBranes.Elliptic

/-- The point over `v` of the graph with factor `n`, at height `i s` in the third coordinate. -/
def graph (n : ℂ) (s : ℝ) (v : ℂ) : Fin 3 → ℂ :=
  ![v + n * conj v, -Complex.I * (v - n * conj v), Complex.I * s]

/-- The coordinate over which the maps are graphs. -/
def recover : (Fin 3 → ℂ) →L[ℝ] ℂ :=
  ((2 : ℂ)⁻¹ • (ContinuousLinearMap.proj 0 + Complex.I • ContinuousLinearMap.proj 1 :
    (Fin 3 → ℂ) →L[ℂ] ℂ)).restrictScalars ℝ

theorem recover_apply (x : Fin 3 → ℂ) : recover x = 2⁻¹ * (x 0 + Complex.I * x 1) := rfl

theorem recover_graph (n : ℂ) (s : ℝ) (v : ℂ) : recover (graph n s v) = v := by
  rw [recover_apply]
  simp only [graph, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination -(2⁻¹ * (v - n * conj v)) * Complex.I_sq

/-- If the first two coordinates of a point of the graph are real, then the factor is one. -/
theorem eq_one_of_im_eq_zero {n v : ℂ} {s : ℝ} (hv : v ≠ 0) (h0 : (graph n s v 0).im = 0)
    (h1 : (graph n s v 1).im = 0) : n = 1 := by
  have e0 := Complex.conj_eq_iff_im.2 h0
  have e1 := Complex.conj_eq_iff_im.2 h1
  simp only [graph, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_mul, map_neg, map_sub,
    Complex.conj_I, Complex.conj_conj] at e0 e1
  have h : n * conj v = 1 * conj v := by
    have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
    refine mul_left_cancel₀ h2 ?_
    linear_combination -e0 + Complex.I * e1 - (conj v - conj n * v + v - n * conj v) * Complex.I_sq
  exact mul_right_cancel₀ ((map_ne_zero (starRingEnd ℂ)).2 hv) h

/-- For the factor one the point of the graph is real. -/
theorem graph_one (v : ℂ) : graph 1 0 v = ![((2 * v.re : ℝ) : ℂ), ((2 * v.im : ℝ) : ℂ), 0] := by
  funext k
  apply Complex.ext <;> fin_cases k <;> simp [graph] <;> ring

/-- The turn of the factor. -/
def turn (x : ℝ) : ℝ :=
  x * Real.smoothTransition (2 * (x - 1 / 4))

/-- The factor of the disc, as a function of `|v|²`. -/
def factor (x : ℝ) : ℂ :=
  1 - (1 - turn x) * Complex.exp (Real.pi * turn x * Complex.I)

/-- The cut-off: `1` for `x ≤ 1/8` and `0` for `1/4 ≤ x`. -/
def cutoff (x : ℝ) : ℝ :=
  1 - Real.smoothTransition (8 * (x - 1 / 8))

theorem factor_eq_zero {x : ℝ} (h : x ≤ 1 / 4) : factor x = 0 := by
  have h1 : turn x = 0 := by
    rw [turn, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
  simp [factor, h1]

theorem turn_eq {x : ℝ} (h : 3 / 4 ≤ x) : turn x = x := by
  rw [turn, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

theorem factor_one : factor 1 = 1 := by
  rw [factor, turn_eq (by norm_num)]
  simp

theorem factor_ne_one {x : ℝ} (h0 : 0 ≤ x) (h : x < 1) : factor x ≠ 1 := by
  have h1 : turn x < 1 :=
    (mul_le_of_le_one_right h0 (Real.smoothTransition.le_one _)).trans_lt h
  intro h2
  rw [factor, sub_eq_self, mul_eq_zero, or_iff_left (Complex.exp_ne_zero _)] at h2
  have h3 : (1 : ℝ) - turn x = 0 := by exact_mod_cast h2
  linarith

theorem cutoff_eq_one {x : ℝ} (h : x ≤ 1 / 8) : cutoff x = 1 := by
  rw [cutoff, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

theorem cutoff_eq_zero {x : ℝ} (h : 1 / 4 ≤ x) : cutoff x = 0 := by
  rw [cutoff, Real.smoothTransition.one_of_one_le (by linarith), sub_self]

theorem cutoff_mem (x : ℝ) : cutoff x ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 (Real.smoothTransition.le_one _), sub_le_self _ (Real.smoothTransition.nonneg _)⟩

theorem contDiff_turn : ContDiff ℝ ∞ turn :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const)))

theorem contDiff_factor : ContDiff ℝ ∞ factor := by
  have h : ContDiff ℝ ∞ fun x => (turn x : ℂ) := Complex.ofRealCLM.contDiff.comp contDiff_turn
  exact contDiff_const.sub ((contDiff_const.sub h).mul
    (((contDiff_const.mul h).mul contDiff_const).cexp))

theorem contDiff_cutoff : ContDiff ℝ ∞ cutoff :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const)))

/-- On the circle the factor has the derivative `-1`. -/
theorem hasDerivAt_factor_one : HasDerivAt factor (-1) 1 := by
  have h1 : HasDerivAt turn 1 1 := by
    refine (hasDerivAt_id (1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds (show (3 : ℝ) / 4 < 1 by norm_num)] with x hx
    exact turn_eq hx.le
  have h2 := h1.ofReal_comp
  have h3 := ((h2.const_sub 1).mul
    (((h2.const_mul (Real.pi : ℂ)).mul_const Complex.I).cexp)).const_sub 1
  refine h3.congr_deriv ?_
  rw [turn_eq (by norm_num)]
  simp

/-- The disc at the parameter `t`. -/
def discMap (t : ℝ) (v : ℂ) : Fin 3 → ℂ :=
  graph (factor (Complex.normSq v)) (t * cutoff (Complex.normSq v)) v

/-- The factor of the annulus with the parameter `r`. -/
def ringFactor (r x : ℝ) : ℂ :=
  ((r ^ 2 * (1 - 16 * x) / x * cutoff x : ℝ) : ℂ) + factor x

/-- The annulus with the parameter `r`. -/
def ringMap (r : ℝ) (v : ℂ) : Fin 3 → ℂ :=
  graph (ringFactor r (Complex.normSq v)) 0 v

theorem contDiffAt_graph {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n f : V → ℂ}
    {s : V → ℝ} {x : V} (hn : ContDiffAt ℝ ∞ n x) (hs : ContDiffAt ℝ ∞ s x)
    (hf : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (fun y => graph (n y) (s y) (f y)) x := by
  have hc : ContDiffAt ℝ ∞ (fun y => n y * conj (f y)) x :=
    hn.mul (Complex.conjCLE.contDiff.contDiffAt.comp x hf)
  have hs' : ContDiffAt ℝ ∞ (fun y => (s y : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x hs
  refine contDiffAt_pi.2 fun k => ?_
  fin_cases k
  · exact hf.add hc
  · exact contDiffAt_const.mul (hf.sub hc)
  · exact contDiffAt_const.mul hs'

theorem contDiff_discMap : ContDiff ℝ ∞ fun q : ℝ × ℂ => discMap q.1 q.2 := by
  have hx : ContDiff ℝ ∞ fun q : ℝ × ℂ => Complex.normSq q.2 :=
    Disc.contDiff_normSq.comp contDiff_snd
  exact contDiff_iff_contDiffAt.2 fun q => contDiffAt_graph (contDiff_factor.comp hx).contDiffAt
    (contDiff_fst.mul (contDiff_cutoff.comp hx)).contDiffAt contDiff_snd.contDiffAt

theorem contDiffAt_ringMap {q : ℝ × ℂ} (hv : q.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => ringMap q.1 q.2) q := by
  have hx : ContDiff ℝ ∞ fun q : ℝ × ℂ => Complex.normSq q.2 :=
    Disc.contDiff_normSq.comp contDiff_snd
  have h : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => q.1 ^ 2 * (1 - 16 * Complex.normSq q.2) /
      Complex.normSq q.2 * cutoff (Complex.normSq q.2)) q :=
    (((contDiff_fst.pow 2).mul (contDiff_const.sub (contDiff_const.mul hx))).contDiffAt.div
      hx.contDiffAt (Complex.normSq_pos.2 hv).ne').mul (contDiff_cutoff.comp hx).contDiffAt
  exact contDiffAt_graph ((Complex.ofRealCLM.contDiff.contDiffAt.comp q h).add
    (contDiff_factor.comp hx).contDiffAt) contDiffAt_const contDiff_snd.contDiffAt

end SkeinsOnBranes.Elliptic
