/-
Shears of the torus, and a closed curve of the once-punctured torus which can be moved off the
arc of the meridian.
-/
import Canon.Surface.PuncturedTorus
import Canon.Lemmas.Surface.Curve
import Canon.Lemmas.Surface.IsotopyOpens
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Shears of the torus

A continuous real function `φ` on the circle gives the shears `(z, w) ↦ (z, w · exp (t φ(z)))`
of the torus `Circle × Circle`, an isotopy of the torus.  When `φ` vanishes near `1` the shears
are the identity near the circle `{1} × Circle`, and they restrict to an isotopy with compact
support of the once-punctured torus, where the point `(1, 1)` is removed.  Such a shear moves the
graph of `z ↦ exp (Re z)`, a closed curve of the punctured torus which meets the arc of the
meridian `Circle × {1}` in the two points `(±i, 1)`, off this arc.  The file contains lemmas
only.

## Main results

* `Surface.torusFibreShear`: the shears of the torus for a continuous real function on the
  circle.
* `Surface.isMulticurve_puncturedTorus_graph`: the graph of `z ↦ exp (Re z)` is a simple
  diagram of the punctured torus.
* `Surface.nonempty_puncturedTorus_graph_inter_meridian_arc`,
  `Surface.geometricIntersection_puncturedTorus_meridian_arc_graph`: it meets the arc of the
  meridian, and its geometric intersection number with this arc is `0`.
-/

open Set Topology

noncomputable section

namespace Surface

/-- The shear of the torus `Circle × Circle` at the time `t` for a continuous real function `φ`
on the circle: the homeomorphism `(z, w) ↦ (z, w · exp (t φ(z)))`. -/
def torusFibreShear (φ : C(Circle, ℝ)) (t : ℝ) : Circle × Circle ≃ₜ Circle × Circle where
  toFun p := (p.1, p.2 * Circle.exp (t * φ p.1))
  invFun p := (p.1, p.2 * Circle.exp (-(t * φ p.1)))
  left_inv p := by
    refine Prod.ext rfl ?_
    show p.2 * Circle.exp (t * φ p.1) * Circle.exp (-(t * φ p.1)) = p.2
    rw [mul_assoc, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero, mul_one]
  right_inv p := by
    refine Prod.ext rfl ?_
    show p.2 * Circle.exp (-(t * φ p.1)) * Circle.exp (t * φ p.1) = p.2
    rw [mul_assoc, ← Circle.exp_add, neg_add_cancel, Circle.exp_zero, mul_one]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The shears of the torus depend continuously on the time and the point. -/
theorem continuous_torusFibreShear (φ : C(Circle, ℝ)) :
    Continuous fun p : unitInterval × (Circle × Circle) => torusFibreShear φ p.1 p.2 := by
  have : Continuous fun p : unitInterval × (Circle × Circle) =>
      (p.2.1, p.2.2 * Circle.exp ((p.1 : ℝ) * φ p.2.1)) := by fun_prop
  exact this

/-- The shear at the time `0` is the identity. -/
theorem torusFibreShear_zero (φ : C(Circle, ℝ)) :
    torusFibreShear φ ((0 : unitInterval) : ℝ) = Homeomorph.refl (Circle × Circle) := by
  ext p
  · rfl
  · show ((p.2 * Circle.exp (((0 : unitInterval) : ℝ) * φ p.1) : Circle) : ℂ) = p.2
    rw [Set.Icc.coe_zero, zero_mul, Circle.exp_zero, mul_one]

/-- The cut-off function `z ↦ max 0 (1 - 2 Re z)` on the circle, which vanishes where
`Re z ≥ 1/2`. -/
def shearCutoff : C(Circle, ℝ) :=
  ⟨fun z => max 0 (1 - 2 * (z : ℂ).re), by fun_prop⟩

/-- The real part of a point of the circle is at most `1` in absolute value. -/
theorem abs_re_circle_le (z : Circle) : |(z : ℂ).re| ≤ 1 := by
  have h := Complex.abs_re_le_norm (z : ℂ)
  rwa [Circle.norm_coe] at h

/-- The sum `Re z + max 0 (1 - 2 Re z)` lies between `1/2` and `2`. -/
theorem re_add_shearCutoff_mem (z : Circle) :
    (z : ℂ).re + shearCutoff z ∈ Icc (1 / 2 : ℝ) 2 := by
  have h := abs_le.1 (abs_re_circle_le z)
  show (z : ℂ).re + max 0 (1 - 2 * (z : ℂ).re) ∈ Icc (1 / 2 : ℝ) 2
  rcases le_total (1 - 2 * (z : ℂ).re) 0 with h0 | h0
  · rw [max_eq_left h0]
    constructor <;> linarith [h.1, h.2]
  · rw [max_eq_right h0]
    constructor <;> linarith [h.1, h.2]

/-- No number between `1/2` and `2` is an integer multiple of `2π`. -/
theorem circle_exp_ne_one_of_mem {s : ℝ} (hs : s ∈ Icc (1 / 2 : ℝ) 2) :
    Circle.exp s ≠ 1 := by
  intro h
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h
  have hpi := Real.pi_gt_three
  rcases le_or_gt n 0 with h0 | h0
  · have h1 : (n : ℝ) ≤ 0 := by exact_mod_cast h0
    have h2 : (n : ℝ) * (2 * Real.pi) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h1 (by positivity)
    linarith [hs.1]
  · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast h0
    have h2 : (1 : ℝ) * (2 * Real.pi) ≤ (n : ℝ) * (2 * Real.pi) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    linarith [hs.2]

/-- The points `(z, exp (Re z))` of the torus are not the point `(1, 1)`. -/
theorem graph_mem_puncturedTorus (z : Circle) :
    ((z, Circle.exp (z : ℂ).re) : Circle × Circle) ∈ puncturedTorus := by
  intro h
  have h1 : z = 1 := congrArg Prod.fst h
  have h2 : Circle.exp (z : ℂ).re = 1 := congrArg Prod.snd h
  rw [h1] at h2
  refine circle_exp_ne_one_of_mem (s := 1) ⟨by norm_num, by norm_num⟩ ?_
  simpa using h2

/-- The graph of `z ↦ exp (Re z)` is a simple diagram of the punctured torus: a simple closed
curve which is not contractible, the first coordinate mapping it identically onto the circle. -/
theorem isMulticurve_puncturedTorus_graph :
    IsMulticurve {x : puncturedTorus |
      (x : Circle × Circle).2 = Circle.exp ((x : Circle × Circle).1 : ℂ).re} := by
  let γ : C(Circle, puncturedTorus) :=
    ⟨fun z => ⟨(z, Circle.exp (z : ℂ).re), graph_mem_puncturedTorus z⟩,
      Continuous.subtype_mk (by fun_prop) graph_mem_puncturedTorus⟩
  have hγ : IsEmbedding γ := by
    refine IsEmbedding.of_comp γ.continuous continuous_subtype_val ?_
    exact isEmbedding_graph (f := fun z : Circle => Circle.exp (z : ℂ).re) (by fun_prop)
  have hr : range γ = {x : puncturedTorus |
      (x : Circle × Circle).2 = Circle.exp ((x : Circle × Circle).1 : ℂ).re} := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      rfl
    · intro hx
      exact ⟨(x : Circle × Circle).1, Subtype.ext (Prod.ext rfl (Eq.symm hx))⟩
  rw [← hr]
  refine IsSimpleClosedCurve.isMulticurve_of_not_isContractibleCurve ⟨γ, hγ, rfl⟩ ?_
  exact not_isContractibleCurve_of_retraction γ hγ
    ⟨fun x => (x : Circle × Circle).1, continuous_fst.comp continuous_subtype_val⟩ fun _ => rfl

/-- The graph of `z ↦ exp (Re z)` in the punctured torus meets the arc of the meridian
`Circle × {1}`: the point `(i, 1)` lies on both. -/
theorem nonempty_puncturedTorus_graph_inter_meridian_arc :
    ({x : puncturedTorus |
        (x : Circle × Circle).2 = Circle.exp ((x : Circle × Circle).1 : ℂ).re} ∩
      {x : puncturedTorus | (x : Circle × Circle).2 = 1}).Nonempty := by
  have hre : ((Circle.exp (Real.pi / 2) : Circle) : ℂ).re = 0 := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_two]
  have hmem : ((Circle.exp (Real.pi / 2), 1) : Circle × Circle) ∈ puncturedTorus := by
    intro h
    have hpi := Real.pi_gt_three
    have hpi' := Real.pi_le_four
    exact circle_exp_ne_one_of_mem (s := Real.pi / 2) ⟨by linarith, by linarith⟩
      (congrArg Prod.fst h)
  refine ⟨⟨(Circle.exp (Real.pi / 2), 1), hmem⟩, ?_, rfl⟩
  show (1 : Circle) = Circle.exp ((Circle.exp (Real.pi / 2) : Circle) : ℂ).re
  rw [hre, Circle.exp_zero]

/-- The graph of `z ↦ exp (Re z)` in the punctured torus can be moved off the arc of the
meridian `Circle × {1}` by an isotopy with compact support, a shear which is the identity where
`Re z ≥ 1/2`: their geometric intersection number is `0`. -/
theorem geometricIntersection_puncturedTorus_meridian_arc_graph :
    geometricIntersection {x : puncturedTorus | (x : Circle × Circle).2 = 1}
      {x : puncturedTorus |
        (x : Circle × Circle).2 = Circle.exp ((x : Circle × Circle).1 : ℂ).re} = 0 := by
  rw [geometricIntersection_comm]
  have hK : IsCompact {p : Circle × Circle | (p.1 : ℂ).re ≤ 1 / 2} :=
    (isClosed_le (by fun_prop) continuous_const).isCompact
  have hKU : {p : Circle × Circle | (p.1 : ℂ).re ≤ 1 / 2} ⊆ puncturedTorus := by
    intro p hp h1
    have hp' : (p.1 : ℂ).re ≤ 1 / 2 := hp
    rw [h1] at hp'
    norm_num at hp'
  have hfix : ∀ t : unitInterval, ∀ p ∉ {p : Circle × Circle | (p.1 : ℂ).re ≤ 1 / 2},
      torusFibreShear shearCutoff t p = p := by
    intro t p hp
    have hp' : 1 / 2 < (p.1 : ℂ).re := not_le.1 hp
    have h0 : shearCutoff p.1 = 0 := max_eq_left (by linarith)
    refine Prod.ext rfl ?_
    show p.2 * Circle.exp ((t : ℝ) * shearCutoff p.1) = p.2
    rw [h0, mul_zero, Circle.exp_zero, mul_one]
  have hiso := IsotopicWithCompactSupport.of_opens (U := puncturedTorus)
    (fun t : unitInterval => torusFibreShear shearCutoff t)
    (continuous_torusFibreShear shearCutoff) (torusFibreShear_zero shearCutoff) hK hKU hfix
    {x : puncturedTorus | (x : Circle × Circle).2 = Circle.exp ((x : Circle × Circle).1 : ℂ).re}
  refine geometricIntersection_eq_zero_of_disjoint hiso ?_
  rw [Set.disjoint_left]
  rintro x ⟨y, hy, hyx⟩ hx
  have hy' : (y : Circle × Circle).2 = Circle.exp ((y : Circle × Circle).1 : ℂ).re := hy
  have hx' : (x : Circle × Circle).2 = 1 := hx
  have h2 : (y : Circle × Circle).2 *
      Circle.exp (((1 : unitInterval) : ℝ) * shearCutoff (y : Circle × Circle).1) = 1 := by
    rw [← hx', ← hyx]
    rfl
  rw [hy', Set.Icc.coe_one, one_mul, ← Circle.exp_add] at h2
  exact circle_exp_ne_one_of_mem (re_add_shearCutoff_mem _) h2

end Surface

end
