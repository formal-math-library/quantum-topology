/-
A curve of characters on which countably many traces are not constant.
-/
import Canon.CharacterVariety.IdealPoint
import Canon.Lemmas.AlgebraicSet.CurveThroughPoint
import Canon.Lemmas.CharacterVariety.Cyclic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# A curve of characters through the start of an analytic arc

Along an analytic arc of `SL₂(ℂ)`-representations the characters lie in an irreducible set, and
so countably many traces which vary along the arc vary on some curve of characters through its
start.  A trace `± 2 cosh (w / 2)` varies when the derivative of `w` at the start is not zero,
and the derivative of `a z + b v z` is not zero when that of `v` is not real.

## Main results

* `Manifold3.CyclicSurgery.exists_curve_of_analytic_arc`: the curve.
* `Manifold3.CyclicSurgery.exists_curve_of_cosh_arc`: the curve of a lattice whose traces along
  the arc are `± 2 cosh ((a z + b v z) / 2)`.
-/

open Metric Topology Filter AlgebraicSet CharacterVariety
open scoped MatrixGroups

namespace Manifold3.CyclicSurgery

/-- `cosh` takes a value other than a given one near `0` after composition with a function of
non-zero derivative vanishing there. -/
theorem exists_cosh_ne {w : ℂ → ℂ} {d : ℂ} (hd : d ≠ 0) (hw : HasStrictDerivAt w d 0)
    (hw0 : w 0 = 0) {r : ℝ} (hr : 0 < r) : ∃ z ∈ ball (0 : ℂ) r, Complex.cosh (w z) ≠ 1 := by
  have hnhds : w '' ball 0 r ∈ 𝓝 (0 : ℂ) := by
    have h := hw.map_nhds_eq hd
    rw [hw0] at h
    rw [← h]
    exact image_mem_map (ball_mem_nhds _ hr)
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 hnhds
  have hmem : ((ε / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) ε := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  obtain ⟨z, hz, hzw⟩ := hsub hmem
  refine ⟨z, hz, ?_⟩
  rw [hzw, ← Complex.ofReal_cosh]
  exact_mod_cast (Real.one_lt_cosh.2 (by positivity)).ne'

variable {G : Type*} [Group G] [Group.FG G]

/-- **The curve of an analytic arc of representations.** Countably many traces which vary along
an analytic arc of representations vary on some curve of characters through its start. -/
theorem exists_curve_of_analytic_arc {r : ℝ} (hr : 0 < r) (R : ℂ → G →* SL(2, ℂ))
    (hR : ∀ g i j, AnalyticOnNhd ℂ (fun z => R z g i j) (ball 0 r))
    {ι : Type*} [Countable ι] [Nonempty ι] (e : ι → G)
    (he : ∀ i, ∃ z ∈ ball (0 : ℂ) r, character (R z) (e i) ≠ character (R 0) (e i)) :
    ∃ C : Curve (characterCoordinateRing G), characterMapB (R 0) ∈ C.carrier ∧
      ∀ i c, curveTrace C (e i) ≠ algebraMap ℂ C.functionField c := by
  refine exists_curve_mem_forall_nonconstant_of_analytic (characterCoordinateRing G)
    characterCoordinateRing.exists_forall_eq_apply characterCoordinateRing.eq_of_forall_apply_eq
    hr (fun z => characterMapB (R z)) ?_
    (fun i => ⟨traceFunction (e i), Algebra.subset_adjoin (Set.mem_range_self _)⟩) he
  rintro ⟨f, hf⟩
  change AnalyticOnNhd ℂ (fun z => f (characterMapB (R z))) (ball 0 r)
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    have h : AnalyticOnNhd ℂ (fun z => R z g 0 0 + R z g 1 1) (ball 0 r) :=
      (hR g 0 0).add (hR g 1 1)
    simpa [traceFunction, characterMapB, character, Matrix.trace_fin_two] using h
  | algebraMap c => exact analyticOnNhd_const
  | add x y _ _ hx hy => exact hx.add hy
  | mul x y _ _ hx hy => exact hx.mul hy

/-- **The curve of a lattice with hyperbolic cosines as traces.** If along an analytic arc of
representations the trace of `e (a, b)` is `± 2 cosh ((a z + b v z) / 2)` with `v 0 = 0` and
`deriv v 0` not real, and some commutator has trace other than `2` at the start, then some curve
of characters has no constant trace on the non-zero lattice vectors and a commutator trace other
than `2`. -/
theorem exists_curve_of_cosh_arc {r : ℝ} (hr : 0 < r) (R : ℂ → G →* SL(2, ℂ))
    (hR : ∀ g i j, AnalyticOnNhd ℂ (fun z => R z g i j) (ball 0 r)) {v : ℂ → ℂ}
    (hv : AnalyticOnNhd ℂ v (ball 0 r)) (hv0 : v 0 = 0) (hv' : (deriv v 0).im ≠ 0)
    (e : ℤ → ℤ → G) (he : ∀ z ∈ ball (0 : ℂ) r, ∀ a b : ℤ,
      (R z (e a b)).1.trace = 2 * Complex.cosh ((a * z + b * v z) / 2) ∨
        (R z (e a b)).1.trace = -(2 * Complex.cosh ((a * z + b * v z) / 2)))
    {g h : G} (hirr : (R 0 (g * h * g⁻¹ * h⁻¹)).1.trace ≠ 2) :
    ∃ C : Curve (characterCoordinateRing G), characterMapB (R 0) ∈ C.carrier ∧
      (∀ a b : ℤ, (a, b) ≠ 0 → ∀ c, curveTrace C (e a b) ≠ algebraMap ℂ C.functionField c) ∧
      curveTrace C (g * h * g⁻¹ * h⁻¹) ≠ 2 := by
  have : Nonempty {p : ℤ × ℤ // p ≠ 0} := ⟨⟨(1, 0), by decide⟩⟩
  suffices hvar : ∀ p : {p : ℤ × ℤ // p ≠ 0}, ∃ z ∈ ball (0 : ℂ) r,
      character (R z) (e p.1.1 p.1.2) ≠ character (R 0) (e p.1.1 p.1.2) by
    obtain ⟨C, hC, hne⟩ := exists_curve_of_analytic_arc hr R hR
      (fun p : {p : ℤ × ℤ // p ≠ 0} => e p.1.1 p.1.2) hvar
    refine ⟨C, hC, fun a b hab => hne ⟨(a, b), hab⟩, fun h2 => hirr ?_⟩
    have h2' : curveTrace C (g * h * g⁻¹ * h⁻¹) = algebraMap ℂ C.functionField 2 := by
      rw [h2, map_ofNat]
    exact (Curve.algebraMap_functionField_eq_const_iff C
      ⟨traceFunction (g * h * g⁻¹ * h⁻¹), Algebra.subset_adjoin (Set.mem_range_self _)⟩ 2).1
      h2' _ hC
  rintro ⟨⟨a, b⟩, hab⟩
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr
  have hd : ((a : ℂ) + b * deriv v 0) / 2 ≠ 0 := fun h => hab <| by
    have h1 : (a : ℂ) + b * deriv v 0 = 0 := by linear_combination 2 * h
    have hb : b = 0 := by
      have := congrArg Complex.im h1
      simpa [hv'] using this
    have ha : a = 0 := by simpa [hb] using h1
    rw [ha, hb]
    rfl
  have hw : HasStrictDerivAt (fun z : ℂ => ((a : ℂ) * z + b * v z) / 2)
      (((a : ℂ) + b * deriv v 0) / 2) 0 := by
    have := (((hasStrictDerivAt_id (0 : ℂ)).const_mul (a : ℂ)).add
      ((hv 0 h0).hasStrictDerivAt.const_mul (b : ℂ))).div_const (2 : ℂ)
    simpa [Pi.add_def] using this
  -- the square of the trace is `4 cosh ^ 2`
  by_contra! hconst
  obtain ⟨z, hz, hne⟩ := exists_cosh_ne (mul_ne_zero two_ne_zero hd) (hw.const_mul (2 : ℂ))
    (by simp [hv0]) hr
  apply hne
  have hsq : ∀ z ∈ ball (0 : ℂ) r, (R z (e a b)).1.trace ^ 2 =
      2 + 2 * Complex.cosh (2 * (((a : ℂ) * z + b * v z) / 2)) := fun z hz => by
    rw [Complex.cosh_two_mul]
    rcases he z hz a b with h | h <;> rw [h] <;>
      linear_combination 2 * Complex.cosh_sq ((a * z + b * v z) / 2)
  have heq := hsq z hz
  rw [show (R z (e a b)).1.trace = (R 0 (e a b)).1.trace from hconst z hz, hsq 0 h0] at heq
  simp [hv0] at heq
  exact heq

end Manifold3.CyclicSurgery
