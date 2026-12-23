/-
The compact right-angled dodecahedron of hyperbolic 3-space.
-/
import Canon.Models.FurtherNotions.RightAngledManifold.Polyhedron
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# The right-angled dodecahedron

The regular dodecahedron of hyperbolic 3-space with dihedral angle `π / 2`.  Its faces are
orthogonal to the directions of the vertices of the icosahedron, the vectors `(0, ± 1, ± φ)` and
their cyclic permutations, where `φ` is the golden ratio.

## Main definitions and results

* `ComparisonTheorems.RightAngled.dodecahedron`: the twelve faces, as oriented planes.
* `ComparisonTheorems.RightAngled.inner_dodecahedron`: two faces are orthogonal or far apart.
* `ComparisonTheorems.RightAngled.isCompact_dodecahedron`: the dodecahedron is compact.
-/

open Hyperbolic Hyperbolic.Wall Set
open scoped goldenRatio

noncomputable section

namespace ComparisonTheorems.RightAngled

/-- The vertices of a regular icosahedron. -/
def icosahedron (i : Fin 3 × Bool × Bool) : Fin 3 → ℝ :=
  let s : ℝ := if i.2.1 then 1 else -1
  let t : ℝ := if i.2.2 then φ else -φ
  ![![0, s, t], ![t, 0, s], ![s, t, 0]] i.1

/-- The vertices have the same distance from the centre. -/
theorem icosahedron_sq (i : Fin 3 × Bool × Bool) :
    icosahedron i 0 ^ 2 + icosahedron i 1 ^ 2 + icosahedron i 2 ^ 2 = φ + 2 := by
  have h := Real.goldenRatio_sq
  obtain ⟨k, s, t⟩ := i
  fin_cases k <;> cases s <;> cases t <;> simp [icosahedron] <;> linarith

/-- **The faces of the right-angled dodecahedron**, as oriented planes with the dodecahedron on
their positive side. -/
def dodecahedron (i : Fin 3 × Bool × Bool) : Wall where
  a := (√φ + icosahedron i 2) / √2
  b := ⟨icosahedron i 0 / √2, icosahedron i 1 / √2⟩
  d := (√φ - icosahedron i 2) / √2
  normal := by
    have h := icosahedron_sq i
    have h1 : √φ ^ 2 = φ := Real.sq_sqrt Real.goldenRatio_pos.le
    have h2 : √2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
    rw [Complex.normSq_mk]
    field_simp
    linear_combination h - h1 - h2

/-- The product of two faces. -/
theorem inner_eq (i j : Fin 3 × Bool × Bool) : (dodecahedron i).inner (dodecahedron j) =
    (icosahedron i 0 * icosahedron j 0 + icosahedron i 1 * icosahedron j 1 +
      icosahedron i 2 * icosahedron j 2 - φ) / 2 := by
  have h1 : √φ ^ 2 = φ := Real.sq_sqrt Real.goldenRatio_pos.le
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  simp only [Wall.inner, dodecahedron, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  generalize Real.goldenRatio = f at *
  field_simp
  linear_combination -2 * h1 - (icosahedron i 0 * icosahedron j 0 +
    icosahedron i 1 * icosahedron j 1 + icosahedron i 2 * icosahedron j 2 - f) * h2

/-- Two faces are orthogonal, or their planes do not meet. -/
theorem inner_dodecahedron {i j : Fin 3 × Bool × Bool} (h : i ≠ j) :
    (dodecahedron i).inner (dodecahedron j) = 0 ∨ (dodecahedron i).inner (dodecahedron j) < -1 := by
  have h1 := Real.goldenRatio_sq
  have h2 := Real.one_lt_goldenRatio
  rw [inner_eq]
  obtain ⟨k, s, t⟩ := i
  obtain ⟨k', s', t'⟩ := j
  fin_cases k <;> fin_cases k' <;> simp [icosahedron] <;> split_ifs <;>
    first
    | exact Or.inl (by linarith)
    | exact Or.inr (by linarith)
    | simp_all

/-- The centre of the dodecahedron. -/
def centre : UpperHalfSpace := .mk 0 1 one_pos

/-- The centre lies inside the dodecahedron. -/
theorem value_centre_pos (i : Fin 3 × Bool × Bool) : 0 < (dodecahedron i).value centre := by
  have h : (dodecahedron i).value centre = 2 * √φ / √2 := by
    simp [value, dodecahedron, coordN, coordW, coordD, centre]
    ring
  rw [h]
  have := Real.goldenRatio_pos
  positivity

/-- Two faces are orthogonal or have no common point. -/
theorem isRightAngled_dodecahedron : IsRightAngled dodecahedron := fun i j hij =>
  (inner_dodecahedron hij).imp_right fun h p hi hj => by
    have := value_add_pos p h.le (add_pos (value_centre_pos i) (value_centre_pos j))
    rw [hi, hj, add_zero] at this
    exact this.false

/-- The function of a face at a point of hyperbolic space. -/
theorem value_dodecahedron (i : Fin 3 × Bool × Bool) (p : UpperHalfSpace) :
    √2 * (dodecahedron i).value p = √φ * (coordN p + coordD p) +
      (icosahedron i 0 * (2 * (coordW p).re) + icosahedron i 1 * (2 * (coordW p).im) +
        icosahedron i 2 * (coordN p - coordD p)) := by
  simp only [value, dodecahedron, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  field_simp
  ring

/-- The linear coordinates of a point are those of a vector of the hyperboloid. -/
theorem coord_sq (p : UpperHalfSpace) : (coordN p + coordD p) ^ 2 -
    ((2 * (coordW p).re) ^ 2 + (2 * (coordW p).im) ^ 2 + (coordN p - coordD p) ^ 2) = 4 := by
  have ht := p.t_pos.ne'
  simp only [coordN, coordD, coordW, Complex.normSq_apply, Complex.div_ofReal_re,
    Complex.div_ofReal_im]
  field_simp
  ring

/-- The points of the dodecahedron have a bounded linear coordinate. -/
theorem coord_le {p : UpperHalfSpace} (h : ∀ i, 0 ≤ (dodecahedron i).value p) :
    coordN p + coordD p ≤ 4 := by
  have h1 := Real.goldenRatio_sq
  have h2 := Real.one_lt_goldenRatio
  have h3 : √φ ^ 2 = φ := Real.sq_sqrt Real.goldenRatio_pos.le
  have h4 := coord_sq p
  have h5 : ∀ i, 0 ≤ √φ * (coordN p + coordD p) +
      (icosahedron i 0 * (2 * (coordW p).re) + icosahedron i 1 * (2 * (coordW p).im) +
        icosahedron i 2 * (coordN p - coordD p)) := fun i => by
    rw [← value_dodecahedron]
    exact mul_nonneg (Real.sqrt_nonneg 2) (h i)
  generalize 2 * (coordW p).re = x, 2 * (coordW p).im = y, coordN p - coordD p = z,
    coordN p + coordD p = A, √φ = r at *
  have hx : φ * |x| + |z| ≤ r * A := by
    have h6 := h5 (1, true, true)
    have h7 := h5 (1, true, false)
    have h8 := h5 (1, false, true)
    have h9 := h5 (1, false, false)
    simp [icosahedron] at h6 h7 h8 h9
    rcases abs_cases x with ⟨e, -⟩ | ⟨e, -⟩ <;> rcases abs_cases z with ⟨e', -⟩ | ⟨e', -⟩ <;>
      rw [e, e'] <;> linarith
  have hy : φ * |y| + |x| ≤ r * A := by
    have h6 := h5 (2, true, true)
    have h7 := h5 (2, true, false)
    have h8 := h5 (2, false, true)
    have h9 := h5 (2, false, false)
    simp [icosahedron] at h6 h7 h8 h9
    rcases abs_cases x with ⟨e, -⟩ | ⟨e, -⟩ <;> rcases abs_cases y with ⟨e', -⟩ | ⟨e', -⟩ <;>
      rw [e, e'] <;> linarith
  have hz : φ * |z| + |y| ≤ r * A := by
    have h6 := h5 (0, true, true)
    have h7 := h5 (0, true, false)
    have h8 := h5 (0, false, true)
    have h9 := h5 (0, false, false)
    simp [icosahedron] at h6 h7 h8 h9
    rcases abs_cases y with ⟨e, -⟩ | ⟨e, -⟩ <;> rcases abs_cases z with ⟨e', -⟩ | ⟨e', -⟩ <;>
      rw [e, e'] <;> linarith
  have h6 : (2 * φ - 1) * (x ^ 2 + y ^ 2 + z ^ 2) ≤ φ * A ^ 2 := by
    rw [← sq_abs x, ← sq_abs y, ← sq_abs z]
    nlinarith [mul_nonneg (abs_nonneg x) (sub_nonneg.2 hx), mul_nonneg (abs_nonneg y)
      (sub_nonneg.2 hy), mul_nonneg (abs_nonneg z) (sub_nonneg.2 hz),
      sq_nonneg (|x| + |y| + |z| - r * A)]
  have h7 : 8 / 5 < φ := by nlinarith
  have h8 : φ < 13 / 8 := by nlinarith
  nlinarith

/-- **The dodecahedron is compact.** -/
theorem isCompact_dodecahedron : IsCompact {p | ∀ i, 0 ≤ (dodecahedron i).value p} := by
  have hc : IsClosed {p | ∀ i, 0 ≤ (dodecahedron i).value p} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_value _)
  refine (isCompact_closedBall centre (Real.arsinh 2)).of_isClosed_subset hc fun p hp => ?_
  have h := coord_le hp
  have h0 : 0 ≤ coordN p :=
    div_nonneg (add_nonneg (Complex.normSq_nonneg _) (sq_nonneg _)) p.t_pos.le
  have h1 : Real.cosh (dist p centre) = (coordN p + coordD p) / 2 := by
    rw [cosh_dist_coord]
    simp [coordN, coordD, coordW, centre]
  rw [Metric.mem_closedBall, ← abs_of_nonneg (dist_nonneg (x := p) (y := centre)),
    ← abs_of_nonneg (Real.arsinh_nonneg_iff.2 (zero_le_two (α := ℝ))), ← Real.cosh_le_cosh, h1,
    Real.cosh_arsinh]
  exact Real.le_sqrt_of_sq_le (by nlinarith [coordD_pos p, h0])

end ComparisonTheorems.RightAngled
