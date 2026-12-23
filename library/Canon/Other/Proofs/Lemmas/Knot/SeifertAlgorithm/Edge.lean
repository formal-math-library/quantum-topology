import Canon.Other.Proofs.Lemmas.Knot.SeifertAlgorithm.Piece
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The gradient of the band and the direction of its edges

The band is regular, and at each of its edges, run with `q` increasing, the surface lies on the
same side: the triple product of the gradient of the function cutting off the edge, the gradient
of the equation and the velocity of the edge is positive.
-/

noncomputable section

open scoped ContDiff Topology
open Set Real

namespace Canon.SeifertBand

/-- The partial derivative of `bandEqn` in `p`. -/
def gradP (p q z : ℝ) : ℝ := 3 * p ^ 2 - q ^ 2 - gap q + bend z

/-- The partial derivative of `bandEqn` in `q`. -/
def gradQ (p q z : ℝ) : ℝ := -(p * (2 * q + deriv gap q)) + bend z / 2

/-- The partial derivative of `bandEqn` in `z`. -/
def gradZ (p q z : ℝ) : ℝ := deriv bend z * (p + q / 2)

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P Q Z : E → ℝ}
  {P' Q' Z' : E →L[ℝ] ℝ} {x : E}

/-- The chain rule for `bandEqn`. -/
lemma hasFDerivAt_bandEqn (hP : HasFDerivAt P P' x) (hQ : HasFDerivAt Q Q' x)
    (hZ : HasFDerivAt Z Z' x) :
    HasFDerivAt (fun y => bandEqn (P y) (Q y) (Z y))
      (gradP (P x) (Q x) (Z x) • P' + gradQ (P x) (Q x) (Z x) • Q' +
        gradZ (P x) (Q x) (Z x) • Z') x := by
  have hg : HasFDerivAt (fun y => gap (Q y)) (deriv gap (Q x) • Q') x :=
    ((contDiff_gap.differentiable (by simp) (Q x)).hasDerivAt).comp_hasFDerivAt x hQ
  have hb : HasFDerivAt (fun y => bend (Z y)) (deriv bend (Z x) • Z') x :=
    ((contDiff_bend.differentiable (by simp) (Z x)).hasDerivAt).comp_hasFDerivAt x hZ
  refine ((hP.mul (((hP.pow 2).sub (hQ.pow 2)).sub hg)).add
    (hb.mul (hP.add (hQ.mul_const (2 : ℝ)⁻¹)))).congr_fderiv ?_
  ext v
  simp [gradP, gradQ, gradZ]
  ring

/-- The chain rule for `slope`, below height `0`. -/
lemma hasFDerivAt_slope (hP : HasFDerivAt P P' x) (hQ : HasFDerivAt Q Q' x)
    (hZ : HasFDerivAt Z Z' x) (hz : Z x < 0) :
    HasFDerivAt (fun y => slope (P y) (Q y) (Z y))
      ((2 / bend (Z x)) • ((2 * Q x + deriv gap (Q x)) • Q' - (2 * P x) • P' -
        ((Q x ^ 2 + gap (Q x) - P x ^ 2) * deriv bend (Z x) / bend (Z x)) • Z')) x := by
  have hg : HasFDerivAt (fun y => gap (Q y)) (deriv gap (Q x) • Q') x :=
    ((contDiff_gap.differentiable (by simp) (Q x)).hasDerivAt).comp_hasFDerivAt x hQ
  have hb : HasFDerivAt (fun y => bend (Z y)) (deriv bend (Z x) • Z') x :=
    ((contDiff_bend.differentiable (by simp) (Z x)).hasDerivAt).comp_hasFDerivAt x hZ
  have hne := (bend_pos hz).ne'
  have hnum := (((hQ.pow 2).add hg).sub (hP.pow 2)).sub hb |>.const_mul (2 : ℝ)
  refine (hnum.mul ((hasDerivAt_inv hne).comp_hasFDerivAt x hb)).congr_fderiv ?_
  ext v
  simp
  field_simp
  ring

end Calculus

/-- A triple product. -/
def tripleProduct (a b c : ℝ × ℝ × ℝ) : ℝ :=
  a.1 * (b.2.1 * c.2.2 - b.2.2 * c.2.1) + a.2.1 * (b.2.2 * c.1 - b.1 * c.2.2) +
    a.2.2 * (b.1 * c.2.1 - b.2.1 * c.1)

/-- The band and the walls above it are regular. -/
lemma grad_ne_zero {p q z : ℝ} (h : bandEqn p q z = 0) (hz : z < 0 ∨ |p| = width q) :
    (gradP p q z, gradQ p q z, gradZ p q z) ≠ 0 := by
  intro h0
  simp only [Prod.mk_eq_zero] at h0
  obtain ⟨h₁, h₂, h₃⟩ := h0
  rcases lt_or_ge z 0 with hz' | hz'
  · have hb := bend_pos hz'
    have hl : p + q / 2 = 0 := (mul_eq_zero.1 h₃).resolve_left (deriv_bend_neg hz').ne
    rw [bandEqn, hl, mul_zero, add_zero, mul_eq_zero] at h
    rcases h with h | h
    · simp [gradQ, h, hb.ne'] at h₂
    · obtain rfl : q = -2 * p := by linarith
      have := gap_nonneg (-2 * p)
      have hp : p = 0 := by nlinarith
      simp [gradQ, hp, hb.ne'] at h₂
  · obtain hw := hz.resolve_left hz'.not_gt
    rw [gradP, bend_eq_zero hz', add_zero, ← sq_abs p, hw, sq_width] at h₁
    nlinarith [sq_add_gap_pos q]

lemma deriv_edgeHeight_eq_zero {s : ℝ} (hs : s = 1 ∨ s = -1) {q : ℝ} (hq : 1 ≤ q ^ 2) :
    deriv (edgeHeight s) q = 0 :=
  IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun y => by
    rw [edgeHeight_eq_zero s hq]; exact edgeHeight_nonpos hs y)

lemma hasDerivAt_edgeHeight {s : ℝ} (hs : s = 1 ∨ s = -1) (q : ℝ) :
    HasDerivAt (edgeHeight s) (deriv (edgeHeight s) q) q :=
  ((contDiff_edgeHeight hs).differentiable (by simp) q).hasDerivAt

lemma deriv_gap_edge {s : ℝ} (hs : s = 1 ∨ s = -1) (q : ℝ) :
    deriv gap q = (1 + s / 2) * (deriv bend (edgeHeight s q) * deriv (edgeHeight s) q) := by
  have hk : 1 + s / 2 ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have h₁ : HasDerivAt (fun t => bend (edgeHeight s t)) _ q :=
    (contDiff_bend.differentiable (by simp) _).hasDerivAt.comp q (hasDerivAt_edgeHeight hs q)
  have h₂ := (contDiff_gap.differentiable (by simp) q).hasDerivAt.div_const (1 + s / 2)
  rw [show (fun t => bend (edgeHeight s t)) = fun t => gap t / (1 + s / 2) from
    funext (bend_edgeHeight hs)] at h₁
  rw [h₁.unique h₂, mul_div_cancel₀ _ hk]

/-- Along the edge over `p = s q` below height `0`, the band lies to the left: the gradient of
`1 - s * slope`, up to a positive factor, the gradient of the equation and the velocity make a
positive triple product. -/
lemma tripleProduct_edge {s q : ℝ} (hs : s = 1 ∨ s = -1) (hq : q ^ 2 < 1) :
    let z := edgeHeight s q
    0 < tripleProduct
      (s * (2 * (s * q)), -s * (2 * q + deriv gap q),
        s * ((q ^ 2 + gap q - (s * q) ^ 2) * deriv bend z / bend z))
      (gradP (s * q) q z, gradQ (s * q) q z, gradZ (s * q) q z)
      (s, 1, deriv (edgeHeight s) q) := by
  intro z
  have hz : z < 0 := edgeHeight_neg hs hq
  have hg := gap_pos hq
  have hb : bend z = gap q / (1 + s / 2) := bend_edgeHeight hs q
  have hgd := deriv_gap_edge hs q
  change deriv gap q = (1 + s / 2) * (deriv bend z * _) at hgd
  have hneg := deriv_bend_neg hz
  simp only [tripleProduct, gradP, gradQ, gradZ, hb, hgd]
  generalize deriv bend z = b at hneg
  generalize deriv (edgeHeight s) q = d
  rcases hs with rfl | rfl
  · calc (0 : ℝ) < gap q / (3 / 2) * (-b / 2) * (3 + (3 / 2) * d ^ 2) := by
          have : 0 < -b := by linarith
          positivity
      _ = _ := by field_simp; ring
  · calc (0 : ℝ) < gap q / (1 / 2) * (-b / 2) * (1 + (1 / 2) * d ^ 2) := by
          have : 0 < -b := by linarith
          positivity
      _ = _ := by field_simp; ring

/-- Along an edge both functions are constant, to first order. -/
lemma tangent_edge {s q : ℝ} (hs : s = 1 ∨ s = -1) (hq : q ^ 2 < 1) :
    let z := edgeHeight s q
    s * (2 * (s * q)) * s + -s * (2 * q + deriv gap q) +
        s * ((q ^ 2 + gap q - (s * q) ^ 2) * deriv bend z / bend z) * deriv (edgeHeight s) q = 0 ∧
      gradP (s * q) q z * s + gradQ (s * q) q z + gradZ (s * q) q z * deriv (edgeHeight s) q = 0 :=
    by
  intro z
  constructor
  · have hb : bend z = gap q / (1 + s / 2) := bend_edgeHeight hs q
    have hgd := deriv_gap_edge hs q
    have hg := (gap_pos hq).ne'
    rw [hb, hgd]
    rcases hs with rfl | rfl <;> field_simp <;> ring
  · have h := (hasFDerivAt_bandEqn ((hasDerivAt_id q).const_mul s).hasFDerivAt
      (hasFDerivAt_id q) (hasDerivAt_edgeHeight hs q).hasFDerivAt).hasDerivAt
    rw [show (fun y => bandEqn (s * id y) (id y) (edgeHeight s y)) = fun _ => 0 from
      funext (bandEqn_edge hs)] at h
    simpa using h.unique (hasDerivAt_const q 0)

/-- Of two forms that vanish on `u`, where `u.2.1 = 1`, the middle minor has the sign of the
triple product. -/
lemma middle_pos_of_tripleProduct_pos {a b : ℝ × ℝ × ℝ} {u₁ u₃ : ℝ}
    (ha : a.1 * u₁ + a.2.1 + a.2.2 * u₃ = 0) (hb : b.1 * u₁ + b.2.1 + b.2.2 * u₃ = 0)
    (h : 0 < tripleProduct a b (u₁, 1, u₃)) : 0 < a.2.2 * b.1 - a.1 * b.2.2 := by
  have key : tripleProduct a b (u₁, 1, u₃) =
      (a.2.2 * b.1 - a.1 * b.2.2) * (u₁ ^ 2 + 1 + u₃ ^ 2) := by
    simp only [tripleProduct]
    linear_combination (u₁ * b.2.2 - u₃ * b.1) * ha + (u₃ * a.1 - u₁ * a.2.2) * hb
  exact pos_of_mul_pos_left (key ▸ h) (by positivity)

end Canon.SeifertBand
