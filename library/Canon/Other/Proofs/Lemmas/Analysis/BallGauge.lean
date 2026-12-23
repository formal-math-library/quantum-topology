import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The gauge of the unit ball seen from an interior point

For a point `p` of the open unit ball and a vector `v` there is one positive number `μ` with
`p + μ⁻¹ • v` on the unit sphere. It depends smoothly on both, and the point of the sphere is the
radial projection of `p + v` from `p`.
-/

noncomputable section

open scoped RealInnerProductSpace ContDiff
open Set

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The positive number `μ` with `p + μ⁻¹ • v` on the unit sphere. -/
def ballGauge (p v : E) : ℝ :=
  (⟪p, v⟫ + √(⟪p, v⟫ ^ 2 + (1 - ‖p‖ ^ 2) * ‖v‖ ^ 2)) / (1 - ‖p‖ ^ 2)

/-- The point of the unit sphere in the direction of `v` seen from `p`. -/
def sphereRay (p v : E) : E := p + (ballGauge p v)⁻¹ • v

variable {p v : E}

omit [InnerProductSpace ℝ E] in
lemma one_sub_norm_sq_pos (hp : ‖p‖ < 1) : 0 < 1 - ‖p‖ ^ 2 := by
  nlinarith [norm_nonneg p]

lemma ballGauge_radicand_pos (hp : ‖p‖ < 1) (hv : v ≠ 0) :
    0 < ⟪p, v⟫ ^ 2 + (1 - ‖p‖ ^ 2) * ‖v‖ ^ 2 :=
  add_pos_of_nonneg_of_pos (sq_nonneg _)
    (mul_pos (one_sub_norm_sq_pos hp) (pow_pos (norm_pos_iff.2 hv) 2))

lemma ballGauge_pos (hp : ‖p‖ < 1) (hv : v ≠ 0) : 0 < ballGauge p v := by
  have ha := mul_pos (one_sub_norm_sq_pos hp) (pow_pos (norm_pos_iff.2 hv) 2)
  refine div_pos ?_ (one_sub_norm_sq_pos hp)
  have : |⟪p, v⟫| < √(⟪p, v⟫ ^ 2 + (1 - ‖p‖ ^ 2) * ‖v‖ ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  linarith [neg_abs_le ⟪p, v⟫]

/-- Being on the sphere is a quadratic condition on the number. -/
lemma norm_add_inv_smul_eq_one_iff {μ : ℝ} (hμ : μ ≠ 0) :
    ‖p + μ⁻¹ • v‖ = 1 ↔ (1 - ‖p‖ ^ 2) * μ ^ 2 - 2 * ⟪p, v⟫ * μ - ‖v‖ ^ 2 = 0 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_add_sq_real, real_inner_smul_right, norm_smul,
    mul_pow, Real.norm_eq_abs, sq_abs]
  field_simp
  constructor <;> intro h <;> linarith

lemma norm_sphereRay (hp : ‖p‖ < 1) (hv : v ≠ 0) : ‖sphereRay p v‖ = 1 := by
  rw [sphereRay, norm_add_inv_smul_eq_one_iff (ballGauge_pos hp hv).ne']
  have ha := (one_sub_norm_sq_pos hp).ne'
  have hs := Real.sq_sqrt (ballGauge_radicand_pos hp hv).le
  rw [ballGauge]
  field_simp
  linear_combination hs

lemma ballGauge_eq_of (hp : ‖p‖ < 1) (hv : v ≠ 0) {μ : ℝ} (hμ : 0 < μ)
    (h : ‖p + μ⁻¹ • v‖ = 1) : ballGauge p v = μ := by
  have hg := ballGauge_pos hp hv
  have e1 := (norm_add_inv_smul_eq_one_iff hg.ne').1 (norm_sphereRay hp hv)
  have e2 := (norm_add_inv_smul_eq_one_iff hμ.ne').1 h
  have hc : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.2 hv) 2
  have hpos : 0 < (1 - ‖p‖ ^ 2) * μ - 2 * ⟪p, v⟫ :=
    (mul_pos_iff_of_pos_right hμ).1 (by nlinarith)
  have hsum : (1 - ‖p‖ ^ 2) * (ballGauge p v + μ) - 2 * ⟪p, v⟫ ≠ 0 := by
    have := mul_pos (one_sub_norm_sq_pos hp) hg
    intro h0
    linarith
  exact sub_eq_zero.1 ((mul_eq_zero.1 (show (ballGauge p v - μ) *
    ((1 - ‖p‖ ^ 2) * (ballGauge p v + μ) - 2 * ⟪p, v⟫) = 0 by
      linear_combination e1 - e2)).resolve_right hsum)

/-- A point of the sphere has gauge one. -/
lemma ballGauge_sub (hp : ‖p‖ < 1) {u : E} (hu : ‖u‖ = 1) : ballGauge p (u - p) = 1 :=
  ballGauge_eq_of hp (sub_ne_zero.2 fun h => hp.ne (by rw [← h]; exact hu))
    one_pos (by simp [hu])

lemma sphereRay_sub (hp : ‖p‖ < 1) {u : E} (hu : ‖u‖ = 1) : sphereRay p (u - p) = u := by
  simp [sphereRay, ballGauge_sub hp hu]

lemma ballGauge_smul (hp : ‖p‖ < 1) (hv : v ≠ 0) {c : ℝ} (hc : 0 < c) :
    ballGauge p (c • v) = c * ballGauge p v := by
  refine ballGauge_eq_of hp (smul_ne_zero hc.ne' hv) (mul_pos hc (ballGauge_pos hp hv)) ?_
  convert norm_sphereRay hp hv using 3
  rw [smul_smul]
  congr 1
  field_simp

/-- A point of the open ball has gauge less than one. -/
lemma ballGauge_lt_one (hp : ‖p‖ < 1) (hv : v ≠ 0) (h : ‖p + v‖ < 1) : ballGauge p v < 1 := by
  by_contra hge
  rw [not_lt] at hge
  set c := (ballGauge p v)⁻¹ with hc
  have h1 : c ≤ 1 := inv_le_one_of_one_le₀ hge
  have h0 : 0 ≤ c := inv_nonneg.2 (ballGauge_pos hp hv).le
  have hu := norm_sphereRay hp hv
  have e : sphereRay p v = (1 - c) • p + c • (p + v) := by
    simp [sphereRay, ← hc, sub_smul, smul_add]; abel
  rw [e] at hu
  have := norm_add_le ((1 - c) • p) (c • (p + v))
  rw [hu, norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 h1), Real.norm_of_nonneg h0]
    at this
  rcases h0.eq_or_lt with hc0 | hc0
  · rw [← hc0] at this; linarith
  · nlinarith [mul_le_mul_of_nonneg_left hp.le (sub_nonneg.2 h1), mul_lt_mul_of_pos_left h hc0]

lemma exists_pos_smul_of_sphereRay_eq {w : E} (hp : ‖p‖ < 1) (hv : v ≠ 0) (hw : w ≠ 0)
    (h : sphereRay p v = sphereRay p w) : ∃ c : ℝ, 0 < c ∧ w = c • v := by
  refine ⟨ballGauge p w / ballGauge p v, div_pos (ballGauge_pos hp hw) (ballGauge_pos hp hv), ?_⟩
  have e := add_left_cancel h
  rw [div_eq_mul_inv, mul_smul, e, smul_inv_smul₀ (ballGauge_pos hp hw).ne']

section Smooth

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {P V : X → E} {x : X}

lemma ContDiffAt.ballGauge (hP : ContDiffAt ℝ ∞ P x) (hV : ContDiffAt ℝ ∞ V x)
    (hp : ‖P x‖ < 1) (hv : V x ≠ 0) : ContDiffAt ℝ ∞ (fun y => ballGauge (P y) (V y)) x :=
  ((hP.inner ℝ hV).add ((((hP.inner ℝ hV).pow 2).add ((contDiffAt_const.sub (hP.norm_sq ℝ)).mul
    (hV.norm_sq ℝ))).sqrt (ballGauge_radicand_pos hp hv).ne')).div
      (contDiffAt_const.sub (hP.norm_sq ℝ)) (one_sub_norm_sq_pos hp).ne'

lemma ContDiffAt.sphereRay (hP : ContDiffAt ℝ ∞ P x) (hV : ContDiffAt ℝ ∞ V x)
    (hp : ‖P x‖ < 1) (hv : V x ≠ 0) : ContDiffAt ℝ ∞ (fun y => sphereRay (P y) (V y)) x :=
  hP.add (((ContDiffAt.ballGauge hP hV hp hv).inv (ballGauge_pos hp hv).ne').smul hV)

end Smooth

/-- The projection of a moving vector only stops where the velocity is along the vector. -/
lemma exists_smul_of_deriv_sphereRay_eq_zero {V : ℝ → E} {V' : E} {s : ℝ} (hp : ‖p‖ < 1)
    (hVs : ContDiffAt ℝ ∞ V s) (hV : HasDerivAt V V' s) (hv : V s ≠ 0)
    (h : deriv (fun u => sphereRay p (V u)) s = 0) : ∃ c : ℝ, V' = c • V s := by
  have hg :=
    ((ContDiffAt.ballGauge contDiffAt_const hVs hp hv).differentiableAt (by simp)).hasDerivAt
  have hn := (ballGauge_pos hp hv).ne'
  have hd : HasDerivAt (fun u => sphereRay p (V u)) _ s := ((hg.inv hn).smul hV).const_add p
  have e := hd.deriv
  rw [h] at e
  refine ⟨deriv (fun u => ballGauge p (V u)) s / ballGauge p (V s), ?_⟩
  have e' := congrArg (fun z => ballGauge p (V s) • z) e
  simp only [Pi.inv_apply, smul_zero, smul_add, smul_smul, mul_inv_cancel₀ hn, one_smul] at e'
  rw [eq_neg_of_add_eq_zero_left e'.symm, ← neg_smul]
  congr 1
  field_simp

end Canon
