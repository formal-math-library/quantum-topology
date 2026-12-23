import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SaddleExtension
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Tubes about the circle of a saddle

In the coordinates of a linear zero of index one the unstable plane is `y₀ = 0`. The tube is a
thin cylinder over the circle of radius `r / 2` in this plane; it is transverse to the linear
field.

## Main definitions and results

* `saddleTube r η`: the tube;
* `saddleRing r`: its core;
* `eq_zero_of_fderiv_saddleTube_eq_smul`: transversality.
-/

noncomputable section

open Set Real Function
open scoped ContDiff

namespace Canon

/-- The cylinder of height less than `2η` over the circle of radius `r / 2` in the plane
`y₀ = 0`. -/
def saddleTube (r η : ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![η * arctan p.2, r / 2 * cos (2 * π * p.1), r / 2 * sin (2 * π * p.1)]

/-- The squared distance from the axis. -/
def radialSq (y : EuclideanSpace ℝ (Fin 3)) : ℝ := y 1 ^ 2 + y 2 ^ 2

/-- The circle of radius `r / 2` in the plane `y₀ = 0`. -/
def saddleRing (r : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {y | y 0 = 0 ∧ radialSq y = (r / 2) ^ 2}

variable {r η : ℝ}

/-- The tube is smooth. -/
theorem contDiff_saddleTube : ContDiff ℝ ∞ (saddleTube r η) := by
  refine (contDiff_piLp 2).2 fun l => ?_
  fin_cases l
  · exact contDiff_const.mul (contDiff_arctan.comp contDiff_snd)
  · exact contDiff_const.mul (contDiff_cos.comp (contDiff_const.mul contDiff_fst))
  · exact contDiff_const.mul (contDiff_sin.comp (contDiff_const.mul contDiff_fst))

/-- The tube has period one. -/
theorem saddleTube_add_one (x s : ℝ) : saddleTube r η (x + 1, s) = saddleTube r η (x, s) := by
  simp [saddleTube, mul_add]

/-- The tube keeps the distance from the axis. -/
theorem radialSq_saddleTube (p : ℝ × ℝ) : radialSq (saddleTube r η p) = (r / 2) ^ 2 := by
  simp only [radialSq, saddleTube, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination (r / 2) ^ 2 * sin_sq_add_cos_sq (2 * π * p.1)

/-- At height zero the tube is the ring. -/
theorem saddleTube_zero_mem (x : ℝ) : saddleTube r η (x, 0) ∈ saddleRing r :=
  ⟨by simp [saddleTube], radialSq_saddleTube _⟩

/-- Every point of the ring is on the tube at height zero. -/
theorem exists_saddleTube_eq (hr : 0 < r) {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ saddleRing r) :
    ∃ x, saddleTube r η (x, 0) = y := by
  obtain ⟨h0, h1⟩ := hy
  set z : ℂ := ⟨y 1, y 2⟩
  have hn : ‖z‖ = r / 2 := by
    rw [Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, show y 1 ^ 2 + y 2 ^ 2 = _ from h1,
      sqrt_sq (by positivity)]
  have hz : z ≠ 0 := by rw [← norm_pos_iff, hn]; positivity
  refine ⟨Complex.arg z / (2 * π), ?_⟩
  have e : 2 * π * (Complex.arg z / (2 * π)) = Complex.arg z := by field_simp
  ext l
  fin_cases l
  · simp [saddleTube, h0]
  · simp [saddleTube, e, Complex.cos_arg hz, hn]
    field_simp
    rfl
  · simp [saddleTube, e, Complex.sin_arg, hn]
    field_simp
    rfl

/-- The ring is compact. -/
theorem isCompact_saddleRing (hr : 0 < r) : IsCompact (saddleRing r) := by
  have h : saddleRing r = range fun x => saddleTube r 1 (x, 0) :=
    Subset.antisymm (fun y hy => exists_saddleTube_eq hr hy)
      (range_subset_iff.2 fun x => saddleTube_zero_mem x)
  rw [h]
  exact Periodic.compact_of_continuous (fun x => saddleTube_add_one x 0) one_ne_zero
    (contDiff_saddleTube.continuous.comp (continuous_id.prodMk continuous_const))

/-- A point of the tube is within twice its thickness of the ring. -/
theorem dist_saddleTube_le (hη : 0 ≤ η) (p : ℝ × ℝ) :
    dist (saddleTube r η p) (saddleTube r η (p.1, 0)) ≤ 2 * η := by
  have h : |arctan p.2| ≤ 2 := abs_le.2
    ⟨by linarith [neg_pi_div_two_lt_arctan p.2, pi_le_four],
      by linarith [arctan_lt_pi_div_two p.2, pi_le_four]⟩
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
  simp [saddleTube, sqrt_sq_eq_abs, abs_mul, abs_of_nonneg hη]
  nlinarith [abs_nonneg (arctan p.2)]

/-- A thin tube lies in the cube of radius `r`. -/
theorem saddleTube_mem_coordBox (hη : 0 ≤ η) (hηr : 2 * η ≤ r) (p : ℝ × ℝ) :
    saddleTube r η p ∈ coordBox r := fun l => by
  have hr : 0 ≤ r / 2 := by linarith
  fin_cases l
  · have := abs_le.2
      ⟨by linarith [neg_pi_div_two_lt_arctan p.2, pi_le_four],
        (by linarith [arctan_lt_pi_div_two p.2, pi_le_four] : arctan p.2 ≤ (2 : ℝ))⟩
    simp [saddleTube, abs_mul, abs_of_nonneg hη]
    nlinarith
  all_goals
    simp only [saddleTube, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_one,
      Matrix.cons_val, abs_mul, abs_of_nonneg hr]
    exact (mul_le_of_le_one_right hr (by first
      | exact abs_cos_le_one _
      | exact abs_sin_le_one _)).trans (by linarith)

/-- The ring lies in the cube of radius `r`. -/
theorem saddleRing_subset_coordBox (hr : 0 < r) : saddleRing r ⊆ coordBox r := fun y hy => by
  obtain ⟨x, rfl⟩ := exists_saddleTube_eq (η := 0) hr hy
  exact saddleTube_mem_coordBox le_rfl (by linarith) _

/-- The tube is injective modulo the period. -/
theorem saddleTube_injective_mod (hr : r ≠ 0) (hη : η ≠ 0) {p q : ℝ × ℝ}
    (h : saddleTube r η p = saddleTube r η q) : p.2 = q.2 ∧ ∃ m : ℤ, q.1 = p.1 + m := by
  have h0 := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 0) h
  have h1 := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 1) h
  have h2 := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 2) h
  simp [saddleTube, hη, hr, arctan_inj] at h0 h1 h2
  refine ⟨h0, ?_⟩
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (Real.Angle.cos_sin_inj h1.symm h2.symm)
  refine ⟨k, ?_⟩
  have hπ : (2 * π) ≠ 0 := by positivity
  exact mul_left_cancel₀ hπ (by linear_combination hk)

/-- The tube is transverse to the linear field: no vector of it is a multiple of the field. -/
theorem eq_zero_of_fderiv_saddleTube_eq_smul (hr : r ≠ 0) (hη : η ≠ 0) {p v : ℝ × ℝ} {c : ℝ}
    (h : fderiv ℝ (saddleTube r η) p v = c • rateMap 1 (saddleTube r η p)) : v = 0 := by
  have hd := (contDiff_saddleTube (r := r) (η := η)).differentiable (by simp) p |>.hasFDerivAt
  have hcomp : ∀ {l : Fin 3} {D : ℝ × ℝ →L[ℝ] ℝ},
      HasFDerivAt (fun q => saddleTube r η q l) D p →
      D v = c * (morseSign 1 l * saddleTube r η p l) := fun {l D} hl => by
    rw [hl.unique ((EuclideanSpace.proj (𝕜 := ℝ) l).hasFDerivAt.comp p hd)]
    exact (congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y l) h).trans rfl
  have hx : HasFDerivAt (fun q : ℝ × ℝ => 2 * π * q.1)
      ((2 * π) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst.const_mul _
  have h0 := hcomp (l := 0)
    (((hasDerivAt_arctan p.2).comp_hasFDerivAt p hasFDerivAt_snd).const_mul η)
  have h1 := hcomp (l := 1) (hx.cos.const_mul (r / 2))
  have h2 := hcomp (l := 2) (hx.sin.const_mul (r / 2))
  simp [saddleTube, morseSign] at h0 h1 h2
  have hsc := sin_sq_add_cos_sq (2 * π * p.1)
  have hc : c = 0 := (mul_eq_zero.1 (show c * (r / 2) = 0 by
    linear_combination -cos (2 * π * p.1) * h1 - sin (2 * π * p.1) * h2 - c * (r / 2) * hsc))
    |>.resolve_right (by simp [hr])
  subst hc
  have hs : v.2 = 0 := by
    have : (0 : ℝ) < (1 + p.2 ^ 2)⁻¹ := by positivity
    simpa [hη, this.ne'] using h0
  have hf : v.1 = 0 := (mul_eq_zero.1 (show v.1 * (r / 2 * (2 * π)) = 0 by
    linear_combination -sin (2 * π * p.1) * h1 + cos (2 * π * p.1) * h2
      - v.1 * (r / 2 * (2 * π)) * hsc)).resolve_right (by simp [hr, pi_ne_zero])
  exact Prod.ext hf hs

end Canon
