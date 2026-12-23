import Canon.Lemmas.Riemannian.CurvatureTensor
import Mathlib.Analysis.Matrix.PosDef

/-!
# The matrix of a metric is positive definite

* `Riemannian.Coord.sum_smul_vec`: a vector is the sum of its coordinates times the basis vectors.
* `Riemannian.Coord.bilin_eq_sum`: a bilinear form in terms of the coordinates of its first
  argument.
* `Riemannian.Coord.posDef_gram`: the matrix of a metric is positive definite.
* `Riemannian.Coord.det_gram_pos`: the determinant of the metric is positive.
* `Riemannian.Coord.contDiffOn_gram`: the components of the metric are smooth.
* `Riemannian.Coord.contDiffOn_det_gram`: the determinant of the metric is smooth.
* `Riemannian.Coord.contDiffOn_volDensity`: the volume density is smooth.
* `Riemannian.Coord.volDensity_pos`: the volume density is positive.
-/

open scoped ContDiff Topology
open Matrix

namespace Riemannian

namespace Coord

/-- The model space of the coordinates. -/
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

/-- The `i`-th vector of the standard basis. -/
noncomputable abbrev vec (i : Fin n) : Space n := EuclideanSpace.single i 1

variable (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ)

/-- The matrix `g_ij` of the metric at `y`. -/
noncomputable def gram (y : Space n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => g y (vec i) (vec j)

/-- The density `√(det g_ij)` of the Riemannian volume. -/
noncomputable def volDensity (y : Space n) : ℝ := √(gram g y).det

variable {g} {U : Set (Space n)} {y : Space n} {f h : Space n → ℝ}

/-- A vector is the sum of its coordinates times the basis vectors. -/
theorem sum_smul_vec (x : Space n) : ∑ i, x i • vec i = x := by
  ext k
  simp [vec, Pi.single_apply]

/-- A bilinear form in terms of the coordinates of its first argument. -/
theorem bilin_eq_sum (B : Space n →L[ℝ] Space n →L[ℝ] ℝ) (x z : Space n) :
    B x z = ∑ i, x i * B (vec i) z := by
  conv_lhs => rw [← sum_smul_vec x]
  simp [map_sum]

/-- The matrix of a metric is positive definite. -/
theorem posDef_gram (hg : IsMetricOn g U) (hy : y ∈ U) : (gram g y).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.2 ⟨?_, fun x hx => ?_⟩
  · ext i j
    simp [gram, Matrix.conjTranspose_apply, hg.symm y (vec j) (vec i)]
  · have h0 : WithLp.toLp 2 x ≠ (0 : Space n) := fun h => hx (congrArg WithLp.ofLp h)
    have h1 := hg.pos y hy _ h0
    have e : g y (WithLp.toLp 2 x) (WithLp.toLp 2 x) =
        ∑ i, x i * ∑ j, gram g y i j * x j := by
      rw [bilin_eq_sum (g y)]
      refine Finset.sum_congr rfl fun i _ => ?_
      show x i * g y (vec i) (WithLp.toLp 2 x) = _
      congr 1
      calc g y (vec i) (WithLp.toLp 2 x) = g y (vec i) (∑ j, x j • vec j) := by
            exact congrArg (g y (vec i)) (sum_smul_vec (WithLp.toLp 2 x)).symm
        _ = ∑ j, gram g y i j * x j := by simp [gram, mul_comm]
    rw [e] at h1
    simpa [Matrix.mulVec, dotProduct] using h1

/-- The determinant of the metric is positive. -/
theorem det_gram_pos (hg : IsMetricOn g U) (hy : y ∈ U) : 0 < (gram g y).det :=
  (posDef_gram hg hy).det_pos

/-- The components of the metric are smooth. -/
theorem contDiffOn_gram (hg : IsMetricOn g U) (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun z => gram g z i j) U :=
  (hg.contDiffOn.clm_apply contDiffOn_const).clm_apply contDiffOn_const

/-- The determinant of the metric is smooth. -/
theorem contDiffOn_det_gram (hg : IsMetricOn g U) :
    ContDiffOn ℝ ∞ (fun z => (gram g z).det) U := by
  simp only [Matrix.det_apply']
  exact ContDiffOn.sum fun σ _ =>
    contDiffOn_const.mul (contDiffOn_prod fun i _ => contDiffOn_gram hg _ _)

/-- The volume density is smooth. -/
theorem contDiffOn_volDensity (hg : IsMetricOn g U) : ContDiffOn ℝ ∞ (volDensity g) U :=
  (contDiffOn_det_gram hg).sqrt fun _ hz => (det_gram_pos hg hz).ne'

/-- The volume density is positive. -/
theorem volDensity_pos (hg : IsMetricOn g U) (hy : y ∈ U) : 0 < volDensity g y :=
  Real.sqrt_pos.2 (det_gram_pos hg hy)

end Coord

end Riemannian
