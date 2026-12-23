import Canon.Lemmas.Links3.Proofs.Riemannian.Coordinates
import Canon.Lemmas.Riemannian.Entropy.CoordinateIdentity
import Canon.Published3.Riemannian.PerelmanPotential

/-!
# Perelman's potential and his differential Harnack function

In the proof of the entropy formula a positive density `u` comes first and its potential is
`f = -log u - (n/2) log (4πτ)`. The official functions start from the potential `f`, with the
density `u = (4πτ)^(-n/2) e^(-f)`. For a metric in coordinates both give the same functions.

## Main results

* `Published3.Links.PerelmanPotential.gradInner_self_eq`: the squared gradient.
* `Published3.Links.PerelmanPotential.potentialRate_eq`: the rate of the potential.
* `Published3.Links.PerelmanPotential.densityV_eq`: Perelman's function `v`.
-/

open scoped ContDiff
open Riemannian Riemannian.Coord Riemannian.Entropy

namespace Published3.Links.PerelmanPotential

variable {n : ℕ} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {y : Space n}

/-- The squared gradient `∑ g^{ij} ∂_i f ∂_j f` is the square of the length of the gradient. -/
theorem gradInner_self_eq (hg : IsMetricOn g U) (hy : y ∈ U) (f : Space n → ℝ) :
    gradInner g f f y =
      g y (Published3.Riemannian.gradient g f y) (Published3.Riemannian.gradient g f y) := by
  have hX : g y (Published3.Riemannian.gradient g f y) = fderiv ℝ f y := by
    rw [Published3.Riemannian.gradient_eq_inverse, (hg.isInvertible hy).self_apply_inverse]
  set X := Published3.Riemannian.gradient g f y
  rw [hX, fderiv_apply_eq_sum, gradInner]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc ∑ j, ginv g i j y * (pd i f y * pd j f y)
      = (∑ j, ginv g i j y * pd j f y) * pd i f y := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = (∑ j, ginv g i j y * ∑ k, X k * gram g y k j) * pd i f y := by
        congr 1
        exact Finset.sum_congr rfl fun j _ => by
          rw [pd, ← hX, bilin_eq_sum (g y) X]; rfl
    _ = (∑ k, X k * ∑ j, gram g y k j * ginv g j i y) * pd i f y := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        congr 1
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by
          rw [ginv_symm hg y i j]; ring
    _ = X i * pd i f y := by simp [sum_gram_mul_ginv hg hy]

/-- **The rate of the potential.** For a metric in coordinates and a smooth function the two
right-hand sides of the equation for the potential agree. -/
theorem potentialRate_eq (hg : IsMetricOn g U) (hy : y ∈ U) {f : Space n → ℝ}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) y) (τ : ℝ) :
    potentialRate g τ f y = Published3.Riemannian.potentialRate g f τ y := by
  rw [potentialRate, Published3.Riemannian.potentialRate, Coordinates.lap_eq g hf,
    gradInner_self_eq hg hy, Coordinates.scal_eq hg hy]

/-- **Perelman's function `v`.** For a smooth positive density `u` it is the official differential
Harnack function of the potential of `u`. -/
theorem densityV_eq (hg : IsMetricOn g U) (hy : y ∈ U) {u : Space n → ℝ} (hu : ContDiffOn ℝ ∞ u U)
    (hpos : ∀ z ∈ U, 0 < u z) {τ : ℝ} (hτ : 0 < τ) :
    densityV g τ u y = Published3.Riemannian.perelmanHarnack g (potential τ u) τ y := by
  have hf : DifferentiableAt ℝ (fderiv ℝ (potential τ u)) y :=
    (((contDiffOn_potential hu hpos).contDiffAt (hg.isOpen.mem_nhds hy)).fderiv_right
      (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiableAt (by simp)
  have h1 : (4 * Real.pi * τ) ^ (-(n : ℝ) / 2) * Real.exp (-potential τ u y) = u y := by
    rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_add, potential, logScale]
    rw [show Real.log (4 * Real.pi * τ) * (-(n : ℝ) / 2) +
      -(-Real.log (u y) - (n : ℝ) / 2 * Real.log (4 * Real.pi * τ)) = Real.log (u y) by ring]
    exact Real.exp_log (hpos y hy)
  rw [Entropy.densityV_eq hg hu hpos hy, Published3.Riemannian.perelmanHarnack, h1, bracket,
    Coordinates.lap_eq g hf, gradInner_self_eq hg hy, Coordinates.scal_eq hg hy]

end Published3.Links.PerelmanPotential
