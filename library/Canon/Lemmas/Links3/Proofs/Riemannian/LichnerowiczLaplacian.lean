import Canon.Lemmas.Links3.Proofs.Riemannian.RicciEvolution
import Canon.Lemmas.Links3.Proofs.Riemannian.RoughLaplacian
import Canon.Lemmas.Riemannian.Coordinate.Bianchi
import Canon.Published3.Riemannian.LichnerowiczLaplacian

/-!
# The rate of change of the Ricci tensor under the Ricci flow

The evolution equation of the Ricci tensor under the Ricci flow has the right-hand side
`Riemannian.Coord.ricRate`.  It is the official Lichnerowicz Laplacian of the Ricci tensor.

## Main results

* `Published3.Links.riemRic_comm`: the action of the curvature on the Ricci tensor is symmetric.
* `Published3.Links.ricRate_eq_lichnerowiczLaplacian`: the two expressions agree.
-/

namespace Published3.Links

open _root_.Riemannian _root_.Riemannian.Coord Published3.Riemannian

variable {n : ℕ} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {y : Space n}

/-- The action of the curvature on the Ricci tensor is a symmetric tensor. -/
theorem riemRic_comm (hg : IsMetricOn g U) (hy : y ∈ U) (j k : Fin n) :
    riemRic g j k y = riemRic g k j y := by
  obtain ⟨R, hR⟩ : ∃ R : Fin n → Fin n → Fin n → Fin n → ℝ,
      ∀ i a b p, ∑ q, riem g i a b q y * gram g y q p = R i a b p := ⟨_, fun _ _ _ _ => rfl⟩
  have hsymm i a b p : R i a b p = R p b a i := by
    rw [← hR, ← hR, sum_riem_gram_pair hg hy, sum_riem_gram_swap hg hy, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun q _ => by rw [riem_swap g b p, neg_mul, neg_neg]
  have hr i a b m : riem g i a b m y = ∑ p, R i a b p * ginv g p m y := by
    simp only [riem_eq_sum_lowered hg hy i a b m, hR]
  have h a b : riemRic g a b y = ∑ i, ∑ p, R i a b p *
      ∑ l, ∑ m, ginv g i l y * ginv g p m y * ric g m l y := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hr, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_comm_cycle.trans (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl
      fun l _ => Finset.sum_congr rfl fun m _ => by ring)
  rw [h, h, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => ?_
  rw [hsymm, Finset.sum_comm]
  refine congrArg _ (Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => ?_)
  rw [ric_symm hg hy, mul_comm (ginv g i l y)]

/-- **The evolution equation of the Ricci tensor**: its right-hand side is the official Lichnerowicz
Laplacian of the Ricci tensor, at every point where `g` is a Riemannian metric. -/
theorem ricRate_eq_lichnerowiczLaplacian (hg : IsMetricOn g U) (hy : y ∈ U) (j k : Fin n) :
    ricRate g j k y = lichnerowiczLaplacian g (ricciComponents g) ![j, k] y := by
  have hric : (fun J : Fin 2 → Fin n => ric g (J 0) (J 1)) = ricciComponents g := by
    funext J z
    rw [ric_eq_ricciComponents]
    rfl
  rw [ricRate, riemRic_comm hg hy k j, RoughLaplacian.lap2_eq, hric, riemRic_eq_curvatureAction,
    ricSq_eq_composeTwoTensors, lichnerowiczLaplacian]
  ring

end Published3.Links
