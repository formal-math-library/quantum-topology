import Canon.Lemmas.Links3.Proofs.Riemannian.CovariantCommutator
import Canon.Published3.Riemannian.InverseMetric
import Canon.Published3.Riemannian.RoughLaplacian

/-!
# The rough Laplacian in Levi-Civita data

The proofs compute the Laplacian of the components of a tensor over an algebra of functions. For
data realised by a metric in coordinates it is the official rough Laplacian.

## Main results

* `Published3.Links.DataLaplacian.lap_eq`: the two Laplacians have the same components.
-/

open Riemannian.Coord TensorCalc
open Published3.Links.LeviCivitaData (IsRealised eval_G)

namespace Published3.Links.DataLaplacian

variable {n m : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A] {C : LeviCivita (Fin n) A}
  {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {φ : U → A →ₐ[ℝ] ℝ}

/-- **Rough Laplacian.** If a tensor of the proofs has the components `S` on `U`, then its Laplacian
has those of the official rough Laplacian of `S`. -/
theorem lap_eq (h : IsRealised C g U φ) {T : (Fin m → Fin n) → A}
    {S : Riemannian.CovariantTensor n m} (hS : ∀ (y : U) I, φ y (T I) = S I y) (y : U)
    (I : Fin m → Fin n) :
    φ y (C.lap T I) = Riemannian.roughLaplacian (_root_.Riemannian.christoffel g)
      (Riemannian.inverseMetric g) S I y := by
  simp only [LeviCivita.lap, contr, map_sum, map_mul, eval_G h,
    CovariantCommutator.nabla_nabla_eq h hS]
  rfl

end Published3.Links.DataLaplacian
