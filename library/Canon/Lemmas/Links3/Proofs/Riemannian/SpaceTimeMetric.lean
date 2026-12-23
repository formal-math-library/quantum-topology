import Canon.Lemmas.Links3.Proofs.Riemannian.LeviCivitaData
import Canon.Lemmas.Riemannian.Surgery.Harnack.Construction
import Canon.Published3.Riemannian.SpaceTime

/-!
# The inverse metric on space-time

The proof of the Harnack inequality for the Ricci flow extends the inverse metric of Levi-Civita
data by zero to the direction of time. This is the official inverse metric on space-time.

## Main result

* `Published3.Links.SpaceTimeMetric.spaceG_eq`
-/

open Riemannian Riemannian.Coord TensorCalc

namespace Published3.Links.SpaceTimeMetric

variable {n : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A] {C : LeviCivita (Fin n) A}
  {g : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {t : ℝ} {U : Set (Space n)}
  {φ : U → A →ₐ[ℝ] ℝ}

/-- **The inverse metric on space-time** of Levi-Civita data that are realised by the metric at the
time `t` is the official one at the points with this time. -/
theorem spaceG_eq (h : LeviCivitaData.IsRealised C (g t) U φ) (y : U) (a b : Option (Fin n)) :
    φ y (C.spaceG a b) =
      Published3.Riemannian.spaceTimeInverseMetric g (WithLp.toLp 2 (Fin.cons t y.1.ofLp))
        ((finSuccEquiv n).symm a) ((finSuccEquiv n).symm b) := by
  rcases a with _ | a <;> rcases b with _ | b
  · exact map_zero _
  · exact map_zero _
  · exact map_zero _
  · exact LeviCivitaData.eval_G h y a b

end Published3.Links.SpaceTimeMetric
