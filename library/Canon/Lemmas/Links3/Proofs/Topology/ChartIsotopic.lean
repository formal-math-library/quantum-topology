import Canon.Lemmas.Links3.Proofs.Topology.AmbientIsotopy
import Canon.Other.Proofs.Lemmas.Braid.SeifertModel.ExteriorCurves
import Canon.Published3.Topology.OrderedAmbientIsotopy

/-!
# Curves beside the round circle, up to isotopy

Two systems of curves in the coordinates of the exterior of the round circle are related by an
ambient isotopy that keeps the circle exactly when the links that consist of the circle and the
curves are ambient isotopic as links with numbered components.
-/

open Set
open scoped Manifold

namespace Published3.Links.ChartIsotopic

/-- The link that consists of the round circle and of the curves of a system. -/
noncomputable def withCircle {n : ℕ} (P : Fin n → ℝ → ℝ × ℂ) :
    Fin (n + 1) → Set (EuclideanSpace ℝ (Fin 3)) :=
  Fin.cons (range Canon.roundCircle) fun i => range (Canon.chartCurve (P i))

/-- **Curves beside the round circle.** Two systems are isotopic exactly when the round circle with
the curves of the one is ambient isotopic to the round circle with the curves of the other, as a
link with numbered components. -/
theorem chartIsotopic_iff {n : ℕ} (P Q : Fin n → ℝ → ℝ × ℂ) :
    Canon.ChartIsotopic P Q ↔ OrderedAmbientIsotopic (𝓡 3) (withCircle P) (withCircle Q) :=
  AmbientIsotopy.official.exists_congr fun ψ => (Fin.forall_fin_succ (P := fun i =>
    (AmbientIsotopy.official ψ).stage 1 '' withCircle P i = withCircle Q i)).symm

end Published3.Links.ChartIsotopic
