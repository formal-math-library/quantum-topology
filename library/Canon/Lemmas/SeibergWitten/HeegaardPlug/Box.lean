/-
Boxes in the ellipsoid.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Chart

/-!
# Boxes in the ellipsoid

* `SeibergWitten.HeegaardPlug.Ellipsoid.exists_isBox`: there are thin boxes about the line of
  `1 / 2`.
-/

open Manifold Metric Set
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [IsManifold (𝓡 3) ∞ X] {o' : Manifold.Orientation (𝓡 3) X} {T : ℝ}

/-- There are thin boxes about the line of `1 / 2`. -/
theorem Ellipsoid.exists_isBox (E : Ellipsoid o' T) (hT : 6 < T) {s : ℝ} (hs : 0 < s) :
    ∃ β, E.IsBox s β := by
  obtain ⟨β, h1, h2, h3⟩ := exists_isSmoothChart
    (f := fun p : ℂ × ℝ => E.line (1 / 2 + s * p.1, p.2))
    (U := ball 0 (1 / (4 * s)) ×ˢ Ioo (-1) 4) (isOpen_ball.prod isOpen_Ioo)
    (fun p hp q hq h => E.eq_of_scale_eq hs h
      (abs_lt.2 ⟨by linarith [hp.2.2, hq.2.1], by linarith [hp.2.1, hq.2.2]⟩))
    fun p _ => E.isLocalDiffeomorphAt_scale hs p
  exact ⟨β, h1, h2, fun p _ => congrFun h3 p⟩

end SeibergWitten.HeegaardPlug
