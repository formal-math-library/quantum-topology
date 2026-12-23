/-
Seifert fibres of the 3-sphere as orbits of a circle action.
-/
import Canon.Published2.ThreeSphere.CircleAction
import Canon.Published3.Seifert.CircleAction

/-!
# Seifert fibres of the 3-sphere

## Main statement

* `Published3.Seifert.sphereFibres_iff_circleAction`: the fibres of the Seifert fibration of type
  `(a, b)` of the 3-sphere are the orbits of the circle action with the exponents `a` and `b`.
-/

open Metric Published2.ThreeSphere

namespace Published3.Seifert

/-- Two points of the unit sphere of `ℝ⁴` lie on the same fibre of type `(a, b)` exactly if the
circle action with the exponents `a` and `b` on the unit sphere of `ℂ²` carries one to the other. -/
theorem sphereFibres_iff_circleAction (a b : ℤ) {x y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {z w : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1} (hz₀ : z.1 0 = ⟨x.1 0, x.1 1⟩)
    (hz₁ : z.1 1 = ⟨x.1 2, x.1 3⟩) (hw₀ : w.1 0 = ⟨y.1 0, y.1 1⟩) (hw₁ : w.1 1 = ⟨y.1 2, y.1 3⟩) :
    sphereFibres a b x y ↔ ∃ θ : Circle, circleAction a b θ z = w := by
  refine exists_congr fun θ => ?_
  rw [← hz₀, ← hz₁, ← hw₀, ← hw₁]
  constructor
  · rintro ⟨h₀, h₁⟩
    refine Subtype.ext (PiLp.ext fun i => ?_)
    fin_cases i
    exacts [h₀.symm, h₁.symm]
  · rintro rfl
    exact ⟨rfl, rfl⟩

end Published3.Seifert
