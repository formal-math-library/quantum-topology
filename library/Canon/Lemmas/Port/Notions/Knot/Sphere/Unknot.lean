import Canon.Lemmas.Port.Notions.Knot.Sphere.Basic
import Canon.Lemmas.Port.Notions.Knot.Sphere.Tame
import Canon.Lemmas.Port.Notions.Manifold.Isotopy
import Mathlib.Analysis.Complex.Circle

/-!
# The unknot in the three-sphere

The standard unknot is the great circle in the plane of the first two coordinates; it is the image
of the unit circle of the horizontal plane of `ℝ³`.
-/

noncomputable section

namespace Port

open SphereThree

/-- The standard great circle, where the last two coordinates vanish.
-/
def standardCircle : Set SphereThree := {q | q.1 2 = 0 ∧ q.1 3 = 0}

/-- The standard open tube about the great circle, `(z, w) ↦ (z, w) / √(1 + |w|²)`. -/
def standardTubeMap (p : Circle × ℂ) : SphereThree :=
  mk' !₂[(p.1 : ℂ).re / Real.sqrt (1 + Complex.normSq p.2),
      (p.1 : ℂ).im / Real.sqrt (1 + Complex.normSq p.2),
      p.2.re / Real.sqrt (1 + Complex.normSq p.2),
      p.2.im / Real.sqrt (1 + Complex.normSq p.2)] (by
    have hz : (p.1 : ℂ).re ^ 2 + (p.1 : ℂ).im ^ 2 = 1 := by
      have := Circle.normSq_coe p.1
      rw [Complex.normSq_apply] at this
      linear_combination this
    have hp : 0 < 1 + Complex.normSq p.2 := by linarith [Complex.normSq_nonneg p.2]
    simp only [Matrix.cons_val, div_pow, Real.sq_sqrt hp.le]
    field_simp
    rw [Complex.normSq_apply]
    linear_combination hz)

/-- The standard closed tube about the great circle. -/
def standardTube (p : SolidTorus) : SphereThree := standardTubeMap (p.1, p.2)

/-- An unknot in the sphere, as a subset: a set ambient isotopic to the standard great circle.

-/
def IsUnknotInSphere (K : Set SphereThree) : Prop := AreAmbientIsotopic standardCircle K

end Port
