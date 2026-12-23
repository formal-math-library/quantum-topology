import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# The handle of a Seifert presentation

The complement of an unknot is the product of the plane with the circle, the circle being a
meridian. In it lie two ellipses, each in a half of a plane through the axis and clasping the
other at both ends; with the unknot they are Borromean rings. Surgery on both with framing zero
gives the product of a punctured torus with the circle, unchanged far out in the plane. This file
fixes the coordinates of the two sides and says what such a filling is.

The torus has coordinates `(x, y) ↦ (exp (πix), exp (πiy))` and is punctured at `1`; the circle
has `φ ↦ exp (πiφ)`.

## Main definitions

* `Canon.SeifertHandle.curve`, `Canon.SeifertHandle.tube`: the ellipses and their planar tubes;
* `Canon.SeifertHandle.core`: the two new cores;
* `Canon.SeifertHandle.endCoord`: the plane near infinity in the coordinates of the torus;
* `Canon.SeifertHandle.Filling`: a homeomorphism of the complements of the curves and of the
  cores which exchanges the circles of the tubes and is the identity far out.
-/

noncomputable section

open Metric Set Topology

namespace Canon.SeifertHandle

/-- The torus without the point `1`. -/
abbrev PuncturedTorusSurface : Type := {p : Circle × Circle // p ≠ 1}

/-- The product of the punctured torus with the circle. -/
abbrev Product : Type := PuncturedTorusSurface × Circle

/-- The rotation exchanging the two curves. -/
def exchange (p : ℂ × Circle) : ℂ × Circle :=
  (⟨p.1.im, p.1.re⟩, Circle.exp Real.pi * p.2⁻¹)

/-- The rotation exchanging the two cores. -/
def exchangeProduct (p : Product) : Product :=
  (⟨p.1.1.swap, fun h => p.1.2 (Prod.swap_injective h)⟩, Circle.exp Real.pi * p.2⁻¹)

/-- The tube about the first ellipse: at `(z, w)` the ellipse is enlarged by the real part of `w`
and moved out of its plane by the imaginary part. -/
def firstTube (q : Circle × ℂ) : ℂ × Circle :=
  (⟨(1 + q.2.re) * (q.1 : ℂ).re, q.2.im⟩,
    Circle.exp (3 * Real.pi / 4 * ((1 + q.2.re) * (q.1 : ℂ).im)))

/-- The tubes about the two ellipses. -/
def tube : Fin 2 → Circle × ℂ → ℂ × Circle :=
  ![firstTube, exchange ∘ firstTube]

/-- The two ellipses. -/
def curve (i : Fin 2) (z : Circle) : ℂ × Circle :=
  tube i (z, 0)

/-- The two ellipses together. -/
def curves : Set (ℂ × Circle) :=
  ⋃ i, range (curve i)

/-- The first core: the circle `x = 1` at the level `φ = 0`. -/
def firstCore (z : Circle) : Product :=
  (⟨(Circle.exp Real.pi, z), fun h => by
    have h1 := congrArg (fun p : Circle × Circle => ((p.1 : Circle) : ℂ)) h
    simp [Circle.coe_exp] at h1
    norm_num at h1⟩, 1)

/-- The two new cores. -/
def core : Fin 2 → Circle → Product :=
  ![firstCore, exchangeProduct ∘ firstCore]

/-- The two new cores together. -/
def cores : Set Product :=
  ⋃ i, range (core i)

/-- The point of the plane with the torus coordinates `p.re` and `p.im` near the puncture. -/
def endCoord (p : ℂ) : ℂ :=
  ⟨p.re * (1 - |p.im|) / max |p.re| |p.im| ^ 2, p.im * (1 - |p.re|) / max |p.re| |p.im| ^ 2⟩

/-- The product of the punctured torus with the circle as the filling of the complement of the two
ellipses by the circles exchanged: the surgery on both with their planar framings. -/
structure Filling where
  /-- The radius of the tubes in use. -/
  radius : ℝ
  /-- The new solid tori. -/
  solid : Fin 2 → Circle × ℂ → Product
  /-- The identification of the complements. -/
  exterior : ↥curvesᶜ ≃ₜ ↥coresᶜ
  radius_pos : 0 < radius
  injOn_tube : ∀ i, InjOn (tube i) (univ ×ˢ closedBall 0 radius)
  continuousOn_solid : ∀ i, ContinuousOn (solid i) (univ ×ˢ closedBall 0 radius)
  injOn_solid : ∀ i, InjOn (solid i) (univ ×ˢ closedBall 0 radius)
  range_core : ∀ i, range (fun w => solid i (w, 0)) = range (core i)
  /-- The circles of the tubes are exchanged. -/
  gluing : ∀ (i : Fin 2) (z w : Circle) (r : ℝ) (_ : 0 < r) (_ : r ≤ radius),
    ∃ h : tube i (z, r * w) ∈ curvesᶜ,
      (exterior ⟨_, h⟩ : Product) = solid i (w, r * z)
  /-- Near the puncture the identification is the identity of the coordinates. -/
  eq_endCoord : ∃ ε > 0, ∀ (p : ℂ) (_ : p ≠ 0) (ζ : Circle), ‖p‖ < ε →
    ∃ (h : (endCoord p, ζ) ∈ curvesᶜ)
      (h' : (Circle.exp (Real.pi * p.re), Circle.exp (Real.pi * p.im)) ≠ (1 : Circle × Circle)),
      (exterior ⟨_, h⟩ : Product) = (⟨_, h'⟩, ζ)

end Canon.SeifertHandle

end
