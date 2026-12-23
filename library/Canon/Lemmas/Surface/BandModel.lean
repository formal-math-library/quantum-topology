/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Surface.CrossedBands

/-!
# The unit disc with `2 g` crossed bands

A model of the compact orientable surface of genus `g` with one boundary circle, inside
`ℂ × ℝ`: the unit disc of the plane of height zero, with two bands for each of `g` handles.  The
unit circle is cut into `8 g` arcs of angle `π / (4 g)`; the handle `i` owns the arcs
`0, …, 7` that follow the angle `8 i · π / (4 g)`.  Its band `H i` lies in the plane of height
zero outside the unit disc and joins the arcs `0` and `4`; its band `V i` lies on the cylinder
over the unit circle and joins the arcs `2` and `6`.  In the coordinates angle and distance from
the unit circle each band is a half-annulus about a point of the circle, so that the two bands
of a handle cross, and bands meet each other and the disc only along the unit circle.

This file contains the definitions only; the bands are given as maps of the unit square, with
the sides `t = 0` and `t = 1` on the unit circle.

## Main definitions

* `Surface.BandModel.disc`, `Surface.BandModel.arc g i k`: the disc and the arcs of its circle.
* `Surface.BandModel.bandH g i`, `Surface.BandModel.bandV g i`: the two bands of a handle.
* `Surface.BandModel.band g`: all bands, indexed as the generators `aⱼ`, `bⱼ` of the relator of
  the surface group: `aⱼ` is the band `V` and `bⱼ` the band `H` of the handle `g - 1 - j`.
* `Surface.BandModel.carrier g`: the model.
* `Surface.BandModel.chain g`: its boundary circle, as a chain of arcs.
-/

open Set Metric

noncomputable section

namespace Surface.BandModel

/-- The unit disc in the plane of height zero of `ℂ × ℝ`. -/
def disc : C(closedBall (0 : ℂ) 1, ℂ × ℝ) := ⟨fun w => ((w : ℂ), 0), by fun_prop⟩

/-- The angle of one of the `8 g` arcs into which the unit circle is cut. -/
def step (g : ℕ) : ℝ := Real.pi / (4 * g)

/-- The arc number `k` of the handle `i`, from the angle `(8 i + k) · step g` to the angle
`(8 i + k + 1) · step g`. -/
def arc (g : ℕ) (i : Fin g) (k : ℕ) : C(unitInterval, ℂ × ℝ) :=
  discArc disc (step g * (8 * i + k)) (step g * (8 * i + k + 1))

/-- The angle of the point `(s, t)` of a band about the angle `m`: the band is the half-annulus
of radii `3/2` and `5/2` steps, with the radius `3/2 + s` steps and the polar angle `π t`. -/
def bandAngle (g : ℕ) (m : ℝ) (p : unitInterval × unitInterval) : ℝ :=
  m - (3 / 2 + (p.1 : ℝ)) * step g * Real.cos (Real.pi * p.2)

/-- The distance from the unit circle of the point `(s, t)` of a band. -/
def bandHeight (g : ℕ) (p : unitInterval × unitInterval) : ℝ :=
  (3 / 2 + (p.1 : ℝ)) * step g * Real.sin (Real.pi * p.2)

/-- The band `H i`, in the plane of height zero outside the unit disc: its side `t = 0` is the
arc `0` of the handle `i`, reversed, and its side `t = 1` is the arc `4`. -/
def bandH (g : ℕ) (i : Fin g) : C(unitInterval × unitInterval, ℂ × ℝ) :=
  ⟨fun p => (((1 + bandHeight g p : ℝ) : ℂ) *
    Circle.exp (bandAngle g (step g * (8 * i + 5 / 2)) p), 0), by
    unfold bandHeight bandAngle
    fun_prop⟩

/-- The band `V i`, on the cylinder over the unit circle: its side `t = 0` is the arc `2` of the
handle `i`, reversed, and its side `t = 1` is the arc `6`. -/
def bandV (g : ℕ) (i : Fin g) : C(unitInterval × unitInterval, ℂ × ℝ) :=
  ⟨fun p => ((Circle.exp (bandAngle g (step g * (8 * i + 9 / 2)) p) : ℂ), bandHeight g p), by
    unfold bandHeight bandAngle
    fun_prop⟩

/-- The bands, indexed as the generators of the relator of the surface group: the generator
`aⱼ` is the band `V` and the generator `bⱼ` the band `H` of the handle `g - 1 - j`. -/
def band (g : ℕ) : Fin g ⊕ Fin g → C(unitInterval × unitInterval, ℂ × ℝ) :=
  Sum.elim (fun j => bandV g j.rev) (fun j => bandH g j.rev)

/-- The model: the unit disc with its `2 g` bands. -/
def carrier (g : ℕ) : Set (ℂ × ℝ) := range disc ∪ ⋃ x, range (band g x)

/-- The part of the boundary circle of the model in the handle `i`: the outer side of `H i`,
the arc `5`, the inner side of `V i` backwards, the arc `3`, the inner side of `H i` backwards,
the arc `1`, the outer side of `V i`, the arc `7`. -/
def handleChain (g : ℕ) (i : Fin g) : List C(unitInterval, ℂ × ℝ) :=
  [(bandH g i).comp squareRight, arc g i 5, (bandV g i).comp squareLeft, arc g i 3,
    (bandH g i).comp squareLeft, arc g i 1, (bandV g i).comp squareRight, arc g i 7]

/-- The boundary circle of the model, as a chain of `8 g` arcs. -/
def chain (g : ℕ) : List C(unitInterval, ℂ × ℝ) := (List.finRange g).flatMap (handleChain g)

end Surface.BandModel
