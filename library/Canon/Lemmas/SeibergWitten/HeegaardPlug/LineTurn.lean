/-
The almost complex structure of a moving field in coordinates along parallel lines.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Guide

/-!
# Fields that turn parallel lines

The left multiplication by a moving unit field is an almost complex structure on the product of the
line and a three-manifold. We give its formula in coordinates along lines of length one.

## Main definition

* `SeibergWitten.HeegaardPlug.lineTurn`: the almost complex structure.
-/

open Complex
open scoped ComplexConjugate

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The coordinates are `z = s * I - t` and the number `w` of the line, for the time `s` and the
place `t` on the line. The quarter turn about the lines takes `1` to `ν`, and the unit field has the
components `-σ * V`. Then the left multiplication by this field takes `(z, w)` to this vector. -/
def lineTurn (σ : ℝ) (ν : ℂ) (V : ℂ × ℝ) (x : ℂ × ℂ) : ℂ × ℂ :=
  (σ * (conj V.1 * quarterTurn ν x.2).im * I - (conj V.1 * x.2).im - σ * V.2 * I * x.1,
    V.2 * quarterTurn ν x.2 + x.1.re * quarterTurn ν V.1 - σ * x.1.im * V.1)

end SeibergWitten.HeegaardPlug
