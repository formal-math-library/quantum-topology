/-
The framed HOMFLY polynomial of oriented link diagrams with the blackboard framing.
-/
import Canon.LinkPoly.Homfly

/-!
# The framed HOMFLY polynomial

The framed HOMFLY polynomial `X` of a framed oriented link is the HOMFLY polynomial of the link
multiplied by a power of `x v⁻¹`, the exponent being the writhe of a diagram of the link whose
blackboard framing is the given framing.  It is an invariant of framed links, with
`x⁻¹ X(L₊) - x X(L₋) = z X(L₀)`, and a positive curl multiplies it by `x v⁻¹`.  This file states
the definition for functions on oriented link diagrams, each diagram standing for the link it
presents with the blackboard framing.

## Main definitions

* `LinkPoly.IsFramedHomfly x v z X`: the function `X` on oriented diagrams is the framed HOMFLY
  polynomial with the parameters `x`, `v` and `z`.
-/

namespace LinkPoly

open Diagram

/-- The function `X` on oriented link diagrams is the framed HOMFLY polynomial with the parameters
`x`, `v` and `z`: on the diagram `D` of a framed oriented link `L`, framed by the blackboard
parallel of `D`, it is `X(L) = (x v⁻¹) ^ ω(D) * P(L)`, where `ω(D)` is the writhe of `D`, the sum
of the signs of its crossings, and `P(L)` is the HOMFLY polynomial of `L` in `v` and `z`, with
`v⁻¹ P(L₊) - v P(L₋) = z P(L₀)`, normalised so that `X` is `1` on the empty link and
`(v⁻¹ - v) / z` on the unknot with framing zero.

The function `P` of `LinkPoly.IsHomflyPT` is `1` on the unknot, so the polynomial `P(L)` of a
non-empty link is `(v⁻¹ - v) / z` times its value.

See more: aiston-morton-idempotents-hecke p.3
See more: aiston-morton-idempotents-hecke p.3
Convention: `x`, `v` and `z` are units of any commutative ring, the source being the Laurent polynomials in three variables; the HOMFLY relation is `v⁻¹ P(L₊) - v P(L₋) = z P(L₀)`, which is `LinkPoly.IsHomflyPT` with first parameter `v⁻¹`. -/
def IsFramedHomfly {R : Type*} [CommRing R] (x v z : Rˣ)
    (X : (Σ D : PD, D.Orientation) → R) : Prop :=
  ∃ P : (Σ D : PD, D.Orientation) → R, IsHomflyPT v⁻¹ (z : R) P ∧
    (∀ (D : PD) (o : D.Orientation), D.numCrossings + D.loops = 0 → X ⟨D, o⟩ = 1) ∧
    ∀ (D : PD) (o : D.Orientation), D.numCrossings + D.loops ≠ 0 →
      X ⟨D, o⟩ = (((x * v⁻¹) ^ D.writhe o : Rˣ) : R) *
        ((((v⁻¹ : Rˣ) : R) - (v : R)) * ((z⁻¹ : Rˣ) : R) * P ⟨D, o⟩)

end LinkPoly
