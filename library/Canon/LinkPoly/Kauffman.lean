/-
The two-variable Kauffman polynomial of link diagrams, its Dubrovnik form and the Q polynomial.
-/
import Canon.Diagram.Skein
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Group.Units.Defs

/-!
# The Kauffman polynomial

Kauffman's two-variable polynomial of an oriented link is computed from an invariant of regular
isotopy of unoriented link diagrams, which is characterised by its behaviour under the second and
third Reidemeister moves, under the addition of a curl, and under a relation between the four
diagrams that differ at one crossing.  This file states these characterisations for functions on
the codes `Diagram.PD`, with values in any commutative ring.

## Main definitions

* `LinkPoly.IsKauffmanLambda a z Λ`: the function `Λ` on unoriented diagrams is Kauffman's
  invariant of regular isotopy with parameters `a` and `z`.
* `LinkPoly.IsKauffmanF a z F`: the function `F` on oriented diagrams is the Kauffman polynomial,
  the invariant of regular isotopy corrected by the writhe.
* `LinkPoly.IsDubrovnik a z Λ`, `LinkPoly.IsDubrovnikF a z F`: the same for the Dubrovnik form of
  the polynomial, whose relation has differences in place of sums.
* `LinkPoly.IsQPolynomial z Q`: the function `Q` on unoriented diagrams is the Q polynomial of
  Brandt, Lickorish, Millett and Ho.

All five are properties of a function: the existence of the polynomials is a theorem, and is not
part of the definitions.  Each condition names the planarity of the codes it concerns, Euler's
formula `Diagram.IsPlanarPairing` for the pairing of the ends, which every code `Diagram.PD`
satisfies.  The conditions do not concern the code without components.
-/

namespace LinkPoly

open Diagram

variable {R : Type*} [CommRing R]

/-- The function `Λ` on unoriented link diagrams, with values in a commutative ring, is Kauffman's
invariant of regular isotopy with parameters `a` and `z`: it takes the same value on two diagrams
that differ by a relabelling or by a second or third Reidemeister move, takes the value `1` on a
circle without crossings, is multiplied by `a` when a positive curl is added to a diagram and by
`a⁻¹` when a negative curl is added, and satisfies `Λ(D₊) + Λ(D₋) = z (Λ(D₀) + Λ(D∞))` for every
four diagrams which differ at one crossing as the two crossings and the two smoothings.

See more: cdm-vassiliev-book p.59
Convention: a curl whose crossing has writhe `+1` multiplies `Λ` by `a`; `a` is a unit and `z` an element of any commutative ring, the source being the Laurent polynomials in `a`, `z` over the integers; the code without components is not constrained. -/
def IsKauffmanLambda (a : Rˣ) (z : R) (Λ : PD → R) : Prop :=
  (∀ D D' : PD, IsPlanarPairing D.edge → IsPlanarPairing D'.edge →
    (D.Iso D' ∨ D.IsOmega2 D' ∨ D.IsOmega3 D') → Λ D = Λ D') ∧
  (∀ D : PD, D.numCrossings = 0 → D.loops = 1 → Λ D = 1) ∧
  (∀ D D' : PD, IsPlanarPairing D.edge → IsPlanarPairing D'.edge → D.AddsCurl true D' →
    Λ D' = a * Λ D) ∧
  (∀ D D' : PD, IsPlanarPairing D.edge → IsPlanarPairing D'.edge → D.AddsCurl false D' →
    Λ D' = (a⁻¹ : Rˣ) * Λ D) ∧
  ∀ Dp Dm D0 Di : PD, IsPlanarPairing Dp.edge → IsPlanarPairing Dm.edge →
    IsPlanarPairing D0.edge → IsPlanarPairing Di.edge →
    PD.IsKauffmanQuadruple Dp Dm D0 Di → Λ Dp + Λ Dm = z * (Λ D0 + Λ Di)

/-- The function `F` on oriented link diagrams is the two-variable Kauffman polynomial with
parameters `a` and `z`: on every diagram `D` it is `a ^ (-w(D)) * Λ(D)`, where `w(D)` is the
writhe of `D` and `Λ` is Kauffman's invariant of regular isotopy of unoriented diagrams.

See more: cdm-vassiliev-book p.60
Convention: the code without components is not constrained. -/
def IsKauffmanF (a : Rˣ) (z : R) (F : (Σ D : PD, D.Orientation) → R) : Prop :=
  ∃ Λ : PD → R, IsKauffmanLambda a z Λ ∧
    ∀ (D : PD) (o : D.Orientation), IsPlanarPairing D.edge →
      F ⟨D, o⟩ = (a ^ (-D.writhe o) : Rˣ) * Λ D

/-- The function `Λ` on unoriented link diagrams, with values in a commutative ring, is the
Dubrovnik form of Kauffman's invariant of regular isotopy with parameters `a` and `z`: it takes
the same value on two diagrams that differ by a relabelling or by a second or third Reidemeister
move, takes the value `1` on a circle without crossings, is multiplied by `(a - a⁻¹) / z + 1` when
a circle without crossings is added to a diagram, by `a` when a positive curl is added and by
`a⁻¹` when a negative curl is added, and satisfies `Λ(D₊) - Λ(D₋) = z (Λ(D₀) - Λ(D∞))` for every
four diagrams which differ at one crossing as the two crossings and the two smoothings.

See more: zhang-gauss-diagram-kauffman p.3
Convention: `D₀` is the smoothing of `D₊` that splits a circle off a curl of writhe `+1`, which multiplies `Λ` by `a`; a circle has value `1`; the rule for an added circle is multiplied by `z` and imposed on non-empty diagrams; `a`, `z` lie in any commutative ring. -/
def IsDubrovnik (a : Rˣ) (z : R) (Λ : PD → R) : Prop :=
  (∀ D D' : PD, IsPlanarPairing D.edge → IsPlanarPairing D'.edge →
    (D.Iso D' ∨ D.IsOmega2 D' ∨ D.IsOmega3 D') → Λ D = Λ D') ∧
  (∀ D : PD, D.numCrossings = 0 → D.loops = 1 → Λ D = 1) ∧
  (∀ D : PD, IsPlanarPairing D.edge → D.numCrossings + D.loops ≠ 0 →
    z * Λ D.addLoop = (a - (a⁻¹ : Rˣ) + z) * Λ D) ∧
  (∀ D D' : PD, IsPlanarPairing D.edge → IsPlanarPairing D'.edge → D.AddsCurl true D' →
    Λ D' = a * Λ D) ∧
  (∀ D D' : PD, IsPlanarPairing D.edge → IsPlanarPairing D'.edge → D.AddsCurl false D' →
    Λ D' = (a⁻¹ : Rˣ) * Λ D) ∧
  ∀ Dp Dm D0 Di : PD, IsPlanarPairing Dp.edge → IsPlanarPairing Dm.edge →
    IsPlanarPairing D0.edge → IsPlanarPairing Di.edge →
    PD.IsKauffmanQuadruple Dp Dm D0 Di → Λ Dp - Λ Dm = z * (Λ D0 - Λ Di)

/-- The function `F` on oriented link diagrams is the Dubrovnik form of the Kauffman polynomial
with parameters `a` and `z`: on every diagram `D` it is `a ^ (-w(D)) * Λ(D)`, where `w(D)` is the
writhe of `D` and `Λ` is the Dubrovnik form of Kauffman's invariant of regular isotopy.

See more: zhang-gauss-diagram-kauffman p.3
Convention: the code without components is not constrained. -/
def IsDubrovnikF (a : Rˣ) (z : R) (F : (Σ D : PD, D.Orientation) → R) : Prop :=
  ∃ Λ : PD → R, IsDubrovnik a z Λ ∧
    ∀ (D : PD) (o : D.Orientation), IsPlanarPairing D.edge →
      F ⟨D, o⟩ = (a ^ (-D.writhe o) : Rˣ) * Λ D

/-- The function `Q` on unoriented link diagrams, with values in a commutative ring, is the Q
polynomial with parameter `z`: it takes the same value on two diagrams that differ by a
relabelling or by a Reidemeister move, so that it is an invariant of unoriented links, takes the
value `1` on a circle without crossings, and satisfies `Q(D₊) + Q(D₋) = z (Q(D₀) + Q(D∞))` for
every four diagrams which differ at one crossing as the two crossings and the two smoothings.

See more: ohtsuki-problems-invariants p.19
Convention: the parameter is an element `z` of any commutative ring, the polynomial being the case of the Laurent polynomials in `z` over the integers; the code without components is not constrained. -/
def IsQPolynomial (z : R) (Q : PD → R) : Prop :=
  (∀ D D' : PD, IsPlanarPairing D.edge → IsPlanarPairing D'.edge →
    (D.Iso D' ∨ D.IsReidemeisterMove D') → Q D = Q D') ∧
  (∀ D : PD, D.numCrossings = 0 → D.loops = 1 → Q D = 1) ∧
  ∀ Dp Dm D0 Di : PD, IsPlanarPairing Dp.edge → IsPlanarPairing Dm.edge →
    IsPlanarPairing D0.edge → IsPlanarPairing Di.edge →
    PD.IsKauffmanQuadruple Dp Dm D0 Di → Q Dp + Q Dm = z * (Q D0 + Q Di)

end LinkPoly
