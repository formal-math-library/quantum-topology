/-
The relations of Kauffman's invariant of regular isotopy, without its normalisation.
-/
import Canon.Diagram.Skein
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Group.Units.Defs

/-!
# The relations of Kauffman's regular isotopy invariant

A function on unoriented diagrams may satisfy the local rules of Kauffman's invariant of regular
isotopy whatever its value on a circle, as do the multiples of the invariant and the functions
induced by linear forms on the Kauffman skein module.

## Main definitions

* `LinkPoly.SatisfiesKauffmanRelations a z Λ`: invariance under the second and third Reidemeister
  moves, the two curl relations and the skein relation.
-/

namespace LinkPoly

open Diagram

variable {R : Type*} [CommRing R]

/-- The function `Λ` on unoriented link diagrams satisfies **Kauffman's relations of regular
isotopy** with parameters `a` and `z`: it takes the same value on two diagrams that differ by a
relabelling or by a second or third Reidemeister move, is multiplied by `a` when a positive curl
is added and by `a⁻¹` when a negative one is, and has `Λ(D₊) + Λ(D₋) = z (Λ(D₀) + Λ(D∞))` for
every four diagrams which differ at one crossing as the two crossings and the two smoothings.
Kauffman's invariant is such a function with the value `1` on a circle.

See more: standard textbooks
Convention: no value is prescribed on any diagram, so multiples are allowed; a curl whose crossing has writhe `+1` multiplies `Λ` by `a`; `a` is a unit and `z` any element of the ring. -/
def SatisfiesKauffmanRelations (a : Rˣ) (z : R) (Λ : PD → R) : Prop :=
  (∀ D D' : PD, IsPlanarPairing D.edge → IsPlanarPairing D'.edge →
    (D.Iso D' ∨ D.IsOmega2 D' ∨ D.IsOmega3 D') → Λ D = Λ D') ∧
  (∀ D D' : PD, IsPlanarPairing D.edge → IsPlanarPairing D'.edge → D.AddsCurl true D' →
    Λ D' = a * Λ D) ∧
  (∀ D D' : PD, IsPlanarPairing D.edge → IsPlanarPairing D'.edge → D.AddsCurl false D' →
    Λ D' = (a⁻¹ : Rˣ) * Λ D) ∧
  ∀ Dp Dm D0 Di : PD, IsPlanarPairing Dp.edge → IsPlanarPairing Dm.edge →
    IsPlanarPairing D0.edge → IsPlanarPairing Di.edge →
    PD.IsKauffmanQuadruple Dp Dm D0 Di → Λ Dp + Λ Dm = z * (Λ D0 + Λ Di)

end LinkPoly
