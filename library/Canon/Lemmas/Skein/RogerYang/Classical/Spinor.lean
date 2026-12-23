/-
The identity between determinants of plane vectors behind the crossing relation of the classical
skein algebra of arcs and links.
-/
import Canon.Lemmas.Teichmuller.KleinFace

/-!
# Determinant identities for arcs and links

In the classical limit an arc between two punctures is evaluated by the determinant of the two
vectors at its ends, and a knot by the trace of a matrix.  The relations of the skein algebra of
arcs and links become identities of plane vectors; here is the one of a crossing.

## Main statements

* `Skein.RogerYang.Classical.vecDet_mul_vecDet`: the relation of a crossing.
-/

open Teichmuller
open scoped MatrixGroups

noncomputable section

namespace Skein.RogerYang.Classical

/-- **The relation of a crossing.**  For four plane vectors, the product of the determinants of
the two crossed pairs is the sum of the products for the two uncrossed pairings. -/
theorem vecDet_mul_vecDet (a b c d : ℝ × ℝ) :
    vecDet a c * vecDet b d = vecDet a b * vecDet c d + vecDet a d * vecDet b c := by
  simp only [vecDet]
  ring

end Skein.RogerYang.Classical
