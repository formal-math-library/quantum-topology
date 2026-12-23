/-
The orbit map of a fibred solid torus and the regular part of the base of a Seifert fibration.
-/
import Canon.Lemmas.Links3.Seifert.RegularPoints

/-!
# The orbit map and the regular points of the base

The orbit map of the proofs is defined on the open solid torus `ℂ × S¹`, the official one on
`D² × S¹`.  The regular part of the base in the proofs consists of the official regular points in
the interior of the base.

## Main results

* `Published3.Links.SeifertBase.tubeProj_eq`
* `Published3.Links.SeifertBase.regularPart_eq`
-/

open Manifold3 Metric

namespace Published3.Links.SeifertBase

/-- **The orbit map of the fibred solid torus**, on the part of `ℂ × S¹` over the closed disc. -/
theorem tubeProj_eq (p : ℤ) (q : ℕ) (x : closedBall (0 : ℂ) 1 × Circle) :
    tubeProj p q (x.1, x.2) = Seifert.orbitMap p q x :=
  rfl

/-- **The regular part of the base** consists of the regular points in the interior of the base. -/
theorem regularPart_eq {M : Type*} [TopologicalSpace M] (S : SeifertFibration M) :
    S.regularPart = Seifert.regularPoints S ∩ Seifert.baseInterior S :=
  Seifert.regularPart_eq S

end Published3.Links.SeifertBase
