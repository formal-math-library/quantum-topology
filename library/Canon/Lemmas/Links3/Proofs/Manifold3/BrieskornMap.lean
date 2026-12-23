/-
The equations of a Brieskorn link in the proofs are the official ones.
-/
import Canon.Lemmas.Manifold3.Brieskorn
import Canon.Published3.Manifold3.BrieskornMap

/-!
# The equations of a Brieskorn link

The proofs on Brieskorn links in `ℂ³` describe a link by the map `Manifold3.linkMap`.  This is the
official map for three variables.

## Main results

* `Published3.Links.BrieskornMap.linkMap_eq`: the two maps are equal.
-/

namespace Published3.Links.BrieskornMap

/-- **The equations of a Brieskorn link** in the proofs are the official ones. -/
theorem linkMap_eq (p : Fin 3 → ℕ) : Manifold3.linkMap p = brieskornMap p :=
  rfl

end Published3.Links.BrieskornMap
