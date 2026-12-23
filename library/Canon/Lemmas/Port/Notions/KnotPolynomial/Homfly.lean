import Canon.Lemmas.Port.Notions.KnotPolynomial.Skein
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.Ring.Defs

/-!
# The HOMFLY-PT polynomial

The polynomial is characterised by its skein relation and its value on the unknot. We define when
a function of the nonempty oriented link types satisfies these two laws for given values of the
parameters; that exactly one function does so over `ℤ[v^±1, z^±1]` is a theorem.
-/

noncomputable section

namespace Port

variable {R : Type*} [CommRing R]

/-- A HOMFLY-PT invariant with parameters `v` and `z`: a function of nonempty oriented link types
that is `1` on the unknot and satisfies `v⁻¹ P(L₊) - v P(L₋) = z P(L₀)` on every skein triple.

-/
structure IsHomflyInvariant (v : Rˣ) (z : R) (P : NonemptyLinkType → R) : Prop where
  /-- The value on the unknot is `1`. -/
  unknot : ∀ (L : Link) (h : L.numComponents ≠ 0), L.IsUnknot → P (.of L h) = 1
  /-- The skein relation. -/
  skein : ∀ (Lp Lm L₀ : Link) (hp : Lp.numComponents ≠ 0) (hm : Lm.numComponents ≠ 0)
    (h₀ : L₀.numComponents ≠ 0), Lp.IsSkeinTriple Lm L₀ →
    (↑v⁻¹ : R) * P (.of Lp hp) - (v : R) * P (.of Lm hm) = z * P (.of L₀ h₀)

end Port
