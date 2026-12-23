import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.GroupTheory.MonoidLocalization.Away
import Mathlib.LinearAlgebra.FreeModule.Basic

namespace Module

variable {R : Type*} [CommRing R] (M : Type*) [AddCommGroup M] [Module R M]

/-- An element `x` of a commutative ring `R` is *good* relative to an `R`-module `M` when the
localization `M[x⁻¹]` is a free module over the localized ring `R[x⁻¹]`. Lurie states it for
`R = π₀(A)` of an E∞-ring `A` and `M` projective of finite rank; only the commutative ring enters.
See more: Lurie, Elliptic Cohomology II: Orientations, §1.4, proof of Proposition 1.4.11, p. 48
(prose).
Catalogue: ht-def-good-element-of-0-r-relative-to-a-projective-module-m. -/
def IsFreeAway (x : R) : Prop :=
  Module.Free (Localization.Away x) (LocalizedModule.Away x M)

/-- Unfolding `Module.IsFreeAway`: `x` is good for `M` exactly when `LocalizedModule.Away x M` is a
free `Localization.Away x`-module.
See more: Lurie, Elliptic Cohomology II: Orientations, §1.4, proof of Proposition 1.4.11, p. 48
(prose).
Catalogue: ht-def-good-element-of-0-r-relative-to-a-projective-module-m. -/
@[simp]
theorem isFreeAway_iff (x : R) :
    IsFreeAway M x ↔ Module.Free (Localization.Away x) (LocalizedModule.Away x M) :=
  Iff.rfl

end Module
