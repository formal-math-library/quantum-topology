import Mathlib.Algebra.Lie.Ideal
import Mathlib.Algebra.Lie.Semisimple.Defs

/-!
# Simple Lie algebras and isomorphisms

## Main results

* `LieAlgebra.isSimple_of_lieEquiv`: simplicity passes along isomorphisms of Lie algebras.
-/

namespace LieAlgebra

/-- Simplicity passes along isomorphisms of Lie algebras. -/
theorem isSimple_of_lieEquiv {k L L' : Type*} [CommRing k] [LieRing L] [LieAlgebra k L]
    [LieRing L'] [LieAlgebra k L'] (e : L ≃ₗ⁅k⁆ L') (h : IsSimple k L') : IsSimple k L where
  eq_bot_or_eq_top I := by
    have key (x : L) : x ∈ I ↔ e x ∈ I.comap e.symm.toLieHom := by simp
    refine (h.eq_bot_or_eq_top (I.comap e.symm.toLieHom)).imp (fun hI => ?_) fun hI => ?_
    · ext x
      simp [key, hI]
    · ext x
      simp [key, hI]
  non_abelian hL := h.non_abelian (e.symm.injective.isLieAbelian hL)

end LieAlgebra
