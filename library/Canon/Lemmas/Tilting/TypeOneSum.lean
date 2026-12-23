/-
Direct sums and quotients of modules of type 1.
-/
import Canon.Lemmas.Tilting.Representation
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Direct sums and quotients of modules of type 1

The direct sum of two modules of type 1 is of type 1, and the quotient by a nonzero submodule has
smaller dimension.
-/

namespace Tilting

open QuantumGroup Module

section Summand

universe u

variable {I : Type*} [Unique I] (C : CartanDatum I) {k : Type*} [Field k] (ζ : kˣ)

/-- The quotient of a finite-dimensional module over an algebra by a nonzero submodule has
smaller dimension. -/
theorem finrank_quotient_lt_of_ne_bot {A : Type*} [Ring A] [Algebra k A] {V : Type*}
    [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V] [Module.Finite k V]
    {D : Submodule A V} (hD : D ≠ ⊥) : finrank k (V ⧸ D) < finrank k V := by
  have h1 := Submodule.finrank_quotient_add_finrank (D.restrictScalars k)
  have h2 : finrank k (V ⧸ D.restrictScalars k) = finrank k (V ⧸ D) :=
    (Submodule.Quotient.restrictScalarsEquiv k D).finrank_eq
  obtain ⟨a, ha, ha0⟩ := (Submodule.ne_bot_iff _).1 hD
  have h3 : 0 < finrank k (D.restrictScalars k) :=
    Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨a, ha⟩, fun h => ha0 (congrArg Subtype.val h)⟩
  omega

variable {V V' : Type u} [AddCommGroup V] [Module k V]
  [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V]
  [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) V]
  [AddCommGroup V'] [Module k V'] [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V']
  [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) V']

omit [Unique I] in
/-- The direct sum of two modules of type 1 is of type 1. -/
theorem isTypeOne_prod
    (hV : RestrictedUq.IsTypeOne
      (Algebra.lsmul k k V : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V))
    (hV' : RestrictedUq.IsTypeOne
      (Algebra.lsmul k k V' : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V')) :
    RestrictedUq.IsTypeOne (Algebra.lsmul k k (V × V') :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k (V × V')) := by
  have e : (Algebra.lsmul k k (V × V') :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k (V × V')) =
      Hopf.prodRep (Algebra.lsmul k k V) (Algebra.lsmul k k V') :=
    AlgHom.ext fun a => LinearMap.ext fun p => Prod.ext rfl rfl
  rw [e]
  exact RestrictedUq.IsTypeOne.prod hV hV'

end Summand

end Tilting
