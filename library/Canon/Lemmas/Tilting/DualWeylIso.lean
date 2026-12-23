/-
Dual Weyl filtrations of isomorphic representations.
-/
import Canon.Lemmas.Tilting.Representation
import Canon.Tilting.Basic
import Mathlib.Tactic

/-!
# Dual Weyl filtrations of isomorphic representations
-/

namespace Tilting

open QuantumGroup CategoryTheory

universe u

variable {I : Type*} (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k] (ζ : kˣ)

/-- A representation isomorphic to one with a dual Weyl filtration has a dual Weyl
filtration. -/
theorem hasDualWeylFiltration_of_iso
    {M N : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)} (e : M ≅ N)
    (h : letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) M.V :=
        Module.compHom M.V M.ρ.toRingHom
      HasDualWeylFiltration C k ζ M.V) :
    letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) N.V :=
      Module.compHom N.V N.ρ.toRingHom
    HasDualWeylFiltration C k ζ N.V := by
  let _ : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) M.V :=
    Module.compHom M.V M.ρ.toRingHom
  let _ : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) N.V :=
    Module.compHom N.V N.ρ.toRingHom
  exact HasFiltration.of_linearEquiv (Hopf.FDRep.isRepHom_linearEquivOfIso e).toLinearEquiv h

end Tilting
