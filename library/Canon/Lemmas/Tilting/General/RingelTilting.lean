/-
From Ringel's module to a tilting module with a given highest weight.
-/
import Canon.Lemmas.Tilting.General.ExtensionDual
import Canon.Tilting.Category

/-!
# A tilting module with a given highest weight from Ringel's module

Let `U` be the restricted quantum group of a Cartan datum of finite type at a unit `ζ` of a
field `k` of characteristic zero, and let `x` be a weight.  Ringel's construction gives a
finite-dimensional module `M` of type 1 with a Weyl filtration, whose weights lie below `x`, in
which `x` has multiplicity one, and by which all extensions of Weyl modules split.  By the
transposition of extensions (`Tilting.ExtensionsSplit.dual`) all extensions of the dual of `M`
by duals of Weyl modules split, so by Donkin's criterion the dual of `M` has a Weyl filtration,
that is, `M` has a dual Weyl filtration: `M` is a tilting module.

* `Tilting.exists_isTilting_greatest_of`: this step, with Donkin's criterion and the existence
  of Ringel's module as hypotheses.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

namespace Tilting

open QuantumGroup

universe u

variable {I : Type*} [Fintype I] (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k]
  (ζ : kˣ)

/-- If Donkin's criterion holds (a finite-dimensional module of type 1 all of whose extensions
by duals of Weyl modules split has a Weyl filtration), then a finite-dimensional module of
type 1 with a Weyl filtration, with weights below `x`, in which `x` has multiplicity one and by
which all extensions of Weyl modules split, is a tilting module with these weights. -/
theorem exists_isTilting_greatest_of (hC : C.IsFiniteType)
    (hT7 : ∀ (M : Type u) [AddCommGroup M] [Module k M]
      [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) M]
      [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) M] [Module.Finite k M],
      RestrictedUq.IsTypeOne (Algebra.lsmul k k M :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k M) →
      (∀ z : I → ℤ, C.IsDominant z → ExtensionsSplit.{u} C ζ M (DualWeylModule C k ζ z)) →
      HasWeylFiltration C k ζ M)
    {x : I → ℤ}
    (h82 : ∃ M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ),
      letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) M.V :=
        Module.compHom M.V M.ρ.toRingHom
      RestrictedUq.IsTypeOne M.ρ ∧ HasWeylFiltration C k ζ M.V ∧
      Module.finrank k (RestrictedUq.weightSpace M.ρ x) = 1 ∧
      (∀ y : I → ℤ, RestrictedUq.weightSpace M.ρ y ≠ ⊥ →
        x - y ∈ AddSubmonoid.closure (Set.range C.simpleRoot)) ∧
      ∀ z : I → ℤ, C.IsDominant z → ExtensionsSplit.{u} C ζ (WeylModule C k ζ z) M.V) :
    ∃ M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ), isTilting C ζ M ∧
      Module.finrank k (RestrictedUq.weightSpace M.ρ x) = 1 ∧
      ∀ y : I → ℤ, RestrictedUq.weightSpace M.ρ y ≠ ⊥ →
        x - y ∈ AddSubmonoid.closure (Set.range C.simpleRoot) := by
  obtain ⟨M, h1, hW, hx, hy, hE⟩ := h82
  let _ : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) M.V :=
    Module.compHom M.V M.ρ.toRingHom
  have tM : IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) M.V :=
    ⟨fun c a v => show M.ρ (c • a) v = c • M.ρ a v by rw [map_smul, LinearMap.smul_apply]⟩
  refine ⟨M, ⟨h1, hW, ?_⟩, hx, hy⟩
  -- the dual of `M`
  let _ : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) (Module.Dual k M.V) :=
    dualModule k (RestrictedUq (RootDatum.rootLattice C) k ζ) M.V
  have tD : IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) (Module.Dual k M.V) :=
    isScalarTower_dualModule k _ M.V
  have h1' : RestrictedUq.IsTypeOne (Algebra.lsmul k k M.V :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k M.V) := h1
  have hD1 : RestrictedUq.IsTypeOne (Algebra.lsmul k k (Module.Dual k M.V) :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k (Module.Dual k M.V)) :=
    RestrictedUq.IsTypeOne.dualRep h1'
  have hDW : HasWeylFiltration C k ζ (Module.Dual k M.V) :=
    hT7 (Module.Dual k M.V) hD1 fun z hz => ExtensionsSplit.dual hC (hE z hz)
  exact (hasDualWeylFiltration_iff_hasWeylFiltration_dualRep C ζ M.ρ hC).2 hDW

end Tilting
