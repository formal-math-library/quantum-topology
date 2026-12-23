/-
Weyl modules of the restricted quantum group: the kernel and uniqueness.
-/
import Canon.QuantumGroup.RestrictedWeyl
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Lemmas on Weyl modules as universal finite quotients

Let `M` be the Verma module of highest weight `x` of the restricted quantum group `U` at a unit
`ζ` of a commutative ring `B`, and let `π : M → Δ` be a homomorphism of `U`-modules.

* `isWeylModule_iff_ker_le`: `π` is a Weyl module exactly when it is onto, `Δ` is finitely
  generated over `B`, and the kernel of `π` lies in every submodule of `M` whose quotient is
  finitely generated over `B`.
* `IsWeylModule.existsUnique_comp_eq'`: the factorisation property for quotients in any
  universe.
* `IsWeylModule.ker_eq`, `IsWeylModule.existsUnique_linearEquiv`: two Weyl modules of the same
  highest weight have the same kernel, and are isomorphic by exactly one isomorphism under `M`.
-/

namespace QuantumGroup

namespace RestrictedUq

universe u v w w'

variable {I : Type u} {C : CartanDatum I} {B : Type v} [CommRing B] {ζ : Bˣ} {x : I → ℤ}
variable {Δ : Type w} [AddCommGroup Δ] [Module B Δ]
  [Module (RestrictedUq (RootDatum.rootLattice C) B ζ) Δ]
  [IsScalarTower B (RestrictedUq (RootDatum.rootLattice C) B ζ) Δ]
  {π : VermaModule C B ζ x →ₗ[RestrictedUq (RootDatum.rootLattice C) B ζ] Δ}
variable {V : Type w'} [AddCommGroup V] [Module B V]
  [Module (RestrictedUq (RootDatum.rootLattice C) B ζ) V]
  [IsScalarTower B (RestrictedUq (RootDatum.rootLattice C) B ζ) V]

omit [Module B Δ] [IsScalarTower B (RestrictedUq (RootDatum.rootLattice C) B ζ) Δ] [Module B V]
  [IsScalarTower B (RestrictedUq (RootDatum.rootLattice C) B ζ) V] in
/-- A homomorphism out of the Verma module factors, in exactly one way, through a surjection
whose kernel it kills. -/
theorem existsUnique_comp_eq_of_ker_le (hπ : Function.Surjective π)
    (p : VermaModule C B ζ x →ₗ[RestrictedUq (RootDatum.rootLattice C) B ζ] V)
    (hle : LinearMap.ker π ≤ LinearMap.ker p) :
    ∃! f : Δ →ₗ[RestrictedUq (RootDatum.rootLattice C) B ζ] V, f ∘ₗ π = p := by
  refine ⟨(LinearMap.ker π).liftQ p hle ∘ₗ (π.quotKerEquivOfSurjective hπ).symm.toLinearMap,
    LinearMap.ext fun m => ?_, fun g hg => LinearMap.ext fun d => ?_⟩
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]
  · obtain ⟨m, rfl⟩ := hπ d
    have h1 : g (π m) = p m := LinearMap.congr_fun hg m
    rw [h1, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]

/-- The quotient of the Verma module by the kernel of a surjection onto a module that is
finitely generated over the base ring is finitely generated over the base ring. -/
theorem finite_quotient_ker
    (p : VermaModule C B ζ x →ₗ[RestrictedUq (RootDatum.rootLattice C) B ζ] V)
    (hp : Function.Surjective p) (hV : Module.Finite B V) :
    Module.Finite B (VermaModule C B ζ x ⧸ LinearMap.ker p) :=
  Module.Finite.of_surjective
    ((p.quotKerEquivOfSurjective hp).symm.toLinearMap.restrictScalars B)
    (p.quotKerEquivOfSurjective hp).symm.surjective

namespace IsWeylModule

/-- The kernel of a Weyl module lies in every submodule of the Verma module whose quotient is
finitely generated over the base ring. -/
theorem ker_le (h : IsWeylModule C B ζ x π)
    (N : Submodule (RestrictedUq (RootDatum.rootLattice C) B ζ) (VermaModule C B ζ x))
    (hN : Module.Finite B (VermaModule C B ζ x ⧸ N)) : LinearMap.ker π ≤ N := by
  obtain ⟨f, hf, -⟩ := h.existsUnique_comp_eq (VermaModule C B ζ x ⧸ N) N.mkQ
    (Submodule.mkQ_surjective N) hN
  intro m hm
  have h1 := LinearMap.congr_fun hf m
  rw [LinearMap.comp_apply, LinearMap.mem_ker.1 hm, map_zero] at h1
  exact (Submodule.Quotient.mk_eq_zero N).1 h1.symm

/-- The kernel of a Weyl module lies in the kernel of every surjection from the Verma module
onto a module that is finitely generated over the base ring. -/
theorem ker_le_ker (h : IsWeylModule C B ζ x π)
    (p : VermaModule C B ζ x →ₗ[RestrictedUq (RootDatum.rootLattice C) B ζ] V)
    (hp : Function.Surjective p) (hV : Module.Finite B V) :
    LinearMap.ker π ≤ LinearMap.ker p :=
  h.ker_le _ (finite_quotient_ker p hp hV)

/-- The factorisation property of a Weyl module, for quotients of the Verma module in any
universe. -/
theorem existsUnique_comp_eq' (h : IsWeylModule C B ζ x π)
    (p : VermaModule C B ζ x →ₗ[RestrictedUq (RootDatum.rootLattice C) B ζ] V)
    (hp : Function.Surjective p) (hV : Module.Finite B V) :
    ∃! f : Δ →ₗ[RestrictedUq (RootDatum.rootLattice C) B ζ] V, f ∘ₗ π = p :=
  existsUnique_comp_eq_of_ker_le h.surjective p (h.ker_le_ker p hp hV)

end IsWeylModule

/-- A homomorphism `π` from the Verma module is a Weyl module exactly when it is onto a module
that is finitely generated over the base ring and its kernel lies in every submodule of the
Verma module whose quotient is finitely generated over the base ring. -/
theorem isWeylModule_iff_ker_le :
    IsWeylModule C B ζ x π ↔ Function.Surjective π ∧ Module.Finite B Δ ∧
      ∀ N : Submodule (RestrictedUq (RootDatum.rootLattice C) B ζ) (VermaModule C B ζ x),
        Module.Finite B (VermaModule C B ζ x ⧸ N) → LinearMap.ker π ≤ N :=
  ⟨fun h => ⟨h.surjective, h.finite, h.ker_le⟩, fun h =>
    ⟨h.1, h.2.1, fun _ _ _ _ _ p hp hV =>
      existsUnique_comp_eq_of_ker_le h.1 p (h.2.2 _ (finite_quotient_ker p hp hV))⟩⟩

namespace IsWeylModule

variable {Δ' : Type w'} [AddCommGroup Δ'] [Module B Δ']
  [Module (RestrictedUq (RootDatum.rootLattice C) B ζ) Δ']
  [IsScalarTower B (RestrictedUq (RootDatum.rootLattice C) B ζ) Δ']
  {π' : VermaModule C B ζ x →ₗ[RestrictedUq (RootDatum.rootLattice C) B ζ] Δ'}

/-- Two Weyl modules of the same highest weight have the same kernel in the Verma module. -/
theorem ker_eq (h : IsWeylModule C B ζ x π) (h' : IsWeylModule C B ζ x π') :
    LinearMap.ker π = LinearMap.ker π' :=
  le_antisymm (h.ker_le_ker π' h'.surjective h'.finite) (h'.ker_le_ker π h.surjective h.finite)

/-- Two Weyl modules of the same highest weight are isomorphic, by exactly one isomorphism
that commutes with the maps from the Verma module. -/
theorem existsUnique_linearEquiv (h : IsWeylModule C B ζ x π) (h' : IsWeylModule C B ζ x π') :
    ∃! e : Δ ≃ₗ[RestrictedUq (RootDatum.rootLattice C) B ζ] Δ', e.toLinearMap ∘ₗ π = π' := by
  refine ⟨(π.quotKerEquivOfSurjective h.surjective).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (h.ker_eq h') ≪≫ₗ π'.quotKerEquivOfSurjective h'.surjective,
    LinearMap.ext fun m => ?_, fun e he => LinearEquiv.ext fun d => ?_⟩
  · rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
      LinearEquiv.trans_apply, LinearMap.quotKerEquivOfSurjective_symm_apply,
      Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]
  · obtain ⟨m, rfl⟩ := h.surjective d
    have h1 := LinearMap.congr_fun he m
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1
    rw [h1, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
      LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.quotEquivOfEq_mk,
      LinearMap.quotKerEquivOfSurjective_apply_mk]

end IsWeylModule

end RestrictedUq

end QuantumGroup
