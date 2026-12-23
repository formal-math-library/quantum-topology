/-
The traces of `K_α` and of its inverse agree on the endomorphisms of the finite-dimensional
representations of a restricted quantum group; for quantum `sl₂` the pivotal structure of
`K_{2ρ}` is spherical.
-/
import Canon.Lemmas.QuantumGroup.RestrictedRelations
import Canon.Lemmas.QuantumGroup.RestrictedHopf
import Canon.Lemmas.QuantumGroup.NaturalModule
import Canon.Lemmas.Hopf.FDRepPivotal
import Canon.Lemmas.Tilting.PivotalElement

/-!
# The traces of `K_α` and of its inverse

Let `U` be the restricted quantum group of the root lattice datum of a Cartan datum, at a unit
`ζ` of a field.  For a simple root `α_i` the difference `K_{α_i} - K_{-α_i}` is a multiple of
the commutator of `E_i` and `F_i`, so for every endomorphism `f` of a finite-dimensional
representation the traces of `K_{α_i} ∘ f` and of `K_{-α_i} ∘ f` agree
(`Tilting.trace_K_root_comp_eq`).  For quantum `sl₂`, where `2ρ` is the simple root, the
quantum traces at `K_{2ρ}` and at its inverse therefore agree
(`Tilting.quantumTrace_K_twoRho_typeA_one`), and the pivotal structure that `K_{2ρ}` gives to
the finite-dimensional representations is spherical (`Tilting.isSpherical_typeA_one`).
-/

namespace Tilting

open QuantumGroup CategoryTheory

section General

variable {I : Type*} (C : CartanDatum I) {k : Type*} [Field k] (ζ : kˣ)

/-- For every endomorphism `f` of a finite-dimensional representation of the restricted quantum
group, and every simple root `α_i`, the traces of `K_{α_i} ∘ f` and of `K_{-α_i} ∘ f` agree:
their difference is a multiple of the trace of `(E_i F_i - F_i E_i) ∘ f`, which vanishes
because `f` commutes with `F_i`. -/
theorem trace_K_root_comp_eq (i : I)
    (M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)) (f : M ⟶ M) :
    LinearMap.trace k M.V (M.ρ (RestrictedUq.K (RootDatum.rootLattice C) k ζ
        ((RootDatum.rootLattice C).root i)) ∘ₗ f.1) =
      LinearMap.trace k M.V (M.ρ (RestrictedUq.K (RootDatum.rootLattice C) k ζ
        (-(RootDatum.rootLattice C).root i)) ∘ₗ f.1) := by
  have h1 := RestrictedUq.sub_inv_smul_kBinomial_one (RootDatum.rootLattice C) k ζ i 0
  rw [neg_zero, zpow_zero, Units.val_one, one_smul, one_smul, ← RestrictedUq.E_mul_F_sub] at h1
  have h2 := congrArg (fun a => LinearMap.trace k M.V (M.ρ a ∘ₗ f.1)) h1
  simp only [map_smul, map_sub, map_mul, LinearMap.smul_comp, LinearMap.sub_comp] at h2
  have h3 : LinearMap.trace k M.V
        ((M.ρ (RestrictedUq.F (RootDatum.rootLattice C) k ζ i 1) *
          M.ρ (RestrictedUq.E (RootDatum.rootLattice C) k ζ i 1)) ∘ₗ f.1) =
      LinearMap.trace k M.V
        ((M.ρ (RestrictedUq.E (RootDatum.rootLattice C) k ζ i 1) *
          M.ρ (RestrictedUq.F (RootDatum.rootLattice C) k ζ i 1)) ∘ₗ f.1) := by
    rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.comp_assoc,
      LinearMap.trace_comp_comm', LinearMap.comp_assoc, f.2, ← LinearMap.comp_assoc]
  rw [h3, sub_self, smul_zero] at h2
  exact sub_eq_zero.1 h2.symm

end General

section TypeAOne

variable {k : Type*} [Field k] [Algebra ℚ k] (ζ : kˣ)

/-- The Cartan datum of type `A₁` is of finite type. -/
theorem isFiniteType_typeA_one : (CartanDatum.typeA 1).IsFiniteType := by
  intro β hβ
  have h0 : β 0 ≠ 0 := fun h => hβ (funext fun i => by fin_cases i; exact h)
  have e : (CartanDatum.typeA 1).rootNorm β = 2 * β 0 ^ 2 := by
    have e1 : (CartanDatum.typeA 1).cartan 0 0 = 2 := by decide
    have e2 : ((CartanDatum.typeA 1).d 0 : ℤ) = 1 := rfl
    simp only [CartanDatum.rootNorm, CartanDatum.form, CartanDatum.toWeight,
      CartanDatum.simpleRoot, Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul, e1, e2]
    ring
  rw [e]
  positivity

/-- For quantum `sl₂` the quantum traces at `K_{2ρ}` and at its inverse agree on the
endomorphisms of every finite-dimensional representation. -/
theorem quantumTrace_K_twoRho_typeA_one
    (M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) k ζ))
    (f : M ⟶ M) :
    Hopf.quantumTraceB M.ρ (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) k ζ
        (CartanDatum.typeA 1).twoRho) f.1 =
      Hopf.quantumTraceB M.ρ (HopfAlgebra.antipode k
        (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) k ζ
          (CartanDatum.typeA 1).twoRho)) f.1 := by
  rw [RestrictedUq.antipode_K, CartanDatum.twoRho_typeA_one]
  exact trace_K_root_comp_eq (CartanDatum.typeA 1) ζ 0 M f

/-- For quantum `sl₂` the pivotal structure that `K_{2ρ}` gives to the finite-dimensional
representations of the restricted quantum group is spherical. -/
theorem isSpherical_typeA_one
    (hg : Hopf.IsPivotalElem k (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) k ζ
      (CartanDatum.typeA 1).twoRho)) :
    @IsSpherical (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) k ζ))
      _ _ _ (Hopf.FDRep.pivotalCategory hg) :=
  (Hopf.FDRep.isSpherical_iff hg).2 fun M f => quantumTrace_K_twoRho_typeA_one ζ M f

/-- The Cartan datum of type `A₁` is of finite type, as a fact for instance arguments. -/
instance fact_isFiniteType_typeA_one : Fact (CartanDatum.typeA 1).IsFiniteType :=
  ⟨isFiniteType_typeA_one⟩

end TypeAOne

end Tilting
