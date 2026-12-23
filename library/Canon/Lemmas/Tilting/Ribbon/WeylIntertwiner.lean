/-
Linear maps out of a Weyl module that commute with the divided powers of the `F_i`.
-/
import Canon.Lemmas.Tilting.Ribbon.HighestWeightRestricted
import Canon.Hopf.Representation

/-!
# Maps out of Weyl modules that commute with the lowering operators

Let `W` be the Weyl module of highest weight `x` of the restricted quantum group at a unit `ζ`
of a commutative ring `B`, with generator `η`, and let `h : W → V` be a linear map to a module
`ρ` that commutes with all divided powers `F_i^(r)`.  If `h η` is a vector of weight `x` that
the divided powers `E_i^(r)`, `r ≠ 0`, kill, then `h` is a homomorphism of modules
(`Tilting.WeylModule.isRepHom_of_forall_F_apply`).

The integral form `U_A` acts on highest weight vectors of weight `x` through its negative part,
by an element that depends on the weight only (`QuantumGroup.RestrictedUq.
exists_sub_mem_highestWeightIdeal`); so `h (u η) = u (h η)` for all `u`, and `W` is generated
by `η`.
-/

namespace Tilting

open QuantumGroup TensorProduct

namespace WeylModule

variable {I : Type*} (C : CartanDatum I) {B : Type*} [CommRing B] (ζ : Bˣ) {x : I → ℤ}
  {V : Type*} [AddCommGroup V] [Module B V]
  {ρ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B V}

/-- A linear map `h` from the Weyl module `W(x)` to a module `ρ` of the restricted quantum group
that commutes with the divided powers `F_i^(r)` and sends the generator to a vector of weight
`x` killed by the divided powers `E_i^(r)`, `r ≠ 0`, is a homomorphism of modules. -/
theorem isRepHom_of_forall_F_apply {h : WeylModule C B ζ x →ₗ[B] V}
    (hv : h (highestWeightVector C B ζ x) ∈ RestrictedUq.weightSpace ρ x)
    (hE : ∀ i (r : ℕ), r ≠ 0 →
      ρ (RestrictedUq.E (RootDatum.rootLattice C) B ζ i r) (h (highestWeightVector C B ζ x)) = 0)
    (hF : ∀ i (r : ℕ) (w : WeylModule C B ζ x),
      h (action C B ζ x (RestrictedUq.F (RootDatum.rootLattice C) B ζ i r) w) =
        ρ (RestrictedUq.F (RootDatum.rootLattice C) B ζ i r) (h w)) :
    Hopf.IsRepHom (action C B ζ x) ρ h := by
  have hneg : Uq.lusztigFormNeg ℤ ℚ (RootDatum.rootLattice C) ≤
      Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C) :=
    Algebra.adjoin_mono fun x hx => Or.inl (Or.inr hx)
  -- `h` commutes with the negative part of the integral form
  have step1 : ∀ (z : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))
      (_ : z ∈ Uq.lusztigFormNeg ℤ ℚ (RootDatum.rootLattice C))
      (hz' : z ∈ Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) (w : WeylModule C B ζ x),
      h (action C B ζ x (RestrictedUq.ofLusztigForm (RootDatum.rootLattice C) B ζ ⟨z, hz'⟩) w) =
        ρ (RestrictedUq.ofLusztigForm (RootDatum.rootLattice C) B ζ ⟨z, hz'⟩) (h w) := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨i, n, rfl⟩ := hz
      intro hz' w
      exact hF i n w
    | algebraMap a =>
      intro hz' w
      have e : (⟨_, hz'⟩ : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) =
          algebraMap (laurentSubalgebra ℤ ℚ) (Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) a :=
        Subtype.ext rfl
      rw [e, RestrictedUq.ofLusztigForm_algebraMap, AlgHom.commutes, AlgHom.commutes,
        Module.algebraMap_end_apply, Module.algebraMap_end_apply, map_smul]
    | add z z' hz hz' ihz ihz' =>
      intro hzz' w
      have e : (⟨z + z', hzz'⟩ : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) =
          ⟨z, hneg hz⟩ + ⟨z', hneg hz'⟩ := Subtype.ext rfl
      rw [e, map_add, map_add, LinearMap.add_apply, map_add, map_add, LinearMap.add_apply, ihz,
        ihz']
    | mul z z' hz hz' ihz ihz' =>
      intro hzz' w
      have e : (⟨z * z', hzz'⟩ : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) =
          ⟨z, hneg hz⟩ * ⟨z', hneg hz'⟩ := Subtype.ext rfl
      rw [e, map_mul, map_mul, Module.End.mul_apply, map_mul, Module.End.mul_apply, ihz, ihz']
  -- on the generator, `h` commutes with the integral form
  have step2 : ∀ u : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C),
      h (action C B ζ x (RestrictedUq.ofLusztigForm (RootDatum.rootLattice C) B ζ u)
        (highestWeightVector C B ζ x)) =
      ρ (RestrictedUq.ofLusztigForm (RootDatum.rootLattice C) B ζ u)
        (h (highestWeightVector C B ζ x)) := by
    intro u
    obtain ⟨y, hy, hJ⟩ := RestrictedUq.exists_sub_mem_highestWeightIdeal C x u
    rw [RestrictedUq.ofLusztigForm_apply_eq_of_sub_mem_highestWeightIdeal
        (highestWeightVector_mem_weightSpace C B ζ x)
        (fun i r hr => E_smul_highestWeightVector C B ζ x i hr) hJ,
      RestrictedUq.ofLusztigForm_apply_eq_of_sub_mem_highestWeightIdeal hv hE hJ]
    exact step1 y hy y.2 _
  -- on the generator, `h` commutes with the restricted quantum group
  let S : Submodule B (RestrictedUq (RootDatum.rootLattice C) B ζ) :=
    { carrier := {a | h (action C B ζ x a (highestWeightVector C B ζ x)) =
        ρ a (h (highestWeightVector C B ζ x))}
      add_mem' := fun {a b} ha hb => by
        change h (action C B ζ x (a + b) _) = ρ (a + b) _
        rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, ha, hb]
      zero_mem' := by
        change h (action C B ζ x 0 _) = ρ 0 _
        rw [map_zero, map_zero, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
      smul_mem' := fun c a ha => by
        change h (action C B ζ x (c • a) _) = ρ (c • a) _
        rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, ha] }
  have step3 : ∀ a : RestrictedUq (RootDatum.rootLattice C) B ζ, a ∈ S := by
    intro a
    let _ := specializationAlgebra B ζ
    refine TensorProduct.induction_on a S.zero_mem (fun b u => ?_)
      (fun a b ha hb => S.add_mem ha hb)
    have e : (b ⊗ₜ[laurentSubalgebra ℤ ℚ] u : RestrictedUq (RootDatum.rootLattice C) B ζ) =
        b • RestrictedUq.ofLusztigForm (RootDatum.rootLattice C) B ζ u := by
      change _ = b • ((1 : B) ⊗ₜ[laurentSubalgebra ℤ ℚ] u)
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [e]
    exact S.smul_mem b (step2 u)
  -- the Weyl module is generated by its highest weight vector
  intro a
  refine LinearMap.ext fun w => ?_
  have hw : w ∈ Submodule.span (RestrictedUq (RootDatum.rootLattice C) B ζ)
      {highestWeightVector C B ζ x} := by
    rw [span_highestWeightVector]
    exact Submodule.mem_top
  obtain ⟨a', rfl⟩ := Submodule.mem_span_singleton.mp hw
  have h1 : action C B ζ x a (a' • highestWeightVector C B ζ x) =
      action C B ζ x (a * a') (highestWeightVector C B ζ x) := by
    rw [map_mul, Module.End.mul_apply]
    rfl
  have h2 : h (a' • highestWeightVector C B ζ x) = ρ a' (h (highestWeightVector C B ζ x)) :=
    step3 a'
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h1, h2]
  exact (step3 (a * a')).trans (by rw [map_mul, Module.End.mul_apply])

end WeylModule

end Tilting
