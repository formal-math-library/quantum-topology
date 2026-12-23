/-
The Verma modules of the restricted quantum group at the generic parameter.
-/
import Canon.Lemmas.QuantumGroup.RestrictedCharacter
import Canon.Lemmas.QuantumGroup.RestrictedVerma
import Canon.Lemmas.Tilting.GenericVerma

/-!
# Verma modules at the generic parameter

The library has two Verma modules of highest weight `x`: `QuantumGroup.VermaModuleB`, over the
quantum group given by generators and relations at a parameter of a field, and
`QuantumGroup.RestrictedUq.VermaModule`, over the base change of Lusztig's integral form to a ring
with a chosen unit.  At the generic parameter, the unit `X` of the field `ℚ(X)`, they are the same
module.

* `SharedLemmasB.VermaGeneric.ofUq_surjective`: when no quantum factorial vanishes, the generators
  `E_i`, `F_i` and `K_μ` generate the restricted quantum group over a field.
* `SharedLemmasB.VermaGeneric.exists_linearEquiv_vermaModule`: the isomorphism of the two Verma
  modules.
-/

namespace SharedLemmasB.VermaGeneric

open QuantumGroup TensorProduct

section Surjective

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ)
  (k : Type*) [Field k] (ζ : kˣ)
  (hζ : ∀ i, ((ζ ^ C.d i : kˣ) : k) - (((ζ ^ C.d i)⁻¹ : kˣ) : k) ≠ 0)

/-- Over a field in which no quantum factorial at the parameters `ζ ^ d i` vanishes, the divided
powers are multiples of powers, so the quantum group given by generators and relations maps onto
the restricted quantum group. -/
theorem ofUq_surjective (h : ∀ i n, qFactorial (ζ ^ C.d i) n ≠ 0) :
    Function.Surjective (RestrictedUq.ofUq R k ζ hζ) := by
  rw [← AlgHom.range_eq_top, eq_top_iff, ← RestrictedUq.adjoin_generators R k ζ]
  refine Algebra.adjoin_le ?_
  rintro _ ((⟨p, rfl⟩ | ⟨p, rfl⟩) | ⟨μ, rfl⟩)
  · change RestrictedUq.E R k ζ p.1 p.2 ∈ (RestrictedUq.ofUq R k ζ hζ).range
    rw [RestrictedUq.E_eq_dividedPower R k ζ p.1 p.2 (h p.1 p.2).isUnit,
      ← RestrictedUq.ofUq_E R k ζ hζ]
    exact Subalgebra.smul_mem _ (Subalgebra.pow_mem _ (AlgHom.mem_range_self _ _) _) _
  · change RestrictedUq.F R k ζ p.1 p.2 ∈ (RestrictedUq.ofUq R k ζ hζ).range
    rw [RestrictedUq.F_eq_dividedPower R k ζ p.1 p.2 (h p.1 p.2).isUnit,
      ← RestrictedUq.ofUq_F R k ζ hζ]
    exact Subalgebra.smul_mem _ (Subalgebra.pow_mem _ (AlgHom.mem_range_self _ _) _) _
  · exact ⟨Uq.K k ζ R μ, RestrictedUq.ofUq_K R k ζ hζ μ⟩

end Surjective

open Tilting

variable {I : Type*} (C : CartanDatum I) (x : I → ℤ)

/-- The map `b ⊗ w ↦ b • w` from the lattice of the generic Verma module, extended to `ℚ(X)`, to
the Verma module is linear. -/
theorem fiber_smul (r : RatFunc ℚ)
    (w : GenericVerma.Carrier C x (RatFunc ℚ) (genericParameter ℚ)) :
    GenericVerma.fiber C x (r • w) = r • GenericVerma.fiber C x w := by
  have h : (GenericVerma.fiber C x).comp (DistribSMul.toAddMonoidHom _ r) =
      (DistribSMul.toAddMonoidHom _ r).comp (GenericVerma.fiber C x) := by
    let _ : Module (laurentSubalgebra ℤ ℚ) (RatFunc ℚ) :=
      (specializationAlgebra (RatFunc ℚ) (genericParameter ℚ)).toModule
    refine AddMonoidHom.ext fun w => ?_
    refine TensorProduct.induction_on w ?_ (fun b m => mul_smul r b _) fun a b ha hb => ?_
    · exact (map_zero _).trans (map_zero _).symm
    · exact (map_add _ a b).trans ((congrArg₂ (· + ·) ha hb).trans (map_add _ a b).symm)
  exact DFunLike.congr_fun h w

/-- The map `b ⊗ w ↦ b • w` from the extended lattice to the Verma module carries the action of
the restricted quantum group to the action of the quantum group. -/
theorem fiber_ofUq_smul (u : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))
    (w : GenericVerma.Carrier C x (RatFunc ℚ) (genericParameter ℚ)) :
    GenericVerma.fiber C x (RestrictedUq.ofUq (RootDatum.rootLattice C) (RatFunc ℚ)
        (genericParameter ℚ) (fun i => genericParameter_pow_sub_inv_ne_zero ℚ (C.d_pos i).ne') u •
          w) = u • GenericVerma.fiber C x w := by
  have key := fun u : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C) =>
    fiberMap_baseChangeAction_one_tmul
      (algB := specializationAlgebra (RatFunc ℚ) (genericParameter ℚ))
      (v := GenericVerma.genericVector C x) (RatFunc ℚ) (RingHom.id (RatFunc ℚ))
      algebraMap_specialization_genericParameter u
  induction u using Uq.induction_on generalizing w with
  | algebraMap r => rw [AlgHom.commutes, algebraMap_smul, algebraMap_smul, fiber_smul]
  | E i =>
    rw [RestrictedUq.ofUq_E]
    exact (key _ w).trans (congrArg (· • _) (dividedPower_one _ _))
  | F i => rw [RestrictedUq.ofUq_F, GenericVerma.fiber_F_smul, dividedPower_one]
  | K μ =>
    rw [RestrictedUq.ofUq_K]
    exact key _ w
  | add a b ha hb => rw [map_add, add_smul, map_add, ha, hb, add_smul]
  | mul a b ha hb => rw [map_mul, ← smul_smul, ha, hb, smul_smul]

/-- **The two Verma modules agree at the generic parameter.**  Over `ℚ(X)` with `q = X`, the Verma
module of highest weight `x` of the quantum group given by generators and relations is the Verma
module of the restricted quantum group: the canonical generators correspond, and `E_i`, `F_i`
and `K_μ` act as the first divided powers `E_i^(1)`, `F_i^(1)` and as `K_μ`. -/
theorem exists_linearEquiv_vermaModule :
    ∃ e : VermaModuleB (genericParameter ℚ) (RootDatum.rootLattice C) (C.weight x) ≃ₗ[RatFunc ℚ]
        RestrictedUq.VermaModule C (RatFunc ℚ) (genericParameter ℚ) x,
      e (vermaVac _ _ _) = RestrictedUq.VermaModule.vector C _ _ x ∧
      (∀ i m, e (Uq.E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i • m) =
        RestrictedUq.E (RootDatum.rootLattice C) (RatFunc ℚ) (genericParameter ℚ) i 1 • e m) ∧
      (∀ i m, e (Uq.F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i • m) =
        RestrictedUq.F (RootDatum.rootLattice C) (RatFunc ℚ) (genericParameter ℚ) i 1 • e m) ∧
      ∀ μ m, e (Uq.K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) μ • m) =
        RestrictedUq.K (RootDatum.rootLattice C) (RatFunc ℚ) (genericParameter ℚ) μ • e m := by
  let φ := RestrictedUq.ofUq (RootDatum.rootLattice C) (RatFunc ℚ) (genericParameter ℚ)
    (fun i => genericParameter_pow_sub_inv_ne_zero ℚ (C.d_pos i).ne')
  have hφ : Function.Surjective φ := ofUq_surjective _ _ _ _ fun i n =>
    qFactorial_genericParameter_pow_ne_zero ℚ (C.d_pos i).ne' n
  let _ : Module (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))
      (RestrictedUq.VermaModule C (RatFunc ℚ) (genericParameter ℚ) x) :=
    Module.compHom _ φ.toRingHom
  have hsmul : ∀ (u : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))
      (m : RestrictedUq.VermaModule C (RatFunc ℚ) (genericParameter ℚ) x), u • m = φ u • m :=
    fun _ _ => rfl
  have : IsScalarTower (RatFunc ℚ)
      (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))
      (RestrictedUq.VermaModule C (RatFunc ℚ) (genericParameter ℚ) x) :=
    IsScalarTower.of_algebraMap_smul fun r m => by
      rw [hsmul, AlgHom.commutes, algebraMap_smul]
  let f := VermaModuleB.lift (genericParameter ℚ) (RootDatum.rootLattice C) (C.weight x)
    (RestrictedUq.VermaModule.vector C (RatFunc ℚ) (genericParameter ℚ) x)
    (fun i => by
      rw [hsmul, RestrictedUq.ofUq_E]
      exact RestrictedUq.VermaModule.E_smul_vector C _ _ x i one_ne_zero)
    (fun μ => by
      rw [hsmul, RestrictedUq.ofUq_K]
      exact RestrictedUq.VermaModule.K_smul_vector C _ _ x μ)
  have hf : f (vermaVac _ _ _) = RestrictedUq.VermaModule.vector C _ _ x :=
    VermaModuleB.lift_vermaVac
  let g : RestrictedUq.VermaModule C (RatFunc ℚ) (genericParameter ℚ) x →
      VermaModuleB (genericParameter ℚ) (RootDatum.rootLattice C) (C.weight x) := fun m =>
    GenericVerma.fiber C x (RestrictedUq.VermaModule.lift
      (GenericVerma.vector C x (RatFunc ℚ) (genericParameter ℚ))
      (fun i _ hr => GenericVerma.E_smul_vector C x _ _ i hr)
      (GenericVerma.K_smul_vector C x _ _) (GenericVerma.kBinomial_smul_vector C x _ _) m)
  have hg : Function.LeftInverse g f := by
    intro m
    obtain ⟨u, rfl⟩ := Submodule.mem_span_singleton.1
      ((span_vermaVac (genericParameter ℚ) (RootDatum.rootLattice C) (C.weight x)).ge
        (Submodule.mem_top (x := m)))
    change GenericVerma.fiber C x _ = _
    rw [map_smul f, hf, hsmul, map_smul, RestrictedUq.VermaModule.lift_vector]
    exact (fiber_ofUq_smul C x u _).trans (congrArg (u • ·) (GenericVerma.fiber_vector C x))
  have hs : Function.Surjective f := by
    intro m
    obtain ⟨w, rfl⟩ := RestrictedUq.VermaModule.exists_smul_vector_eq C _ _ x m
    obtain ⟨u, rfl⟩ := hφ w
    exact ⟨u • vermaVac _ _ _, by rw [map_smul f, hf, hsmul]⟩
  refine ⟨LinearEquiv.ofBijective (f.restrictScalars (RatFunc ℚ)) ⟨hg.injective, hs⟩, hf,
    fun i m => ?_, fun i m => ?_, fun μ m => ?_⟩
  · exact (map_smul f _ m).trans (by rw [hsmul, RestrictedUq.ofUq_E]; rfl)
  · exact (map_smul f _ m).trans (by rw [hsmul, RestrictedUq.ofUq_F]; rfl)
  · exact (map_smul f _ m).trans (by rw [hsmul, RestrictedUq.ofUq_K]; rfl)

end SharedLemmasB.VermaGeneric
