/-
A module of the restricted quantum group at the generic parameter with a highest weight vector
of any weight: the lattice of the generic Verma module.
-/
import Canon.QuantumGroup.Restricted
import Canon.QuantumGroup.Verma
import Canon.QuantumGroup.WeightModule
import Canon.QuantumGroup.RestrictedWeight
import Canon.Lemmas.Tilting.IntegralLattice
import Canon.Lemmas.QuantumGroup.VermaLift

/-!
# The generic Verma module as a module of the restricted quantum group

Let `C` be a Cartan datum and `x : I → ℤ` a weight.  Over `ℚ(X)`, with `q = X`, the quantum
group of the root lattice datum has the Verma module of highest weight `x`, with generator
`v`.  The lattice `U_A v` that Lusztig's integral form over `A = ℤ[X, X⁻¹]` generates from `v`
has, for every commutative ring `B` and unit `ζ` of `B`, the base change `B ⊗_A (U_A v)` along
`X ↦ ζ`, a module over the restricted quantum group `U` at `ζ`.

* `Tilting.GenericVerma.Carrier C x B ζ`: this module; `Tilting.GenericVerma.vector C x B ζ`:
  its generator `1 ⊗ v`.
* `E_smul_vector`, `K_smul_vector`, `kBinomial_smul_vector`: the divided powers `E_i^(r)`,
  `r ≠ 0`, kill the generator, `K_μ` multiplies it by `ζ ^ (μ, x)` and `[K_i; c choose t]` by
  the Gaussian binomial coefficient `[x i + c choose t]`.
* `F_smul_vector_ne_zero`: at the generic parameter, `B = ℚ(X)` and `ζ = X`, in rank one, no
  divided power `F^(r)` kills the generator, whatever the weight.
-/

namespace Tilting

namespace GenericVerma

open QuantumGroup TensorProduct

variable {I : Type*} (C : CartanDatum I) (x : I → ℤ)

/-- The generator of the Verma module of highest weight `x` of the generic quantum group over
`ℚ(X)`. -/
noncomputable def genericVector :
    VermaModuleB (genericParameter ℚ) (RootDatum.rootLattice C) (C.weight x) :=
  vermaVac (genericParameter ℚ) (RootDatum.rootLattice C) (C.weight x)

/-- The action of the ring `ℤ[X, X⁻¹]` on the lattice `U_A v`. -/
noncomputable instance instModuleSpan :
    Module (laurentSubalgebra ℤ ℚ)
      ↥(Submodule.span (Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) {genericVector C x}) :=
  Module.compHom _ (algebraMap (laurentSubalgebra ℤ ℚ)
    (Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)))

/-- The action of `ℤ[X, X⁻¹]` on the lattice `U_A v` is compatible with the action of Lusztig's
integral form. -/
instance instIsScalarTowerSpan :
    IsScalarTower (laurentSubalgebra ℤ ℚ) (Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C))
      ↥(Submodule.span (Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) {genericVector C x}) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

variable (B : Type*) [CommRing B] (ζ : Bˣ)

/-- The base change `B ⊗_A (U_A v)` of the lattice of the generic Verma module of highest weight
`x`, along the ring homomorphism `A = ℤ[X, X⁻¹] → B` with `X ↦ ζ`. -/
def Carrier : Type _ :=
  letI := specializationAlgebra B ζ
  B ⊗[laurentSubalgebra ℤ ℚ]
    ↥(Submodule.span (Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) {genericVector C x})

/-- The additive group structure of the base change `Carrier C x B ζ`. -/
noncomputable instance instAddCommGroup : AddCommGroup (Carrier C x B ζ) := by
  delta Carrier; infer_instance

/-- The `B`-module structure of the base change `Carrier C x B ζ`. -/
noncomputable instance instModuleBase : Module B (Carrier C x B ζ) := by
  delta Carrier; infer_instance

/-- The action of the restricted quantum group at `ζ` on `B ⊗_A (U_A v)`. -/
noncomputable def action :
    RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B (Carrier C x B ζ) :=
  letI := specializationAlgebra B ζ
  (baseChangeAction (laurentSubalgebra ℤ ℚ) B
    (Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C))
    ↥(Submodule.span (Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) {genericVector C x}) :
    B ⊗[laurentSubalgebra ℤ ℚ] (Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) →ₐ[B]
      Module.End B (B ⊗[laurentSubalgebra ℤ ℚ]
        ↥(Submodule.span (Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) {genericVector C x})))

/-- The module structure of `Carrier C x B ζ` over the restricted quantum group at `ζ`, given by
`action C x B ζ`. -/
noncomputable instance instModule :
    Module (RestrictedUq (RootDatum.rootLattice C) B ζ) (Carrier C x B ζ) :=
  Module.compHom _ (action C x B ζ).toRingHom

/-- The actions of `B` and of the restricted quantum group at `ζ` on `Carrier C x B ζ` are
compatible. -/
instance instIsScalarTower :
    IsScalarTower B (RestrictedUq (RootDatum.rootLattice C) B ζ) (Carrier C x B ζ) :=
  ⟨fun b u w => by
    change (action C x B ζ (b • u)) w = b • (action C x B ζ u) w
    rw [map_smul, LinearMap.smul_apply]⟩

/-- The generator `1 ⊗ v` of the module. -/
noncomputable def vector : Carrier C x B ζ :=
  letI := specializationAlgebra B ζ
  ((1 : B) ⊗ₜ[laurentSubalgebra ℤ ℚ]
    (⟨genericVector C x, Submodule.subset_span rfl⟩ :
      ↥(Submodule.span (Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) {genericVector C x})) :
    B ⊗[laurentSubalgebra ℤ ℚ]
      ↥(Submodule.span (Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) {genericVector C x}))

/-- The scalar multiplication of the restricted quantum group on `Carrier C x B ζ` is the action
`action C x B ζ`. -/
theorem smul_eq_action (u : RestrictedUq (RootDatum.rootLattice C) B ζ) (w : Carrier C x B ζ) :
    u • w = action C x B ζ u w :=
  rfl

/-- The value of the weight with coordinates `x` on the simple root `i` is `d i * x i`. -/
theorem weight_root (i : I) :
    C.weight x ((RootDatum.rootLattice C).root i) = (C.d i : ℤ) * x i := by
  simp [CartanDatum.weight, RootDatum.rootLattice]

/-- The divided powers `E_i^(r)`, `r ≠ 0`, kill the generator. -/
theorem E_smul_vector (i : I) {r : ℕ} (hr : r ≠ 0) :
    RestrictedUq.E (RootDatum.rootLattice C) B ζ i r • vector C x B ζ = 0 :=
  letI := specializationAlgebra B ζ
  baseChangeAction_dividedPower_E_generator (v := genericVector C x) B
    (E_smul_vermaVac (genericParameter ℚ) (RootDatum.rootLattice C) (C.weight x)) i hr

/-- The element `K_μ` multiplies the generator by `ζ ^ (μ, x)`. -/
theorem K_smul_vector (μ : I →₀ ℤ) :
    RestrictedUq.K (RootDatum.rootLattice C) B ζ μ • vector C x B ζ =
      ((ζ ^ C.weight x μ : Bˣ) : B) • vector C x B ζ :=
  letI := specializationAlgebra B ζ
  baseChangeAction_K_generator (v := genericVector C x) B
    (K_smul_vermaVac (genericParameter ℚ) (RootDatum.rootLattice C) (C.weight x))
    (laurentUnit ℤ ℚ) (map_laurentUnit ℤ ℚ) μ ζ (map_specialization_laurentUnit B ζ)

/-- The binomial element `[K_i; c choose t]` multiplies the generator by the Gaussian binomial
coefficient `[x i + c choose t]` at `ζ ^ d i`. -/
theorem kBinomial_smul_vector (i : I) (c : ℤ) (t : ℕ) :
    RestrictedUq.kBinomial (RootDatum.rootLattice C) B ζ i c t • vector C x B ζ =
      qBinomialInt (ζ ^ C.d i) (x i + c) t • vector C x B ζ :=
  letI := specializationAlgebra B ζ
  baseChangeAction_kBinom_generator (v := genericVector C x) B
    (K_smul_vermaVac (genericParameter ℚ) (RootDatum.rootLattice C) (C.weight x))
    (laurentUnit ℤ ℚ) (map_laurentUnit ℤ ℚ)
    (fun _ hm => genericParameter_pow_ne_one ℚ hm) i (x i) (weight_root C x i) c t _ ζ
    (map_specialization_laurentUnit B ζ)

/-- At the generic parameter: the map from the module back to the generic Verma module,
`b ⊗ w ↦ b • w`. -/
noncomputable def fiber :
    Carrier C x (RatFunc ℚ) (genericParameter ℚ) →+
      VermaModuleB (genericParameter ℚ) (RootDatum.rootLattice C) (C.weight x) :=
  fiberMap (algB := specializationAlgebra (RatFunc ℚ) (genericParameter ℚ))
    (v := genericVector C x) (RatFunc ℚ) (RingHom.id (RatFunc ℚ))
    algebraMap_specialization_genericParameter

/-- At the generic parameter, the map `fiber C x` sends the generator `vector` of the module to the
generator of the generic Verma module. -/
theorem fiber_vector :
    fiber C x (vector C x (RatFunc ℚ) (genericParameter ℚ)) =
      vermaVac (genericParameter ℚ) (RootDatum.rootLattice C) (C.weight x) :=
  (fiberMap_tmul (algB := specializationAlgebra (RatFunc ℚ) (genericParameter ℚ))
    (v := genericVector C x) (RatFunc ℚ) (RingHom.id (RatFunc ℚ))
    algebraMap_specialization_genericParameter 1 _).trans (one_smul _ _)

/-- At the generic parameter, the map `fiber C x` carries the action of the divided power `F_i^(r)`
of the restricted quantum group to the action of the divided power of the generator `F_i` on the
generic Verma module. -/
theorem fiber_F_smul (i : I) (r : ℕ) (w : Carrier C x (RatFunc ℚ) (genericParameter ℚ)) :
    fiber C x
        (RestrictedUq.F (RootDatum.rootLattice C) (RatFunc ℚ) (genericParameter ℚ) i r • w) =
      dividedPowerB (genericParameter ℚ ^ C.d i)
        (Uq.F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i) r • fiber C x w :=
  fiberMap_baseChangeAction_one_tmul
    (algB := specializationAlgebra (RatFunc ℚ) (genericParameter ℚ))
    (v := genericVector C x)
    (RatFunc ℚ) (RingHom.id (RatFunc ℚ)) algebraMap_specialization_genericParameter _ w

/-- At the generic parameter, in rank one, no divided power `F^(r)` kills the generator. -/
theorem F_smul_vector_ne_zero [Unique I] (r : ℕ) :
    RestrictedUq.F (RootDatum.rootLattice C) (RatFunc ℚ) (genericParameter ℚ) default r •
      vector C x (RatFunc ℚ) (genericParameter ℚ) ≠ 0 := by
  intro h
  have h0 := congrArg (fiber C x) h
  rw [fiber_F_smul, fiber_vector, map_zero, dividedPowerB, smul_assoc] at h0
  have h1 := (smul_eq_zero.1 h0).resolve_left (by
    rw [Ring.inverse_eq_inv']
    exact inv_ne_zero (qFactorial_genericParameter_pow_ne_zero ℚ (C.d_pos default).ne' r))
  exact (VermaModuleB.linearIndependent_F_pow_smul_vermaVac (genericParameter ℚ)
    (RootDatum.rootLattice C) (C.weight x)).ne_zero r h1

end GenericVerma

end Tilting
