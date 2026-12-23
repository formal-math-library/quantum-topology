import Canon.Lemmas.TwistedAlexander.TwistedRational
import Canon.Lemmas.TwistedAlexander.KernelCosets
import Canon.Lemmas.TwistedAlexander.RestrictScalars
import Canon.Lemmas.RingTheory.ModuleOrderTransport

/-!
# The inverse class and the substitution `t ↦ t⁻¹`

Let `N` be a space with base point `x₀`, `φ : π₁(N, x₀) → ℤ` a homomorphism and `ρ` a
representation of `π₁(N, x₀)` on an `R`-module `V`.  The map `p ⊗ v ↦ p(t⁻¹) ⊗ v` of
`V[t^{±1}]` is semilinear over the automorphism `t ↦ t⁻¹` of `R[t^{±1}]` and carries the action
`g ↦ t^{-φ(g)} ρ(g)` to the action `g ↦ t^{φ(g)} ρ(g)`.  It induces a semilinear bijection of
the homology modules of `N`, so the orders of the homology for `φ⁻¹` are the orders of the
homology for `φ` with `t` inverted.

## Main statements

* `TwistedAlexanderB.invertTensor`: the map `p ⊗ v ↦ p(t⁻¹) ⊗ v`.
* `TwistedAlexanderB.isModuleOrder_inv_iff`: the orders of the homology for the class `-φ` are
  those for `φ` with `t` inverted.
-/

open scoped LaurentPolynomial TensorProduct

open LaurentPolynomial

namespace TwistedAlexanderB

/-- The polynomials `t^{-d} - 1` and `t^d - 1` differ by the unit `-t^{-d}`. -/
theorem associated_T_neg_sub_one {R : Type} [CommRing R] (d : ℤ) :
    Associated (T (-d) - 1 : R[T;T⁻¹]) (T d - 1) :=
  ⟨(IsUnit.neg (isUnit_T (R := R) d)).unit, by
    rw [IsUnit.unit_spec, sub_mul, mul_neg, ← T_add, neg_add_cancel, T_zero, one_mul]
    ring⟩

variable {π R V : Type} [Group π] [CommRing R] [AddCommGroup V] [Module R V]

/-- The ring automorphism `t ↦ t⁻¹` of `R[t^{±1}]`. -/
noncomputable abbrev invertRingEquiv (R : Type) [CommRing R] : R[T;T⁻¹] ≃+* R[T;T⁻¹] :=
  (invert : R[T;T⁻¹] ≃ₐ[R] R[T;T⁻¹]).toRingEquiv

/-- The map `p ⊗ v ↦ p(t⁻¹) ⊗ v` of `V[t^{±1}] = R[t^{±1}] ⊗_R V`; it is semilinear over the
automorphism `t ↦ t⁻¹` of `R[t^{±1}]`. -/
noncomputable def invertTensor :
    R[T;T⁻¹] ⊗[R] V →ₛₗ[(invertRingEquiv R : R[T;T⁻¹] →+* R[T;T⁻¹])] R[T;T⁻¹] ⊗[R] V where
  toFun := LinearMap.rTensor V (invert : R[T;T⁻¹] ≃ₐ[R] R[T;T⁻¹]).toLinearMap
  map_add' := map_add _
  map_smul' c x := by
    induction x using TensorProduct.induction_on with
    | zero => rw [smul_zero, map_zero, smul_zero]
    | tmul p v =>
      rw [TensorProduct.smul_tmul', LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, smul_eq_mul,
        AlgEquiv.toLinearMap_apply, AlgEquiv.toLinearMap_apply, map_mul,
        TensorProduct.smul_tmul', smul_eq_mul]
      rfl
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

/-- The map `invertTensor` sends `p ⊗ v` to `p(t⁻¹) ⊗ v`. -/
theorem invertTensor_tmul (p : R[T;T⁻¹]) (v : V) :
    invertTensor (p ⊗ₜ[R] v) = invert p ⊗ₜ[R] v := rfl

/-- The map `p ⊗ v ↦ p(t⁻¹) ⊗ v` is an involution. -/
theorem invertTensor_invertTensor (x : R[T;T⁻¹] ⊗[R] V) : invertTensor (invertTensor x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul p v =>
    have h := (invert (R := R)).symm_apply_apply p
    rw [invert_symm] at h
    rw [invertTensor_tmul, invertTensor_tmul, h]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The map `p ⊗ v ↦ p(t⁻¹) ⊗ v` is bijective. -/
theorem bijective_invertTensor :
    Function.Bijective (invertTensor : R[T;T⁻¹] ⊗[R] V → R[T;T⁻¹] ⊗[R] V) :=
  Function.Involutive.bijective invertTensor_invertTensor

/-- The map `p ⊗ v ↦ p(t⁻¹) ⊗ v` carries the action `g ↦ t^{-φ(g)} ρ(g)` to the action
`g ↦ t^{φ(g)} ρ(g)`. -/
theorem invertTensor_coefficientRep_inv (φ : π →* Multiplicative ℤ) (ρ : Representation R π V)
    (g : π) (x : R[T;T⁻¹] ⊗[R] V) :
    invertTensor (coefficientRep φ⁻¹ ρ g x) = coefficientRep φ ρ g (invertTensor x) := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | tmul p v =>
    rw [coefficientRep_apply_tmul, invertTensor_tmul, invertTensor_tmul,
      coefficientRep_apply_tmul, map_mul, invert_T, MonoidHom.inv_apply, toAdd_inv, neg_neg]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

variable {N : Type} [TopologicalSpace N] {x₀ : N}

/-- For a class `φ` and a representation `ρ` of the fundamental group of a pointed space, the
substitution `t ↦ t⁻¹` on the coefficients induces a bijection from the homology with
coefficients in `coefficientRep φ⁻¹ ρ` to the homology with coefficients in `coefficientRep φ ρ`
that is semilinear over the automorphism `t ↦ t⁻¹` of `R[t^{±1}]`. -/
theorem exists_semilinearMap_module_inv (φ : FundamentalGroup N x₀ →* Multiplicative ℤ)
    (ρ : Representation R (FundamentalGroup N x₀) V) (i : ℕ) :
    ∃ j : TwistedAlexanderB.module φ⁻¹ ρ i →ₛₗ[(invertRingEquiv R : R[T;T⁻¹] →+* R[T;T⁻¹])]
        TwistedAlexanderB.module φ ρ i, Function.Bijective j :=
  ⟨Rep.twistedHomologyMapₛₗ (Rep.of (coefficientRep φ⁻¹ ρ)) (Rep.of (coefficientRep φ ρ))
      invertTensor (invertTensor_coefficientRep_inv φ ρ)
      (AlgebraicTopology.liftedSimplicesAction N x₀) i,
    CategoryTheory.ShortComplex.moduleCatHomologyMapₛₗ_bijective _ _ _ _ _ _ _
      (Rep.bijective_twistedChainsMapₛₗ _ _ _ _ _ bijective_invertTensor _).2
      (Rep.bijective_twistedChainsMapₛₗ _ _ _ _ _ bijective_invertTensor _)
      (Rep.bijective_twistedChainsMapₛₗ _ _ _ _ _ bijective_invertTensor _).1⟩

/-- **The class `-φ`.**  The orders of the homology for `-φ` are those for `φ` with `t` inverted. -/
theorem isModuleOrder_inv_iff (φ : FundamentalGroup N x₀ →* Multiplicative ℤ)
    (ρ : Representation R (FundamentalGroup N x₀) V) (i : ℕ) (Δ : R[T;T⁻¹]) :
    IsModuleOrder φ⁻¹ ρ i Δ ↔ IsModuleOrder φ ρ i (invert Δ) := by
  obtain ⟨j, hj⟩ := exists_semilinearMap_module_inv φ ρ i
  exact (Module.isOrder_ringEquiv_iff (invertRingEquiv R)
    (AddEquiv.ofBijective j.toAddMonoidHom hj) (fun a x => j.map_smulₛₗ a x)).symm

end TwistedAlexanderB
