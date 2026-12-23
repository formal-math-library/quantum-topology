import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Spencer.OperatorExtension

/-!
# Elements of inverse images

An element of a module over the differential operators of an algebra gives one of the inverse image
along a homomorphism. For a basis of the module its relations are the operators that vanish on the
source. Along a localisation the inverse image is the localisation.

## Main results

* `SatakeTheory.CoarseFunctor.Spencer.smul_toInverseImage`: the action of operators.
* `SatakeTheory.CoarseFunctor.Spencer.smul_toInverseImage_eq_zero_iff`: relations.
* `SatakeTheory.CoarseFunctor.Spencer.exists_toInverseImage`: localisations.
-/

noncomputable section

universe u

open DerivedGeometry DerivedGeometry.SmoothCrystals
open scoped TensorProduct

namespace SatakeTheory.CoarseFunctor.Spencer

attribute [local instance] functionsModule

variable {k R S : Type u} [CommRing k] [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
  [Algebra R S] [IsScalarTower k R S] [∀ n, Module.Finite R (PrincipalParts k R n)]
  [∀ n, Module.Projective R (PrincipalParts k R n)] (M : ModuleCat.{u} (differentialOperators k R))

/-- **An operator that extends one on the source** acts on the elements that come from the module by
that one. -/
theorem smul_toInverseImage {P : differentialOperators k R} {Q : differentialOperators k S}
    (h : ∀ r, Q.1 (algebraMap R S r) = algebraMap R S (P.1 r)) (m : M) :
    Q • toInverseImage S M m = toInverseImage S M (P • m) := by
  change inducedAction M (mulOperator_smul M) Q ((1 : S) ⊗ₜ[R] m) = (1 : S) ⊗ₜ[R] (P • m)
  rw [inducedAction_tmul, show postcompose k R S Q (1 ⊗ₜ[R] oneOperator k R) =
      1 ⊗ₜ[R] ⟨P.1, (mem_operators k R R).2 P.2⟩ from transfer_ext fun r => by
    rw [contract_postcompose, contractOn_tmul, contractOn_tmul, ← Algebra.algebraMap_eq_smul_one,
      ← Algebra.algebraMap_eq_smul_one]
    exact h r]
  rfl

variable {M}

theorem mulOperator_smul_toInverseImage (s : S) (m : M) :
    (mulOperator s : differentialOperators k S) • toInverseImage S M m = s ⊗ₜ[R] m := by
  refine (inducedAction_mulOperator M (mulOperator_smul M) s ((1 : S) ⊗ₜ[R] m)).trans ?_
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- **The relations of a basis** in the inverse image are the operators that vanish on the
source. -/
theorem smul_toInverseImage_eq_zero_iff {e : M}
    (he : Function.Bijective fun P : differentialOperators k R => P • e)
    (Q : differentialOperators k S) :
    Q • toInverseImage S M e = 0 ↔ ∀ r, Q.1 (algebraMap R S r) = 0 := by
  have ho : Function.Bijective (toDifferentialOperator k R) :=
    ⟨fun P P' h => Subtype.ext (congrArg (fun P => P.1) h),
      fun P => ⟨⟨P.1, (mem_operators k R R).2 P.2⟩, rfl⟩⟩
  let x := postcompose k R S Q (1 ⊗ₜ[R] oneOperator k R)
  have hx (r) : contract k R S x r = Q.1 (algebraMap R S r) := by
    rw [contract_postcompose, contractOn_tmul, Algebra.algebraMap_eq_smul_one]
    rfl
  let a := LinearEquiv.lTensor S
    (LinearEquiv.ofBijective (actionMap M (mulOperator_smul M) e) (he.comp ho))
  have h : Q • toInverseImage S M e = 0 ↔ x = 0 := a.map_eq_zero_iff
  rw [h]
  exact ⟨fun h r => by rw [← hx, h, map_zero]; rfl,
    fun h => transfer_ext fun r => by rw [hx, h, map_zero]; rfl⟩

/-- **A basis generates the inverse image**, if operators lift to the target. -/
theorem exists_smul_toInverseImage {e : M}
    (he : Function.Surjective fun P : differentialOperators k R => P • e)
    (hS : ∀ P : differentialOperators k R, ∃ Q : differentialOperators k S,
      ∀ r, Q.1 (algebraMap R S r) = algebraMap R S (P.1 r)) (x : (inverseImage k R S).obj M) :
    ∃ Q : differentialOperators k S, Q • toInverseImage S M e = x := by
  change S ⊗[R] M at x
  induction x with
  | zero => exact ⟨0, zero_smul _ _⟩
  | add x y hx hy =>
    obtain ⟨Q, hQ⟩ := hx
    obtain ⟨Q', hQ'⟩ := hy
    exact ⟨Q + Q', (add_smul _ _ _).trans (congrArg₂ _ hQ hQ')⟩
  | tmul s m =>
    obtain ⟨P, rfl⟩ := he m
    obtain ⟨Q, hQ⟩ := hS P
    refine ⟨mulOperator s * Q, ?_⟩
    rw [mul_smul, smul_toInverseImage M hQ, mulOperator_smul_toInverseImage]

variable (s : R) [IsLocalization.Away s S]

/-- **Elements of the localisation** come from the module after multiplication with powers. -/
theorem exists_toInverseImage (y : (inverseImage k R S).obj M) : ∃ (N : ℕ) (x : M),
    toInverseImage S M x =
      (mulOperator (algebraMap R S s) : differentialOperators k S) ^ N • y := by
  obtain ⟨⟨x, _, N, rfl⟩, hx⟩ := IsLocalizedModule.surj (Submonoid.powers s)
    (TensorProduct.mk R S M 1) (inverseImageFunctions M y)
  refine ⟨N, x, ?_⟩
  rw [← map_pow, ← map_pow]
  refine (hx.symm.trans ?_ : (1 : S) ⊗ₜ[R] x = _)
  refine (algebraMap_smul S (s ^ N) (inverseImageFunctions (k := k) M y)).symm.trans ?_
  exact ((inverseImageFunctions (k := k) (S := S) M).map_smul (algebraMap R S (s ^ N)) y).symm

/-- Elements that vanish in the localisation are killed by a power. -/
theorem exists_pow_smul_eq_zero {x : M} (hx : toInverseImage S M x = 0) :
    ∃ N : ℕ, (mulOperator s : differentialOperators k R) ^ N • x = 0 := by
  obtain ⟨⟨_, N, rfl⟩, hN⟩ := IsLocalizedModule.exists_of_eq (S := Submonoid.powers s)
    (f := TensorProduct.mk R S M 1) (x₁ := x) (x₂ := 0) (hx.trans (map_zero _).symm)
  refine ⟨N, ?_⟩
  rw [← map_pow, mulOperator_smul]
  exact hN.trans (smul_zero _)

end SatakeTheory.CoarseFunctor.Spencer

end
