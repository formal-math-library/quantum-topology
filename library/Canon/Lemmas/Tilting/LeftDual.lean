import Canon.Tilting.Category

/-!
# The left dual through the inverse of the antipode

The left dual of a representation of the restricted quantum group has two forms: the linear
functionals on which the quantum group acts through the antipode, paired with the representation
through `K_{2ρ}`, and those on which it acts through the inverse of the antipode, with the usual
pairing.  They are isomorphic.

## Main results

* `QuantumGroup.RestrictedUq.exists_leftDual_equiv`.
-/

open CategoryTheory MonoidalCategory TensorProduct

namespace QuantumGroup.RestrictedUq

universe u

variable {I : Type*} [Fintype I] {C : CartanDatum I} [Fact C.IsFiniteType] {k : Type u} [Field k]
  [Algebra ℚ k] {ζ : kˣ}
  {P : ObjectProperty (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ))} [P.IsMonoidal]
  [Fact (∀ M, P M → P Mᘁ)]

/-- **The left dual with the inverse of the antipode.**  In the rigid structure
`QuantumGroup.RestrictedUq.rigidCategory` the left dual of a representation is isomorphic to the
space of its linear functionals on which `S a` acts as `φ ↦ φ ∘ a`, for the antipode `S`, and the
evaluation becomes `m ⊗ φ ↦ φ m`. -/
theorem exists_leftDual_equiv (T : P.FullSubcategory) :
    ∃ e : ((rigidCategory C ζ P).leftDual T).leftDual.obj.V ≃ₗ[k] Module.Dual k T.obj.V,
      (∀ a φ, e (((rigidCategory C ζ P).leftDual T).leftDual.obj.ρ (HopfAlgebra.antipode k a) φ) =
        e φ ∘ₗ T.obj.ρ a) ∧
      ∀ (m : T.obj.V) (φ : ((rigidCategory C ζ P).leftDual T).leftDual.obj.V),
        ((rigidCategory C ζ P).leftDual T).exact.evaluation.hom.1 (m ⊗ₜ[k] φ) = e φ m := by
  set K := RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho
  have hK : Hopf.IsPivotalElem k K := isPivotalElem_K_twoRho C ζ Fact.out
  have h₁ : T.obj.ρ K ∘ₗ T.obj.ρ (HopfAlgebra.antipode k K) = LinearMap.id := by
    rw [← Module.End.mul_eq_comp, ← map_mul, hK.isGroupLikeElem.mul_antipode_cancel, map_one]
    rfl
  have h₂ : T.obj.ρ (HopfAlgebra.antipode k K) ∘ₗ T.obj.ρ K = LinearMap.id := by
    rw [← Module.End.mul_eq_comp, ← map_mul, hK.isGroupLikeElem.antipode_mul_cancel, map_one]
    rfl
  refine ⟨(LinearEquiv.ofLinearMap _ _ h₁ h₂).dualMap, fun a φ => LinearMap.ext fun m => ?_,
    fun m φ => rfl⟩
  have h : HopfAlgebra.antipode k (HopfAlgebra.antipode k a) * K = K * a := by
    rw [hK.antipode_antipode, mul_assoc, hK.isGroupLikeElem.antipode_mul_cancel, mul_one]
  exact congrArg (show Module.Dual k T.obj.V from φ) (LinearMap.congr_fun
    ((map_mul T.obj.ρ _ _).symm.trans ((congrArg T.obj.ρ h).trans (map_mul T.obj.ρ _ _))) m)

end QuantumGroup.RestrictedUq
