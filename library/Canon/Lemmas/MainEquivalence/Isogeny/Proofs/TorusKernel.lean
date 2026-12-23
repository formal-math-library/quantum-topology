import Canon.Lemmas.MainEquivalence.Doubled.Proofs.KernelValues

/-!
# The kernel of an isogeny from a product with a torus

Let `G × S ⟶ M` be an isogeny with a torus `S`.  Its kernel acts on `G` through points of the centre
of `G`, and the characters of these points are restrictions of characters of the kernel.

## Main results

* `SatakeTheory.MainEquivalence.exists_centrePoints_fst`: the points of the centre.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement MonoidalCategory
  HopfAlgebra _root_.MainEquivalence TensorProduct
open scoped MonObj

namespace SatakeTheory.MainEquivalence

attribute [local instance] BorelTorus.isMonHom_algHomEquivSpec

variable {k H Λ Z H' Λ' : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  [AddCommGroup Z] [Module.Free ℤ Z] [Module.Finite ℤ Z] [CommRing H'] [HopfAlgebra k H']
  [AddCommGroup Λ'] [Module.Free ℤ Λ'] [Module.Finite ℤ Λ'] {P : Pinning k H Λ}
  {P' : Pinning k H' Λ'} {T : Pinning k (AddMonoidAlgebra k Z) Z}
  {Q : Pinning k (H ⊗[k] AddMonoidAlgebra k Z) (Λ × Z)} {φ : H' →ₐc[k] H ⊗[k] AddMonoidAlgebra k Z}
  {c : Λ' →+ Λ × Z}

/-- **The kernel of an isogeny `G × S ⟶ M`** with a torus `S` acts on `G` through central points. -/
theorem exists_centrePoints_fst (hQ : IsProduct P T Q (AddMonoidHom.inl _ _) (AddMonoidHom.inr _ _))
    (hφ : IsIsogeny Q P' φ c) (z : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶
      hopfGroup k (AddMonoidAlgebra k ((Λ × Z) ⧸ c.range))) :
    ∃ z₁ : CentrePoints P, z₁ ≫ centreMap P =
        z ≫ kernelInclusion Q c ≫ isogenyHom (FDComod.includeLeftBialgHom k H _) ∧
      ∀ x : Λ, centreCharacter P x z₁ =
        pointCharacter (k := k) ((x, (0 : Z)) : (Λ × Z) ⧸ c.range) z := by
  have := finiteType_addMonoidAlgebra k Z
  let g : Λ ⧸ AddSubgroup.closure P.simpleRoots →+ (Λ × Z) ⧸ c.range :=
    QuotientAddGroup.map _ _ (AddMonoidHom.inl _ _) ((AddSubgroup.closure_le _).2 fun α hα =>
      hφ.simpleRoots_subset (hQ.simpleRoots_eq.ge (.inl ⟨α, hα, rfl⟩)))
  refine ⟨z ≫ isogenyHom (AddMonoidAlgebra.mapDomainBialgHom k g), ?_,
    fun x => pointCharacter_comp g _ z⟩
  rw [Category.assoc]
  refine congrArg (z ≫ ·) ?_
  rw [← algHomEquivSpec_comp, ← algHomEquivSpec_comp]
  refine congrArg _ (AlgHom.ext fun a => ?_)
  change AddMonoidAlgebra.mapDomainBialgHom k g (AddMonoidAlgebra.mapDomainBialgHom k _
    (P.torus a)) = AddMonoidAlgebra.mapDomainBialgHom k _ (Q.torus (a ⊗ₜ 1))
  rw [hQ.torus_tmul, map_one, map_one, mul_one]
  simp only [AddMonoidAlgebra.mapDomainBialgHom_mapDomainBialgHom]
  rfl

end SatakeTheory.MainEquivalence

end
