import Canon.Lemmas.MainEquivalence.ParabolicComodules.InjectiveWeights

/-!
# Reduction to injective representations with bounded weights

A representation of a parabolic subgroup in characteristic zero has finite injective dimension, and
it has a resolution by injective representations with the same bound on the weights. So a class of
representations that is closed like the kernel of an exact functor contains all representations
with a bound if it contains the injective ones.

## Main results

* `MainEquivalence.IsKernelClass.prop_of_forall_injective`: the reduction.
-/

universe u

open CategoryTheory Limits DerivedGeometry HopfAlgebra PositiveGradedBialgebra SatakeTheory.Parabolic

namespace MainEquivalence

variable {k H X : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [AddCommGroup X] {φ : H →ₐc[k] AddMonoidAlgebra k X} {l : X →+ ℤ}

/-- A kernel class that contains the injective representations of countable dimension with weights
at most `w` contains all representations with these bounds. -/
theorem IsKernelClass.prop_of_forall_injective
    {Z : ObjectProperty (Comod.{u, u, u} k (ParabolicFunctions φ l))} (hZ : IsKernelClass Z) {w : ℤ}
    (h : ∀ I : Comod.{u, u, u} k (ParabolicFunctions φ l), Injective I →
      Module.rank k I ≤ Cardinal.aleph0 → HasWeightsLE (parabolicCocharacter φ l) w I → Z I)
    (N : Comod.{u, u, u} k (ParabolicFunctions φ l)) (hN₀ : Module.rank k N ≤ Cardinal.aleph0)
    (hN : HasWeightsLE (parabolicCocharacter φ l) w N) : Z N := by
  have : Algebra.FiniteType k (ParabolicFunctions φ l) :=
    .of_surjective (Ideal.Quotient.mkₐ k _) (Ideal.Quotient.mkₐ_surjective k _)
  obtain ⟨n, hn'⟩ := AffineGroup.exists_hasInjectiveDimensionLT k (ParabolicFunctions φ l)
  have hn := hn' N
  clear hn' this
  induction n generalizing N with
  | zero => exact h N (injective_iff_hasInjectiveDimensionLT_one.mpr hn) hN₀ hN
  | succ n ih =>
    obtain ⟨I, i, _, hI, hI₀, hI'⟩ := exists_injective_hasWeightsLE N hN₀ hN
    have hS : (ShortComplex.mk i (cokernel.π i) (cokernel.condition _)).ShortExact :=
      { exact := ShortComplex.exact_cokernel _ }
    have hπ : Function.Surjective (Comod.Hom.toLinearMap (cokernel.π i)) :=
      (ModuleCat.epi_iff_surjective ((Comod.forget k _).map (cokernel.π i))).1 inferInstance
    refine hZ.of_shortExact₁ hS (h I hI hI₀ hI')
      (ih _ ?_ ?_ ((hS.hasInjectiveDimensionLT_X₃_iff n hI).mpr hn))
    · exact (LinearMap.rank_le_of_surjective _ hπ).trans hI₀
    · intro m hm v
      obtain ⟨v, rfl⟩ := hπ v
      rw [Comod.Hom.comm_apply, ← ComoduleComplex.lTensor_rTensor]
      exact (congrArg _ (hI' m hm v)).trans (map_zero _)

end MainEquivalence
