import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Adjoint
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Distribution.Smooth
import Canon.Lemmas.RootDatum.RepresentativeAlgebra.FiniteType

/-!
# The group of a based root datum is smooth and connected

The point derivations of the operators generate the group, so it is connected, and its Lie
algebra normalises their span.

## Main results

* `RootPairing.Base.FunctionRing.generatedIdeal_range_lieMap`: the operators generate the group.
* `RootPairing.Base.FunctionRing.connectedSpace`, `RootPairing.Base.FunctionRing.smooth`.
* `RootPairing.Base.FunctionRing.lie_mem_range_lieMap`: the span of their derivations is an ideal
  of the Lie algebra.
-/

noncomputable section

open Function HopfAlgebra WithConv

attribute [local instance] UniversalEnvelopingAlgebra.hopfAlgebra

namespace RootPairing.Base.FunctionRing

universe u

variable {ι X Y : Type u} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y}
  {k : Type u} [Field k] [CharZero k] {b : P.Base}

/-- The values at an element of the generating algebra form a generated distribution. -/
theorem toConv_flip_mem_generatedDistributions (u : b.genAlgebra k) :
    (toConv ((toForm k b).flip u) : WithConv (b.FunctionRing k →ₗ[k] k)) ∈
      generatedDistributions (LinearMap.range (lieMap k b).toLinearMap) := by
  induction u using UniversalEnvelopingAlgebra.hopfAlgebra.induction k
    (FreeLieAlgebra k (b.support ⊕ b.support ⊕ Y)) with
  | hr r =>
    have h : (toConv ((toForm k b).flip (algebraMap k (b.genAlgebra k) r)) :
        WithConv (b.FunctionRing k →ₗ[k] k)) = r • 1 := by
      refine WithConv.ext (LinearMap.ext fun f => ?_)
      rw [ofConv_toConv, LinearMap.flip_apply, Algebra.algebraMap_eq_smul_one, map_smul,
        ofConv_smul, LinearMap.smul_apply, ← counit_apply, LinearMap.convOne_apply]
      rfl
    exact h ▸ Subalgebra.smul_mem _ (one_mem _) r
  | hι x => exact toConv_toForm_mem_generatedDistributions _ (LinearMap.mem_range_self _ x)
  | hmul a c ha hc => exact convMul_eval (k := k) (b := b) a c ▸ mul_mem ha hc
  | hadd a c ha hc =>
    rw [map_add, toConv_add]
    exact add_mem ha hc

/-- The point derivations of the operators generate the group. -/
theorem generatedIdeal_range_lieMap :
    generatedIdeal (LinearMap.range (lieMap k b).toLinearMap) = ⊥ :=
  eq_bot_iff.2 fun _ hf => Ideal.mem_bot.2 (ext fun u => by
    rw [map_zero, LinearMap.zero_apply]
    exact (mem_generatedIdeal _).1 hf _ (toConv_flip_mem_generatedDistributions u))

/-- The group is connected. -/
theorem connectedSpace : ConnectedSpace (PrimeSpectrum (b.FunctionRing k)) := by
  have h := connectedSpace_generatedIdeal (LinearMap.range (lieMap k b).toLinearMap)
  rw [generatedIdeal_range_lieMap] at h
  exact (PrimeSpectrum.homeomorphOfRingEquiv
    (RingEquiv.quotientBot (b.FunctionRing k))).surjective.connectedSpace
      (Homeomorph.continuous _)

variable [Fintype ι] [P.IsReduced] [Module.Free ℤ X] [Module.Finite ℤ X]

instance : Algebra.FiniteType k (b.FunctionRing k) := finiteType

variable [IsAlgClosed k]

/-- The group is smooth. -/
theorem smooth : Algebra.Smooth k (b.FunctionRing k) :=
  smooth_of_charZero

omit [IsAlgClosed k] in
/-- The Lie algebra normalises the span of the derivations of the operators. -/
theorem lie_mem_range_lieMap (ξ : PointDerivation k (b.FunctionRing k))
    {η : PointDerivation k (b.FunctionRing k)}
    (hη : η ∈ LinearMap.range (lieMap k b).toLinearMap) :
    ⁅ξ, η⁆ ∈ LinearMap.range (lieMap k b).toLinearMap := by
  refine lie_mem_of_generatedIdeal (s := LinearMap.range (lieMap k b).toLinearMap) ?_
    (fun f hf => ?_) hη
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact ⟨⁅x, y⁆, LieHom.map_lie _ x y⟩
  · rw [generatedIdeal_range_lieMap, Ideal.mem_bot] at hf
    rw [hf, map_zero]

end RootPairing.Base.FunctionRing
