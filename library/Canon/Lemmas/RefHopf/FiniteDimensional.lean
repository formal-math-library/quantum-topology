/-
A semisimple Hopf algebra over a field is finite-dimensional.
-/
import Canon.Lemmas.Hopf.LarsonRadford
import Canon.Lemmas.Hopf.Maschke
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-!
# Semisimple Hopf algebras are finite-dimensional

A left integral `Λ` of counit `1` gives the tensor `u = ∑ Λ₁ ⊗ S Λ₂`, with `(h ⊗ 1) u = u (1 ⊗ h)`
and product of legs `1`. Write `u` with legs in finite-dimensional subspaces. Then `h ↦ (h ⊗ 1) u`
takes its values in a finite-dimensional subspace of `H ⊗ H`, and multiplying the legs recovers `h`.

* `Hopf.finiteDimensional_of_counit_leftIntegral`: a Hopf algebra over a field with a left
  integral of counit `1` is finite-dimensional.
* `Hopf.finiteDimensional_of_isSemisimpleRing`: so is a semisimple one.
-/

open Coalgebra HopfAlgebra
open scoped TensorProduct

namespace Hopf

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]

/-- **Sweedler.** A Hopf algebra over a field with a left integral of counit `1` has finite
dimension. -/
theorem finiteDimensional_of_counit_leftIntegral {Λ : H}
    (hΛ : ∀ x : H, x * Λ = counit (R := k) x • Λ) (h1 : counit (R := k) Λ = 1) :
    FiniteDimensional k H := by
  set u : H ⊗[k] H := (antipode k).lTensor H (comul Λ) with hu
  obtain ⟨L, hL⟩ : ∃ L : Finset (H × H), u = ∑ p ∈ L, p.1 ⊗ₜ[k] p.2 := by
    obtain ⟨S, hS⟩ := TensorProduct.exists_finset (R := k) u
    exact ⟨S, hS⟩
  classical
  let a : H →ₗ[k] H ⊗[k] H := LinearMap.mulRight k u ∘ₗ
    (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H).toLinearMap
  let A : Submodule k H := Submodule.span k (L.image Prod.fst : Set H)
  let B : Submodule k H := Submodule.span k (L.image Prod.snd : Set H)
  have hmulr : ∀ h : H, (h ⊗ₜ[k] (1 : H)) * u = ∑ p ∈ L, (h * p.1) ⊗ₜ[k] p.2 := by
    intro h
    simp [hL, Finset.mul_sum]
  have hmull : ∀ h : H, (h ⊗ₜ[k] (1 : H)) * u = ∑ p ∈ L, p.1 ⊗ₜ[k] (p.2 * h) := by
    intro h
    rw [tmul_one_mul_lTensor_antipode_comul hΛ h, ← hu, hL]
    simp [Finset.sum_mul]
  -- The left legs may be taken in `A` and the right legs in `B` at once.
  obtain ⟨π, hπ⟩ := B.subtype.exists_leftInverse_of_injective B.ker_subtype
  let pB : H →ₗ[k] H := B.subtype ∘ₗ π
  have hpB : ∀ b ∈ B, pB b = b := fun b hb => by
    have := congrArg (fun f : B →ₗ[k] B => f ⟨b, hb⟩) hπ
    simpa [pB] using congrArg Subtype.val this
  have hfix : ∀ h : H, a h = ∑ p ∈ L, p.1 ⊗ₜ[k] pB (p.2 * h) := by
    intro h
    have e1 : pB.lTensor H (a h) = a h := by
      show pB.lTensor H ((h ⊗ₜ[k] (1 : H)) * u) = (h ⊗ₜ[k] (1 : H)) * u
      rw [hmulr, map_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [LinearMap.lTensor_tmul, hpB _ (Submodule.subset_span (by
        simpa using ⟨p.1, hp⟩))]
    rw [← e1]
    show pB.lTensor H ((h ⊗ₜ[k] (1 : H)) * u) = _
    rw [hmull, map_sum]
    simp
  have hrange : LinearMap.range a ≤ LinearMap.range (TensorProduct.map A.subtype B.subtype) := by
    rintro _ ⟨h, rfl⟩
    rw [hfix]
    refine Submodule.sum_mem _ fun p hp => ?_
    exact ⟨(⟨p.1, Submodule.subset_span (by simpa using ⟨p.2, hp⟩)⟩ : A) ⊗ₜ[k] π (p.2 * h),
      by simp [pB]⟩
  have hinj : Function.Injective a := by
    have hleft : ∀ h : H, LinearMap.mul' k H (a h) = h := by
      intro h
      have hsum : ∑ p ∈ L, p.1 * p.2 = (1 : H) := by
        have := mul'_lTensor_antipode_comul (k := k) Λ
        rw [← hu, hL, map_sum, h1, one_smul] at this
        simpa using this
      show LinearMap.mul' k H ((h ⊗ₜ[k] (1 : H)) * u) = h
      rw [hmulr, map_sum]
      simp only [LinearMap.mul'_apply, mul_assoc]
      rw [← Finset.mul_sum, hsum, mul_one]
    exact Function.LeftInverse.injective hleft
  have : Module.Finite k A := Module.Finite.iff_fg.2 ⟨L.image Prod.fst, rfl⟩
  have : Module.Finite k B := Module.Finite.iff_fg.2 ⟨L.image Prod.snd, rfl⟩
  have : FiniteDimensional k ↥(LinearMap.range a) := Submodule.finiteDimensional_of_le hrange
  exact Module.Finite.equiv (LinearEquiv.ofInjective a hinj).symm

/-- A Hopf algebra over a field whose underlying ring is semisimple has finite dimension. -/
theorem finiteDimensional_of_isSemisimpleRing (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H]
    [IsSemisimpleRing H] : FiniteDimensional k H := by
  obtain ⟨Λ, hΛ, h1⟩ :=
    exists_left_integral_of_isSemisimpleRing (Bialgebra.counitAlgHom k H)
  exact finiteDimensional_of_counit_leftIntegral hΛ h1

end Hopf
