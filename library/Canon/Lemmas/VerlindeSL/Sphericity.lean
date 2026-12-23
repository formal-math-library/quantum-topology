/-
The comodules of quantum `SL_n` are spherical for the pivot.
-/
import Canon.Lemmas.VerlindeSL.KinkForm
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Sphericity of the comodules

In the category of comodules with the pivotal structure `K⁻¹`, the inverse of the action of the
pivot, the two traces of an endomorphism `f` are `Tr (K ∘ f)` and `Tr (K⁻¹ ∘ f)`. They are equal
(`VerlindeSL.trace_comp_eq_quantumTrace`), as the kink form is invariant under the antipode.
-/

open CategoryTheory MonoidalCategory QuantumGroup FDComod

namespace VerlindeSL

variable {q : ℂˣ} {n : ℕ}

/-- The pivot and its composite with the antipode act by inverse maps. -/
theorem pivotMap_act_antipode (X : FDComod ℂ (OqSL ℂ q n).1) :
    pivotMap X ∘ₗ act ((pivot q n).toLinearMap ∘ₗ HopfAlgebra.antipode ℂ) X = LinearMap.id := by
  let b := Module.finBasis ℂ X
  refine b.ext fun j => ?_
  have hp (l) : pivotMap X (b l) = ∑ a, pivot q n (coeff X b a l) • b a :=
    act_basis (pivot q n).toLinearMap X b l
  have h (a) := congrArg (pivot q n) ((isComatrix_coeff X b).sum_mul_antipode a j)
  simp only [map_sum, map_mul] at h
  rw [LinearMap.comp_apply, act_basis _ X b, map_sum]
  simp only [map_smul, hp, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    fun a i => mul_comm (pivot q n (HopfAlgebra.antipode ℂ (coeff X b i j)))
      (pivot q n (coeff X b a i)), h]
  simp

/-- The traces of an endomorphism of a comodule with the pivot and with its inverse are equal. -/
theorem trace_comp_eq_quantumTrace {X : FDComod ℂ (OqSL ℂ q n).1} {e : X →ₗ[ℂ] X}
    (he : ∀ x, pivotMap X (e x) = x) (f : X ⟶ X) :
    LinearMap.trace ℂ X (e ∘ₗ FDComod.Hom.toLinearMap f) = quantumTraceB X f := by
  have h : e = act ((pivot q n).toLinearMap ∘ₗ HopfAlgebra.antipode ℂ) X :=
    LinearMap.ext fun x => (pivotMap_bijective X).1
      ((he x).trans (LinearMap.congr_fun (pivotMap_act_antipode X) x).symm)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hp : pivot q 0 = Bialgebra.counitAlgHom ℂ (OqSL ℂ q 0).1 := OqSL.hom_ext fun i => i.elim0
    have hK : pivotMap X = LinearMap.id :=
      (congrArg (fun π : (OqSL ℂ q 0).1 →ₐ[ℂ] ℂ => act π.toLinearMap X) hp).trans (act_counit X)
    rw [quantumTrace_apply, hK]
    simp only [hK, LinearMap.id_apply] at he
    rw [LinearMap.ext (g := LinearMap.id) he]
  · obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq ((q : ℂ)⁻¹) hn
    have hc' : c ^ n * (q : ℂ) = 1 := by rw [hc, inv_mul_cancel₀ q.ne_zero]
    rw [h]
    exact (OqSL.rForm hc').trace_act_antipode (pivot q n) antipode_antipode_hitL_pivot
      (kinkForm_antipode hc') f

end VerlindeSL
