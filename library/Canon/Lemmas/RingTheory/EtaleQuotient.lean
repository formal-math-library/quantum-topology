/-
Quotients of rings by finite free actions.
-/
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Smooth.Fiber

/-!
# Quotients by finite free actions are étale

An algebra with a nondegenerate trace form whose dual bases have an invertible contraction is finite
and étale. In particular a ring is so over the invariants of a finite group that acts on it freely.

## Main results

* `Algebra.finite_and_etale_of_dualBases`: algebras with a separable trace form.
* `Algebra.finite_and_etale_of_free`: quotients by free actions.
-/

open TensorProduct

namespace Algebra

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- **Algebras with a separable trace form are finite and étale**: `u` and `v` are dual bases of the
form `r (a * b)`, and `∑ u i * v i` is a unit. -/
theorem finite_and_etale_of_dualBases {ι : Type*} [Fintype ι] (r : A →ₗ[R] R) (u v : ι → A)
    (hu : ∀ a, ∑ i, r (v i * a) • u i = a) (hc : IsUnit (∑ i, u i * v i)) :
    Module.Finite R A ∧ Etale R A := by
  -- the form is nondegenerate, so these are dual bases in the other order, too
  have hv (a : A) : ∑ i, r (a * u i) • v i = a := by
    refine sub_eq_zero.1 ((hu _).symm.trans (Finset.sum_eq_zero fun j _ => ?_))
    suffices h : r (v j * (∑ i, r (a * u i) • v i - a)) = 0 by rw [h, zero_smul]
    rw [mul_sub, map_sub, Finset.mul_sum, map_sum, sub_eq_zero]
    conv_rhs => rw [← hu (v j), Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul_comm, map_smul, smul_mul_assoc, map_smul, smul_eq_mul, smul_eq_mul,
      mul_comm a, mul_comm (v j), mul_comm]
  let p : (ι → R) →ₗ[R] A := Fintype.linearCombination R u
  have hp : p ∘ₗ LinearMap.pi (fun i => r ∘ₗ LinearMap.mulLeft R (v i)) = LinearMap.id :=
    LinearMap.ext hu
  have : Module.Projective R A := .of_split _ p hp
  have : Module.Finite R A := .of_surjective p fun a => ⟨_, LinearMap.congr_fun hp a⟩
  have := Module.finitePresentation_of_projective R A
  obtain ⟨c, hc⟩ := hc
  have : FormallyUnramified R A := by
    refine FormallyUnramified.iff_exists_tensorProduct.2
      ⟨(∑ i, u i ⊗ₜ v i) * (1 ⊗ₜ (↑c⁻¹ : A)), fun s => ?_, ?_⟩
    · rw [← mul_assoc, sub_mul, Finset.mul_sum, Finset.mul_sum]
      have h1 : ∑ i, (s ⊗ₜ[R] (1 : A)) * u i ⊗ₜ v i = ∑ i, ((1 : A) ⊗ₜ[R] s) * u i ⊗ₜ v i := by
        simp only [TensorProduct.tmul_mul_tmul, one_mul]
        calc ∑ i, (s * u i) ⊗ₜ[R] v i = ∑ i, ∑ j, (r (v j * (s * u i)) • u j) ⊗ₜ[R] v i := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← TensorProduct.sum_tmul, hu]
          _ = ∑ j, ∑ i, u j ⊗ₜ[R] (r (v j * s * u i) • v i) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
              rw [TensorProduct.smul_tmul, mul_assoc]
          _ = ∑ j, u j ⊗ₜ[R] (s * v j) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← TensorProduct.tmul_sum, hv, mul_comm]
      rw [h1, sub_self, zero_mul]
    · simp [← hc]
  exact ⟨inferInstance, .of_formallyUnramified_of_flat⟩

/-- **Quotients by free actions are finite and étale**: a finite family `T` of endomorphisms of `A`
over `R`, one of them the identity, has sums in `R`, and the others have no fixed points. -/
theorem finite_and_etale_of_free {Z : Type*} [Fintype Z] (T : Z → A →ₐ[R] A) {z₀ : Z}
    (h₀ : T z₀ = AlgHom.id R A) (hR : Function.Injective (algebraMap R A))
    (hsum : ∀ a, ∑ z, T z a ∈ Set.range (algebraMap R A))
    (hfree : ∀ z ≠ z₀, Ideal.span (Set.range fun a => a - T z a) = ⊤) :
    Module.Finite R A ∧ Etale R A := by
  classical
  obtain ⟨r, hr⟩ : ∃ r : A →ₗ[R] R, ∀ a, algebraMap R A (r a) = ∑ z, T z a :=
    ⟨(LinearEquiv.ofInjective (Algebra.linearMap R A) hR).symm.toLinearMap ∘ₗ
      (∑ z, (T z).toLinearMap).codRestrict _ fun a => by simpa using hsum a, fun a =>
      (congrArg Subtype.val (LinearEquiv.apply_symm_apply
        (LinearEquiv.ofInjective (Algebra.linearMap R A) hR) _)).trans (by simp)⟩
  let m (z : Z) : A ⊗[R] A →ₐ[R] A :=
    (TensorProduct.lmul' R).comp (TensorProduct.map (AlgHom.id R A) (T z))
  have hm (z x y) : m z (x ⊗ₜ y) = x * T z y := by simp [m]
  have h1 (z : Z) (hz : z ≠ z₀) : ∃ t, m z₀ t = 1 ∧ m z t = 0 := by
    have hsurj : Function.Surjective (m z₀) := fun a => ⟨a ⊗ₜ 1, by rw [hm, map_one, mul_one]⟩
    have h2 : (1 : A) ∈ (RingHom.ker (m z)).map (m z₀) := by
      refine (hfree z hz).ge.trans (Ideal.span_le.2 ?_) Submodule.mem_top
      rintro _ ⟨a, rfl⟩
      refine (Ideal.mem_map_iff_of_surjective _ hsurj).2 ⟨1 ⊗ₜ a - T z a ⊗ₜ 1, ?_, ?_⟩
      · rw [RingHom.mem_ker, map_sub, hm, hm, map_one, mul_one, one_mul, sub_self]
      · rw [map_sub, hm, hm, map_one, mul_one, one_mul, h₀, AlgHom.id_apply]
    obtain ⟨t, ht, ht'⟩ := (Ideal.mem_map_iff_of_surjective _ hsurj).1 h2
    exact ⟨t, ht', ht⟩
  choose! t ht ht' using h1
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset (∏ z ∈ Finset.univ.erase z₀, t z)
  have hmS (z : Z) : ∑ i : S, i.1.1 * T z i.1.2 = if z = z₀ then 1 else 0 := by
    have h3 : m z (∏ z ∈ Finset.univ.erase z₀, t z) = ∑ i : S, i.1.1 * T z i.1.2 := by
      rw [hS, map_sum, ← Finset.sum_coe_sort]
      exact Finset.sum_congr rfl fun i _ => hm z _ _
    rw [← h3, map_prod]
    split_ifs with hz
    · exact Finset.prod_eq_one fun w hw => by rw [hz, ht w (Finset.ne_of_mem_erase hw)]
    · exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hz, Finset.mem_univ z⟩) (ht' z hz)
  refine finite_and_etale_of_dualBases (ι := S) r (fun i => i.1.1) (fun i => i.1.2) (fun a => ?_) ?_
  · calc ∑ i : S, r (i.1.2 * a) • i.1.1 = ∑ z, T z a * ∑ i : S, i.1.1 * T z i.1.2 := by
          simp only [Algebra.smul_def, hr, Finset.sum_mul, Finset.mul_sum, map_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun i _ => ?_
          ring
      _ = a := by
          simp only [hmS, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
            h₀, AlgHom.id_apply]
  · have h4 := hmS z₀
    simp only [h₀, AlgHom.id_apply, if_true] at h4
    rw [h4]
    exact isUnit_one

end Algebra
