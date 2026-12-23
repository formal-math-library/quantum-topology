import Canon.Lemmas.MainEquivalence.Kernels.ConstantRoots

/-!
# Vectors with constant squares over polynomial rings

Let an invertible module over `S[σ]` have a perfect pairing into `S[σ]`. Near each prime of `S` it
has a vector whose square is a unit of `S`.

## Main results

* `SatakeTheory.MainEquivalence.exists_constantCoeff_square_notMem`
* `SatakeTheory.MainEquivalence.exists_square_eq_C`
-/

universe u

open MvPolynomial
open LanglandsTheory.RootAlgebra (exists_sum_eq_one pairing_comm pairing_smul)

namespace SatakeTheory.MainEquivalence

variable {S σ : Type*} {R N : Type u} [CommRing S] [Algebra ℚ S] [CommRing R]
  (e : R ≃+* MvPolynomial σ S) [AddCommGroup N] [Module R N] [Module.Invertible R N]
  {q : N →ₗ[R] N →ₗ[R] R} (hq : Function.Surjective (TensorProduct.lift q))

include hq

/-- Some vector has a square that does not vanish at a given point of the zero section. -/
theorem exists_constantCoeff_square_notMem (p : Ideal S) [p.IsPrime] :
    ∃ n, constantCoeff (e (q n n)) ∉ p := by
  by_contra! h
  obtain ⟨l, a, b, hab⟩ := exists_sum_eq_one hq
  refine Ideal.one_notMem p ?_
  have h₂ : IsUnit (2 : S) :=
    map_ofNat (algebraMap ℚ S) 2 ▸ (IsUnit.mk0 (2 : ℚ) two_ne_zero).map (algebraMap ℚ S)
  have key (x y) : constantCoeff (e (q x y)) ∈ p := by
    have h' := p.sub_mem (p.sub_mem (h (x + y)) (h x)) (h y)
    rw [← map_sub, ← map_sub, ← map_sub, ← map_sub] at h'
    have e' : q (x + y) (x + y) - q x x - q y y = 2 * q x y := by
      simp only [map_add, LinearMap.add_apply, pairing_comm q y x]
      ring
    rw [e', map_mul, map_mul, map_ofNat, map_ofNat] at h'
    exact (p.unit_mul_mem_iff_mem h₂).1 h'
  rw [← map_one constantCoeff, ← map_one e, ← hab, map_sum, map_sum]
  exact sum_mem fun i _ ↦ key _ _

/-- A vector whose square is a unit at zero gives one whose square is this unit. -/
theorem exists_square_eq_C [IsReduced S] [Finite σ] {n : N} {u : S} (hu : IsUnit u)
    (hn : constantCoeff (e (q n n)) = u) : ∃ m, q m m = e.symm (C u) := by
  obtain ⟨v, rfl⟩ := hu
  have hv : e.symm (C (v⁻¹ : Sˣ)) * e.symm (C (v : S)) = 1 := by
    rw [← map_mul, ← map_mul, v.inv_mul, map_one, map_one]
  have hs : Function.Surjective (TensorProduct.lift (e.symm (C (v⁻¹ : Sˣ)) • q)) := by
    intro r
    obtain ⟨t, ht⟩ := hq (e.symm (C (v : S)) * r)
    refine ⟨t, ?_⟩
    have : TensorProduct.lift (e.symm (C (v⁻¹ : Sˣ)) • q) =
      e.symm (C (v⁻¹ : Sˣ)) • TensorProduct.lift q := TensorProduct.ext' fun _ _ ↦ rfl
    rw [this, LinearMap.smul_apply, ht, smul_eq_mul, ← mul_assoc, hv, one_mul]
  obtain ⟨m, hm⟩ := exists_square_eq_one e hs (n := n) (by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, map_mul, map_mul,
      e.apply_symm_apply, constantCoeff_C, hn, v.inv_mul])
  refine ⟨m, ?_⟩
  rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul] at hm
  rw [← mul_one (e.symm (C (v : S))), ← hm, ← mul_assoc, mul_comm (e.symm (C (v : S))), hv, one_mul]

end SatakeTheory.MainEquivalence
