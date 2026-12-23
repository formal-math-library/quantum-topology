import Canon.Lemmas.StatementNotions.EtaleCohomology.IntegralDescent
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Invariant.Basic

/-!
# Points of a quotient by a finite group

Let a finite group act on a ring `C` with the ring of invariants `B`.  The points of `B` over an
algebraically closed field lift to `C`, and the group acts transitively on the lifts.

## Main results

* `MainEquivalence.exists_smul_eq_of_isInvariant`: the lifts of a point are translates.
* `MainEquivalence.exists_algHom_forall_exists_smul`: points lift.
-/

namespace MainEquivalence

variable {B C K : Type*} (G : Type*) [CommRing B] [CommRing C] [Algebra B C] [Group G] [Finite G]
  [MulSemiringAction G C] [Algebra.IsInvariant B C G] [Field K] [Algebra B K]

open MvPolynomial in
attribute [local instance] algebraMvPolynomial in
/-- The lifts of a point over a field are translates of each other. -/
theorem exists_smul_eq_of_isInvariant [SMulCommClass G B C] (x x' : C →ₐ[B] K) :
    ∃ w : G, ∀ c, x (w • c) = x' c := by
  -- the action on polynomials with one variable for each element of `C`
  have hmap (g : G) (p : MvPolynomial C C) : g • p = map (MulSemiringAction.toRingHom G C g) p :=
    ext _ _ fun m => by rw [coeff_smul, coeff_map, MulSemiringAction.toRingHom_apply]
  let _ : MulSemiringAction G (MvPolynomial C C) :=
    { (inferInstance : DistribMulAction G (MvPolynomial C C)) with
      smul_one := fun g => by rw [hmap, map_one]
      smul_mul := fun g p q => by rw [hmap, hmap, hmap, map_mul] }
  have : SMulCommClass G (MvPolynomial C B) (MvPolynomial C C) := ⟨fun g b p => by
    have h : g • algebraMap (MvPolynomial C B) (MvPolynomial C C) b = algebraMap _ _ b :=
      ext _ _ fun m => by
        rw [coeff_smul, algebraMap_def, coeff_map, Algebra.algebraMap_eq_smul_one, smul_comm,
          smul_one]
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul', h]⟩
  have : Algebra.IsInvariant (MvPolynomial C B) (MvPolynomial C C) G := ⟨fun p hp =>
    mem_range_map_iff_coeffs_subset.2 fun c hc => by
      obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hc
      exact Algebra.IsInvariant.isInvariant (G := G) _ fun g => by rw [← coeff_smul, hp]⟩
  -- two primes over the same prime: both send the variable of `c` to `x' c`
  have h (y : C →ₐ[B] K) : (eval₂Hom y.toRingHom x').comp (algebraMap (MvPolynomial C B) _) =
      eval₂Hom (algebraMap B K) x' := ringHom_ext (fun b => by simp) fun c => by simp
  let P := RingHom.ker (eval₂Hom x.toRingHom x')
  let Q := RingHom.ker (eval₂Hom x'.toRingHom x')
  have : P.IsPrime := RingHom.ker_isPrime _
  have : Q.IsPrime := RingHom.ker_isPrime _
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (MvPolynomial C B)
    (MvPolynomial C C) G P Q (by
      rw [Ideal.under_def, Ideal.under_def, RingHom.comap_ker, RingHom.comap_ker, h, h])
  refine ⟨g⁻¹, fun c => ?_⟩
  have h : X c - MvPolynomial.C c ∈ Q := by simp [Q, RingHom.mem_ker]
  rw [hg, Ideal.mem_pointwise_smul_iff_inv_smul_mem, hmap, RingHom.mem_ker, map_sub, map_X, map_C,
    map_sub, sub_eq_zero] at h
  simpa using h.symm

/-- **Points of a quotient by a finite group** lift, and the group acts transitively on the
lifts. -/
theorem exists_algHom_forall_exists_smul [SMulCommClass G B C] [FaithfulSMul B C] [IsAlgClosed K] :
    ∃ x : C →ₐ[B] K, ∀ x' : C →ₐ[B] K, ∃ w : G, ∀ c, x (w • c) = x' c :=
  have := Algebra.IsInvariant.isIntegral B C G
  have ⟨x⟩ := StatementNotions.IsAlgClosed.nonempty_algHom_of_isIntegral (A := B) C K
    fun p _ => Algebra.IsIntegral.comap_surjective B C p
  ⟨x, exists_smul_eq_of_isInvariant G x⟩

end MainEquivalence
