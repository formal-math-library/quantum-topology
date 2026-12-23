import Canon.Lemmas.MainEquivalence.Slice.FixedParameters
import Mathlib.RingTheory.Smooth.Basic

/-!
# Slice families over open sets of the line are smooth

The total space of a slice family over `R[a, b]`, where `a b` is the coordinate of an open set
`Spec R` of the line, is an open set of the plane.

## Main results

* `MainEquivalence.SliceFamily.smooth`
-/

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands

namespace MainEquivalence.SliceFamily

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]

/-- The terms of non-zero coefficients are not zero. -/
theorem eq_zero_of_term {R : Type u} [CommRing R] [IsDomain R] [Algebra k R] {s : R}
    (S : SliceFamily H X s) (hs : s ≠ 0) {n : ℤ} {r : R} (h : S.term n r = 0) : r = 0 := by
  have h' : S.param (r * s ^ (n.toNat + (-n).toNat)) =
      S.term n r * (S.neg ^ n.toNat * S.pos ^ (-n).toNat) := by
    rw [map_mul, map_pow, ← S.pos_mul_neg, term]
    ring
  rw [h, zero_mul, ← map_zero S.param] at h'
  exact (mul_eq_zero.1 (S.param_injective h')).resolve_right (pow_ne_zero _ hs)

/-- Over an open set of the line the total space of a slice family is smooth. -/
theorem smooth {f : Polynomial k} (hf : f ≠ 0)
    (S : SliceFamily H X (algebraMap (Polynomial k) (Localization.Away f) .X)) :
    Algebra.Smooth k S.family.toBunPoint.algebra := by
  have := IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hf)
  have hinj : Function.Injective (algebraMap (Polynomial k) (Localization.Away f)) :=
    IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hf)
  let φ : MvPolynomial Bool k →ₐ[k] S.family.toBunPoint.algebra :=
    MvPolynomial.aeval (Bool.rec S.neg S.pos)
  let q : Polynomial k →ₐ[k] MvPolynomial Bool k := Polynomial.aeval (.X true * .X false)
  have hq (p : Polynomial k) : φ (q p) = S.param (algebraMap _ _ p) := by
    suffices φ.comp q = S.param.comp (Algebra.algHom k _ _) from DFunLike.congr_fun this p
    refine Polynomial.algHom_ext (Eq.trans ?_ S.pos_mul_neg)
    simp [φ, q]
  let _ := φ.toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial Bool k) S.family.toBunPoint.algebra :=
    .of_algebraMap_eq' φ.comp_algebraMap.symm
  have hu : IsUnit (φ (q f)) := by
    rw [hq]
    exact (IsLocalization.Away.algebraMap_isUnit f).map S.param
  have : IsLocalization.Away (q f) S.family.toBunPoint.algebra := by
    refine .mk _ hu (fun x => ?_) fun p p' h => ⟨0, ?_⟩
    · obtain ⟨P, rfl⟩ := S.exists_eq x
      change ∃ n a, _ * φ (q f) ^ n = φ a
      induction P using MvPolynomial.induction_on with
      | C r =>
        obtain ⟨n, p, hp⟩ := IsLocalization.Away.surj f r
        exact ⟨n, q p, by rw [hq, hq, MvPolynomial.eval₂_C, ← hp, map_mul, map_pow]; rfl⟩
      | add P Q hP hQ =>
        obtain ⟨n, p, hp⟩ := hP
        obtain ⟨m, p', hp'⟩ := hQ
        exact ⟨n + m, p * q f ^ m + p' * q f ^ n, by
          rw [MvPolynomial.eval₂_add, map_add, map_mul, map_mul, ← hp, ← hp', map_pow, map_pow]
          ring⟩
      | mul_X P i hP =>
        obtain ⟨n, p, hp⟩ := hP
        exact ⟨n, p * .X i, by
          rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul, ← hp, MvPolynomial.aeval_X]
          ring⟩
    · rw [pow_zero, one_mul, one_mul]
      refine (injective_iff_map_eq_zero φ).2 (fun p hp => ?_) h
      have hX : MvPolynomial.X true * MvPolynomial.X false = q.toRingHom .X :=
        (Polynomial.aeval_X _).symm
      obtain ⟨r, hr⟩ := exists_eval₂_eq_sum hX (p.map Polynomial.C)
      have hp' : (p.map Polynomial.C).eval₂ q.toRingHom
          (Bool.rec (.X false) (.X true)) = p := by
        have h₁ : q.toRingHom.comp Polynomial.C = MvPolynomial.C := RingHom.ext (q.commutes ·)
        have h₂ : (Bool.rec (.X false) (.X true) : Bool → MvPolynomial Bool k) = .X := by
          ext1 i
          cases i <;> rfl
        rw [MvPolynomial.eval₂_map, h₁, h₂, MvPolynomial.eval₂_eta]
      rw [hp'] at hr
      have hr' : ∑ n ∈ r.support, S.term n (algebraMap _ _ (r n)) = 0 := by
        rw [← hp, hr, map_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [map_mul, map_mul, map_pow, map_pow]
        rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
        exact congrArg (· * _) (hq (r n)).symm
      obtain ⟨δ, hδ⟩ := S.exists_weights
      have h₀ : r = 0 := by
        rw [← Finsupp.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
        refine fun n hn => Finsupp.mem_support_iff.1 hn (hinj ?_)
        rw [map_zero]
        exact S.eq_zero_of_term (fun h => Polynomial.X_ne_zero (hinj (h.trans (map_zero _).symm)))
          (eq_zero_of_sum_eq_zero (δ : _ →+ _) (fun n => hδ n _) hr' hn)
      rw [hr, h₀]
      simp
  have := Algebra.Smooth.of_isLocalization_Away (A := S.family.toBunPoint.algebra) (q f)
  have : Algebra.Smooth k (MvPolynomial Bool k) := ⟨inferInstance, inferInstance⟩
  exact Algebra.Smooth.comp k (MvPolynomial Bool k) _

end MainEquivalence.SliceFamily
