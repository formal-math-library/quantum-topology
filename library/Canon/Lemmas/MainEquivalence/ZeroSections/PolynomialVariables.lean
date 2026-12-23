import Canon.Lemmas.ClassicalLanglands.SixOperations.RegularKoszulCoordinates
import Canon.Lemmas.MainEquivalence.Contraction.PolynomialCoordinates
import Canon.Lemmas.MainEquivalence.ZeroSections.TorsionTargets

/-!
# Torsion complexes over the operators on polynomials

The variables of an algebra of polynomials over an algebra with coordinates are a regular sequence,
also for right multiplication on the differential operators, and powers of them move past each
operator.  So complexes on which the variables are locally nilpotent have maps to such complexes in
non-positive degrees.

## Main results

* `SatakeTheory.MainEquivalence.exists_hom_ne_zero_of_polynomial`
-/

noncomputable section

universe u

open CategoryTheory Limits MvPolynomial DerivedCategory DerivedGeometry
open ClassicalLanglands.SixOperations

namespace ClassicalLanglands.SixOperations.RightQuotient

/-- The variables of an algebra of polynomials are a regular sequence. -/
theorem isRightRegular_X {S B : Type*} [CommRing S] [CommRing B] {n : ℕ}
    (e : MvPolynomial (Fin n) S ≃+* B) : IsRightRegular fun i => e (X i) := by
  have h (j : ℕ) (p : MvPolynomial (Fin n) S) :
      e p ∈ leftIdeal (fun i => e (X i)) j ↔ p ∈ Ideal.span (X '' {i : Fin n | i.1 < j}) := by
    have h' : leftIdeal (fun i => e (X i)) j =
        (Ideal.span (X '' {i : Fin n | i.1 < j})).map (e : MvPolynomial (Fin n) S →+* B) := by
      rw [Ideal.map_span, Set.image_image]
      rfl
    exact h' ▸ Ideal.apply_mem_of_equiv_iff
  intro i x hx
  obtain ⟨p, rfl⟩ := e.surjective x
  rw [h, mem_ideal_span_X_image]
  rw [← map_mul, h, mem_ideal_span_X_image] at hx
  intro α hα
  obtain ⟨l, hl, hl'⟩ := hx (α + Finsupp.single i 1) (by
    rw [mem_support_iff, coeff_mul_X]
    exact mem_support_iff.1 hα)
  refine ⟨l, hl, ?_⟩
  rwa [Finsupp.add_apply, Finsupp.single_eq_of_ne (ne_of_lt hl), add_zero] at hl'

end ClassicalLanglands.SixOperations.RightQuotient

namespace SatakeTheory.MainEquivalence

/-- If the commutator with `g` is nilpotent on `P`, powers of `g` move past `P`. -/
theorem exists_pow_mul_eq_mul_pow {E : Type*} [Ring E] {g P : E} {n : ℕ}
    (hP : (fun P => P * g - g * P)^[n] P = 0) (m : ℕ) : ∃ Q, g ^ (n + m) * P = Q * g ^ m := by
  induction n generalizing P m with
  | zero => exact ⟨0, by rw [show P = 0 from hP, mul_zero, zero_mul]⟩
  | succ n ih =>
    induction m with
    | zero => exact ⟨g ^ (n + 1) * P, by rw [pow_zero, mul_one, add_zero]⟩
    | succ m ihm =>
      obtain ⟨Q, hQ⟩ := ihm
      obtain ⟨Q', hQ'⟩ := ih hP (m + 1)
      refine ⟨Q - Q', ?_⟩
      rw [sub_mul, ← hQ', mul_sub, pow_succ _ m, ← mul_assoc Q, ← hQ, ← mul_assoc, ← mul_assoc,
        ← pow_succ, add_right_comm n 1 m, add_assoc n m 1, sub_sub_cancel]
      congr 2
      omega

/-- Commutators with functions are locally nilpotent on differential operators. -/
theorem exists_iterate_commutator_eq_zero {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (f : A) (P : differentialOperators k A) :
    ∃ n : ℕ, (fun P => P * mulOperator f - mulOperator f * P)^[n] P = 0 := by
  obtain ⟨n, hP⟩ := P.2
  refine ⟨n + 1, ?_⟩
  induction n generalizing P with
  | zero =>
    have h : P * mulOperator f = mulOperator f * P := Subtype.ext (LinearMap.ext (hP f))
    exact sub_eq_zero.2 h
  | succ n ih => exact ih _ (hP f)

/-- **Complexes over the operators on polynomials on which the variables are locally nilpotent** and
that have cohomology in degree `0` have a map that is not zero to such a complex in non-positive
degrees. -/
theorem exists_hom_ne_zero_of_polynomial {k S B : Type u} [Field k] [CharZero k] [CommRing S]
    [CommRing B] [Algebra k S] [Algebra k B] [Algebra S B] [IsScalarTower k S B]
    [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k B))] {m n : ℕ}
    (c : CoordinateSystem k S (Fin m)) (e : MvPolynomial (Fin n) S ≃ₐ[S] B)
    {Q : DerivedCategory (ModuleCat.{u} (differentialOperators k B))}
    (hQ : ∀ i, powerTorsion (mulOperator (e (X i)) : differentialOperators k B) Q)
    (h₀ : ¬ IsZero ((homologyFunctor _ 0).obj Q)) :
    ∃ J : DerivedCategory (ModuleCat.{u} (differentialOperators k B)),
      (∀ i, powerTorsion (mulOperator (e (X i)) : differentialOperators k B) J) ∧
        (∀ j : ℤ, 0 < j → IsZero ((homologyFunctor _ j).obj J)) ∧ ∃ φ : Q ⟶ J, φ ≠ 0 := by
  have hc (f g : B) : Commute (mulOperator f : differentialOperators k B) (mulOperator g) :=
    (Commute.all f g).map mulOperator
  refine RightQuotient.exists_hom_ne_zero (A := differentialOperators k B)
    (a := fun i => mulOperator (e (X i))) (fun i j => hc _ _)
    (RightQuotient.isRightRegular_coeff (c.polynomial e).differentialFrame _
      (RightQuotient.isRightRegular_X e.toRingEquiv)) (fun i P => ?_) hQ h₀
  obtain ⟨l, hl⟩ := exists_iterate_commutator_eq_zero (e (X i)) P
  obtain ⟨Q, hQ⟩ := exists_pow_mul_eq_mul_pow (E := differentialOperators k B) hl 1
  refine ⟨l + 1, ?_⟩
  rw [hQ, pow_one]
  exact Submodule.smul_mem _ Q (Submodule.subset_span ⟨i, i.2, rfl⟩)

end SatakeTheory.MainEquivalence

end
