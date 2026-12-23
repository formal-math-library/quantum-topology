import Canon.Other.Proofs.Lemmas.CharacterVariety.SurfaceRelator.AlgebraicHull
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.IsIntegral

/-!
# Parameters that generate a field of full transcendence degree

A spanning family no larger than the transcendence degree is algebraically independent, and a
quadratic over a transcendental `p` whose discriminant and constant coefficient do not vanish has
no root in the field that `p` generates.
-/

open Set

namespace Canon

variable {k : Type*} [Field k] {K : Type*} [Field K] [Algebra k K]

/-- If every element is algebraic over a finite set no larger than the transcendence degree then
the set is algebraically independent. -/
theorem algebraicIndependent_of_algebraicHull_eq_top {S : Finset K}
    (hS : algebraicHull k (S : Set K) = ⊤) (hcard : (S.card : Cardinal) ≤ Algebra.trdeg k K) :
    AlgebraicIndependent k ((↑) : S → K) := by
  have hrange : Set.range ((↑) : S → K) = (S : Set K) := Subtype.range_coe
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range ((↑) : S → K))) K := by
    rw [hrange, ← AlgebraicIndependent.matroid_spanning_iff, Matroid.spanning_iff,
      ← coe_algebraicHull, hS]
    simp
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k ((↑) : S → K)
    (by simpa using hcard)).1

/-- The quadratic `h² - L p h - (M p² + N)` in a transcendental `p` has no root in the field that
`p` generates, if the discriminant `L² + 4 M` and the constant `N` are nonzero elements of the
ground field. -/
theorem mul_self_ne_of_transcendental {F : IntermediateField k K} {p : K}
    (hp : Transcendental F p) {L M N : F} (hdisc : L ^ 2 + 4 * M ≠ 0) (hN : N ≠ 0) {h : K}
    (hh : h ∈ IntermediateField.adjoin F {p}) : h * h ≠ L * p * h + (M * p ^ 2 + N) := by
  classical
  intro heq
  have hinj : Function.Injective (Polynomial.aeval p : Polynomial F →ₐ[F] K) :=
    transcendental_iff_injective.1 hp
  set B : Polynomial F := Polynomial.C L * Polynomial.X with hB
  set D : Polynomial F := Polynomial.C M * Polynomial.X ^ 2 + Polynomial.C N with hD
  have hBD : Polynomial.aeval p B = L * p ∧ Polynomial.aeval p D = M * p ^ 2 + N := by
    simp [hB, hD, IntermediateField.algebraMap_apply]
  obtain ⟨r, t, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff F h).1 hh
  rcases eq_or_ne t 0 with rfl | ht
  · refine hN (Polynomial.C_eq_zero.1 (hinj ?_))
    have h0 : Polynomial.aeval p D = 0 := by rw [hBD.2]; simpa using heq.symm
    have h0' : D = 0 := hinj (by rw [h0, map_zero])
    have := congrArg (Polynomial.coeff · 0) h0'
    simp [hD, Polynomial.coeff_C] at this
    simp [this]
  have ht' : Polynomial.aeval p t ≠ 0 := fun e => ht (hinj (by rw [e, map_zero]))
  have hrt : r * r = B * r * t + D * (t * t) := hinj (by
    simp only [map_add, map_mul, hBD.1, hBD.2]
    have := congrArg (· * Polynomial.aeval p t ^ 2) heq
    field_simp at this
    linear_combination this)
  obtain ⟨r', t', er, et, hu⟩ := extract_gcd r t
  have hg : GCDMonoid.gcd r t ≠ 0 := fun e => ht (by rw [et, e, zero_mul])
  have hrt' : r' * r' = B * r' * t' + D * (t' * t') := by
    refine mul_left_cancel₀ (mul_ne_zero hg hg) ?_
    generalize GCDMonoid.gcd r t = g at er et
    subst er et
    linear_combination hrt
  have hco : IsCoprime t' (r' * r') :=
    IsCoprime.mul_right ((gcd_isUnit_iff _ _).1 hu).symm ((gcd_isUnit_iff _ _).1 hu).symm
  obtain ⟨c, hc, rfl⟩ := Polynomial.isUnit_iff.1
    (hco.isUnit_of_dvd' dvd_rfl ⟨B * r' + D * t', by linear_combination hrt'⟩)
  set q := r' * Polynomial.C c⁻¹ with hq
  have hq2 : q * q = B * q + D := by
    have hcc : Polynomial.C c * Polynomial.C c⁻¹ = (1 : Polynomial F) := by
      rw [← map_mul, mul_inv_cancel₀ hc.ne_zero, map_one]
    linear_combination Polynomial.C c⁻¹ ^ 2 * hrt' +
      (B * r' * Polynomial.C c⁻¹ + D * (Polynomial.C c * Polynomial.C c⁻¹ + 1)) * hcc
  have hq1 : q.natDegree ≤ 1 := by
    by_contra! hlt
    have hq0 : q ≠ 0 := fun e => by simp [e] at hlt
    have h1 : (B * q + D).natDegree ≤ q.natDegree + 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine Polynomial.natDegree_mul_le.trans ?_
        have : B.natDegree ≤ 1 := by rw [hB]; compute_degree
        omega
      · have : D.natDegree ≤ 2 := by rw [hD]; compute_degree
        omega
    rw [← hq2, Polynomial.natDegree_mul hq0 hq0] at h1
    omega
  obtain ⟨u, v, e⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one hq1
  rw [e] at hq2
  have c0 := congrArg (Polynomial.coeff · 0) hq2
  have c1 := congrArg (Polynomial.coeff · 1) hq2
  have c2 := congrArg (Polynomial.coeff · 2) hq2
  simp [hB, hD, Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ,
    Polynomial.coeff_C, Polynomial.coeff_X] at c0 c1 c2
  have hv : v ≠ 0 := fun h0 => hN (by simp [← c0, h0])
  have h2 : 2 * u - L = 0 :=
    (mul_eq_zero.1 (show v * (2 * u - L) = 0 by linear_combination c1)).resolve_left hv
  exact hdisc (by linear_combination -4 * c2 + (2 * u - L) * h2)

end Canon
