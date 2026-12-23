import Canon.Lemmas.ModularData.ComplexCharacter
import Canon.Lemmas.ModularData.Kronecker

/-!
# Integrality of a dimension function on the adjoint part of a fusion rule

Let `N` be a fusion rule with Frobenius reciprocity on a finite label set `I` (no commutativity
is assumed) and `F : I → ℝ` a positive multiplicative function (the Frobenius–Perron dimension)
whose squares have a natural number as their sum.  Then `F z` is a natural number for every
label `z` that occurs in the product of a label with its dual
(`exists_natCast_eq_of_fusionCoeff_dual_ne_zero`): the adjoint subcategory of a weakly integral
fusion category is integral (Etingof, Nikshych and Ostrik, *On fusion categories*,
Proposition 8.27).

The source takes a limit of powers of the regular object.  Here the conjugates of the numbers
suffice: a conjugate `χ` of the character `F` is again multiplicative with
`∑ x, χ x * χ (dual x) = ∑ x, F x ^ 2`; it takes conjugate values on dual labels
(`conj_apply_eq_apply_dual_of_frobenius`) and is bounded by `F` in absolute value, so
`‖χ x‖ = F x` for all `x`, hence `χ z = F z` on the labels `z` of the product of `x` with its
dual.  So `F z` is its only conjugate, a rational number, and it is an algebraic integer.
-/

namespace ModularData

open Finset Polynomial
open scoped ComplexConjugate

/-- A complex number that is integral over `ℤ` and is the only complex root of its minimal
polynomial over `ℚ` is an integer. -/
theorem exists_intCast_eq_of_forall_aeval_minpoly {α : ℂ} (hα : IsIntegral ℤ α)
    (h : ∀ r : ℂ, aeval r (minpoly ℚ α) = 0 → r = α) : ∃ m : ℤ, α = m := by
  have hαQ : IsIntegral ℚ α := hα.tower_top
  have hsep : (minpoly ℚ α).Separable := (minpoly.irreducible hαQ).separable
  have hcard := card_rootSet_eq_natDegree (K := ℂ) hsep (IsAlgClosed.splits _)
  have hset : (minpoly ℚ α).rootSet ℂ = {α} := by
    ext r
    rw [mem_rootSet_of_ne (minpoly.ne_zero hαQ), Set.mem_singleton_iff]
    exact ⟨h r, fun hr => hr ▸ minpoly.aeval ℚ α⟩
  have hdeg : (minpoly ℚ α).natDegree = 1 := by
    rw [← hcard]
    simp [hset]
  obtain ⟨q, rfl⟩ := minpoly.natDegree_eq_one_iff.mp hdeg
  have hq : IsIntegral ℤ q := (isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective).mp hα
  obtain ⟨m, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq
  exact ⟨m, by simp⟩

variable {I : Type*} [Fintype I] {N : I → I → I → ℕ} {dual : I → I}

/-- A nonzero complex function that is multiplicative for structure constants with Frobenius
reciprocity takes conjugate values on dual labels: `conj (χ x) = χ (dual x)`.  The structure
constants need not be commutative; the reciprocity is `N (dual x) z y = N x y z`, the adjunction
between the products with `x` and with its dual on the left. -/
theorem conj_apply_eq_apply_dual_of_frobenius
    (hfrob : ∀ x y z, N (dual x) z y = N x y z)
    {χ : I → ℂ} (hχ : ∀ x y, χ x * χ y = ∑ z, (N x y z : ℂ) * χ z) (hχ0 : χ ≠ 0) (x : I) :
    conj (χ x) = χ (dual x) := by
  have hP : (∑ w, conj (χ w) * χ w) ≠ 0 := by
    obtain ⟨w₀, hw₀⟩ := Function.ne_iff.mp hχ0
    have hre : ∀ w, conj (χ w) * χ w = ((Complex.normSq (χ w) : ℝ) : ℂ) := fun w => by
      rw [mul_comm, Complex.mul_conj]
    simp_rw [hre]
    rw [← Complex.ofReal_sum]
    have hpos : 0 < ∑ w, Complex.normSq (χ w) :=
      Finset.sum_pos' (fun w _ => Complex.normSq_nonneg _)
        ⟨w₀, Finset.mem_univ _, Complex.normSq_pos.mpr hw₀⟩
    exact_mod_cast hpos.ne'
  -- the sum of `conj (χ y) * N x y z * χ z` over `y` and `z`, computed in two ways
  have h1 : ∑ y, ∑ z, conj (χ y) * ((N x y z : ℂ) * χ z) = χ x * ∑ w, conj (χ w) * χ w := by
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [← mul_sum, ← hχ x y]
    ring
  have h2 : ∑ y, ∑ z, conj (χ y) * ((N x y z : ℂ) * χ z)
      = conj (χ (dual x)) * ∑ w, conj (χ w) * χ w := by
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun z _ => ?_
    have h3 : conj (χ (dual x)) * conj (χ z) = ∑ y, (N x y z : ℂ) * conj (χ y) := by
      rw [← map_mul, hχ (dual x) z, map_sum]
      exact sum_congr rfl fun y _ => by rw [map_mul, Complex.conj_natCast, hfrob x y z]
    calc ∑ y, conj (χ y) * ((N x y z : ℂ) * χ z)
        = (∑ y, (N x y z : ℂ) * conj (χ y)) * χ z := by
          rw [sum_mul]
          exact sum_congr rfl fun y _ => by ring
      _ = conj (χ (dual x)) * (conj (χ z) * χ z) := by rw [← h3]; ring
  have h4 : χ x = conj (χ (dual x)) := mul_right_cancel₀ hP (h1.symm.trans h2)
  rw [h4, Complex.conj_conj]

/-- **Integrality on the adjoint part.** Let `F` be a positive real multiplicative function for
a fusion rule with Frobenius reciprocity, invariant under the duality, and suppose that the sum
of the squares of its values is a natural number.  Then `F z` is a natural number for every
label `z` that occurs in the product of a label `x` with its dual. -/
theorem exists_natCast_eq_of_fusionCoeff_dual_ne_zero
    (hfrob : ∀ x y z, N (dual x) z y = N x y z)
    {F : I → ℝ} (hF : ∀ x y, F x * F y = ∑ z, (N x y z : ℝ) * F z) (hFpos : ∀ x, 0 < F x)
    (hFdual : ∀ x, F (dual x) = F x) {n : ℕ} (hn : ∑ x, F x ^ 2 = n)
    {x z : I} (hz : N x (dual x) z ≠ 0) : ∃ a : ℕ, F z = a := by
  classical
  -- the character `F`, with complex values
  let χ : I → ℂ := fun w => (F w : ℂ)
  have hχ : ∀ a b, χ a * χ b = ∑ c, (N a b c : ℂ) * χ c := fun a b => by
    simp only [χ]
    rw [← Complex.ofReal_mul, hF a b]
    push_cast
    rfl
  have hχ0 : χ ≠ 0 := fun h0 => by
    have h1 : (F z : ℂ) = 0 := congrFun h0 z
    exact (hFpos z).ne' (by exact_mod_cast h1)
  have hn0 : (n : ℝ) ≠ 0 := by
    rw [← hn]
    exact (sum_pos (fun w _ => pow_pos (hFpos w) 2) ⟨z, mem_univ z⟩).ne'
  -- the relation `∑ w, χ w * χ (dual w) = n`, as a polynomial
  set Q : MvPolynomial I ℚ :=
    ∑ w, MvPolynomial.X w * MvPolynomial.X (dual w) - MvPolynomial.C (n : ℚ) with hQ
  have hQaeval : ∀ ψ : I → ℂ, MvPolynomial.aeval ψ Q = ∑ w, ψ w * ψ (dual w) - (n : ℂ) :=
    fun ψ => by
      rw [hQ, map_sub, map_sum, MvPolynomial.aeval_C, eq_ratCast, Rat.cast_natCast]
      congr 1
      exact sum_congr rfl fun w _ => by rw [map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  have hQχ : MvPolynomial.aeval χ Q = 0 := by
    rw [hQaeval, sub_eq_zero]
    have h1 : ((∑ w, F w ^ 2 : ℝ) : ℂ) = (n : ℂ) := by rw [hn]; norm_cast
    rw [← h1]
    push_cast
    exact sum_congr rfl fun w _ => by simp only [χ]; rw [hFdual, sq]
  -- every conjugate of `F z` is `F z`
  have hroot : ∀ r : ℂ, aeval r (minpoly ℚ (χ z)) = 0 → r = χ z := by
    intro r hr
    have hr' : aeval r (minpoly ℚ (MvPolynomial.aeval χ (MvPolynomial.X z : MvPolynomial I ℚ)))
        = 0 := by
      rw [MvPolynomial.aeval_X]
      exact hr
    obtain ⟨χ', hχ', hrel, rfl⟩ := exists_mul_eq_sum_of_aeval_minpoly hχ hχ0 _ hr'
    rw [MvPolynomial.aeval_X]
    have hsum : ∑ w, χ' w * χ' (dual w) = (n : ℂ) := by
      have h1 := hrel Q hQχ
      rwa [hQaeval, sub_eq_zero] at h1
    have hχ'0 : χ' ≠ 0 := fun h0 => by
      rw [h0] at hsum
      simp only [Pi.zero_apply, mul_zero, sum_const_zero] at hsum
      exact hn0 (by exact_mod_cast hsum.symm)
    have hconj := conj_apply_eq_apply_dual_of_frobenius hfrob hχ' hχ'0
    have hnormsq : ∀ w, χ' w * χ' (dual w) = ((‖χ' w‖ ^ 2 : ℝ) : ℂ) := fun w => by
      rw [← hconj w, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hsum' : ∑ w, ‖χ' w‖ ^ 2 = ∑ w, F w ^ 2 := by
      rw [hn]
      have h1 : ((∑ w, ‖χ' w‖ ^ 2 : ℝ) : ℂ) = (n : ℂ) := by
        rw [← hsum, Complex.ofReal_sum]
        exact sum_congr rfl fun w _ => (hnormsq w).symm
      exact_mod_cast h1
    have hnorm := forall_norm_eq_of_sum_eq hF hFpos hχ' hsum'
    refine eq_of_mul_eq_ofReal hF hFpos hχ' (x := x) (y := dual x) ?_ hz
    rw [hnormsq, hnorm, hFdual, sq]
  obtain ⟨m, hm⟩ := exists_intCast_eq_of_forall_aeval_minpoly
    (isIntegral_of_mul_eq_sum hχ hχ0 z) hroot
  have hm' : F z = (m : ℝ) := by
    have h1 : (F z : ℂ) = (m : ℂ) := hm
    exact_mod_cast h1
  have hm0 : 0 ≤ m := by
    have := hFpos z
    rw [hm'] at this
    exact_mod_cast this.le
  refine ⟨m.toNat, ?_⟩
  rw [hm']
  exact_mod_cast congrArg (Int.cast : ℤ → ℝ) (Int.toNat_of_nonneg hm0).symm

end ModularData
