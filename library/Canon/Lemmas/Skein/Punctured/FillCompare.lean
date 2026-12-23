/-
Comparison of coefficients under the filling of the puncture.
-/
import Canon.Lemmas.Skein.Punctured.Span

/-!
# Comparison of coefficients under the filling of the puncture

Let `φ` be an algebra map from the skein algebra of the once-punctured torus to that of the torus
which sends the class `∂` of the loop round the puncture to `-(A² + A⁻²)` and the family
`Skein.Punctured.slopeBasis` to a linearly independent family.  If `A² + A⁻²` is no unit, a sum
of two multiples of monomials `∂ ^ m * x_u ^ c` whose image is a combination of two members of
the family with unit coefficients, and of a third member, is the combination of these two
members, and the third coefficient vanishes.

## Main results

* `Skein.Punctured.exists_eq_smul_pow_mul_slopeBasis_of_isStd`: a multiple of a monomial is a
  multiple of a power of `∂` times a member of the family `slopeBasis`.
* `Skein.Punctured.add_eq_of_map_add_eq`: the comparison of coefficients.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.Punctured

open Skein.TorusProductToSum

variable (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- A multiple of a monomial `∂ ^ m * x_u ^ c` is a multiple of a power of `∂` times a member of
the family `slopeBasis`. -/
theorem exists_eq_smul_pow_mul_slopeBasis_of_isStd {n : ℕ} {y : SkeinAlgebra o' R A}
    (h : IsStd o' R A n y) :
    ∃ (r : R) (m : ℕ) (j : Option (ℕ × Slope)),
      y = r • (punctureClass o' R A ^ m * slopeBasis o' R A j) := by
  obtain ⟨r, m, c, u, -, hu, rfl⟩ := h
  rcases c with _ | c
  · exact ⟨r, m, none, by simp [slopeBasis]⟩
  · have hv : ∃ v : Slope, slopeClass o' R A v.1 = slopeClass o' R A u := by
      rcases eq_zero_or_isRep_or_isRep_neg u with rfl | h | h
      · exact (not_isCoprime_zero_zero hu).elim
      · exact ⟨⟨u, hu, h⟩, rfl⟩
      · exact ⟨⟨-u, by simpa using hu.neg_neg, h⟩, slopeClass_neg o' R A hu⟩
    obtain ⟨v, hv⟩ := hv
    exact ⟨r, m, some (c, v), by simp [slopeBasis, hv]⟩

variable {o' R A}

/-- The image of a multiple of a monomial under a map which sends `∂` to `-(A² + A⁻²)`. -/
theorem map_smul_pow_mul_slopeBasis
    {φ : SkeinAlgebra o' R A →ₐ[R] SkeinAlgebra Surface.torusOrientation R A}
    (hpun : φ (punctureClass o' R A) =
        -(((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) •
          (1 : SkeinAlgebra Surface.torusOrientation R A)))
    (r : R) (m : ℕ) (j : Option (ℕ × Slope)) :
    φ (r • (punctureClass o' R A ^ m * slopeBasis o' R A j)) =
      (r * (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) ^ m) • φ (slopeBasis o' R A j) := by
  haveI : T2Space (Circle × Circle) := inferInstance
  rw [map_smul, map_mul, map_pow, hpun, ← neg_smul, smul_pow, one_pow, smul_mul_assoc, one_mul,
    smul_smul]

/-- **Comparison of coefficients.**  If `A² + A⁻²` is no unit and the map `φ` sends `∂` to
`-(A² + A⁻²)` and the family `slopeBasis` to a linearly independent family, then a sum of two
multiples of monomials whose image is `p • φ b_i + q • φ b_k + c • φ b_o`, with `p` and `q`
units and `i`, `k`, `o` distinct, equals `p • b_i + q • b_k`, and `c = 0`. -/
theorem add_eq_of_map_add_eq [Nontrivial R]
    (hδ : ¬ IsUnit ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2))
    {φ : SkeinAlgebra o' R A →ₐ[R] SkeinAlgebra Surface.torusOrientation R A}
    (hli : LinearIndependent R (fun i => φ (slopeBasis o' R A i)))
    (hpun : φ (punctureClass o' R A) =
        -(((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) •
          (1 : SkeinAlgebra Surface.torusOrientation R A)))
    {n n' : ℕ} {y y' : SkeinAlgebra o' R A} (hy : IsStd o' R A n y) (hy' : IsStd o' R A n' y')
    {i k o : Option (ℕ × Slope)} (hik : i ≠ k) (hoi : o ≠ i) (hok : o ≠ k)
    {p q : R} (hp : IsUnit p) (hq : IsUnit q) {c : R}
    (h : φ (y + y') = p • φ (slopeBasis o' R A i) + q • φ (slopeBasis o' R A k) +
      c • φ (slopeBasis o' R A o)) :
    c = 0 ∧ y + y' = p • slopeBasis o' R A i + q • slopeBasis o' R A k := by
  classical
  obtain ⟨r, m, j, rfl⟩ := exists_eq_smul_pow_mul_slopeBasis_of_isStd o' R A hy
  obtain ⟨r', m', j', rfl⟩ := exists_eq_smul_pow_mul_slopeBasis_of_isStd o' R A hy'
  rw [map_add, map_smul_pow_mul_slopeBasis hpun, map_smul_pow_mul_slopeBasis hpun] at h
  set d : R := -((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) with hd
  have hdu : ¬ IsUnit d := by rwa [hd, IsUnit.neg_iff]
  have key : ∀ (r : R) (m : ℕ), IsUnit (r * d ^ m) → m = 0 := by
    intro r m hu
    by_contra hm
    exact hdu ((isUnit_pow_iff hm).1 (isUnit_of_mul_isUnit_right hu))
  have h0 : (0 : R) ≠ p := fun h => not_isUnit_zero (h ▸ hp)
  have h0' : (0 : R) ≠ q := fun h => not_isUnit_zero (h ▸ hq)
  have hf : Finsupp.single j (r * d ^ m) + Finsupp.single j' (r' * d ^ m') =
      Finsupp.single i p + Finsupp.single k q + Finsupp.single o c := by
    apply hli
    simp only [map_add, Finsupp.linearCombination_single]
    exact h
  have hi := DFunLike.congr_fun hf i
  have hk := DFunLike.congr_fun hf k
  have ho := DFunLike.congr_fun hf o
  simp only [Finsupp.add_apply, Finsupp.single_apply, if_true, if_neg hik, if_neg hoi, if_neg hok,
    if_neg hik.symm, if_neg hoi.symm, if_neg hok.symm, add_zero, zero_add] at hi hk ho
  by_cases hji : j = i
  · subst hji
    rw [if_neg hik, zero_add] at hk
    have hj'k : j' = k := by
      by_contra hne
      rw [if_neg hne] at hk
      exact h0' hk
    subst hj'k
    rw [if_pos rfl] at hk
    rw [if_pos rfl, if_neg hik.symm, add_zero] at hi
    rw [if_neg hoi.symm, if_neg hok.symm, add_zero] at ho
    have hm : m = 0 := key r m (hi ▸ hp)
    have hm' : m' = 0 := key r' m' (hk ▸ hq)
    subst hm hm'
    rw [pow_zero, mul_one] at hi hk
    refine ⟨ho.symm, ?_⟩
    rw [hi, hk, pow_zero, one_mul, one_mul]
  · rw [if_neg hji, zero_add] at hi
    have hj'i : j' = i := by
      by_contra hne
      rw [if_neg hne] at hi
      exact h0 hi
    subst hj'i
    rw [if_pos rfl] at hi
    rw [if_neg hik, add_zero] at hk
    have hjk : j = k := by
      by_contra hne
      rw [if_neg hne] at hk
      exact h0' hk
    subst hjk
    rw [if_pos rfl] at hk
    rw [if_neg hok.symm, if_neg hoi.symm, add_zero] at ho
    have hm : m = 0 := key r m (hk ▸ hq)
    have hm' : m' = 0 := key r' m' (hi ▸ hp)
    subst hm hm'
    rw [pow_zero, mul_one] at hi hk
    refine ⟨ho.symm, ?_⟩
    rw [hi, hk, pow_zero, one_mul, one_mul, add_comm]

end Skein.Punctured
