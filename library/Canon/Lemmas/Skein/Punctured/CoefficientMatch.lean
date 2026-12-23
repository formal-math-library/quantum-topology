/-
Comparison of coefficients for the images of multiples of monomials under an algebra map.
-/
import Canon.Lemmas.Skein.Punctured.Line

/-!
# Comparison of coefficients under the filling

The skein algebra of the punctured torus is spanned by the monomials `∂ ^ m * x_u ^ c` in the
class `∂` of the loop round the puncture and the classes `x_u` of the curves of the various
slopes.  An algebra map `φ` which sends `∂` to the scalar `-d` and the family
`Skein.Punctured.slopeBasis` to a linearly independent family allows to read off a sum of
multiples of monomials from its image.  This file has the tools.

## Main statements

* `Skein.Punctured.eq_and_eq_of_smul_add_smul_eq`: comparison of coefficients in a linearly
  independent family, for two terms.
* `Skein.Punctured.IsStd.exists_map_eq`: the image of a multiple of a monomial.
* `Skein.Punctured.eq_zero_of_isUnit_mul_neg_pow`: a unit coefficient of the image forces the
  exponent of `∂` to be zero, if `d` is not a unit.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.Punctured

open Skein.TorusProductToSum

section LinearIndependent

variable {ι R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {v : ι → M}

open Classical in
/-- The combinatorial core of the comparison of coefficients: if the coefficients of the indices
`a ≠ b` in `s₀ e_{j₀} + s₁ e_{j₁}` are `t₀ ≠ 0` and `t₁ ≠ 0`, then `j₀, j₁` are `a, b` in some
order, with the matching coefficients. -/
theorem eq_and_eq_of_ite_add_ite_eq {a b j₀ j₁ : ι} (hab : a ≠ b) {s₀ s₁ t₀ t₁ : R}
    (ht₀ : t₀ ≠ 0) (ht₁ : t₁ ≠ 0)
    (ha : (if j₀ = a then s₀ else 0) + (if j₁ = a then s₁ else 0) = t₀)
    (hb : (if j₀ = b then s₀ else 0) + (if j₁ = b then s₁ else 0) = t₁) :
    (j₀ = a ∧ j₁ = b ∧ s₀ = t₀ ∧ s₁ = t₁) ∨ (j₀ = b ∧ j₁ = a ∧ s₀ = t₁ ∧ s₁ = t₀) := by
  by_cases h0 : j₀ = a
  · have h0b : j₀ ≠ b := fun h' => hab (h0.symm.trans h')
    rw [if_neg h0b, zero_add] at hb
    by_cases h1 : j₁ = b
    · have h1a : j₁ ≠ a := fun h' => hab (h'.symm.trans h1)
      rw [if_pos h0, if_neg h1a, add_zero] at ha
      rw [if_pos h1] at hb
      exact Or.inl ⟨h0, h1, ha, hb⟩
    · rw [if_neg h1] at hb
      exact (ht₁ hb.symm).elim
  · rw [if_neg h0, zero_add] at ha
    by_cases h1 : j₁ = a
    · have h1b : j₁ ≠ b := fun h' => hab (h1.symm.trans h')
      rw [if_pos h1] at ha
      rw [if_neg h1b, add_zero] at hb
      by_cases h0b : j₀ = b
      · rw [if_pos h0b] at hb
        exact Or.inr ⟨h0b, h1, hb, ha⟩
      · rw [if_neg h0b] at hb
        exact (ht₁ hb.symm).elim
    · rw [if_neg h1] at ha
      exact (ht₀ ha.symm).elim

/-- **Comparison of coefficients, two terms.**  In a linearly independent family `v`, if
`s₀ • v j₀ + s₁ • v j₁ = t₀ • v a + t₁ • v b` with `a ≠ b` and `t₀, t₁ ≠ 0`, then `j₀, j₁` are
`a, b` in some order, with the matching coefficients. -/
theorem eq_and_eq_of_smul_add_smul_eq (hv : LinearIndependent R v) {a b j₀ j₁ : ι}
    (hab : a ≠ b) {s₀ s₁ t₀ t₁ : R} (ht₀ : t₀ ≠ 0) (ht₁ : t₁ ≠ 0)
    (h : s₀ • v j₀ + s₁ • v j₁ = t₀ • v a + t₁ • v b) :
    (j₀ = a ∧ j₁ = b ∧ s₀ = t₀ ∧ s₁ = t₁) ∨ (j₀ = b ∧ j₁ = a ∧ s₀ = t₁ ∧ s₁ = t₀) := by
  classical
  have E : Finsupp.single j₀ s₀ + Finsupp.single j₁ s₁ =
      Finsupp.single a t₀ + Finsupp.single b t₁ := by
    apply hv
    simp only [map_add, Finsupp.linearCombination_single]
    exact h
  have Ea := DFunLike.congr_fun E a
  have Eb := DFunLike.congr_fun E b
  simp only [Finsupp.add_apply, Finsupp.single_apply, if_true, if_neg hab, if_neg hab.symm,
    add_zero, zero_add] at Ea Eb
  exact eq_and_eq_of_ite_add_ite_eq hab ht₀ ht₁ Ea Eb

end LinearIndependent

/-- If `r * (-d) ^ m` is a unit and `d` is not, then `m = 0`. -/
theorem eq_zero_of_isUnit_mul_neg_pow {R : Type*} [CommRing R] {d r : R} (hd : ¬ IsUnit d)
    {m : ℕ} (h : IsUnit (r * (-d) ^ m)) : m = 0 := by
  by_contra hm
  have h1 : IsUnit ((-d) ^ m) := isUnit_of_mul_isUnit_right h
  have h2 : IsUnit (-d) := (isUnit_pow_iff hm).1 h1
  exact hd (by simpa using h2.neg)

variable (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- The class of the curve of a chosen slope is a member of the family
`Skein.Punctured.slopeBasis`. -/
theorem slopeBasis_some_zero (v : Slope) :
    slopeBasis o' R A (some (0, v)) = slopeClass o' R A v.1 :=
  pow_one _

/-- The powers of the class of the curve of a chosen slope are members of the family
`Skein.Punctured.slopeBasis`. -/
theorem slopeBasis_some (k : ℕ) (v : Slope) :
    slopeBasis o' R A (some (k, v)) = slopeClass o' R A v.1 ^ (k + 1) :=
  rfl

/-- Every power of the class of a curve of coprime slope is a member of the family
`Skein.Punctured.slopeBasis`. -/
theorem exists_slopeBasis_eq_pow {u : ℤ × ℤ} (hu : IsCoprime u.1 u.2) (c : ℕ) :
    ∃ j, slopeClass o' R A u ^ c = slopeBasis o' R A j := by
  rcases c with _ | c
  · exact ⟨none, pow_zero _⟩
  · have hv : ∃ v : Slope, slopeClass o' R A v.1 = slopeClass o' R A u := by
      rcases eq_zero_or_isRep_or_isRep_neg u with rfl | h | h
      · exact (not_isCoprime_zero_zero hu).elim
      · exact ⟨⟨u, hu, h⟩, rfl⟩
      · exact ⟨⟨-u, by simpa using hu.neg_neg, h⟩, slopeClass_neg o' R A hu⟩
    obtain ⟨v, hv⟩ := hv
    exact ⟨some (c, v), by rw [slopeBasis_some, hv]⟩

variable {o' R A}

/-- **The image of a multiple of a monomial.**  Let `φ` be an algebra map on the skein algebra
of the punctured torus which sends the class `∂` of the loop round the puncture to the scalar
`-d`.  A multiple `y` of a monomial is `r • (∂ ^ m * b)` for a member `b` of the family
`Skein.Punctured.slopeBasis`, and then `φ y = (r * (-d) ^ m) • φ b`. -/
theorem IsStd.exists_map_eq {S : Type*} [Ring S] [Algebra R S]
    (φ : SkeinAlgebra o' R A →ₐ[R] S) {d : R}
    (hpun : φ (punctureClass o' R A) = -(d • (1 : S))) {n : ℕ} {y : SkeinAlgebra o' R A}
    (hy : IsStd o' R A n y) :
    ∃ (r : R) (m : ℕ) (j : Option (ℕ × Slope)),
      y = r • (punctureClass o' R A ^ m * slopeBasis o' R A j) ∧
        φ y = (r * (-d) ^ m) • φ (slopeBasis o' R A j) := by
  obtain ⟨r, m, c, u, -, hu, rfl⟩ := hy
  obtain ⟨j, hj⟩ := exists_slopeBasis_eq_pow o' R A hu c
  refine ⟨r, m, j, by rw [hj], ?_⟩
  have hpow : (-(d • (1 : S))) ^ m = (-d) ^ m • (1 : S) := by
    rw [← neg_smul, smul_pow, one_pow]
  rw [hj, map_smul, map_mul, map_pow, hpun, hpow, smul_mul_assoc, one_mul, smul_smul]

end Skein.Punctured
