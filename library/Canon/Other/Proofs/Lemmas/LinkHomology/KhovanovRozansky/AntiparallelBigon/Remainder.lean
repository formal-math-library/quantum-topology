import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.AntiparallelBigon.Models
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# The first entry left where both crossings are wide

With `u = v + d - a` the second entries of the two wide edges differ by a polynomial `F` of degree
less than `n - 1` in `v` that vanishes where `c = a` and `b = d`. It is written
`F = (a - c) g₂ - (b - d) g₁` with `g₁ + g₂` of exact degree `n - 2` in `v`.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

variable {σ : Type}

/-- A polynomial differs from its image under an endomorphism by an element of any ideal that
contains these differences for the variables. -/
lemma sub_apply_mem_of_forall (I : Ideal (MvPolynomial σ ℚ))
    (φ : MvPolynomial σ ℚ →ₐ[ℚ] MvPolynomial σ ℚ) (h : ∀ i, X i - φ (X i) ∈ I)
    (f : MvPolynomial σ ℚ) : f - φ f ∈ I := by
  have e : Ideal.Quotient.mkₐ ℚ I = (Ideal.Quotient.mkₐ ℚ I).comp φ :=
    MvPolynomial.algHom_ext fun i => Ideal.Quotient.eq.2 (h i)
  exact Ideal.Quotient.eq.1 (AlgHom.congr_fun e f)

/-- A homogeneous element of the ideal of two linear forms has homogeneous coefficients. -/
lemma exists_homogeneous_coefficients {f p q : MvPolynomial σ ℚ} {m : ℕ}
    (hf : HasDegree f (2 * (m : ℤ) + 2)) (hp : HasDegree p 2) (hq : HasDegree q 2)
    (hmem : f ∈ Ideal.span {p, q}) :
    ∃ g h, HasDegree g (2 * (m : ℤ)) ∧ HasDegree h (2 * (m : ℤ)) ∧ f = g * p + h * q := by
  classical
  obtain ⟨g, h, rfl⟩ := Ideal.mem_span_pair.1 hmem
  have hdeg : ∀ u : MvPolynomial σ ℚ, HasDegree (homogeneousComponent m u) (2 * (m : ℤ)) :=
    fun u e he => by
      rw [coeff_homogeneousComponent] at he
      split at he
      · next hc => rw [hc]
      · exact absurd rfl he
  refine ⟨_, _, hdeg g, hdeg h, ?_⟩
  have hrest : ∀ (u r : MvPolynomial σ ℚ) (e : σ →₀ ℕ), HasDegree r 2 → e.degree = m + 1 →
      ((u - homogeneousComponent m u) * r).coeff e = 0 := by
    intro u r e hr he
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    by_contra hne
    have h₂ := hr _ (right_ne_zero_of_mul hne)
    have h₁ := left_ne_zero_of_mul hne
    have hx' : x.1.degree = m := by
      have := congrArg Finsupp.degree (Finset.mem_antidiagonal.1 hx)
      rw [map_add, he] at this
      omega
    rw [coeff_sub, coeff_homogeneousComponent, if_pos hx', sub_self] at h₁
    exact h₁ rfl
  have hright : HasDegree (homogeneousComponent m g * p + homogeneousComponent m h * q)
      (2 * (m : ℤ) + 2) := ((hdeg g).mul hp).add ((hdeg h).mul hq)
  ext e
  by_cases he : e.degree = m + 1
  · have hg := hrest g p e hp he
    have hh := hrest h q e hq he
    rw [sub_mul, coeff_sub, sub_eq_zero] at hg hh
    rw [coeff_add, coeff_add, hg, hh]
  · have h₁ : (g * p + h * q).coeff e = 0 := by
      by_contra hne
      have := hf e hne
      omega
    have h₂ : (homogeneousComponent m g * p + homogeneousComponent m h * q).coeff e = 0 := by
      by_contra hne
      have := hright e hne
      omega
    rw [h₁, h₂]

/-- `u₂` of affine arguments after a map of the coefficients. -/
lemma map_powerSumDiffProd_affine {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (t p₀ p₁ q₀ q₁ : R) (m : ℕ) :
    (powerSumDiffProd (Polynomial.C t + Polynomial.C 1 * Polynomial.X)
        (Polynomial.C p₀ + Polynomial.C p₁ * Polynomial.X)
        (Polynomial.C q₀ + Polynomial.C q₁ * Polynomial.X) m).map φ =
      powerSumDiffProd (Polynomial.C (φ t) + Polynomial.C 1 * Polynomial.X)
        (Polynomial.C (φ p₀) + Polynomial.C (φ p₁) * Polynomial.X)
        (Polynomial.C (φ q₀) + Polynomial.C (φ q₁) * Polynomial.X) m := by
  rw [← Polynomial.coe_mapRingHom, map_powerSumDiffProd]
  simp

namespace AntiparallelBigon

variable (ρ : Bool) (k : ℕ)

/-- The difference `a - c`. -/
def outerFirst : MvPolynomial (Fin 4) ℚ := endCoeff ρ 0 - endCoeff ρ 3

/-- The difference `b - d`. -/
def outerSecond : MvPolynomial (Fin 4) ℚ := endCoeff ρ 2 - endCoeff ρ 1

/-- The second entry of a wide edge after the substitution, in `v`. -/
def wideEntry (c : Fin 2) : Polynomial (MvPolynomial (Fin 4) ℚ) :=
  toUnivariate (substitution elimSide (bothValue ρ)
    (first ρ (k + 1) Finset.univ (PairMap.row c 1)))

lemma wideEntry_degree (c : Fin 2) : HasUnivariateDegree (wideEntry ρ k c) (2 * (k : ℤ)) := by
  refine hasTotalDegree_iff_toUnivariate.1 ((hasTotalDegree_substitution
    ((hasTotalDegree_X _).add (hasTotalDegree_C_of_forall
      ((HasDegree.var _).sub (HasDegree.var _))))
    (hasTotalDegree_rows ρ (k + 1) Finset.univ _).1).congr ?_)
  rw [rowDegree_row]
  simp
  ring

lemma wideEntry_eq :
    wideEntry ρ k 0 = powerSumDiffProd
        (Polynomial.C (endCoeff ρ 1) + Polynomial.C 1 * Polynomial.X)
        (Polynomial.C (endCoeff ρ 0 * (endCoeff ρ 1 - endCoeff ρ 0)) +
          Polynomial.C (endCoeff ρ 0) * Polynomial.X)
        (Polynomial.C 0 + Polynomial.C (endCoeff ρ 1) * Polynomial.X) (k + 2) ∧
      wideEntry ρ k 1 = powerSumDiffProd
        (Polynomial.C (endCoeff ρ 1 - endCoeff ρ 0 + endCoeff ρ 3) +
          Polynomial.C 1 * Polynomial.X)
        (Polynomial.C 0 + Polynomial.C (endCoeff ρ 2) * Polynomial.X)
        (Polynomial.C (endCoeff ρ 3 * (endCoeff ρ 1 - endCoeff ρ 0)) +
          Polynomial.C (endCoeff ρ 3) * Polynomial.X) (k + 2) := by
  obtain ⟨hv, hv'⟩ := substitution_side (bothValue ρ)
  constructor <;>
    rw [wideEntry, first_row] <;> cases ρ <;>
      simp [toUnivariate, corners, endVariable_eq, wideEdgeSecond, map_powerSumDiffProd, hv,
        hv'] <;>
      simp [bothValue] <;> congr 1 <;> ring

/-- The polynomial `F`. -/
def remainder : Polynomial (MvPolynomial (Fin 4) ℚ) := wideEntry ρ k 0 - wideEntry ρ k 1

variable (l : ℕ)

/-- `F` has degree below `n - 1`. -/
lemma coeff_remainder_of_lt {i : ℕ} (hi : l < i) : (remainder ρ (l + 1)).coeff i = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, i = (l + 1) + j := ⟨i - (l + 1), by omega⟩
  rw [remainder, Polynomial.coeff_sub, (wideEntry_eq ρ _).1, (wideEntry_eq ρ _).2,
    coeff_powerSumDiffProd_affine, coeff_powerSumDiffProd_affine, sub_self]

/-- The identification of `c` with `a` and of `b` with `d`. -/
def identifyEnds : MvPolynomial (Fin 4) ℚ →ₐ[ℚ] MvPolynomial (Fin 4) ℚ :=
  aeval fun j => if j = ends ρ 3 then endCoeff ρ 0 else if j = ends ρ 2 then endCoeff ρ 1 else X j

lemma identifyEnds_endCoeff :
    identifyEnds ρ (endCoeff ρ 0) = endCoeff ρ 0 ∧ identifyEnds ρ (endCoeff ρ 1) = endCoeff ρ 1 ∧
      identifyEnds ρ (endCoeff ρ 2) = endCoeff ρ 1 ∧
      identifyEnds ρ (endCoeff ρ 3) = endCoeff ρ 0 := by
  cases ρ <;> simp [identifyEnds, endCoeff, ends]

/-- `F` lies in the ideal of `a - c` and `b - d`. -/
lemma coeff_remainder_mem (i : ℕ) :
    (remainder ρ k).coeff i ∈ Ideal.span {outerFirst ρ, outerSecond ρ} := by
  obtain ⟨h0, h1, h2, h3⟩ := identifyEnds_endCoeff ρ
  have hzero : (remainder ρ k).map (identifyEnds ρ).toRingHom = 0 := by
    rw [remainder, Polynomial.map_sub, (wideEntry_eq ρ k).1, (wideEntry_eq ρ k).2,
      map_powerSumDiffProd_affine, map_powerSumDiffProd_affine, sub_eq_zero]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, map_mul, map_sub, map_zero,
      h0, h1, h2, h3]
    rw [powerSumDiffProd_comm]
    congr 1; ring
  have hi := congrArg (fun u => u.coeff i) hzero
  simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at hi
  have hker : ∀ j, X j - identifyEnds ρ (X j) ∈ Ideal.span {outerFirst ρ, outerSecond ρ} := by
    intro j
    by_cases hj3 : j = ends ρ 3
    · subst hj3
      rw [show X (ends ρ 3) - identifyEnds ρ (X (ends ρ 3)) = (-1) * outerFirst ρ by
        rw [show (X (ends ρ 3) : MvPolynomial (Fin 4) ℚ) = endCoeff ρ 3 from rfl, h3, outerFirst]
        ring]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    by_cases hj2 : j = ends ρ 2
    · subst hj2
      rw [show X (ends ρ 2) - identifyEnds ρ (X (ends ρ 2)) = outerSecond ρ by
        rw [show (X (ends ρ 2) : MvPolynomial (Fin 4) ℚ) = endCoeff ρ 2 from rfl, h2, outerSecond]]
      exact Ideal.subset_span (by simp)
    simp [identifyEnds, hj3, hj2]
  have h := sub_apply_mem_of_forall _ (identifyEnds ρ) hker ((remainder ρ k).coeff i)
  rwa [show identifyEnds ρ ((remainder ρ k).coeff i) = 0 from hi, sub_zero] at h

/-- The specialisation `a = b = 0`, `c = -1`, `d = 1`. -/
def specialEnds : MvPolynomial (Fin 4) ℚ →ₐ[ℚ] ℚ :=
  aeval fun j => if j = ends ρ 3 then -1 else if j = ends ρ 1 then 1 else 0

/-- The top coefficient of `F` there. -/
lemma specialEnds_coeff_remainder :
    specialEnds ρ ((remainder ρ (l + 1)).coeff l) = -((l : ℚ) + 3) := by
  have hs : specialEnds ρ (endCoeff ρ 0) = 0 ∧ specialEnds ρ (endCoeff ρ 1) = 1 ∧
      specialEnds ρ (endCoeff ρ 2) = 0 ∧ specialEnds ρ (endCoeff ρ 3) = -1 := by
    cases ρ <;> simp [specialEnds, endCoeff, ends]
  obtain ⟨h0, h1, h2, h3⟩ := hs
  rw [← coeff_powerSumDiffProd_bigon]
  show (specialEnds ρ).toRingHom _ = _
  rw [← Polynomial.coeff_map]
  refine congrArg (fun u => Polynomial.coeff u l) ?_
  rw [remainder, Polynomial.map_sub, (wideEntry_eq ρ _).1, (wideEntry_eq ρ _).2,
    map_powerSumDiffProd_affine, map_powerSumDiffProd_affine]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, map_mul, map_sub, map_zero,
    h0, h1, h2, h3]
  norm_num [add_comm]
  try ring_nf

/-- The splitting of `F`, with the top coefficient of `g₁ + g₂` a non-zero rational. -/
theorem exists_remainder_split :
    ∃ g₁ g₂ : ℕ → MvPolynomial (Fin 4) ℚ,
      (∀ i ≤ l, HasDegree (g₁ i) (2 * (l : ℤ) - 2 * i) ∧
        HasDegree (g₂ i) (2 * (l : ℤ) - 2 * i)) ∧
      (∀ i, i ≤ l →
        (remainder ρ (l + 1)).coeff i = outerFirst ρ * g₂ i - outerSecond ρ * g₁ i) ∧
      g₁ l + g₂ l = C (-((l : ℚ) + 3)) := by
  have h : ∀ i, ∃ g₁ g₂ : MvPolynomial (Fin 4) ℚ, i ≤ l →
      HasDegree g₁ (2 * (l : ℤ) - 2 * i) ∧ HasDegree g₂ (2 * (l : ℤ) - 2 * i) ∧
        (remainder ρ (l + 1)).coeff i = outerFirst ρ * g₂ - outerSecond ρ * g₁ := by
    intro i
    by_cases hi : i ≤ l
    · obtain ⟨m, rfl⟩ : ∃ m, l = i + m := ⟨l - i, by omega⟩
      have hd : HasDegree ((remainder ρ (i + m + 1)).coeff i) (2 * (m : ℤ) + 2) := by
        rw [remainder, Polynomial.coeff_sub]
        exact ((wideEntry_degree ρ _ 0 i).sub (wideEntry_degree ρ _ 1 i)).congr
          (by push_cast; ring)
      obtain ⟨g, g', hg, hg', he⟩ := exists_homogeneous_coefficients hd
        ((HasDegree.var _).sub (HasDegree.var _)) ((HasDegree.var _).sub (HasDegree.var _))
        (coeff_remainder_mem ρ (i + m + 1) i)
      exact ⟨-g', g, fun _ => ⟨hg'.neg.congr (by push_cast; ring), hg.congr (by push_cast; ring),
        by rw [he]; show g * outerFirst ρ + g' * outerSecond ρ = _; ring⟩⟩
    · exact ⟨0, 0, fun h => absurd h hi⟩
  choose g₁ g₂ hg using h
  refine ⟨g₁, g₂, fun i hi => ⟨(hg i hi).1, (hg i hi).2.1⟩, fun i hi => (hg i hi).2.2, ?_⟩
  obtain ⟨d₁, d₂, he⟩ := hg l le_rfl
  have hconst : ∀ g : MvPolynomial (Fin 4) ℚ, HasDegree g 0 → g = C (constantCoeff g) :=
    fun g hg => MvPolynomial.ext _ _ fun m => by
      by_cases hm : m = 0
      · subst hm; simp [constantCoeff_eq]
      · rw [coeff_C, if_neg (Ne.symm hm)]
        by_contra hne
        exact hm ((Finsupp.degree_eq_zero_iff m).1 (by have := hg m hne; omega))
  have e₁ := hconst _ (d₁.congr (by ring))
  have e₂ := hconst _ (d₂.congr (by ring))
  have hs : constantCoeff (g₁ l) + constantCoeff (g₂ l) = -((l : ℚ) + 3) := by
    rw [← specialEnds_coeff_remainder ρ l, he, e₁, e₂]
    cases ρ <;> simp [specialEnds, outerFirst, outerSecond, endCoeff, ends, add_comm]
  rw [e₁, e₂, ← map_add, hs]

end AntiparallelBigon

end Canon.LinkHomology.KhovanovRozansky
