import Canon.MatrixFactorization.OfMatrix
import Canon.Lemmas.MatrixFactorization.Degree
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Multiplication on a quotient by a monic polynomial, in coordinates

Let `S = ℚ[x_i]` and let `G` be a monic polynomial of degree `r` in one more variable `y` over
`S`.  The quotient `S[y]/(G)` is free over `S` on `1, y, …, y^(r-1)`, and multiplication by a
polynomial `q` followed by reduction modulo `G` has a matrix in these bases.  This file gives these
matrices (`quotMat`), their products, and the degrees of their entries when `q` and `G` are
homogeneous, the variable `y` having degree `2`.

## Main definitions and results

* `MatrixFactorization.IsHomPoly p D`: the coefficient of `y^j` in `p` is homogeneous of degree
  `D - 2 j`.
* `MatrixFactorization.IsHomPoly.modByMonic`: the remainder of a homogeneous polynomial modulo a
  homogeneous monic polynomial is homogeneous.
* `MatrixFactorization.quotMat G r r' q`: the matrix of `p ↦ q p mod G` from polynomials of degree
  less than `r` to polynomials of degree less than `r'`.
* `MatrixFactorization.quotMat_mul`: the product of two such matrices.
-/

open Polynomial

namespace MatrixFactorization

variable {κ : Type}

/-- A polynomial in one variable `y` over `ℚ[x_i]` is homogeneous of degree `D`, the variable `y`
having degree `2`: the coefficient of `y^j` is homogeneous of degree `D - 2 j`. -/
def IsHomPoly (p : (MvPolynomial κ ℚ)[X]) (D : ℤ) : Prop :=
  ∀ j : ℕ, HasDegree (p.coeff j) (D - 2 * j)

namespace IsHomPoly

variable {p q : (MvPolynomial κ ℚ)[X]} {D D' : ℤ}

theorem zero (D : ℤ) : IsHomPoly (0 : (MvPolynomial κ ℚ)[X]) D := fun j => by
  rw [coeff_zero]
  exact HasDegree.zero _

theorem congr (hp : IsHomPoly p D) (h : D = D') : IsHomPoly p D' := h ▸ hp

theorem add (hp : IsHomPoly p D) (hq : IsHomPoly q D) : IsHomPoly (p + q) D := fun j => by
  rw [coeff_add]
  exact (hp j).add (hq j)

theorem neg (hp : IsHomPoly p D) : IsHomPoly (-p) D := fun j => by
  rw [coeff_neg]
  exact (hp j).neg

theorem sub (hp : IsHomPoly p D) (hq : IsHomPoly q D) : IsHomPoly (p - q) D := fun j => by
  rw [coeff_sub]
  exact (hp j).sub (hq j)

theorem C {c : MvPolynomial κ ℚ} (hc : HasDegree c D) : IsHomPoly (Polynomial.C c) D := fun j => by
  rw [coeff_C]
  split_ifs with h
  · subst h
    simpa using hc
  · exact HasDegree.zero _

theorem X : IsHomPoly (Polynomial.X : (MvPolynomial κ ℚ)[X]) 2 := fun j => by
  rw [coeff_X]
  split_ifs with h
  · subst h
    simpa using (HasDegree.one (ι := κ))
  · exact HasDegree.zero _

theorem one : IsHomPoly (1 : (MvPolynomial κ ℚ)[X]) 0 := C HasDegree.one

theorem mul (hp : IsHomPoly p D) (hq : IsHomPoly q D') : IsHomPoly (p * q) (D + D') := fun j => by
  rw [coeff_mul]
  refine HasDegree.sum _ _ _ fun x hx => ?_
  have hx' : x.1 + x.2 = j := Finset.mem_antidiagonal.1 hx
  refine ((hp x.1).mul (hq x.2)).congr ?_
  subst hx'
  push_cast
  ring

theorem X_pow (m : ℕ) : IsHomPoly (Polynomial.X ^ m : (MvPolynomial κ ℚ)[X]) (2 * m) := by
  induction m with
  | zero => simpa using (one (κ := κ))
  | succ m ih =>
    rw [pow_succ]
    exact (ih.mul X).congr (by push_cast; ring)

theorem sum {α : Type} (s : Finset α) (f : α → (MvPolynomial κ ℚ)[X])
    (h : ∀ a ∈ s, IsHomPoly (f a) D) : IsHomPoly (∑ a ∈ s, f a) D := fun j => by
  rw [finsetSum_coeff]
  exact HasDegree.sum _ _ _ fun a ha => h a ha j

/-- The remainder of a homogeneous polynomial modulo a homogeneous monic polynomial is
homogeneous of the same degree. -/
theorem modByMonic {G : (MvPolynomial κ ℚ)[X]} (hG : G.Monic)
    (hGh : IsHomPoly G (2 * G.natDegree)) (hp : IsHomPoly p D) : IsHomPoly (p %ₘ G) D := by
  suffices H : ∀ (m : ℕ) (p : (MvPolynomial κ ℚ)[X]), p.natDegree = m → IsHomPoly p D →
      IsHomPoly (p %ₘ G) D from H _ p rfl hp
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro p hn hp
  by_cases hlt : p.degree < G.degree
  · rwa [(modByMonic_eq_self_iff hG).2 hlt]
  · have hle : G.degree ≤ p.degree := not_lt.1 hlt
    have hp0 : p ≠ 0 := by
      rintro rfl
      rw [degree_zero, le_bot_iff, degree_eq_bot] at hle
      exact hG.ne_zero hle
    have hnat : G.natDegree ≤ p.natDegree := natDegree_le_natDegree hle
    have ha : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hp0
    obtain ⟨t, ht⟩ : ∃ t, t = Polynomial.C p.leadingCoeff * Polynomial.X ^ (p.natDegree - G.natDegree) * G :=
      ⟨_, rfl⟩
    have htdeg : t.degree = p.degree := by
      rw [ht, degree_mul, degree_C_mul_X_pow _ ha, degree_eq_natDegree hp0,
        degree_eq_natDegree hG.ne_zero, ← Nat.cast_add, Nat.sub_add_cancel hnat]
    have htlead : t.leadingCoeff = p.leadingCoeff := by
      rw [ht, leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X_pow, hG.leadingCoeff,
        mul_one, mul_one]
    have hdeg : (p - t).degree < p.degree := degree_sub_lt_left htdeg.symm hp0 htlead.symm
    have hmod : p %ₘ G = (p - t) %ₘ G := by
      refine modByMonic_eq_of_dvd_sub hG ?_
      rw [sub_sub_cancel, ht]
      exact dvd_mul_left _ _
    have hth : IsHomPoly t D := by
      rw [ht]
      refine ((((C (hp p.natDegree)).mul (X_pow _)).mul hGh)).congr ?_
      rw [Nat.cast_sub hnat]
      ring
    rw [hmod]
    by_cases h0 : p - t = 0
    · rw [h0, zero_modByMonic]
      exact zero D
    · exact ih _ (hn ▸ natDegree_lt_natDegree h0 hdeg) _ rfl (hp.sub hth)

end IsHomPoly

/-- The matrix of the map `p ↦ q p mod G` from the polynomials of degree less than `r`, with the
basis `1, y, …, y^(r-1)`, to the polynomials of degree less than `r'`: the entry in row `i` and
column `j` is the coefficient of `y^i` in the remainder of `q y^j` modulo `G`.  For a monic `G` of
degree `r = r'` this is the matrix of multiplication by `q` on `S[y]/(G)`. -/
noncomputable def quotMat (G : (MvPolynomial κ ℚ)[X]) (r r' : ℕ) (q : (MvPolynomial κ ℚ)[X]) :
    Matrix (Fin r') (Fin r) (MvPolynomial κ ℚ) :=
  fun i j => ((q * Polynomial.X ^ (j : ℕ)) %ₘ G).coeff i

theorem quotMat_apply (G : (MvPolynomial κ ℚ)[X]) (r r' : ℕ) (q : (MvPolynomial κ ℚ)[X])
    (i : Fin r') (j : Fin r) :
    quotMat G r r' q i j = ((q * Polynomial.X ^ (j : ℕ)) %ₘ G).coeff i :=
  rfl

/-- The entries of `quotMat` are homogeneous when `q` and the monic polynomial `G` are. -/
theorem hasDegree_quotMat {G : (MvPolynomial κ ℚ)[X]} (hG : G.Monic)
    (hGh : IsHomPoly G (2 * G.natDegree)) {q : (MvPolynomial κ ℚ)[X]} {D : ℤ} (hq : IsHomPoly q D)
    (r r' : ℕ) (i : Fin r') (j : Fin r) :
    HasDegree (quotMat G r r' q i j) (D + 2 * (j : ℕ) - 2 * (i : ℕ)) :=
  (IsHomPoly.modByMonic hG hGh (hq.mul (IsHomPoly.X_pow j))) i

theorem quotMat_add (G : (MvPolynomial κ ℚ)[X]) (r r' : ℕ) (q q' : (MvPolynomial κ ℚ)[X]) :
    quotMat G r r' (q + q') = quotMat G r r' q + quotMat G r r' q' := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.add_apply, quotMat_apply, quotMat_apply, quotMat_apply, add_mul, add_modByMonic,
    coeff_add]

theorem quotMat_zero (G : (MvPolynomial κ ℚ)[X]) (r r' : ℕ) :
    quotMat G r r' 0 = 0 := by
  refine Matrix.ext fun i j => ?_
  rw [quotMat_apply, zero_mul, zero_modByMonic, coeff_zero, Matrix.zero_apply]

theorem quotMat_neg (G : (MvPolynomial κ ℚ)[X]) (r r' : ℕ) (q : (MvPolynomial κ ℚ)[X]) :
    quotMat G r r' (-q) = -quotMat G r r' q := by
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← quotMat_add, neg_add_cancel, quotMat_zero]

theorem quotMat_sub (G : (MvPolynomial κ ℚ)[X]) (r r' : ℕ) (q q' : (MvPolynomial κ ℚ)[X]) :
    quotMat G r r' (q - q') = quotMat G r r' q - quotMat G r r' q' := by
  rw [sub_eq_add_neg, quotMat_add, quotMat_neg, sub_eq_add_neg]

theorem quotMat_C_mul (G : (MvPolynomial κ ℚ)[X]) (r r' : ℕ) (c : MvPolynomial κ ℚ)
    (q : (MvPolynomial κ ℚ)[X]) :
    quotMat G r r' (Polynomial.C c * q) = c • quotMat G r r' q := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.smul_apply, quotMat_apply, quotMat_apply, mul_assoc, ← smul_eq_C_mul,
    smul_modByMonic, coeff_smul]

/-- The matrix of a multiple of the modulus vanishes. -/
theorem quotMat_of_dvd {G : (MvPolynomial κ ℚ)[X]} (hG : G.Monic) (r r' : ℕ)
    {q : (MvPolynomial κ ℚ)[X]} (h : G ∣ q) : quotMat G r r' q = 0 := by
  refine Matrix.ext fun i j => ?_
  rw [quotMat_apply, (modByMonic_eq_zero_iff_dvd hG).2 (Dvd.dvd.mul_right h _), coeff_zero,
    Matrix.zero_apply]

/-- Below the degree of the modulus nothing is reduced. -/
theorem quotMat_apply_of_lt {G : (MvPolynomial κ ℚ)[X]} (hG : G.Monic) (r r' : ℕ)
    {q : (MvPolynomial κ ℚ)[X]} (i : Fin r') (j : Fin r)
    (h : (q * Polynomial.X ^ (j : ℕ)).degree < G.degree) :
    quotMat G r r' q i j = (q * Polynomial.X ^ (j : ℕ)).coeff i := by
  rw [quotMat_apply, (modByMonic_eq_self_iff hG).2 h]

/-- The matrix of multiplication by `1` on `S[y]/(G)` is the identity matrix. -/
theorem quotMat_one {G : (MvPolynomial κ ℚ)[X]} (hG : G.Monic) :
    quotMat G G.natDegree G.natDegree 1 = 1 := by
  refine Matrix.ext fun i j => ?_
  have h : ((1 : (MvPolynomial κ ℚ)[X]) * Polynomial.X ^ (j : ℕ)).degree < G.degree := by
    rw [one_mul, degree_X_pow, degree_eq_natDegree hG.ne_zero]
    exact_mod_cast j.2
  rw [quotMat_apply_of_lt hG _ _ i j h, one_mul, coeff_X_pow, Matrix.one_apply]
  simp only [Fin.ext_iff]

/-- The matrix of multiplication by a constant on `S[y]/(G)` is a scalar matrix. -/
theorem quotMat_C {G : (MvPolynomial κ ℚ)[X]} (hG : G.Monic) (c : MvPolynomial κ ℚ) :
    quotMat G G.natDegree G.natDegree (Polynomial.C c) = c • (1 : Matrix _ _ (MvPolynomial κ ℚ)) := by
  rw [← mul_one (Polynomial.C c), quotMat_C_mul, quotMat_one hG]

/-- A polynomial of degree less than `r` is the sum of its first `r` terms. -/
theorem eq_sum_fin_of_degree_lt {P : (MvPolynomial κ ℚ)[X]} {r : ℕ} (h : P.degree < r) :
    P = ∑ k : Fin r, Polynomial.C (P.coeff k) * Polynomial.X ^ (k : ℕ) := by
  rw [Fin.sum_univ_eq_sum_range (fun k => Polynomial.C (P.coeff k) * Polynomial.X ^ k) r]
  refine Polynomial.ext fun m => ?_
  rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  by_cases hm : m < r
  · rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · intro h'
      exact absurd (Finset.mem_range.2 hm) h'
  · rw [coeff_eq_zero_of_degree_lt (lt_of_lt_of_le h (by exact_mod_cast not_lt.1 hm))]
    symm
    apply Finset.sum_eq_zero
    intro b hb
    have : m ≠ b := fun e => hm (e ▸ Finset.mem_range.1 hb)
    simp [this]

/-- The product of the matrices of `p ↦ q p mod G'` and `p ↦ q' p mod G''` is the matrix of
`p ↦ q' q p mod G''`, as soon as `G''` divides `q' G'`. -/
theorem quotMat_mul {G' G'' : (MvPolynomial κ ℚ)[X]} (hG' : G'.Monic) (hG'' : G''.Monic)
    (r r'' : ℕ) {q q' : (MvPolynomial κ ℚ)[X]} (hdvd : G'' ∣ q' * G') :
    quotMat G'' G'.natDegree r'' q' * quotMat G' r G'.natDegree q = quotMat G'' r r'' (q' * q) := by
  refine Matrix.ext fun i j => ?_
  obtain ⟨P, hP⟩ : ∃ P, P = (q * Polynomial.X ^ (j : ℕ)) %ₘ G' := ⟨_, rfl⟩
  have hPdeg : P.degree < (G'.natDegree : WithBot ℕ) := by
    rw [hP, ← degree_eq_natDegree hG'.ne_zero]
    exact degree_modByMonic_lt _ hG'
  have hsum := eq_sum_fin_of_degree_lt hPdeg
  have h1 : (q' * q * Polynomial.X ^ (j : ℕ)) %ₘ G'' = (q' * P) %ₘ G'' := by
    refine modByMonic_eq_of_dvd_sub hG'' ?_
    have hdiv : q * Polynomial.X ^ (j : ℕ) - P = G' * ((q * Polynomial.X ^ (j : ℕ)) /ₘ G') := by
      rw [hP]
      have := modByMonic_add_div (q * Polynomial.X ^ (j : ℕ)) G'
      linear_combination (-1 : (MvPolynomial κ ℚ)[X]) * this
    have : q' * q * Polynomial.X ^ (j : ℕ) - q' * P
        = q' * G' * ((q * Polynomial.X ^ (j : ℕ)) /ₘ G') := by
      rw [mul_assoc, ← mul_sub, hdiv, mul_assoc]
    rw [this]
    exact Dvd.dvd.mul_right hdvd _
  have h2 : (q' * P) %ₘ G'' = ∑ k : Fin G'.natDegree,
      P.coeff k • ((q' * Polynomial.X ^ (k : ℕ)) %ₘ G'') := by
    have e : q' * P = ∑ k : Fin G'.natDegree, P.coeff k • (q' * Polynomial.X ^ (k : ℕ)) := by
      conv_lhs => rw [hsum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_eq_C_mul]
      ring
    rw [e, ← modByMonicHom_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, modByMonicHom_apply]
  rw [Matrix.mul_apply, quotMat_apply, h1, h2, finsetSum_coeff]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [quotMat_apply, quotMat_apply, coeff_smul, smul_eq_mul, ← hP, mul_comm]

end MatrixFactorization
