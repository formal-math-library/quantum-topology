/-
The number of distinct complex roots, as a function of the zero pattern of finitely many
polynomials in the parameters.
-/
import Canon.Lemmas.RealAlgebraic.RootContinuity
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Distinct roots and multiplication by the derivative

For a monic polynomial `p` of degree `d` over a field of characteristic zero, multiplication by
the derivative on the polynomials modulo `p` has as kernel a space of dimension `deg gcd(p, p')`,
so the rank of its matrix is the number of distinct roots over an algebraic closure.  For a
polynomial with parameters the rank at a value of the parameters is read off from which
coefficients of the characteristic polynomial of `MᵀM` vanish there.

## Main results

* `RealAlgebraic.rank_derivativeMatrix`: the rank is the number of distinct complex roots.
* `RealAlgebraic.exists_rootCount_polynomials`: finitely many polynomials in the parameters whose
  vanishing determines the number of distinct complex roots.
-/

open Polynomial Matrix

namespace RealAlgebraic

/-- The matrix of multiplication by the derivative of `p` modulo `p`, in the basis of the first
`d` powers of the variable. -/
noncomputable def derivativeMatrix {S : Type*} [CommRing S] (d : ℕ) (p : S[X]) :
    Matrix (Fin d) (Fin d) S :=
  Matrix.of fun i j => ((X ^ (j : ℕ) * derivative p) %ₘ p).coeff i

theorem derivativeMatrix_map {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T) (d : ℕ)
    {p : S[X]} (hp : p.Monic) :
    (derivativeMatrix d p).map f = derivativeMatrix d (p.map f) := by
  ext i j
  rw [Matrix.map_apply, derivativeMatrix, derivativeMatrix, Matrix.of_apply, Matrix.of_apply,
    ← Polynomial.coeff_map, Polynomial.map_modByMonic f hp, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, derivative_map]

/-- Over the complex numbers the gcd of a monic polynomial with its derivative has all the roots,
each with one multiplicity less. -/
theorem card_roots_gcd_derivative [DecidableEq ℂ] {P : ℂ[X]} (hP : P.Monic) :
    (EuclideanDomain.gcd P (derivative P)).natDegree + P.roots.toFinset.card = P.natDegree := by
  classical
  set G := EuclideanDomain.gcd P (derivative P) with hG
  have hP0 : P ≠ 0 := hP.ne_zero
  have hG0 : G ≠ 0 := fun h => hP0 (EuclideanDomain.gcd_eq_zero_iff.1 h).1
  rw [(IsAlgClosed.splits G).natDegree_eq_card_roots,
    (IsAlgClosed.splits P).natDegree_eq_card_roots]
  have hroots : G.roots = P.roots - P.roots.dedup := by
    refine Multiset.ext' fun z => ?_
    rw [count_roots, Multiset.count_sub, count_roots, Multiset.count_dedup]
    by_cases hz : P.IsRoot z
    · have hmem : z ∈ P.roots := (mem_roots hP0).2 hz
      rw [if_pos hmem]
      refine le_antisymm ?_ ?_
      · have h1 : G.rootMultiplicity z ≤ (derivative P).rootMultiplicity z ∨ derivative P = 0 := by
          by_cases h : derivative P = 0
          · exact Or.inr h
          · exact Or.inl ((le_rootMultiplicity_iff h).2
              ((pow_rootMultiplicity_dvd G z).trans (EuclideanDomain.gcd_dvd_right _ _)))
        rcases h1 with h1 | h1
        · rwa [derivative_rootMultiplicity_of_root hz] at h1
        · exfalso
          have hd := Polynomial.derivative_eq_zero.1 h1
          obtain ⟨a, ha⟩ : ∃ a, P = C a := ⟨_, eq_C_of_natDegree_eq_zero hd⟩
          have : a = 0 := by simpa [ha] using hz
          exact hP0 (by rw [ha, this, C_0])
      · refine (le_rootMultiplicity_iff hG0).2 (EuclideanDomain.dvd_gcd ?_ ?_)
        · exact (pow_dvd_pow _ (Nat.sub_le _ 1)).trans (pow_rootMultiplicity_dvd P z)
        · rw [← derivative_rootMultiplicity_of_root hz]
          exact pow_rootMultiplicity_dvd _ z
    · rw [if_neg (fun h => hz (isRoot_of_mem_roots h)), rootMultiplicity_eq_zero hz,
        rootMultiplicity_eq_zero fun h => hz (h.dvd (EuclideanDomain.gcd_dvd_left _ _))]
  rw [hroots, Multiset.card_sub (Multiset.dedup_le _)]
  have h1 : P.roots.toFinset.card = Multiset.card P.roots.dedup := rfl
  have h2 := Multiset.card_le_card (Multiset.dedup_le P.roots)
  omega

/-- The rank of the derivative matrix of a monic polynomial over a field and the degree of its
greatest common divisor with its derivative add up to its degree. -/
theorem rank_derivativeMatrix_add_natDegree_gcd {𝕜 : Type*} [Field 𝕜] [DecidableEq 𝕜] {p : 𝕜[X]}
    (hp : p.Monic) :
    (derivativeMatrix p.natDegree p).rank +
      (EuclideanDomain.gcd p (derivative p)).natDegree = p.natDegree := by
  set d := p.natDegree with hd
  set G := EuclideanDomain.gcd p (derivative p) with hG
  have hp0 : p ≠ 0 := hp.ne_zero
  have hG0 : G ≠ 0 := fun h => hp0 (EuclideanDomain.gcd_eq_zero_iff.1 h).1
  obtain ⟨K, hK⟩ : G ∣ p := EuclideanDomain.gcd_dvd_left _ _
  obtain ⟨L, hL⟩ : G ∣ derivative p := EuclideanDomain.gcd_dvd_right _ _
  have hK0 : K ≠ 0 := fun h => hp0 (by rw [hK, h, mul_zero])
  have hcop : IsCoprime K L := by
    rw [← EuclideanDomain.gcd_isUnit_iff]
    have hab := EuclideanDomain.gcd_eq_gcd_ab p (derivative p)
    rw [← hG] at hab
    set a := EuclideanDomain.gcdA p (derivative p)
    set b := EuclideanDomain.gcdB p (derivative p)
    rw [hL, hK, mul_assoc, mul_assoc, ← mul_add] at hab
    have h1 : K * a + L * b = 1 := mul_left_cancel₀ hG0 (by rw [mul_one]; exact hab.symm)
    exact EuclideanDomain.gcd_isUnit_iff.2 ⟨a, b, by rw [← h1]; ring⟩
  have hdeg : d = G.natDegree + K.natDegree := by rw [hd, hK, natDegree_mul hG0 hK0]
  set M := derivativeMatrix d p with hM
  let poly : (Fin d → 𝕜) ≃ₗ[𝕜] degreeLT 𝕜 d := (degreeLTEquiv 𝕜 d).symm
  have hpoly : ∀ v : Fin d → 𝕜, (poly v : 𝕜[X]) = ∑ j : Fin d, monomial (j : ℕ) (v j) := fun v => rfl
  have hmul : ∀ (v : Fin d → 𝕜) (i : Fin d),
      (M *ᵥ v) i = (((poly v : 𝕜[X]) * derivative p) %ₘ p).coeff i := fun v i => by
    rw [Matrix.mulVec, dotProduct, hpoly, Finset.sum_mul]
    change _ = ((modByMonicHom p) (∑ j : Fin d, monomial (j : ℕ) (v j) * derivative p)).coeff i
    rw [map_sum, finsetSum_coeff]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← C_mul_X_pow_eq_monomial, mul_assoc, ← smul_eq_C_mul, LinearMap.map_smul, coeff_smul,
      smul_eq_mul, mul_comm (M i j)]
    rfl
  have hker : ∀ v, M.mulVecLin v = 0 ↔ K ∣ (poly v : 𝕜[X]) := fun v => by
    rw [Matrix.mulVecLin_apply]
    have h1 : M *ᵥ v = 0 ↔ ((poly v : 𝕜[X]) * derivative p) %ₘ p = 0 := by
      refine ⟨fun h => ?_, fun h => funext fun i => by rw [hmul, h, coeff_zero, Pi.zero_apply]⟩
      ext k
      rw [coeff_zero]
      by_cases hk : k < d
      · have := congrFun h ⟨k, hk⟩
        rwa [hmul, Pi.zero_apply] at this
      · by_cases h1 : p = 1
        · rw [h1, modByMonic_one, coeff_zero]
        · exact coeff_eq_zero_of_natDegree_lt
            (lt_of_lt_of_le (natDegree_modByMonic_lt _ hp h1) (not_lt.1 hk))
    rw [h1, modByMonic_eq_zero_iff_dvd hp, hL, hK, mul_left_comm, mul_dvd_mul_iff_left hG0]
    exact ⟨fun h => hcop.dvd_of_dvd_mul_right h, fun h => h.mul_right L⟩
  let φ : degreeLT 𝕜 G.natDegree →ₗ[𝕜] (Fin d → 𝕜) :=
    { toFun := fun B i => (K * (B : 𝕜[X])).coeff i
      map_add' := fun A B => funext fun i => by simp [mul_add]
      map_smul' := fun c A => funext fun i => by simp }
  have hdegB : ∀ B : degreeLT 𝕜 G.natDegree, K * (B : 𝕜[X]) ∈ degreeLT 𝕜 d := fun B => by
    rw [mem_degreeLT, degree_mul, hdeg, Nat.cast_add, add_comm (G.natDegree : WithBot ℕ),
      degree_eq_natDegree hK0]
    exact WithBot.add_lt_add_left WithBot.coe_ne_bot (mem_degreeLT.1 B.2)
  have hφ : ∀ B, (poly (φ B) : 𝕜[X]) = K * (B : 𝕜[X]) := fun B => by
    have : φ B = degreeLTEquiv 𝕜 d ⟨_, hdegB B⟩ := rfl
    rw [this]
    simp [poly]
  have hinj : Function.Injective φ := fun A B h => by
    have := congrArg (fun v => (poly v : 𝕜[X])) h
    simp only [hφ] at this
    exact Subtype.ext (mul_left_cancel₀ hK0 this)
  have hrange : LinearMap.range φ = LinearMap.ker M.mulVecLin := by
    ext v
    rw [LinearMap.mem_ker, hker]
    constructor
    · rintro ⟨B, rfl⟩
      rw [hφ]
      exact dvd_mul_right K _
    · rintro ⟨B, hB⟩
      have hBdeg : B ∈ degreeLT 𝕜 G.natDegree := by
        rw [mem_degreeLT]
        by_cases hB0 : B = 0
        · rw [hB0, degree_zero]
          exact WithBot.bot_lt_coe _
        · have h := mem_degreeLT.1 (poly v).2
          rw [hB, degree_mul, degree_eq_natDegree hK0, degree_eq_natDegree hB0, ← Nat.cast_add,
            Nat.cast_lt, hdeg] at h
          rw [degree_eq_natDegree hB0, Nat.cast_lt]
          omega
      refine ⟨⟨B, hBdeg⟩, poly.injective (Subtype.ext ?_)⟩
      rw [hφ, hB]
  have h1 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [← hrange, LinearMap.finrank_range_of_inj hinj,
    (degreeLTEquiv 𝕜 G.natDegree).finrank_eq, Module.finrank_fin_fun, Module.finrank_fin_fun] at h1
  exact h1

/-- **The rank of the derivative matrix** of a monic real polynomial is its number of distinct
complex roots. -/
theorem rank_derivativeMatrix {p : ℝ[X]} (hp : p.Monic) :
    (derivativeMatrix p.natDegree p).rank = rootCount p := by
  classical
  have h := card_roots_gcd_derivative (hp.map (algebraMap ℝ ℂ))
  rw [derivative_map, Polynomial.gcd_map, natDegree_map, natDegree_map] at h
  have := rank_derivativeMatrix_add_natDegree_gcd hp
  simp only [rootCount]
  omega

/-- The rank of a real matrix is fixed by which coefficients of the characteristic polynomial of
`MᵀM` are zero. -/
theorem rank_eq_of_charpoly_support {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (h : (Aᵀ * A).charpoly.support = (Bᵀ * B).charpoly.support) : A.rank = B.rank := by
  have key : ∀ A : Matrix (Fin d) (Fin d) ℝ,
      (Aᵀ * A).charpoly.natTrailingDegree + A.rank = d := fun A => by
    classical
    have hA : (Aᵀ * A).IsHermitian := by
      simpa using Matrix.isHermitian_conjTranspose_mul_self A
    rw [← rootMultiplicity_eq_natTrailingDegree', ← count_roots,
      hA.roots_charpoly_eq_eigenvalues, Multiset.count_map,
      ← Matrix.rank_transpose_mul_self, hA.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
    have h1 : Multiset.card (Multiset.filter (fun a => (0 : ℝ) = ((RCLike.ofReal ∘ hA.eigenvalues) a : ℝ))
        (Finset.univ : Finset (Fin d)).val) =
        ((Finset.univ : Finset (Fin d)).filter fun a => hA.eigenvalues a = 0).card := by
      rw [Finset.card_def, Finset.filter_val]
      congr 1
      exact Multiset.filter_congr fun a _ => by simp [eq_comm]
    rw [h1, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have h1 := key A
  have h2 := key B
  rw [natTrailingDegree, trailingDegree, h] at h1
  rw [natTrailingDegree, trailingDegree] at h2
  omega

/-- **Zero patterns determine the number of roots.**  For a monic polynomial whose coefficients
are polynomials in parameters there are finitely many polynomials in the parameters such that
two values of the parameters at which the same of them vanish give the same number of distinct
complex roots. -/
theorem exists_rootCount_polynomials {σ : Type*} {P : (MvPolynomial σ ℝ)[X]} (hP : P.Monic) :
    ∃ T : Finset (MvPolynomial σ ℝ), ∀ x y : σ → ℝ,
      (∀ q ∈ T, MvPolynomial.eval x q = 0 ↔ MvPolynomial.eval y q = 0) →
        rootCount (P.map (MvPolynomial.eval x)) = rootCount (P.map (MvPolynomial.eval y)) := by
  classical
  set M := derivativeMatrix P.natDegree P with hM
  set χ := (Mᵀ * M).charpoly with hχ
  refine ⟨(Finset.range (P.natDegree + 1)).image χ.coeff, fun x y h => ?_⟩
  have hchi : ∀ z : σ → ℝ, ((derivativeMatrix P.natDegree (P.map (MvPolynomial.eval z)))ᵀ *
      derivativeMatrix P.natDegree (P.map (MvPolynomial.eval z))).charpoly =
        χ.map (MvPolynomial.eval z) := fun z => by
    rw [hχ, ← Matrix.charpoly_map, Matrix.map_mul, Matrix.transpose_map, hM,
      derivativeMatrix_map _ _ hP]
  have hdeg : ∀ z : σ → ℝ, (P.map (MvPolynomial.eval z)).natDegree = P.natDegree := fun z =>
    hP.natDegree_map _
  rw [← rank_derivativeMatrix (hP.map _), ← rank_derivativeMatrix (hP.map _), hdeg, hdeg]
  refine rank_eq_of_charpoly_support ?_
  rw [hchi, hchi]
  ext k
  rw [mem_support_iff, mem_support_iff, coeff_map, coeff_map]
  by_cases hk : k ≤ P.natDegree
  · exact not_congr (h _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 (Nat.lt_succ_of_le hk))))
  · rw [coeff_eq_zero_of_natDegree_lt, map_zero, map_zero]
    rw [hχ, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    omega

end RealAlgebraic
