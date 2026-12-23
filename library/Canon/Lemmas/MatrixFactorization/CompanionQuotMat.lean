import Canon.Lemmas.MatrixFactorization.MonicExclusion
import Canon.Lemmas.MatrixFactorization.QuotientMatrix

/-!
# The companion representation in the coordinates of the quotient

The companion representation of the polynomial ring in the variables `ι` on the quotient of the
polynomials in one variable `t` over `ℚ[x_j : j ∈ κ]` by the monic polynomial
`tᵈ + ∑ⱼ cⱼ tʲ` (`MatrixFactorization.companionAlgHom`, `MatrixFactorization.companionRep`) is
given by matrices in the basis `1, t, …, tᵈ⁻¹`.  On a polynomial in the one variable `x_{i₀}`
outside the image of `κ`, with coefficients in the variables `κ`, it is the matrix
`MatrixFactorization.quotMat` of the multiplication by that polynomial followed by the reduction
modulo `tᵈ + ∑ⱼ cⱼ tʲ`.

## Main results

* `MatrixFactorization.companionBasis_repr_mk`: the coordinates of the class of a polynomial of
  degree less than `d` are its coefficients.
* `MatrixFactorization.companionAlgHom_eval₂`, `MatrixFactorization.companionRep_toAlgHom_eval₂`:
  the companion representation on a polynomial in `x_{i₀}`.
* `MatrixFactorization.companionDivision_mulMatrix_eval₂`: the matrix of the multiplication by a
  polynomial in `x_{i₀}` between the quotients by two monic polynomials.
-/

open Polynomial

namespace MatrixFactorization

variable {ι κ : Type} {f : κ → ι}

/-- The coordinates, in the basis `1, t, …, tᵈ⁻¹` of the quotient by `tᵈ + ∑ⱼ cⱼ tʲ`, of the
class of a polynomial of degree less than `d` are its coefficients. -/
theorem companionBasis_repr_mk {d : ℕ} (c : Fin d → MvPolynomial κ ℚ)
    {P : (MvPolynomial κ ℚ)[X]} (h : P.degree < d) (i : Fin d) :
    (companionBasis c).repr (AdjoinRoot.mk (companionPolynomial c) P) i = P.coeff i := by
  have hP : AdjoinRoot.mk (companionPolynomial c) P
      = ∑ k : Fin d, P.coeff k • companionBasis c k := by
    conv_lhs => rw [eq_sum_fin_of_degree_lt h]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, companionBasis_apply,
      ← AdjoinRoot.algebraMap_eq, Algebra.smul_def]
  rw [hP, Module.Basis.repr_sum_self]

/-- The companion representation takes the value at `x_{i₀}` of a polynomial `q` in one variable
over `ℚ[x_j : j ∈ κ]` to the matrix of multiplication by `q` on the quotient by
`tᵈ + ∑ⱼ cⱼ tʲ`. -/
theorem companionAlgHom_eval₂ (hf : Function.Injective f) {i₀ : ι} (hi₀ : i₀ ∉ Set.range f)
    {d : ℕ} (c : Fin d → MvPolynomial κ ℚ) (q : (MvPolynomial κ ℚ)[X]) :
    companionAlgHom f c (q.eval₂
        (MvPolynomial.rename f : MvPolynomial κ ℚ →ₐ[ℚ] MvPolynomial ι ℚ).toRingHom
        (MvPolynomial.X i₀))
      = quotMat (companionPolynomial c) d d q := by
  refine Matrix.ext fun i j => ?_
  have hG := companionPolynomial_monic c
  have hdeg : ((q * X ^ (j : ℕ)) %ₘ companionPolynomial c).degree < d := by
    have h := degree_modByMonic_lt (q * X ^ (j : ℕ)) hG
    rwa [degree_eq_natDegree hG.ne_zero, natDegree_companionPolynomial] at h
  have hmk : AdjoinRoot.mk (companionPolynomial c) (q * X ^ (j : ℕ))
      = AdjoinRoot.mk (companionPolynomial c) ((q * X ^ (j : ℕ)) %ₘ companionPolynomial c) := by
    rw [AdjoinRoot.mk_eq_mk]
    exact ⟨(q * X ^ (j : ℕ)) /ₘ companionPolynomial c,
      sub_eq_of_eq_add' (modByMonic_add_div _ _).symm⟩
  rw [companionAlgHom_apply, companionQuotientMap_eval₂ c hf hi₀,
    Algebra.leftMulMatrix_eq_repr_mul, companionBasis_apply, ← AdjoinRoot.mk_X, ← map_pow,
    ← map_mul, hmk, companionBasis_repr_mk c hdeg, quotMat_apply]

/-- The same for the representation `companionRep`. -/
theorem companionRep_toAlgHom_eval₂ (hf : Function.Injective f) {i₀ : ι}
    (hi₀ : ∀ i, i ∉ Set.range f ↔ i = i₀) {d : ℕ} (c : Fin d → MvPolynomial κ ℚ)
    (hc : ∀ j : Fin d, HasDegree (c j) (2 * ((d : ℤ) - ((j : ℕ) : ℤ))))
    {w₁ : MvPolynomial ι ℚ} {w : MvPolynomial κ ℚ} {a : MvPolynomial ι ℚ}
    (h : w₁ + a * monicOutside f i₀ c = MvPolynomial.rename f w) (q : (MvPolynomial κ ℚ)[X]) :
    (companionRep hf hi₀ c hc h).toAlgHom (q.eval₂
        (MvPolynomial.rename f : MvPolynomial κ ℚ →ₐ[ℚ] MvPolynomial ι ℚ).toRingHom
        (MvPolynomial.X i₀))
      = quotMat (companionPolynomial c) d d q :=
  companionAlgHom_eval₂ hf ((hi₀ i₀).2 rfl) c q

/-- The matrix of the multiplication by the value at `x_{i₀}` of a polynomial `q` in one variable
over `ℚ[x_j : j ∈ κ]`, from the quotient by `tᵈ + ∑ⱼ cⱼ tʲ` to the quotient by a second monic
polynomial `G' = tᵈ' + ∑ⱼ c'ⱼ tʲ`, is the matrix `quotMat G' d d' q` of `p ↦ q p mod G'` on the
polynomials of degree less than `d`. -/
theorem companionDivision_mulMatrix_eval₂ (hf : Function.Injective f) {i₀ : ι}
    (hi₀ : ∀ i, i ∉ Set.range f ↔ i = i₀) {d d' : ℕ} (c : Fin d → MvPolynomial κ ℚ)
    (hc : ∀ j : Fin d, HasDegree (c j) (2 * ((d : ℤ) - ((j : ℕ) : ℤ))))
    (c' : Fin d' → MvPolynomial κ ℚ)
    (hc' : ∀ j : Fin d', HasDegree (c' j) (2 * ((d' : ℤ) - ((j : ℕ) : ℤ))))
    {w₁ : MvPolynomial ι ℚ} {w : MvPolynomial κ ℚ} {a a' : MvPolynomial ι ℚ}
    (h : w₁ + a * monicOutside f i₀ c = MvPolynomial.rename f w)
    (h' : w₁ + a' * monicOutside f i₀ c' = MvPolynomial.rename f w)
    (q : (MvPolynomial κ ℚ)[X]) :
    (companionDivision hf hi₀ c hc h).mulMatrix (companionDivision hf hi₀ c' hc' h')
        (q.eval₂ (MvPolynomial.rename f : MvPolynomial κ ℚ →ₐ[ℚ] MvPolynomial ι ℚ).toRingHom
          (MvPolynomial.X i₀))
      = quotMat (companionPolynomial c') d d' q := by
  refine Matrix.ext fun (i : Fin d') (j : Fin d) => ?_
  have hE : q.eval₂ (MvPolynomial.rename f : MvPolynomial κ ℚ →ₐ[ℚ] MvPolynomial ι ℚ).toRingHom
        (MvPolynomial.X i₀) * MvPolynomial.X i₀ ^ (j : ℕ)
      = (q * X ^ (j : ℕ)).eval₂
        (MvPolynomial.rename f : MvPolynomial κ ℚ →ₐ[ℚ] MvPolynomial ι ℚ).toRingHom
        (MvPolynomial.X i₀) := by
    rw [eval₂_mul, eval₂_pow, eval₂_X]
  refine (companionDivision_mulMatrix c hf hi₀ hc h (companionDivision hf hi₀ c' hc' h') _ i
    j).trans ?_
  rw [hE, companionRep_toAlgHom_eval₂ hf hi₀ c' hc' h']
  change ∑ k : Fin d', quotMat (companionPolynomial c') d' d' (q * X ^ (j : ℕ)) i k *
    (companionDivision hf hi₀ c' hc' h').one k = _
  rw [Finset.sum_eq_single (⟨0, i.pos⟩ : Fin d')]
  · rw [companionDivision_one, if_pos rfl, mul_one, quotMat_apply, quotMat_apply, pow_zero,
      mul_one]
  · intro k _ hk
    rw [companionDivision_one, if_neg fun e => hk (Fin.ext e), mul_zero]
  · intro hn
    exact absurd (Finset.mem_univ _) hn

end MatrixFactorization
