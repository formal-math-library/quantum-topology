/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SUnitEquation.Index
import Canon.Lemmas.NumberTheory.Roth.Hasse

/-!
# Slicing: from the index along hyperplanes to the index at a point

Let `P` be a multihomogeneous polynomial in the blocks of variables `X (h, j)`, `h : Fin m`,
`j : ι`, with index at least `θ` along the product of the hyperplanes `∑ j, b h j * y j = 0`.
This file cuts out of `P` a polynomial `F` in `m` variables with index at least `θ` at the point
`ξ h = - b h (q h) / b h (p h)`, to which Roth's lemma applies.

The product of the hyperplanes is parametrised by the variables `X (h, j)`, `j ∉ {p h, q h}`:
put `X (h, q h) = 1` and solve the equation of the hyperplane `h` for `X (h, p h)`
(`SUnitEquation.sliceVar`). A Hasse derivative of `P` in the variables `X (h, p h)` of small
order vanishes identically under this substitution. For a part `J` of an exponent of `P` in the
variables `X (h, j)`, `j ∉ {p h, q h}`, that is minimal among such parts, the coefficient of
`X ^ J` in the result is the value at `ξ` of the Hasse derivative of the same order of the
polynomial `SUnitEquation.slice p q J P` collecting the monomials of `P` with this part.

## Main result

* `SUnitEquation.exists_weightedOrderGE_of_indexGE`: the slicing statement.
-/

open Finset MvPolynomial

namespace SUnitEquation

variable {m : ℕ} {ι : Type*} [Fintype ι]

section Slice

variable [DecidableEq ι]

/-- The part of the exponent `γ` in the variables `X (h, j)`, `j ∉ {p h, q h}`. -/
noncomputable def outerPart (p q : Fin m → ι) (γ : Fin m × ι →₀ ℕ) : Fin m × ι →₀ ℕ :=
  γ.filter fun k => k.2 ≠ p k.1 ∧ k.2 ≠ q k.1

/-- The exponent `h ↦ γ (h, p h)` in `m` variables read off from the exponent `γ`. -/
noncomputable def diagPart (p : Fin m → ι) (γ : Fin m × ι →₀ ℕ) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun h => γ (h, p h)

/-- The exponent with the value `s h` at `(h, p h)` and `0` at the other variables. -/
noncomputable def diagExponent (p : Fin m → ι) (s : Fin m →₀ ℕ) : Fin m × ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun k => if k.2 = p k.1 then s k.1 else 0

/-- The polynomial collecting the monomials of `P` whose part in the variables `X (h, j)`,
`j ∉ {p h, q h}`, is `J`, with `X (h, p h) = x_h` and the other variables put equal to `1`. -/
noncomputable def slice {R : Type*} [CommSemiring R] (p q : Fin m → ι) (J : Fin m × ι →₀ ℕ)
    (P : MvPolynomial (Fin m × ι) R) : MvPolynomial (Fin m) R :=
  ∑ γ ∈ P.support.filter (fun γ => outerPart p q γ = J), monomial (diagPart p γ) (P.coeff γ)

theorem outerPart_sub_diagExponent (p q : Fin m → ι) (γ : Fin m × ι →₀ ℕ) (s : Fin m →₀ ℕ) :
    outerPart p q (γ - diagExponent p s) = outerPart p q γ := by
  ext k
  simp only [outerPart, Finsupp.filter_apply]
  split_ifs with hk
  · rw [Finsupp.tsub_apply, diagExponent, Finsupp.coe_equivFunOnFinite_symm, if_neg hk.1,
      tsub_zero]
  · rfl

theorem diagExponent_prod_choose (p : Fin m → ι) (γ : Fin m × ι →₀ ℕ) (s : Fin m →₀ ℕ) :
    ((diagExponent p s).prod fun k i => (γ k).choose i) = ∏ h, (γ (h, p h)).choose (s h) := by
  rw [Finsupp.prod_fintype _ _ fun _ => Nat.choose_zero_right _, Fintype.prod_prod_type]
  refine Fintype.prod_congr _ _ fun h => ?_
  rw [Finset.prod_eq_single (p h)]
  · simp [diagExponent]
  · intro j _ hj
    simp [diagExponent, hj]
  · simp

/-- An exponent of multidegree `d` is determined by its parts in the variables `X (h, p h)` and
`X (h, j)`, `j ∉ {p h, q h}`. -/
theorem eq_of_outerPart_eq_of_diagPart_eq {p q : Fin m → ι} {d : Fin m → ℕ}
    {γ₁ γ₂ : Fin m × ι →₀ ℕ} (h₁ : ∀ h, ∑ j, γ₁ (h, j) = d h) (h₂ : ∀ h, ∑ j, γ₂ (h, j) = d h)
    (ho : outerPart p q γ₁ = outerPart p q γ₂) (hd : diagPart p γ₁ = diagPart p γ₂) :
    γ₁ = γ₂ := by
  have hne : ∀ h j, j ≠ q h → γ₁ (h, j) = γ₂ (h, j) := by
    intro h j hj
    by_cases hjp : j = p h
    · subst hjp
      have := DFunLike.congr_fun hd h
      simpa [diagPart] using this
    · have := DFunLike.congr_fun ho (h, j)
      simpa [outerPart, Finsupp.filter_apply, hjp, hj] using this
  ext ⟨h, j⟩
  by_cases hj : j = q h
  · subst hj
    have e₁ := h₁ h
    have e₂ := h₂ h
    rw [← add_sum_erase univ _ (mem_univ (q h))] at e₁ e₂
    have : ∑ j ∈ univ.erase (q h), γ₁ (h, j) = ∑ j ∈ univ.erase (q h), γ₂ (h, j) :=
      sum_congr rfl fun j hj => hne h j (ne_of_mem_erase hj)
    omega
  · exact hne h j hj

variable {R : Type*} [CommSemiring R]

/-- The coefficients of a slice of a multihomogeneous polynomial are coefficients of the
polynomial. -/
theorem coeff_slice_diagPart {p q : Fin m → ι} {P : MvPolynomial (Fin m × ι) R} {d : Fin m → ℕ}
    (hd : IsMultiHomogeneous P d) {γ : Fin m × ι →₀ ℕ} (hγ : γ ∈ P.support) :
    coeff (diagPart p γ) (slice p q (outerPart p q γ) P) = coeff γ P := by
  rw [slice, coeff_sum]
  simp_rw [coeff_monomial]
  rw [Finset.sum_eq_single γ]
  · rw [if_pos rfl]
  · intro γ' hγ' hne
    rw [mem_filter] at hγ'
    rw [if_neg fun h => hne (eq_of_outerPart_eq_of_diagPart_eq (hd γ' hγ'.1) (hd γ hγ) hγ'.2 h)]
  · intro h
    exact (h (mem_filter.2 ⟨hγ, rfl⟩)).elim

omit [Fintype ι] in
/-- The exponents of a slice come from exponents of the polynomial. -/
theorem exists_of_mem_support_slice {p q : Fin m → ι} {J : Fin m × ι →₀ ℕ}
    {P : MvPolynomial (Fin m × ι) R} {β : Fin m →₀ ℕ} (hβ : β ∈ (slice p q J P).support) :
    ∃ γ ∈ P.support, outerPart p q γ = J ∧ diagPart p γ = β := by
  by_contra hno
  refine mem_support_iff.1 hβ ?_
  rw [slice, coeff_sum]
  refine Finset.sum_eq_zero fun γ hγ => ?_
  rw [mem_filter] at hγ
  rw [coeff_monomial, if_neg fun h => hno ⟨γ, hγ.1, hγ.2, h⟩]

variable {K : Type*} [Field K]

/-- The linear polynomial substituted for `X (h, p h)`: the solution of the equation of the
hyperplane `h` for this variable when `X (h, q h) = 1`. -/
noncomputable def sliceForm (b : Fin m → ι → K) (p q : Fin m → ι) (h : Fin m) :
    MvPolynomial (Fin m × ι) K :=
  C (- b h (q h) / b h (p h)) -
    ∑ j ∈ (univ.erase (p h)).erase (q h), C (b h j / b h (p h)) * X (h, j)

/-- The parametrisation of the product of the hyperplanes `∑ j, b h j * y j = 0` by the
variables `X (h, j)`, `j ∉ {p h, q h}`: the variable `X (h, q h)` goes to `1` and `X (h, p h)`
to `SUnitEquation.sliceForm b p q h`. -/
noncomputable def sliceVar (b : Fin m → ι → K) (p q : Fin m → ι) (k : Fin m × ι) :
    MvPolynomial (Fin m × ι) K :=
  if k.2 = q k.1 then 1 else if k.2 = p k.1 then sliceForm b p q k.1 else X k

/-- The values of the parametrisation lie on the hyperplanes. -/
theorem sum_mul_eval_sliceVar (b : Fin m → ι → K) {p q : Fin m → ι} (hpq : ∀ h, p h ≠ q h)
    (hb : ∀ h, b h (p h) ≠ 0) (t : Fin m × ι → K) (h : Fin m) :
    ∑ j, b h j * eval t (sliceVar b p q (h, j)) = 0 := by
  have hq : q h ∈ univ.erase (p h) := mem_erase.2 ⟨(hpq h).symm, mem_univ _⟩
  have h1 : eval t (sliceVar b p q (h, p h)) = eval t (sliceForm b p q h) := by
    simp [sliceVar, hpq h]
  have h2 : eval t (sliceVar b p q (h, q h)) = 1 := by simp [sliceVar]
  have h3 : ∀ j ∈ (univ.erase (p h)).erase (q h),
      b h j * eval t (sliceVar b p q (h, j)) = b h j * t (h, j) := by
    intro j hj
    have hjq : j ≠ q h := (mem_erase.1 hj).1
    have hjp : j ≠ p h := (mem_erase.1 (mem_erase.1 hj).2).1
    simp [sliceVar, hjq, hjp]
  have h4 : ∀ j, b h (p h) * (b h j / b h (p h) * t (h, j)) = b h j * t (h, j) := fun j => by
    field_simp [hb h]
  rw [← add_sum_erase univ _ (mem_univ (p h)), ← add_sum_erase _ _ hq, h1, h2, sum_congr rfl h3,
    sliceForm]
  simp only [map_sub, eval_C, map_sum, map_mul, eval_X]
  rw [mul_sub, mul_sum]
  simp only [h4]
  field_simp [hb h]
  ring

/-- A monomial under the parametrisation. -/
theorem aeval_sliceVar_monomial (b : Fin m → ι → K) {p q : Fin m → ι} (hpq : ∀ h, p h ≠ q h)
    (γ : Fin m × ι →₀ ℕ) (c : K) :
    aeval (sliceVar b p q) (monomial γ c) =
      C c * ((∏ h, sliceForm b p q h ^ γ (h, p h)) * monomial (outerPart p q γ) 1) := by
  have h1 : monomial (outerPart p q γ) (1 : K) =
      ∏ k, (X k : MvPolynomial (Fin m × ι) K) ^ outerPart p q γ k := by
    rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  have h2 : ∏ h, sliceForm b p q h ^ γ (h, p h) =
      ∏ k : Fin m × ι, if k.2 = p k.1 then sliceForm b p q k.1 ^ γ k else 1 := by
    rw [Fintype.prod_prod_type]
    refine Fintype.prod_congr _ _ fun h => ?_
    simp only [Finset.prod_ite_eq', mem_univ, if_true]
  rw [aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, h1, h2, ← prod_mul_distrib,
    algebraMap_eq]
  congr 1
  refine Fintype.prod_congr _ _ fun k => ?_
  rw [outerPart, Finsupp.filter_apply, sliceVar]
  by_cases hq : k.2 = q k.1
  · simp [hq, (hpq k.1).symm]
  · by_cases hp : k.2 = p k.1
    · simp [hp, hpq k.1]
    · simp [hq, hp]

/-- The coefficient of `X ^ J` in a monomial under the parametrisation, when the part of its
exponent in the variables `X (h, j)`, `j ∉ {p h, q h}`, is not strictly below `J`. -/
theorem coeff_aeval_sliceVar_monomial (b : Fin m → ι → K) {p q : Fin m → ι}
    (hpq : ∀ h, p h ≠ q h) (J γ : Fin m × ι →₀ ℕ) (c : K)
    (hJ : outerPart p q γ ≤ J → outerPart p q γ = J) :
    coeff J (aeval (sliceVar b p q) (monomial γ c)) =
      if outerPart p q γ = J then c * ∏ h, (- b h (q h) / b h (p h)) ^ γ (h, p h) else 0 := by
  rw [aeval_sliceVar_monomial b hpq, coeff_C_mul, coeff_mul_monomial']
  by_cases h : outerPart p q γ = J
  · rw [if_pos h, if_pos h.le, h, tsub_self, mul_one, ← constantCoeff_eq, map_prod]
    congr 1
    refine Fintype.prod_congr _ _ fun h => ?_
    rw [map_pow, sliceForm]
    simp
  · rw [if_neg h, if_neg fun hle => h (hJ hle), mul_zero]

/-- The coefficient of `X ^ J` in a Hasse derivative in the variables `X (h, p h)` under the
parametrisation is the value at `ξ h = - b h (q h) / b h (p h)` of the Hasse derivative of the
slice at `J`, when `J` is minimal among the parts of the exponents. -/
theorem coeff_aeval_sliceVar_hasseDeriv (b : Fin m → ι → K) {p q : Fin m → ι}
    (hpq : ∀ h, p h ≠ q h) (J : Fin m × ι →₀ ℕ) (T : Finset (Fin m × ι →₀ ℕ))
    (c : (Fin m × ι →₀ ℕ) → K) (hJ : ∀ γ ∈ T, outerPart p q γ ≤ J → outerPart p q γ = J)
    (s : Fin m →₀ ℕ) :
    coeff J (aeval (sliceVar b p q)
        (hasseDeriv (diagExponent p s) (∑ γ ∈ T, monomial γ (c γ)))) =
      eval (fun h => - b h (q h) / b h (p h)) (hasseDeriv s
        (∑ γ ∈ T.filter (fun γ => outerPart p q γ = J), monomial (diagPart p γ) (c γ))) := by
  rw [map_sum, map_sum, coeff_sum, map_sum, map_sum, sum_filter]
  refine sum_congr rfl fun γ hγ => ?_
  rw [hasseDeriv_monomial, coeff_aeval_sliceVar_monomial b hpq J _ _
    (by rw [outerPart_sub_diagExponent]; exact hJ γ hγ), outerPart_sub_diagExponent]
  split_ifs with h
  · have hch : (s.prod fun h i => (diagPart p γ h).choose i) =
        ∏ h, (γ (h, p h)).choose (s h) := by
      rw [Finsupp.prod_fintype _ _ fun _ => Nat.choose_zero_right _]
      rfl
    rw [hasseDeriv_monomial, eval_monomial, diagExponent_prod_choose, hch,
      Finsupp.prod_fintype _ _ fun _ => pow_zero _]
    congr 1
    refine Fintype.prod_congr _ _ fun h => ?_
    simp [diagPart, diagExponent]
  · rfl

end Slice

/-- (RS) **Slicing.** Let `P ≠ 0` be multihomogeneous of multidegree `d` with index at least
`θ` along the hyperplanes with normal vectors `b h`, and let `p h ≠ q h` be coordinates with
`b h (p h) ≠ 0`. Then there is a non-zero polynomial `F` in `m` variables, of degree at most
`d h` in the variable `h`, every coefficient of which is a coefficient of `P`, with index at
least `θ` at the point `ξ h = - b h (q h) / b h (p h)`. -/
theorem exists_weightedOrderGE_of_indexGE {K : Type*} [Field K] [CharZero K]
    (P : MvPolynomial (Fin m × ι) ℤ) (hP : P ≠ 0) (d : Fin m → ℕ) (hd : IsMultiHomogeneous P d)
    (b : Fin m → ι → K) (p q : Fin m → ι) (hpq : ∀ h, p h ≠ q h) (hb : ∀ h, b h (p h) ≠ 0)
    {θ : ℝ} (hθ : IndexGE P d b θ) :
    ∃ F : MvPolynomial (Fin m) ℤ, F ≠ 0 ∧ (∀ h, F.degreeOf h ≤ d h) ∧
      (∀ γ, ∃ γ', F.coeff γ = P.coeff γ') ∧
      MvPolynomial.WeightedOrderGE (fun h => 1 / (d h : ℝ))
        (MvPolynomial.translate (fun h => - b h (q h) / b h (p h))
          (MvPolynomial.map (Int.castRingHom K) F)) θ := by
  classical
  have : Infinite K := CharZero.infinite K
  -- a minimal part `J` in the variables `X (h, j)`, `j ∉ {p h, q h}`, of an exponent of `P`
  obtain ⟨J, hJ⟩ := Finset.exists_minimal
    ((support_nonempty.2 hP).image (outerPart p q))
  obtain ⟨γ₀, hγ₀, rfl⟩ := mem_image.1 hJ.1
  have hmin : ∀ γ ∈ P.support, outerPart p q γ ≤ outerPart p q γ₀ →
      outerPart p q γ = outerPart p q γ₀ :=
    fun γ hγ hle => le_antisymm hle (hJ.2 (mem_image_of_mem _ hγ) hle)
  have hF : slice p q (outerPart p q γ₀) P ≠ 0 := by
    refine ne_zero_iff.2 ⟨diagPart p γ₀, ?_⟩
    rw [coeff_slice_diagPart hd hγ₀]
    exact mem_support_iff.1 hγ₀
  refine ⟨slice p q (outerPart p q γ₀) P, hF, fun h => ?_, fun β => ?_, fun s hs => ?_⟩
  · -- the partial degrees
    refine degreeOf_le_iff.2 fun β hβ => ?_
    obtain ⟨γ, hγ, -, rfl⟩ := exists_of_mem_support_slice hβ
    rw [← hd γ hγ h, diagPart, Finsupp.coe_equivFunOnFinite_symm]
    exact Finset.single_le_sum (f := fun j => γ (h, j)) (fun _ _ => Nat.zero_le _)
      (mem_univ (p h))
  · -- the coefficients
    by_cases hβ : β ∈ (slice p q (outerPart p q γ₀) P).support
    · obtain ⟨γ, hγ, hγJ, rfl⟩ := exists_of_mem_support_slice hβ
      exact ⟨γ, by rw [← hγJ, coeff_slice_diagPart hd hγ]⟩
    · rw [notMem_support_iff] at hβ
      rcases isEmpty_or_nonempty (Fin m) with hm | ⟨⟨h₀⟩⟩
      · obtain ⟨β', hβ'⟩ := ne_zero_iff.1 hF
        exact absurd (Subsingleton.elim β' β ▸ hβ) hβ'
      · refine ⟨Finsupp.single (h₀, p h₀) (P.totalDegree + 1), ?_⟩
        rw [hβ, coeff_eq_zero_of_totalDegree_lt]
        rw [Finsupp.support_single _ (Nat.succ_ne_zero _), sum_singleton,
          Finsupp.single_eq_same]
        exact Nat.lt_succ_self _
  · -- the index at `ξ`
    by_contra hlt
    rw [not_le] at hlt
    refine mem_support_iff.1 hs ?_
    have hw : (∑ h, ((∑ j, diagExponent p s (h, j) : ℕ) : ℝ) / d h) < θ := by
      refine lt_of_eq_of_lt ?_ hlt
      rw [Finsupp.weight_apply,
        Finsupp.sum_fintype s (fun h c => c • (1 / (d h : ℝ))) fun _ => zero_smul _ _]
      refine Fintype.sum_congr _ _ fun h => ?_
      have : ∑ j, diagExponent p s (h, j) = s h := by
        simp [diagExponent]
      rw [this, nsmul_eq_mul, mul_one_div]
    -- the Hasse derivative vanishes identically under the parametrisation
    have hzero : aeval (sliceVar b p q)
        (hasseDeriv (diagExponent p s) (map (Int.castRingHom K) P)) = 0 := by
      refine MvPolynomial.funext fun t => ?_
      have hcomp : ∀ Q : MvPolynomial (Fin m × ι) ℤ,
          eval t (aeval (sliceVar b p q) (map (Int.castRingHom K) Q)) =
            aeval (fun k => eval t (sliceVar b p q k)) Q := by
        intro Q
        induction Q using MvPolynomial.induction_on with
        | C a => simp
        | add f g hf hg => simp only [map_add, hf, hg]
        | mul_X f i hf => simp only [map_mul, hf, map_X, aeval_X]
      rw [map_zero, ← map_hasseDeriv, hcomp]
      exact hθ _ hw _ (sum_mul_eval_sliceVar b hpq hb t)
    have hsum : map (Int.castRingHom K) P =
        ∑ γ ∈ P.support, monomial γ (Int.castRingHom K (P.coeff γ)) := by
      conv_lhs => rw [P.as_sum]
      simp_rw [map_sum, map_monomial]
    have hslice : map (Int.castRingHom K) (slice p q (outerPart p q γ₀) P) =
        ∑ γ ∈ P.support.filter (fun γ => outerPart p q γ = outerPart p q γ₀),
          monomial (diagPart p γ) (Int.castRingHom K (P.coeff γ)) := by
      simp_rw [slice, map_sum, map_monomial]
    have key := coeff_aeval_sliceVar_hasseDeriv b hpq (outerPart p q γ₀) P.support
      (fun γ => Int.castRingHom K (P.coeff γ)) hmin s
    rw [← hsum, hzero, coeff_zero, ← hslice, eval_hasseDeriv] at key
    exact key.symm

end SUnitEquation
