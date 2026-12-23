/-
The principal cofactors of a square matrix with a left and a right null vector.
-/
import Canon.Lemmas.RingTheory.FittingMatrix
import Canon.Lemmas.RingTheory.FittingMultiple

/-!
# Cofactors of a square matrix with null vectors

Let `A` be a square matrix with `l A = 0` and `A s = 0`.  The columns of the adjugate of `A` are
proportional to `s` (`Matrix.adjugate_mul_eq_adjugate_mul_of_mulVec_eq_zero`).  If `l q` is a
unit, the row `q` of `A` is a combination of the other rows, so the minors of size one less than
`A` are those of `A` without the row `q`, and `s q` multiplies all of them into the multiples of
the principal cofactor at `q`.  Hence, over a domain with greatest common divisors, if `s q` is
relatively prime to another entry of `s`, the principal cofactor at `q` is `s q` times the
greatest common divisor of these minors (`Matrix.associated_adjugate_of_isRelPrime`).
-/

namespace Matrix

variable {R : Type*} [CommRing R]

/-- If `A s = 0`, the columns of the adjugate of `A` are proportional to `s`. -/
theorem adjugate_mul_eq_adjugate_mul_of_mulVec_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n R) (s : n → R) (hs : A *ᵥ s = 0) (i j k : n) :
    A.adjugate j i * s k = A.adjugate k i * s j := by
  set A' : Matrix n n R := A.updateRow i (Pi.single j 1) with hA'
  have h1 : A' *ᵥ s = Pi.single i (s j) := by
    funext r
    by_cases hr : r = i
    · subst hr
      change A' r ⬝ᵥ s = _
      rw [hA', updateRow_self, single_dotProduct, one_mul, Pi.single_eq_same]
    · change A' r ⬝ᵥ s = _
      rw [hA', updateRow_ne hr, Pi.single_eq_of_ne hr]
      exact congrFun hs r
  have h2 : A'.adjugate *ᵥ (A' *ᵥ s) = A'.det • s := by
    rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  rw [h1] at h2
  have h3 := congrFun h2 k
  rw [Pi.smul_apply, smul_eq_mul, mulVec_single] at h3
  have h3' : A'.adjugate k i * s j = A'.det * s k := h3
  have h4 : A'.det = A.adjugate j i := by rw [adjugate_apply]
  have h5 : A'.adjugate k i = A.adjugate k i := by
    rw [adjugate_apply, adjugate_apply, hA', updateRow_idem]
  rw [← h4, ← h5, h3']

/-- **The principal cofactor of a matrix with null vectors.**  Over a domain with greatest common
divisors, let `A` be a square matrix with `l A = 0` and `A s = 0`, where `l q` is a unit and
`s q` is relatively prime to `s j₁`.  If `d` is a greatest common divisor of the minors of
`A` of size one less than `A`, the principal cofactor of `A` at `q` is `s q * d` up to a unit. -/
theorem associated_adjugate_of_isRelPrime [IsDomain R] [IsGCDMonoid R] {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (l s : Fin (m + 1) → R) (hl : l ᵥ* A = 0)
    (hs : A *ᵥ s = 0) (q j₁ : Fin (m + 1)) (hlq : IsUnit (l q))
    (hrel : IsRelPrime (s q) (s j₁)) {d : R} (hd : A.elementaryIdeal 1 ≤ Ideal.span {d})
    (hd' : ∀ e : R, A.elementaryIdeal 1 ≤ Ideal.span {e} → e ∣ d) :
    Associated (A.adjugate q q) (s q * d) := by
  have hprop := adjugate_mul_eq_adjugate_mul_of_mulVec_eq_zero A s hs q q j₁
  -- if `s q = 0` then `s j₁` is a unit and the cofactor vanishes
  by_cases hsq : s q = 0
  · rw [hsq, mul_zero] at hprop
    rw [hsq, isRelPrime_zero_left] at hrel
    rw [hsq, zero_mul, hrel.mul_left_eq_zero.1 hprop]
  set B : Matrix (Fin m) (Fin (m + 1)) R := A.submatrix q.succAbove id with hB
  -- the row `q` is a combination of the other rows
  have hspan : Submodule.span R (Set.range A) = Submodule.span R (Set.range B) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      by_cases hi : i = q
      · subst hi
        obtain ⟨u, hu⟩ := hlq
        have h1 : l i • A i = -∑ k : Fin m, l (i.succAbove k) • A (i.succAbove k) := by
          funext j
          have h2 := congrFun hl j
          rw [Matrix.vecMul, dotProduct, Fin.sum_univ_succAbove _ i] at h2
          rw [Pi.neg_apply, Finset.sum_apply]
          exact eq_neg_of_add_eq_zero_left h2
        have h3 : A i = (↑u⁻¹ : R) • (l i • A i) := by
          rw [smul_smul, ← hu, Units.inv_mul, one_smul]
        rw [SetLike.mem_coe, h3, h1]
        exact Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.sum_mem _ fun k _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)))
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi
        exact Submodule.subset_span ⟨k, rfl⟩
    · refine Submodule.span_mono ?_
      rintro _ ⟨k, rfl⟩
      exact ⟨q.succAbove k, rfl⟩
  have hAB : A.elementaryIdeal 1 = B.elementaryIdeal 1 :=
    elementaryIdeal_eq_of_linearEquiv A B (Submodule.quotEquivOfEq _ _ hspan) 1
  have hBs : B *ᵥ s = 0 := by
    funext k
    exact congrFun hs (q.succAbove k)
  -- the cofactors in the row `q` as determinants of `B` with one more row
  have hdet : ∀ j : Fin (m + 1),
      (withRow (Pi.single j (1 : R)) B).elementaryIdeal 0 = Ideal.span {A.adjugate j q} := by
    intro j
    rw [elementaryIdeal_zero_of_equiv _ (finSuccEquiv' q).symm, adjugate_apply]
    congr 3
    ext r c
    by_cases hr : r = q
    · subst hr
      rw [submatrix_apply, Equiv.symm_symm, finSuccEquiv'_at, updateRow_self]
      rfl
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hr
      rw [submatrix_apply, Equiv.symm_symm, finSuccEquiv'_succAbove, updateRow_ne hr]
      rfl
  have hmem : ∀ j : Fin (m + 1), A.adjugate j q ∈ A.elementaryIdeal 1 := by
    intro j
    rw [hAB]
    refine elementaryIdeal_zero_withRow_le_elementaryIdeal_one B (Pi.single j 1) ?_
    rw [hdet j]
    exact Ideal.mem_span_singleton_self _
  have hmul : ∀ x ∈ A.elementaryIdeal 1, s q * x ∈ Ideal.span {A.adjugate q q} := by
    intro x hx
    rw [hAB] at hx
    have h := mul_mem_elementaryIdeal_zero_withRow B (Pi.single q 1) s (s q) hBs
      (by rw [single_dotProduct, one_mul]) hx
    rwa [hdet q] at h
  -- the cofactor at `(q, q)` is a multiple of `s q`
  obtain ⟨δ, hδ⟩ : s q ∣ A.adjugate q q :=
    hrel.dvd_of_dvd_mul_right ⟨A.adjugate j₁ q, by rw [hprop, mul_comm]⟩
  have hδ' : A.adjugate j₁ q = s j₁ * δ := by
    apply mul_right_cancel₀ hsq
    rw [← hprop, hδ]
    ring
  -- `δ` divides all the minors
  have h1 : δ ∣ d := by
    refine hd' δ fun x hx => ?_
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 (hmul x hx)
    rw [hδ, mul_assoc] at hy
    exact Ideal.mem_span_singleton.2 ⟨y, mul_left_cancel₀ hsq hy⟩
  -- every common divisor of the minors divides `δ`
  have h2 : d ∣ δ := by
    have h := Ideal.le_span_singleton_of_isRelPrime (I := Ideal.span {δ})
      (I' := A.elementaryIdeal 1) hrel (fun z hz => ?_) (fun z hz => ?_) hd
    · exact Ideal.mem_span_singleton.1 (h (Ideal.mem_span_singleton_self δ))
    · obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.1 hz
      rw [← mul_assoc, ← hδ]
      exact Ideal.mul_mem_right _ _ (hmem q)
    · obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.1 hz
      rw [← mul_assoc, ← hδ']
      exact Ideal.mul_mem_right _ _ (hmem j₁)
  rw [hδ]
  exact (associated_of_dvd_dvd h1 h2).mul_left (s q)

end Matrix
