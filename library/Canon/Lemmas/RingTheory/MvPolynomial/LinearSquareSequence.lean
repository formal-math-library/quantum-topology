import Canon.Lemmas.RingTheory.MvPolynomial.SquareModel
import Mathlib.LinearAlgebra.Matrix.SemiringInverse

/-!
# Regular sequences of linear forms and squares in a polynomial ring

In a polynomial ring over `ℚ` in finitely many variables, take linear forms `L₁, …, L_r` and
variables `X_{m₁}, …, X_{m_k}` which together span the linear forms, `r + k` being the number of
variables, and polynomials `Q₁, …, Q_k` with `Q_c ≡ u X_{m_c}²` modulo the ideal of the `L_p`,
for a nonzero constant `u`.  Then `L₁, …, L_r, Q₁, …, Q_k` is a weakly regular sequence, and the
quotient by the ideal it generates has dimension `2 ^ k` over `ℚ`.
-/

open MvPolynomial RingTheory.Sequence

namespace MatrixFactorization

/-- Linear forms `L p` and variables `X (m c)` that together span the linear forms, their number
being the number of variables, followed by polynomials `Q c` congruent to `u X (m c)²` modulo the
ideal of the `L p`: the sequence of the `L p` and the `Q c` is weakly regular, and the quotient
by its ideal has dimension `2 ^ k` over `ℚ`. -/
theorem isWeaklyRegular_and_finrank_of_linear_of_sub_sq_mem {σ : Type} [Finite σ] (r k : ℕ)
    (hcard : r + k = Nat.card σ) (L : Fin r → MvPolynomial σ ℚ) (m : Fin k → σ)
    (hL : ∀ p, L p ∈ Submodule.span ℚ (Set.range (X : σ → MvPolynomial σ ℚ)))
    (hspan : ∀ i, (X i : MvPolynomial σ ℚ) ∈
      Submodule.span ℚ (Set.range L ∪ Set.range fun c => (X (m c) : MvPolynomial σ ℚ)))
    (u : ℚ) (hu : u ≠ 0) (Q : Fin k → MvPolynomial σ ℚ)
    (hQ : ∀ c, Q c - C u * X (m c) ^ 2 ∈ Ideal.span (Set.range L)) :
    IsWeaklyRegular (MvPolynomial σ ℚ) (List.ofFn L ++ List.ofFn Q) ∧
    Module.Finite ℚ (MvPolynomial σ ℚ ⧸ Ideal.ofList (List.ofFn L ++ List.ofFn Q)) ∧
    Module.finrank ℚ (MvPolynomial σ ℚ ⧸ Ideal.ofList (List.ofFn L ++ List.ofFn Q)) = 2 ^ k := by
  classical
  have := Fintype.ofFinite σ
  -- the coefficients of the linear forms `L p`
  have hLc : ∀ p, ∃ c : σ → ℚ, ∑ i, c i • (X i : MvPolynomial σ ℚ) = L p := fun p =>
    (Submodule.mem_span_range_iff_exists_fun ℚ).1 (hL p)
  choose bL hbL using hLc
  -- the family of the `L p` and the `X (m c)`, and the coordinates of the variables in it
  let B : Fin r ⊕ Fin k → MvPolynomial σ ℚ := Sum.elim L fun c => X (m c)
  have hrange : Set.range L ∪ Set.range (fun c => (X (m c) : MvPolynomial σ ℚ)) = Set.range B :=
    (Set.Sum.elim_range _ _).symm
  have hAc : ∀ i, ∃ a : Fin r ⊕ Fin k → ℚ, ∑ j, a j • B j = X i := fun i =>
    (Submodule.mem_span_range_iff_exists_fun ℚ).1 (hrange ▸ hspan i)
  choose A hA using hAc
  let Bm : Matrix (Fin r ⊕ Fin k) σ ℚ := fun j i =>
    Sum.elim (fun p => bL p i) (fun c => if i = m c then 1 else 0) j
  have hB : ∀ j, B j = ∑ i, Bm j i • (X i : MvPolynomial σ ℚ) := by
    rintro (p | c)
    · exact (hbL p).symm
    · simp [B, Bm]
  have hcoeffX : ∀ i i' : σ, coeff (Finsupp.single i' 1) (X i : MvPolynomial σ ℚ) =
      if i = i' then 1 else 0 := by
    intro i i'
    rw [coeff_X]
    simp [Finsupp.single_left_inj]
  have hcoeffB : ∀ j i', coeff (Finsupp.single i' 1) (B j) = Bm j i' := by
    intro j i'
    rw [hB j, coeff_sum]
    simp [coeff_smul, hcoeffX]
  have hAB : (Matrix.of A : Matrix σ (Fin r ⊕ Fin k) ℚ) * Bm = 1 := by
    ext i i'
    have h := congrArg (coeff (Finsupp.single i' 1)) (hA i)
    rw [coeff_sum] at h
    simp only [coeff_smul, hcoeffB, hcoeffX, smul_eq_mul] at h
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact h
  have hBA : Bm * (Matrix.of A : Matrix σ (Fin r ⊕ Fin k) ℚ) = 1 :=
    (Matrix.mul_eq_one_comm_of_card_eq _ _ _ (by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, ← Nat.card_eq_fintype_card,
        hcard])).1 hAB
  -- the linear change of variables and its inverse
  let Θ : MvPolynomial (Fin r ⊕ Fin k) ℚ →ₐ[ℚ] MvPolynomial σ ℚ := aeval B
  let Ψ : MvPolynomial σ ℚ →ₐ[ℚ] MvPolynomial (Fin r ⊕ Fin k) ℚ :=
    aeval fun i => ∑ j, A i j • (X j : MvPolynomial (Fin r ⊕ Fin k) ℚ)
  have h1 : Θ.comp Ψ = AlgHom.id ℚ _ := by
    refine algHom_ext fun i => ?_
    simp only [AlgHom.comp_apply, AlgHom.id_apply, Θ, Ψ, aeval_X, map_sum, map_smul]
    exact hA i
  have h2 : Ψ.comp Θ = AlgHom.id ℚ _ := by
    refine algHom_ext fun j => ?_
    simp only [AlgHom.comp_apply, AlgHom.id_apply, Θ, Ψ, aeval_X]
    rw [hB j]
    simp only [map_sum, map_smul, aeval_X, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul]
    have hone : ∀ j' : Fin r ⊕ Fin k, ∑ i, Bm j i * A i j' = if j = j' then 1 else 0 := by
      intro j'
      have := congrFun (congrFun hBA j) j'
      rwa [Matrix.mul_apply, Matrix.one_apply] at this
    simp [hone]
  let e : MvPolynomial (Fin r ⊕ Fin k) ℚ ≃ₐ[ℚ] MvPolynomial σ ℚ := AlgEquiv.ofAlgHom Θ Ψ h1 h2
  have heL : ∀ p, e (X (Sum.inl p)) = L p := fun p => aeval_X _ _
  have heX : ∀ c, e (X (Sum.inr c)) = X (m c) := fun c => aeval_X _ _
  have hsL : ∀ p, e.symm (L p) = X (Sum.inl p) := fun p => by rw [← heL p, e.symm_apply_apply]
  have hsX : ∀ c, e.symm (X (m c)) = X (Sum.inr c) := fun c => by
    rw [← heX c, e.symm_apply_apply]
  -- transport the hypotheses to the model ring
  let q : Fin k → MvPolynomial (Fin r ⊕ Fin k) ℚ := fun c => e.symm (Q c)
  have hq : ∀ c, q c - C u * X (Sum.inr c) ^ 2 ∈
      Ideal.span (Set.range fun p : Fin r => (X (Sum.inl p) : MvPolynomial (Fin r ⊕ Fin k) ℚ)) := by
    intro c
    have h := Ideal.mem_map_of_mem (e.symm : MvPolynomial σ ℚ →+* MvPolynomial (Fin r ⊕ Fin k) ℚ)
      (hQ c)
    rw [Ideal.map_span, ← Set.range_comp] at h
    have hfun : ((e.symm : MvPolynomial σ ℚ →+* MvPolynomial (Fin r ⊕ Fin k) ℚ) ∘ L) =
        fun p : Fin r => (X (Sum.inl p) : MvPolynomial (Fin r ⊕ Fin k) ℚ) := funext hsL
    rw [hfun] at h
    have hC : e.symm (C u) = C u := e.symm.commutes u
    simpa [q, hC, hsX] using h
  have hlist : (List.ofFn (fun p : Fin r => (X (Sum.inl p) : MvPolynomial (Fin r ⊕ Fin k) ℚ))
      ++ List.ofFn q).map e = List.ofFn L ++ List.ofFn Q := by
    rw [List.map_append, List.map_ofFn, List.map_ofFn]
    congr 2
    · exact funext heL
    · exact funext fun c => e.apply_symm_apply (Q c)
  have hreg := isWeaklyRegular_X_append_of_sub_sq_mem r k u hu q hq
  obtain ⟨hfin, hrank⟩ := finrank_quotient_X_append_of_sub_sq_mem r k u hu q hq
  -- the quotients correspond under the change of variables
  have hideal : Ideal.ofList (List.ofFn L ++ List.ofFn Q) =
      (Ideal.ofList (List.ofFn (fun p : Fin r =>
        (X (Sum.inl p) : MvPolynomial (Fin r ⊕ Fin k) ℚ)) ++ List.ofFn q)).map
        (e : MvPolynomial (Fin r ⊕ Fin k) ℚ →+* MvPolynomial σ ℚ) := by
    rw [Ideal.map_ofList, ← hlist]
    rfl
  let eq := Ideal.quotientEquivAlg _ _ e hideal
  refine ⟨?_, ?_, ?_⟩
  · rw [← hlist]
    refine (AddEquiv.isWeaklyRegular_congr (e := e.toAddEquiv) ?_).1 hreg
    exact List.forall₂_map_right_iff.mpr <| List.forall₂_same.mpr fun a _ x => map_mul e a x
  · exact Module.Finite.equiv eq.toLinearEquiv
  · rw [← eq.toLinearEquiv.finrank_eq, hrank]

end MatrixFactorization
