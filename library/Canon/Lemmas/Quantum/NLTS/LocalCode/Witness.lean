import Canon.Lemmas.Quantum.NLTS.LocalCode.Generic
import Canon.Lemmas.Quantum.NLTS.LocalCode.SparseGraph
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Vandermonde

/-!
# A rigid pair of check matrices at given lines

For given sets of lines of size `a` we produce one pair of check matrices that is rigid at these
lines: a Vandermonde matrix and a sparse matrix whose small sets of columns are independent,
bordered by an identity block on the given columns. Such a witness shows that a generic pair is
rigid, which is the source of product expansion of random codes.

## Main results

* `Quantum.NLTS.exists_sparse_matrix`: sparse matrices with independent small sets of columns.
* `Quantum.NLTS.exists_linesRigid_witness`: the witness.
-/

open Finset Matrix MvPolynomial

namespace Quantum.NLTS

variable {K : Type*} [Field K]

/-- As many independent columns as there are rows make the rows independent. -/
theorem ColsIndep.linearIndependent_rows {ρ ι : Type*} [Fintype ρ] [Fintype ι]
    {H : Matrix ρ ι K} {X : Finset ι} (h : ColsIndep H X) (hX : X.card = Fintype.card ρ) :
    LinearIndependent K fun q => H q := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc q
  obtain ⟨w, -, hw⟩ := h.exists_supported_eq hX (Pi.single q 1)
  have hcH : c ᵥ* H = 0 := by
    ext i
    simpa [vecMul, dotProduct, Finset.sum_apply] using congrFun hc i
  simpa [dotProduct_mulVec, hcH, hw] using (dotProduct_mulVec c H w)

/-- Independent rows extend to an invertible square matrix, at prescribed places. -/
theorem exists_det_ne_zero_submatrix_eq {κ ι : Type*} [Fintype ι] [DecidableEq ι] (f : κ → ι)
    (hf : Function.Injective f) (H : Matrix κ ι K) (hH : LinearIndependent K fun q => H q) :
    ∃ Q : Matrix ι ι K, Q.det ≠ 0 ∧ Q.submatrix f id = H := by
  classical
  have : Fintype κ := Fintype.ofInjective f hf
  let b := Module.Basis.sumExtend hH
  have : Finite (κ ⊕ Module.Basis.sumExtendIndex hH) := Module.Finite.finite_basis b
  have : Finite (Module.Basis.sumExtendIndex hH) := Finite.sum_right κ
  have : Fintype (Module.Basis.sumExtendIndex hH) := Fintype.ofFinite _
  have hcard : Fintype.card {i // i ∉ Set.range f} =
      Fintype.card (Module.Basis.sumExtendIndex hH) := by
    have h1 : Module.finrank K (ι → K) = Fintype.card (κ ⊕ Module.Basis.sumExtendIndex hH) :=
      Module.finrank_eq_card_basis b
    rw [Module.finrank_fintype_fun_eq_card] at h1
    rw [Fintype.card_sum] at h1
    have h2 : Fintype.card {i // i ∈ Set.range f} = Fintype.card κ :=
      (Fintype.card_congr (Equiv.ofInjective f hf)).symm
    rw [Fintype.card_subtype_compl, h2]
    omega
  let e : κ ⊕ Module.Basis.sumExtendIndex hH ≃ ι :=
    (Equiv.sumCongr (Equiv.ofInjective f hf) (Fintype.equivOfCardEq hcard).symm).trans
      (Equiv.sumCompl (· ∈ Set.range f))
  refine ⟨Matrix.of fun i => b (e.symm i), ?_, ?_⟩
  · exact ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1
      (b.linearIndependent.comp _ e.symm.injective))).ne_zero
  · ext q i
    have : e.symm (f q) = Sum.inl q := by
      rw [Equiv.symm_apply_eq]
      simp [e]
    simp [this, b, Module.Basis.sumExtend, Module.Basis.coe_extend]
    rfl

/-- Powers of distinct scalars give a matrix in which any set of at most as many columns as rows is
independent. -/
theorem colsIndep_pow {r : ℕ} {ρ ι : Type*} [Fintype ι] (eρ : ρ ≃ Fin r) (ν : ι → K)
    (hν : Function.Injective ν) (X : Finset ι) (hX : X.card ≤ r) :
    ColsIndep (Matrix.of fun q i => ν i ^ (eρ q : ℕ)) X := by
  classical
  intro c hc hzero
  let e := X.equivFin.symm
  have hv : (fun k => c (e k)) = (0 : Fin X.card → K) := by
    refine eq_zero_of_forall_pow_sum_mul_pow_eq_zero (f := fun k => ν (e k))
      (fun k k' h => e.injective (Subtype.ext (hν h))) fun k => ?_
    have h := congrFun hzero (eρ.symm ⟨k, k.2.trans_le hX⟩)
    simp only [mulVec, dotProduct, of_apply, Equiv.apply_symm_apply, Pi.zero_apply] at h
    rw [← sum_subset (subset_univ X) fun i _ hi => by rw [hc i hi, mul_zero], ← sum_attach,
      ← univ_eq_attach, ← e.sum_comp] at h
    simpa [mul_comm] using h
  funext i
  by_cases hi : i ∈ X
  · simpa using congrFun hv (e.symm ⟨i, hi⟩)
  · exact hc i hi

/-- For `0 < r ≤ n ≤ 6 r` there is an `r × n` matrix with at most `18` nonzero entries in a row, in
which every set of `D ≤ n / 50000` columns is independent, and so is some set of `r` columns. -/
theorem exists_sparse_matrix [Infinite K] {n r D : ℕ} (hr : 0 < r) (hrn : r ≤ n) (hn : n ≤ 6 * r)
    (hD : 50000 * D ≤ n) :
    ∃ (G : Matrix (Fin r) (Fin n) K) (e : Fin r → Fin n), Function.Injective e ∧
      ColsIndep G (univ.image e) ∧
      (∀ q, ∃ U : Finset (Fin n), U.card ≤ 18 ∧ ∀ j, G q j ≠ 0 → j ∈ U) ∧
        ∀ X : Finset (Fin n), X.card ≤ D → ColsIndep G X := by
  classical
  obtain ⟨N, e, he, hNe, hN18, hHall⟩ := exists_sparse_hall hr hrn hn hD
  let M : Matrix (Fin r) (Fin n) (MvPolynomial (Fin r × Fin n) K) :=
    Matrix.of fun q j => if q ∈ N j then MvPolynomial.X (q, j) else 0
  have hopen : ∀ (X : Finset (Fin n)) (f : X → Fin r), Function.Injective f →
      (∀ j : X, f j ∈ N j) → ∃ p : MvPolynomial (Fin r × Fin n) K, p ≠ 0 ∧
        ∀ x, eval x p ≠ 0 → ColsIndep (M.map (eval x)) X := by
    intro X f hf hfN
    refine exists_polynomial_colsIndep M
      (fun qj => if ∃ h : qj.2 ∈ X, f ⟨qj.2, h⟩ = qj.1 then 1 else 0) X fun c hc hzero => ?_
    funext j
    by_cases hj : j ∈ X
    · have h := congrFun hzero (f ⟨j, hj⟩)
      simp only [mulVec, dotProduct, map_apply, Pi.zero_apply] at h
      rw [sum_eq_single j] at h
      · simpa [M, hfN ⟨j, hj⟩, hj] using h
      · intro j' _ hj'
        by_cases hm : j' ∈ X
        · have : f ⟨j', hm⟩ ≠ f ⟨j, hj⟩ := fun h' => hj' (congrArg Subtype.val (hf h'))
          simp only [M, of_apply]
          split_ifs <;> simp [hm, this]
        · rw [hc j' hm, mul_zero]
      · simp
    · exact hc j hj
  have hsmall : ∀ X : {X : Finset (Fin n) // X.card ≤ D}, ∃ p : MvPolynomial (Fin r × Fin n) K,
      p ≠ 0 ∧ ∀ x, eval x p ≠ 0 → ColsIndep (M.map (eval x)) X := by
    rintro ⟨X, hX⟩
    obtain ⟨f, hf, hfN⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
      fun j : X => N j).1 fun s => by
        have h := hHall (s.map (Function.Embedding.subtype _)) (by
          rw [card_map]
          exact (card_le_univ s).trans (by simpa using hX))
        rwa [card_map, map_eq_image, image_biUnion] at h
    exact hopen X f hf hfN
  obtain ⟨p₀, hp₀, hp₀'⟩ := hopen (univ.image e)
    (fun j => (mem_image.1 j.2).choose) (fun j j' h => Subtype.ext (by
      rw [← (mem_image.1 j.2).choose_spec.2, ← (mem_image.1 j'.2).choose_spec.2,
        show (mem_image.1 j.2).choose = (mem_image.1 j'.2).choose from h]))
    fun j => by
      have := hNe (mem_image.1 j.2).choose
      rwa [(mem_image.1 j.2).choose_spec.2] at this
  choose p hp hp' using hsmall
  obtain ⟨x, hx⟩ := exists_eval_forall_ne_zero
    (fun k : Option {X : Finset (Fin n) // X.card ≤ D} => k.elim p₀ p)
    (fun k => by cases k <;> simp [hp₀, hp])
  refine ⟨M.map (eval x), e, he, hp₀' x (hx none),
    fun q => ⟨({j | q ∈ N j} : Finset _), hN18 q, fun j hj => ?_⟩,
    fun X hX => hp' ⟨X, hX⟩ x (hx (some ⟨X, hX⟩))⟩
  by_contra hq
  simp [M, show q ∉ N j by simpa using hq] at hj

/-- Rigidity of a pair in which the second matrix has, on a set `R` of rows vanishing on `B`, at
most `18` nonzero entries in a row and independent small sets of columns. -/
theorem linesRigid_of_sparse {ρ₁ ρ₂ ι : Type*} [Fintype ι] {H : Matrix ρ₁ ι K}
    {G : Matrix ρ₂ ι K} {A B : Finset ι} {S : Finset (ι × ι)} {D r : ℕ} (R : Set ρ₂)
    (hH : ∀ X : Finset ι, X.card ≤ r → ColsIndep H X)
    (hRB : ∀ q ∈ R, ∀ j ∈ B, G q j = 0)
    (hnnz : ∀ q ∈ R, ∃ U : Finset ι, U.card ≤ 18 ∧ ∀ j, G q j ≠ 0 → j ∈ U)
    (hG : ∀ X : Finset ι, X.card ≤ D → ∀ c : ι → K, (∀ j, j ∉ X ∨ j ∈ B → c j = 0) →
      (∀ q ∈ R, (G *ᵥ c) q = 0) → c = 0)
    (hrow : ∀ i, ∃ U : Finset ι, U.card ≤ D ∧ ∀ j, (i, j) ∈ S → j ∈ U)
    (hcol : ∀ j, ∃ U : Finset ι, U.card ≤ D ∧ ∀ i, (i, j) ∈ S → i ∈ U)
    (hr : A.card + 18 * D ≤ r) : LinesRigid H G A B S := by
  classical
  intro c hc hzero i hi j hj
  choose Urow hUrow hUrow' using hrow
  choose Ucol hUcol hUcol' using hcol
  have hv : ∀ q ∈ R, ∀ i, i ∉ A → (G *ᵥ fun j => c i j) q = 0 := by
    intro q hq
    obtain ⟨U, hU, hU'⟩ := hnnz q hq
    have hv0 : (fun i => (G *ᵥ fun j => c i j) q) = 0 := by
      refine hH (A ∪ U.biUnion Ucol) ?_ _ (fun i hi => ?_) ?_
      · refine (card_union_le _ _).trans ((add_le_add le_rfl (card_biUnion_le.trans ?_)).trans hr)
        calc ∑ j ∈ U, #(Ucol j) ≤ ∑ _j ∈ U, D := sum_le_sum fun j _ => hUcol j
          _ = U.card * D := by simp
          _ ≤ 18 * D := Nat.mul_le_mul_right D hU
      · refine sum_eq_zero fun j _ => ?_
        by_contra h
        simp only [mul_eq_zero, not_or] at h
        rcases hc i j h.2 with hS | hA | hB
        · exact hi (mem_union_right _ (mem_biUnion.2 ⟨j, hU' j h.1, hUcol' j i hS⟩))
        · exact hi (mem_union_left _ hA)
        · exact h.1 (hRB q hq j hB)
      · ext p
        have h := congrFun (congrFun hzero p) q
        rw [Matrix.mul_assoc, Matrix.mul_apply] at h
        simp only [Matrix.mul_apply, transpose_apply] at h
        simpa [mulVec, dotProduct, mul_comm] using h
    exact fun i _ => congrFun hv0 i
  have hz := hG (Urow i) (hUrow i) (fun j => if j ∈ B then 0 else c i j)
    (fun j hj => by
      by_cases hB : j ∈ B
      · simp [hB]
      · rw [if_neg hB]
        by_contra h
        rcases hc i j h with hS | hA | hB'
        · exact hj.elim (fun hj => hj (hUrow' i j hS)) hB
        · exact hi hA
        · exact hB hB')
    fun q hq => by
      rw [← hv q hq i hi]
      exact sum_congr rfl fun j _ => by
        by_cases hB : j ∈ B
        · simp [hRB q hq j hB]
        · simp [hB]
  simpa [hj] using congrFun hz j

/-- For sets `A`, `B` of `a` lines there are check matrices `H`, `G` with independent rows, square
independent sets of columns containing `A` and `B`, and rigidity at `A`, `B` for every set of
cells with at most `D` cells in each row and column. -/
theorem exists_linesRigid_witness [Infinite K] {ρ₁ ρ₂ ι : Type*} [Fintype ρ₁] [Fintype ρ₂]
    [Fintype ι] {a D : ℕ} (h₁ : Fintype.card ρ₁ ≤ Fintype.card ι)
    (h₁' : a + 18 * D ≤ Fintype.card ρ₁)
    (h₂ : Fintype.card ρ₂ ≤ Fintype.card ι) (h₂' : a < Fintype.card ρ₂)
    (h₂'' : Fintype.card ι - a ≤ 6 * (Fintype.card ρ₂ - a))
    (hD : 50000 * D ≤ Fintype.card ι - a) (A B : Finset ι) (hA : A.card = a) (hB : B.card = a) :
    ∃ (H : Matrix ρ₁ ι K) (G : Matrix ρ₂ ι K) (I J : Finset ι),
      A ⊆ I ∧ B ⊆ J ∧ I.card = Fintype.card ρ₁ ∧ J.card = Fintype.card ρ₂ ∧
      ColsIndep H I ∧ ColsIndep G J ∧
      (LinearIndependent K fun q => H q) ∧ (LinearIndependent K fun q => G q) ∧
        ∀ S : Finset (ι × ι), (∀ i, ∃ U : Finset ι, U.card ≤ D ∧ ∀ j, (i, j) ∈ S → j ∈ U) →
          (∀ j, ∃ U : Finset ι, U.card ≤ D ∧ ∀ i, (i, j) ∈ S → i ∈ U) → LinesRigid H G A B S := by
  classical
  obtain ⟨G₀, e, he, hJ₀, hnnz, hsmall⟩ := exists_sparse_matrix (K := K)
    (n := Fintype.card ι - a) (r := Fintype.card ρ₂ - a) (D := D) (by omega) (by omega) h₂'' hD
  let eι : Fin (Fintype.card ι - a) ≃ {j // j ∉ B} :=
    Fintype.equivOfCardEq (by simp [Fintype.card_subtype_compl, hB])
  let eρ : ρ₂ ≃ Fin (Fintype.card ρ₂ - a) ⊕ B := Fintype.equivOfCardEq (by simp [hB]; omega)
  let Gl : Fin (Fintype.card ρ₂ - a) → ι → K :=
    fun q' j => if h : j ∈ B then 0 else G₀ q' (eι.symm ⟨j, h⟩)
  let Gr : B → ι → K := fun b j => if j = (b : ι) then 1 else 0
  let G : Matrix ρ₂ ι K := Matrix.of fun q => Sum.elim Gl Gr (eρ q)
  have hGl : ∀ (c : ι → K), (∀ j ∈ B, c j = 0) → ∀ q',
      (G *ᵥ c) (eρ.symm (.inl q')) = (G₀ *ᵥ fun k => c (eι k)) q' := by
    intro c hc q'
    simp only [mulVec, dotProduct, G, Gl, of_apply, Equiv.apply_symm_apply, Sum.elim_inl]
    rw [← sum_subset (subset_univ Bᶜ) fun j _ hj => by rw [hc j (by simpa using hj), mul_zero],
      sum_subtype (p := (· ∉ B)) _ (fun j => by simp), ← eι.sum_comp]
    refine sum_congr rfl fun k _ => ?_
    rw [dif_neg (eι k).2, Subtype.coe_eta, eι.symm_apply_apply]
  let J : Finset ι := B ∪ (univ.image e).map (eι.toEmbedding.trans (Function.Embedding.subtype _))
  have hJcard : J.card = Fintype.card ρ₂ := by
    rw [card_union_of_disjoint, card_map, card_image_of_injective _ he, card_univ,
      Fintype.card_fin, hB]
    · omega
    · rw [disjoint_left]
      intro j hj hj'
      obtain ⟨k, -, rfl⟩ := mem_map.1 hj'
      exact (eι k).2 hj
  have hJ : ColsIndep G J := by
    intro c hc hzero
    have hcB : ∀ j ∈ B, c j = 0 := fun j hj => by
      simpa [G, Gr, mulVec, dotProduct] using congrFun hzero (eρ.symm (.inr ⟨j, hj⟩))
    have h0 := hJ₀ (fun k => c (eι k)) (fun k hk => hc _ fun h => by
      rcases mem_union.1 h with h | h
      · exact (eι k).2 h
      · obtain ⟨k', hk', he'⟩ := mem_map.1 h
        exact hk (eι.injective (Subtype.ext he') ▸ hk'))
      (funext fun q' => by rw [← hGl c hcB, hzero]; rfl)
    funext j
    by_cases hj : j ∈ B
    · exact hcB j hj
    · simpa using congrFun h0 (eι.symm ⟨j, hj⟩)
  let ν : ι → K := Infinite.natEmbedding K ∘ Fin.val ∘ Fintype.equivFin ι
  have hν : Function.Injective ν :=
    (Infinite.natEmbedding K).injective.comp (Fin.val_injective.comp (Equiv.injective _))
  let H : Matrix ρ₁ ι K := Matrix.of fun q i => ν i ^ (Fintype.equivFin ρ₁ q : ℕ)
  obtain ⟨I, hAI, -, hI⟩ := exists_subsuperset_card_eq (subset_univ A)
    (n := Fintype.card ρ₁) (by omega) (by rw [card_univ]; exact h₁)
  have hH : ∀ X : Finset ι, X.card ≤ Fintype.card ρ₁ → ColsIndep H X :=
    colsIndep_pow (Fintype.equivFin ρ₁) ν hν
  refine ⟨H, G, I, J, hAI, subset_union_left, hI, hJcard, hH I hI.le, hJ,
    (hH I hI.le).linearIndependent_rows hI, hJ.linearIndependent_rows hJcard,
    fun S hrow hcol => linesRigid_of_sparse (Set.range fun q' => eρ.symm (.inl q'))
      hH ?_ ?_ ?_ hrow hcol (by omega)⟩
  · rintro _ ⟨q', rfl⟩ j hj
    simp [G, Gl, hj]
  · rintro _ ⟨q', rfl⟩
    obtain ⟨U, hU, hU'⟩ := hnnz q'
    refine ⟨U.map (eι.toEmbedding.trans (Function.Embedding.subtype _)), by rwa [card_map],
      fun j hj => ?_⟩
    by_cases hjB : j ∈ B
    · simp [G, Gl, hjB] at hj
    · exact mem_map.2 ⟨eι.symm ⟨j, hjB⟩, hU' _ (by simpa [G, Gl, hjB] using hj), by simp⟩
  · intro X hX c hc hzero
    have hcB : ∀ j ∈ B, c j = 0 := fun j hj => hc j (.inr hj)
    have h0 := hsmall (univ.filter fun k => (eι k : ι) ∈ X) ((card_le_card_of_injOn
      (fun k => (eι k : ι)) (fun k hk => by simpa using hk)
      (Subtype.val_injective.comp eι.injective).injOn).trans hX)
      (fun k => c (eι k)) (fun k hk => hc _ (.inl (by simpa using hk)))
      (funext fun q' => by rw [← hGl c hcB]; exact hzero _ ⟨q', rfl⟩)
    funext j
    by_cases hj : j ∈ B
    · exact hcB j hj
    · simpa using congrFun h0 (eι.symm ⟨j, hj⟩)

end Quantum.NLTS
