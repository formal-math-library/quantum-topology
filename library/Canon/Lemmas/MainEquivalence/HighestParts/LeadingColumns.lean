import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Leading columns of a subspace

Let a subspace of a coordinate space be spanned by rows that have the identity in the columns `I`
and do not lower a weight of the columns elsewhere.  Then `I` has the least total weight among the
columns of all such frames of the subspace, and the excess of another frame bounds how far its
entries lower the weight.

## Main results

* `MainEquivalence.sum_le_sum_of_span_eq`: leading columns have the least total weight.
* `MainEquivalence.add_sum_le_of_span_eq`: the entries of another frame.
-/

namespace MainEquivalence

variable {k σ ι κ : Type*} [Field k] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {f : σ → ℤ}

/-- An invertible matrix whose entries do not lower a weight has rows of smaller total weight than
its columns. -/
theorem sum_le_sum_of_det_ne_zero {A : Matrix ι ι k} (hA : A.det ≠ 0) {g h : ι → ℤ}
    (hgh : ∀ i j, A i j ≠ 0 → g i ≤ h j) : ∑ i, g i ≤ ∑ i, h i := by
  rw [Matrix.det_apply] at hA
  obtain ⟨π, -, hπ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hA
  rw [← Equiv.sum_comp π g]
  refine Finset.sum_le_sum fun i _ => hgh _ _ fun h0 => hπ ?_
  rw [Finset.prod_eq_zero (f := fun l => A (π l) l) (Finset.mem_univ i) h0, smul_zero]

section Rows

variable {A : ι → σ → k} {I : ι → σ} (hA : ∀ i i', A i (I i') = (1 : Matrix ι ι k) i i')
include hA

/-- Rows with the identity in some columns are independent. -/
theorem linearIndependent_of_leading : LinearIndependent k A :=
  Fintype.linearIndependent_iff.2 fun c hc i => by
    simpa [hA, Matrix.one_apply] using congrFun hc (I i)

/-- A vector in the span of rows with the identity in the columns `I`. -/
theorem eq_sum_of_leading {w : σ → k} (hw : w ∈ Submodule.span k (Set.range A)) :
    w = ∑ i, w (I i) • A i := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 hw
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [hA, Matrix.one_apply]

end Rows

omit [DecidableEq κ] in
/-- Let the rows of `A` have the identity in the columns `I` and not lower `f` elsewhere. Then
columns that separate the span of the rows have at least the total weight of `I`. -/
theorem sum_le_sum_of_separates {A : ι → σ → k} {I : ι → σ} {J : κ → σ}
    (hA : ∀ i i', A i (I i') = (1 : Matrix ι ι k) i i') (hf : ∀ i q, A i q ≠ 0 → f (I i) ≤ f q)
    (hcard : Fintype.card ι = Fintype.card κ)
    (hJ : ∀ w ∈ Submodule.span k (Set.range A), (∀ j, w (J j) = 0) → w = 0) :
    ∑ i, f (I i) ≤ ∑ j, f (J j) := by
  have hlin := linearIndependent_of_leading hA
  obtain ⟨e⟩ := Fintype.card_eq.1 hcard
  have hdet : (Matrix.of fun i i' => A i (J (e i'))).det ≠ 0 := fun h0 => by
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    have hw : ∑ i, v i • A i ∈ Submodule.span k (Set.range A) :=
      sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have h := hJ _ hw fun j => by
      simpa [Matrix.vecMul, dotProduct] using congrFun hv (e.symm j)
    exact hv0 (funext fun i => Fintype.linearIndependent_iff.1 hlin v h i)
  exact (sum_le_sum_of_det_ne_zero hdet (g := fun i => f (I i)) (h := fun i => f (J (e i)))
    fun i i' => hf i _).trans_eq (Equiv.sum_comp e fun j => f (J j))

section Span

variable {A : ι → σ → k} {B : κ → σ → k} {I : ι → σ} {J : κ → σ}
  (hA : ∀ i i', A i (I i') = (1 : Matrix ι ι k) i i')
  (hB : ∀ j j', B j (J j') = (1 : Matrix κ κ k) j j')
  (h : Submodule.span k (Set.range A) = Submodule.span k (Set.range B))
  (hf : ∀ i q, A i q ≠ 0 → f (I i) ≤ f q)
include hA hB h

/-- Two such frames of one subspace have equally many rows. -/
theorem card_eq_of_span_eq : Fintype.card ι = Fintype.card κ := by
  rw [← finrank_span_eq_card (linearIndependent_of_leading hA), h,
    finrank_span_eq_card (linearIndependent_of_leading hB)]

include hf

/-- **Leading columns** have the least total weight. -/
theorem sum_le_sum_of_span_eq : ∑ i, f (I i) ≤ ∑ j, f (J j) :=
  sum_le_sum_of_separates hA hf (card_eq_of_span_eq hA hB h) fun w hw h0 => by
    refine (eq_sum_of_leading hB (h ▸ hw)).trans ?_
    exact Finset.sum_eq_zero fun j _ => by rw [h0, zero_smul]

/-- **An entry of another frame** lowers the weight by at most the difference of the total
weights. -/
theorem add_sum_le_of_span_eq (j : κ) {q : σ} (hq : B j q ≠ 0) :
    f (J j) + ∑ i, f (I i) ≤ f q + ∑ j, f (J j) := by
  have hle := sum_le_sum_of_separates (J := Function.update J j q) hA hf
    (card_eq_of_span_eq hA hB h) fun w hw h0 => by
      have hw' := eq_sum_of_leading hB (h ▸ hw)
      rw [Finset.sum_eq_single j (fun j' _ hj => by
        rw [show w (J j') = 0 by simpa [Function.update_of_ne hj] using h0 j', zero_smul])
        (by simp)] at hw'
      have h1 := congrFun hw' q
      rw [show w q = 0 by simpa using h0 j, Pi.smul_apply, smul_eq_mul] at h1
      rw [hw', (mul_eq_zero.1 h1.symm).resolve_right hq, zero_smul]
  have hsum : ∑ j' ∈ Finset.univ.erase j, f (Function.update J j q j') =
      ∑ j' ∈ Finset.univ.erase j, f (J j') := Finset.sum_congr rfl fun j' hj =>
    congrArg f (Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self, hsum] at hle
  rw [← Finset.add_sum_erase _ (fun j => f (J j)) (Finset.mem_univ j)]
  omega

end Span

end MainEquivalence
