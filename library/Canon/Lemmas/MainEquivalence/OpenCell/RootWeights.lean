import Canon.Lemmas.MainEquivalence.OpenCell.ColumnMinors
import Canon.Lemmas.MainEquivalence.OpenCell.Reductive

/-!
# Weights of the minors of a reductive group

Let `l` be a dominant cocharacter of a reductive group.  A point with limit `1` for `l` moves a
weight vector by vectors whose weights differ from the given one by sums of positive roots on which
`l` is positive.  So the rows and the columns of a minor that does not vanish differ by such a sum.

## Main results

* `HopfAlgebra.WeightRep.sub_mem_closure_of_mat_ne_zero`: the entries of the matrix.
* `HopfAlgebra.WeightRep.sum_sub_mem_closure_of_columnMinor_ne_zero`: the minors.
-/

noncomputable section

open HopfAlgebra WithConv PositiveGradedBialgebra SatakeTheory.Parabolic RootPairing

universe u

namespace HopfAlgebra.WeightRep

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]

/-- The rows of a minor that does not vanish are different. -/
theorem injective_of_columnMinor_ne_zero {φ : H →ₐc[k] AddMonoidAlgebra k X} {n : ℕ}
    (V : WeightRep φ n) {l : X →+ ℤ} {e : ℤ} {R : Type u} [CommRing R] [Algebra k R]
    {f : V.LowIndex l e → Fin n} {g : Points k H R} (hg : V.columnMinor f g ≠ 0) :
    Function.Injective f := fun i j hij => by
  by_contra hne
  exact hg (Matrix.det_zero_of_row_eq hne (funext fun r => by
    rw [Matrix.submatrix_apply, Matrix.submatrix_apply, hij]))

variable [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hH : IsReductive k H) {P : BorelTorus k H X} {n : ℕ}
  (V : WeightRep P.torus n) {l : X →+ ℤ} (hl : P.IsDominant l)

include hH hl

/-- The coefficients of other weights vanish at the points with limit `1`. -/
theorem c_mem_unipotentIdeal {i j : Fin n}
    (hij : V.χ i - V.χ j ∉ AddSubmonoid.closure {α ∈ P.positiveRoots | 0 < l α}) :
    V.c i j ∈ unipotentIdeal (innerAction P.torus) l := by
  obtain ⟨ι, _, R, F, b, hb, -⟩ := P.exists_rootDecomposition hH
  have hset : {i | 0 < l (R.root i)} = {i | R.root i ∈ {α ∈ P.positiveRoots | 0 < l α}} := by
    ext i
    refine ⟨fun hi => ⟨?_, hi⟩, fun hi => hi.2⟩
    have hpos : b.IsPos i := by
      by_contra hneg
      have h : 0 ≤ l (R.root (R.reflectionPerm i i)) :=
        hl _ ((F.positiveRoots_eq hb).ge ⟨_, (Base.IsPos.neg_iff_not b i).2 hneg, rfl⟩)
      rw [R.root_reflectionPerm, R.reflection_apply_self, map_neg] at h
      exact absurd hi (not_lt.2 (neg_nonneg.1 h))
    exact (F.positiveRoots_eq hb).ge ⟨i, hpos, rfl⟩
  rw [eq_generatedIdeal_idealLie (k := k) (unipotentIdeal (innerAction P.torus) l),
    toSubmodule_idealLie_unipotent F, hset, mem_generatedIdeal]
  intro φ hφ
  induction hφ using Algebra.adjoin_induction generalizing i j with
  | mem x hx =>
    obtain ⟨ξ, hξ, rfl⟩ := hx
    exact (forall_toForm_eq_zero_iff_mem_rootSpan F
      (S := fun x => x ∈ {α ∈ P.positiveRoots | 0 < l α}) (by simp)).2 hξ _
      (fun h => hij (AddSubmonoid.subset_closure h)) _ (V.c_mem_grading i j)
  | algebraMap r =>
    rw [LinearMap.convAlgebraMap_apply, V.isComatrix.2, if_neg, map_zero, smul_zero]
    rintro rfl
    exact hij (by rw [sub_self]; exact zero_mem _)
  | add x y _ _ hx hy => rw [ofConv_add, LinearMap.add_apply, hx hij, hy hij, add_zero]
  | mul x y _ _ hx hy =>
    rw [LinearMap.convMul_apply, V.isComatrix.1, map_sum, map_sum]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [TensorProduct.map_tmul, LinearMap.mul'_apply]
    by_cases h : V.χ i - V.χ r ∈ AddSubmonoid.closure {α ∈ P.positiveRoots | 0 < l α}
    · rw [hy (i := r) (j := j) fun h' => hij (by
        rw [← sub_add_sub_cancel (V.χ i) (V.χ r)]; exact add_mem h h'), mul_zero]
    · rw [hx h, zero_mul]

/-- **Weights under the points with limit `1`.** -/
theorem sub_mem_closure_of_mat_ne_zero {R : Type u} [CommRing R] [Algebra k R] {w : Points k H R}
    (hw : ∀ a ∈ unipotentIdeal (innerAction P.torus) l, pointHom w a = 0) {i j : Fin n}
    (h : V.mat w i j ≠ 0) :
    V.χ i - V.χ j ∈ AddSubmonoid.closure {α ∈ P.positiveRoots | 0 < l α} := by
  by_contra hij
  exact h (hw _ (V.c_mem_unipotentIdeal hH hl hij))

/-- **Weights of the minors.** -/
theorem sum_sub_mem_closure_of_columnMinor_ne_zero {e : ℤ} {R : Type u} [CommRing R] [Algebra k R]
    {f : V.LowIndex l e → Fin n} {g : Points k H R} (hg : V.columnMinor f g ≠ 0) :
    ∑ i, V.χ (f i) - ∑ i : V.LowIndex l e, V.χ i ∈
      AddSubmonoid.closure {α ∈ P.positiveRoots | 0 < l α} := by
  obtain ⟨w, hw, hfw⟩ := V.exists_unipotent_columnMinor_ne_zero hg
  rw [columnMinor, Matrix.det_apply] at hfw
  obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hfw
  rw [← Equiv.sum_comp σ fun i => V.χ (f i), ← Finset.sum_sub_distrib]
  exact sum_mem fun i _ => V.sub_mem_closure_of_mat_ne_zero hH hl hw fun h0 => hσ (by
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [Matrix.submatrix_apply, h0]), smul_zero])

end HopfAlgebra.WeightRep

end
