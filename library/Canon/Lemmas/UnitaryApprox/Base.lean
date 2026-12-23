import Canon.Lemmas.UnitaryApprox.Frame
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Topology.Instances.Matrix
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Set.List

/-!
# Words of determinant one near a special unitary matrix

Let `M a` be complex matrices, one for every letter `a`, whose determinants are roots of unity of
a fixed order `N`, and suppose that the closure of the monoid which they generate contains the
special unitary group. A word `w` in the letters has the matrix `(w.map M).prod`.

* `exists_word_det_eq_one_sum_normSq_lt`: every special unitary matrix is approximated, to any
  precision, by the matrix of a word of determinant one. Density gives a word; its determinant is
  a root of unity of order `N` close to `1`, hence equal to `1`.

For any family of matrices in which the special unitary matrices are approximated by members of
determinant one:

* `exists_sqrt_sum_normSq_lt_of_base`: a matrix that is near a special unitary matrix is as near
  to a member of determinant one;
* `exists_finset_net_of_base`: by compactness of the special unitary group
  (`isCompact_specialUnitaryGroup`), finitely many members of determinant one come within a given
  distance of every special unitary matrix.

Distances are Frobenius distances, written as the explicit sums
`∑ i, ∑ j, Complex.normSq ((A - B) i j)` of their squares, or as the square roots of these sums.
-/

namespace UnitaryApprox

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section Frobenius

open scoped Matrix.Norms.Frobenius

omit [DecidableEq ι] in
/-- The Frobenius norm of a complex matrix is the square root of the sum of `Complex.normSq` over
its entries. -/
theorem frobenius_norm_eq_sqrt_sum_normSq {κ : Type*} [Fintype κ] (A : Matrix ι κ ℂ) :
    ‖A‖ = Real.sqrt (∑ i, ∑ j, Complex.normSq (A i j)) := by
  rw [← frobenius_norm_sq, Real.sqrt_sq (norm_nonneg A)]

omit [DecidableEq ι] in
/-- The triangle inequality for the Frobenius distance of complex matrices, written with explicit
sums. -/
theorem sqrt_sum_normSq_sub_le_add {κ : Type*} [Fintype κ] (A B C : Matrix ι κ ℂ) :
    Real.sqrt (∑ i, ∑ j, Complex.normSq ((A - C) i j)) ≤
      Real.sqrt (∑ i, ∑ j, Complex.normSq ((A - B) i j)) +
        Real.sqrt (∑ i, ∑ j, Complex.normSq ((B - C) i j)) := by
  rw [← frobenius_norm_eq_sqrt_sum_normSq, ← frobenius_norm_eq_sqrt_sum_normSq,
    ← frobenius_norm_eq_sqrt_sum_normSq]
  exact norm_sub_le_norm_sub_add_norm_sub A B C

end Frobenius

omit [DecidableEq ι] in
/-- The squared Frobenius distance to a fixed matrix is a continuous function. -/
theorem continuous_sum_normSq_sub (U : Matrix ι ι ℂ) :
    Continuous fun A : Matrix ι ι ℂ => ∑ i, ∑ j, Complex.normSq ((A - U) i j) := by
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact Complex.continuous_normSq.comp
    ((continuous_id.matrix_elem i j).sub continuous_const)

/-- The special unitary group is a compact set of matrices. -/
theorem isCompact_specialUnitaryGroup :
    IsCompact (specialUnitaryGroup ι ℂ : Set (Matrix ι ι ℂ)) := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : ι => Set.pi Set.univ fun _ : ι =>
      Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  refine hbox.of_isClosed_subset ?_ ?_
  · have h1 : IsClosed {A : Matrix ι ι ℂ | A * star A = 1} :=
      isClosed_eq (continuous_id.matrix_mul continuous_id.matrix_conjTranspose) continuous_const
    have h2 : IsClosed {A : Matrix ι ι ℂ | A.det = 1} :=
      isClosed_eq continuous_id.matrix_det continuous_const
    have : (specialUnitaryGroup ι ℂ : Set (Matrix ι ι ℂ)) =
        {A : Matrix ι ι ℂ | A * star A = 1} ∩ {A : Matrix ι ι ℂ | A.det = 1} := by
      ext A
      simp only [SetLike.mem_coe, mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff,
        Set.mem_inter_iff, Set.mem_ofPred_eq]
    rw [this]
    exact h1.inter h2
  · intro A hA i _ j _
    rw [mem_closedBall_zero_iff]
    exact entry_norm_bound_of_unitary (mem_specialUnitaryGroup_iff.1 hA).1 i j

/-- **Approximation with determinant one.** Let `Γ` be a monoid of matrices whose determinants
are `N`-th roots of unity and whose closure contains the special unitary group. Then every
special unitary matrix `U` is approximated, to any precision in the Frobenius distance, by
elements of `Γ` of determinant one. -/
theorem exists_mem_det_eq_one_sum_normSq_lt (Γ : Submonoid (Matrix ι ι ℂ)) {N : ℕ} (hN : 0 < N)
    (hdet : ∀ g ∈ Γ, g.det ^ N = 1)
    (hdense : ∀ U ∈ specialUnitaryGroup ι ℂ, U ∈ closure (Γ : Set (Matrix ι ι ℂ)))
    {U : Matrix ι ι ℂ} (hU : U ∈ specialUnitaryGroup ι ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ Γ, g.det = 1 ∧ ∑ i, ∑ j, Complex.normSq ((g - U) i j) < ε ^ 2 := by
  classical
  -- the `N`-th roots of unity other than `1` form a finite, hence closed, set
  set Z : Set ℂ := {z : ℂ | z ^ N = 1 ∧ z ≠ 1} with hZ
  have hZfin : Z.Finite :=
    (Polynomial.nthRootsFinset N (1 : ℂ)).finite_toSet.subset fun z hz =>
      Finset.mem_coe.2 ((Polynomial.mem_nthRootsFinset hN 1).2 hz.1)
  have hO1 : IsOpen {A : Matrix ι ι ℂ | A.det ∈ Zᶜ} :=
    hZfin.isClosed.isOpen_compl.preimage continuous_id.matrix_det
  have hO2 : IsOpen {A : Matrix ι ι ℂ | ∑ i, ∑ j, Complex.normSq ((A - U) i j) < ε ^ 2} :=
    isOpen_lt (continuous_sum_normSq_sub U) continuous_const
  have hU1 : U ∈ {A : Matrix ι ι ℂ | A.det ∈ Zᶜ} := by
    have : U.det = 1 := (mem_specialUnitaryGroup_iff.1 hU).2
    simp [hZ, this]
  have hU2 : U ∈ {A : Matrix ι ι ℂ | ∑ i, ∑ j, Complex.normSq ((A - U) i j) < ε ^ 2} := by
    change ∑ i, ∑ j, Complex.normSq ((U - U) i j) < ε ^ 2
    simp only [sub_self, Matrix.zero_apply, map_zero, Finset.sum_const_zero]
    positivity
  obtain ⟨g, ⟨hg1, hg2⟩, hgΓ⟩ :=
    mem_closure_iff.1 (hdense U hU) _ (hO1.inter hO2) ⟨hU1, hU2⟩
  refine ⟨g, hgΓ, ?_, hg2⟩
  by_contra hne
  exact hg1 ⟨hdet g hgΓ, hne⟩

/-! ### Words -/

variable {α : Type*}

/-- If the determinants of the letters are `N`-th roots of unity, so is the determinant of every
element of the monoid that the letters generate. -/
theorem det_pow_eq_one_of_mem_closure {M : α → Matrix ι ι ℂ} {N : ℕ}
    (hdet : ∀ a, (M a).det ^ N = 1) {g : Matrix ι ι ℂ}
    (hg : g ∈ Submonoid.closure (Set.range M)) : g.det ^ N = 1 := by
  induction hg using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact hdet a
  | one => simp
  | mul x y _ _ hx hy => rw [Matrix.det_mul, mul_pow, hx, hy, one_mul]

/-- Every element of the monoid generated by the letters is the matrix of a word. -/
theorem exists_word_of_mem_closure {M : α → Matrix ι ι ℂ} {g : Matrix ι ι ℂ}
    (hg : g ∈ Submonoid.closure (Set.range M)) : ∃ w : List α, (w.map M).prod = g := by
  obtain ⟨l, hl, rfl⟩ := Submonoid.exists_list_of_mem_closure hg
  have hmem : l ∈ Set.range (List.map M) := by
    rw [Set.range_list_map]
    exact hl
  obtain ⟨w, rfl⟩ := hmem
  exact ⟨w, rfl⟩

/-- **Approximation by words of determinant one.** Let the matrices `M a` of the letters have
determinants that are `N`-th roots of unity, and let the closure of the monoid that they generate
contain the special unitary group. Then every special unitary matrix `U` is approximated, to any
precision in the Frobenius distance, by the matrix of a word of determinant one. -/
theorem exists_word_det_eq_one_sum_normSq_lt (M : α → Matrix ι ι ℂ) {N : ℕ} (hN : 0 < N)
    (hdet : ∀ a, (M a).det ^ N = 1)
    (hdense : ∀ U ∈ specialUnitaryGroup ι ℂ,
      U ∈ closure (Submonoid.closure (Set.range M) : Set (Matrix ι ι ℂ)))
    {U : Matrix ι ι ℂ} (hU : U ∈ specialUnitaryGroup ι ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : List α, ((w.map M).prod).det = 1 ∧
      ∑ i, ∑ j, Complex.normSq (((w.map M).prod - U) i j) < ε ^ 2 := by
  obtain ⟨g, hg, hg1, hg2⟩ := exists_mem_det_eq_one_sum_normSq_lt
    (Submonoid.closure (Set.range M)) hN (fun g hg => det_pow_eq_one_of_mem_closure hdet hg)
    hdense hU hε
  obtain ⟨w, rfl⟩ := exists_word_of_mem_closure hg
  exact ⟨w, hg1, hg2⟩

/-! ### Families of matrices that approximate the special unitary group

The next results hold for any family `ρ w` of matrices, indexed by any type, in which every
special unitary matrix is approximated by members of determinant one; for the matrices of words
this is the conclusion of `UnitaryApprox.exists_word_det_eq_one_sum_normSq_lt`. -/

section Base

variable {W : Type*}

/-- **Near a matrix that is near the special unitary group.** Let every special unitary matrix
be approximated, to any precision, by matrices `ρ w` of determinant one. If some special unitary
matrix `U` lies at Frobenius distance less than `δ` from a matrix `X`, then so does some `ρ w`
of determinant one. -/
theorem exists_sqrt_sum_normSq_lt_of_base (ρ : W → Matrix ι ι ℂ)
    (hbase : ∀ U ∈ specialUnitaryGroup ι ℂ, ∀ ε : ℝ, 0 < ε →
      ∃ w, (ρ w).det = 1 ∧ ∑ i, ∑ j, Complex.normSq ((ρ w - U) i j) < ε ^ 2)
    {U : Matrix ι ι ℂ} (hU : U ∈ specialUnitaryGroup ι ℂ) (X : Matrix ι ι ℂ) {δ : ℝ}
    (hUX : Real.sqrt (∑ i, ∑ j, Complex.normSq ((U - X) i j)) < δ) :
    ∃ w, (ρ w).det = 1 ∧ Real.sqrt (∑ i, ∑ j, Complex.normSq ((ρ w - X) i j)) < δ := by
  have hε : 0 < δ - Real.sqrt (∑ i, ∑ j, Complex.normSq ((U - X) i j)) := sub_pos.2 hUX
  obtain ⟨w, hw1, hw2⟩ := hbase U hU _ hε
  refine ⟨w, hw1, ?_⟩
  have h1 := sqrt_sum_normSq_sub_le_add (ρ w) U X
  have h2 : Real.sqrt (∑ i, ∑ j, Complex.normSq ((ρ w - U) i j)) <
      δ - Real.sqrt (∑ i, ∑ j, Complex.normSq ((U - X) i j)) :=
    (Real.sqrt_lt' hε).2 hw2
  linarith

/-- **A finite net.** Let every special unitary matrix be approximated, to any precision, by
matrices `ρ w` of determinant one. Then for every `r > 0` finitely many `ρ w` of determinant one
come within Frobenius distance `r` of every special unitary matrix. -/
theorem exists_finset_net_of_base (ρ : W → Matrix ι ι ℂ)
    (hbase : ∀ U ∈ specialUnitaryGroup ι ℂ, ∀ ε : ℝ, 0 < ε →
      ∃ w, (ρ w).det = 1 ∧ ∑ i, ∑ j, Complex.normSq ((ρ w - U) i j) < ε ^ 2)
    {r : ℝ} (hr : 0 < r) :
    ∃ F : Finset W, (∀ w ∈ F, (ρ w).det = 1) ∧
      ∀ U ∈ specialUnitaryGroup ι ℂ, ∃ w ∈ F,
        ∑ i, ∑ j, Complex.normSq ((ρ w - U) i j) < r ^ 2 := by
  classical
  have hr2 : 0 < r / 2 := by positivity
  obtain ⟨w₀, -⟩ := hbase 1 (one_mem _) 1 one_pos
  -- a member of the family for every special unitary matrix
  have hword : ∀ x : Matrix ι ι ℂ, ∃ w, x ∈ specialUnitaryGroup ι ℂ →
      (ρ w).det = 1 ∧ ∑ i, ∑ j, Complex.normSq ((ρ w - x) i j) < (r / 2) ^ 2 := by
    intro x
    by_cases hx : x ∈ specialUnitaryGroup ι ℂ
    · obtain ⟨w, hw⟩ := hbase x hx (r / 2) hr2
      exact ⟨w, fun _ => hw⟩
    · exact ⟨w₀, fun h => absurd h hx⟩
  choose f hf using hword
  -- a finite cover of the special unitary group by balls of radius `r / 2`
  obtain ⟨t, ht, hcover⟩ := isCompact_specialUnitaryGroup.elim_nhds_subcover
    (fun x : Matrix ι ι ℂ =>
      {A : Matrix ι ι ℂ | ∑ i, ∑ j, Complex.normSq ((A - x) i j) < (r / 2) ^ 2})
    (fun x _ => (isOpen_lt (continuous_sum_normSq_sub x) continuous_const).mem_nhds (by
      change ∑ i, ∑ j, Complex.normSq ((x - x) i j) < (r / 2) ^ 2
      simp only [sub_self, Matrix.zero_apply, map_zero, Finset.sum_const_zero]
      positivity))
  refine ⟨t.image f, ?_, ?_⟩
  · intro w hw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hw
    exact (hf x (ht x hx)).1
  · intro U hU
    obtain ⟨x, hx, hUx⟩ := Set.mem_iUnion₂.1 (hcover hU)
    refine ⟨f x, Finset.mem_image_of_mem f hx, ?_⟩
    have h1 := sqrt_sum_normSq_sub_le_add (ρ (f x)) x U
    have h2 : Real.sqrt (∑ i, ∑ j, Complex.normSq ((ρ (f x) - x) i j)) < r / 2 :=
      (Real.sqrt_lt' hr2).2 (hf x (ht x hx)).2
    have h3 : Real.sqrt (∑ i, ∑ j, Complex.normSq ((x - U) i j)) < r / 2 := by
      refine (Real.sqrt_lt' hr2).2 ?_
      have hsymm : ∑ i, ∑ j, Complex.normSq ((x - U) i j) =
          ∑ i, ∑ j, Complex.normSq ((U - x) i j) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [← Complex.normSq_neg, Matrix.sub_apply, Matrix.sub_apply, neg_sub]
      rw [hsymm]
      exact hUx
    refine (Real.sqrt_lt' hr).1 ?_
    linarith

end Base

end UnitaryApprox
