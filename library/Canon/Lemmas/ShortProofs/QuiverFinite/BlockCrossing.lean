/-
The matrices of two blocks move linearly past each other.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.EdgeEntries
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.Hom
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.Columns
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Data.Set.Image

/-!
# Products of entries of two matrices in the other order

The mixed relations are triangular in the product in the wrong order, so such a product lies in the
products in the right order and lower terms.

* `ShortProofs.QuiverFinite.crossSpan`: those products and lower terms.
* `ShortProofs.QuiverFinite.mem_crossSpan_edge`, `mem_crossSpan_loop`, `mem_crossSpan_braid`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Matrix QuantumGroup QuantumGroup.QuiverFrobenius
open scoped Kronecker

namespace ShortProofs.QuiverFinite

variable {k : Type*} [Field k] {q : kˣ} {C : Type*} [CommRing C] {B : Type*} [Ring B]
  [Algebra k B] [Algebra C B]

variable (C) in
/-- The span of `1`, the entries of `P`, of `P'`, and their products in this order. -/
def crossSpan {l m n o : Type*} (P : Matrix l m B) (P' : Matrix n o B) : Submodule C B :=
  Submodule.span C (insert 1 (Set.range fun u : l × m => P u.1 u.2)) *
    Submodule.span C (insert 1 (Set.range fun u : n × o => P' u.1 u.2))

theorem mul_mem_crossSpan {l m n o : Type*} (P : Matrix l m B) (P' : Matrix n o B) (a : l) (b : m)
    (c : n) (e : o) : P a b * P' c e ∈ crossSpan C P P' :=
  Submodule.mul_mem_mul (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨(a, b), rfl⟩))
    (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨(c, e), rfl⟩))

theorem one_mem_crossSpan {l m n o : Type*} (P : Matrix l m B) (P' : Matrix n o B) :
    (1 : B) ∈ crossSpan C P P' := by
  simpa [crossSpan] using Submodule.mul_mem_mul
    (Submodule.subset_span (R := C) (Set.mem_insert (1 : B) (Set.range fun u : l × m => P u.1 u.2)))
    (Submodule.subset_span (R := C)
      (Set.mem_insert (1 : B) (Set.range fun u : n × o => P' u.1 u.2)))

variable [Algebra k C] [IsScalarTower k C B]

/-- A submodule over `C` is closed under the scalars of the field. -/
theorem smul_mem_of_tower {S : Submodule C B} (c : k) {z : B} (hz : z ∈ S) : c • z ∈ S := by
  rw [← algebraMap_smul C c z]
  exact S.smul_mem _ hz

/-- A scalar matrix times a matrix with entries in a submodule has entries there. -/
theorem scalar_mul_mem {S : Submodule C B} {l m n : Type*} [Fintype m] (K : Matrix l m k)
    {Z : Matrix m n B} (hZ : ∀ x y, Z x y ∈ S) (x : l) (y : n) :
    (K.map (algebraMap k B) * Z) x y ∈ S :=
  Submodule.sum_mem _ fun t _ => by
    show algebraMap k B (K x t) * Z t y ∈ S
    rw [← Algebra.smul_def]
    exact smul_mem_of_tower _ (hZ t y)

/-- A matrix with entries in a submodule times a scalar matrix has entries there. -/
theorem mul_scalar_mem {S : Submodule C B} {l m n : Type*} [Fintype m] (K : Matrix m n k)
    {Z : Matrix l m B} (hZ : ∀ x y, Z x y ∈ S) (x : l) (y : n) :
    (Z * K.map (algebraMap k B)) x y ∈ S :=
  Submodule.sum_mem _ fun t _ => by
    show Z x t * algebraMap k B (K t y) ∈ S
    rw [← Algebra.commutes, ← Algebra.smul_def]
    exact smul_mem_of_tower _ (hZ x t)

variable {N M a b a' b' : ℕ}

/-- Entries of `P₁ K P'₂` for a scalar `K`. -/
theorem legOne_scalar_legTwo_mem (P : Matrix (Fin a) (Fin b) B) (P' : Matrix (Fin a') (Fin b') B)
    (K : Matrix (Fin b × Fin a') (Fin b × Fin a') k) (x : Fin a × Fin a') (y : Fin b × Fin b') :
    (legOne P a' * K.map (algebraMap k B) * legTwo b P') x y ∈ crossSpan C P P' := by
  simp only [Matrix.mul_apply, one_kronecker_apply, kronecker_one_apply, Matrix.map_apply,
    Finset.sum_mul]
  refine Submodule.sum_mem _ fun t _ => Submodule.sum_mem _ fun s _ => ?_
  split_ifs <;> try simp
  rw [← Algebra.commutes, ← Algebra.smul_def, smul_mul_assoc]
  exact smul_mem_of_tower _ (mul_mem_crossSpan P P' _ _ _ _)

/-- Entries of `P₂ K P'₁` for a scalar `K`. -/
theorem legTwo_scalar_legOne_mem (P : Matrix (Fin a) (Fin b) B) (P' : Matrix (Fin a') (Fin b') B)
    (K : Matrix (Fin a' × Fin b) (Fin a' × Fin b) k) (x : Fin a' × Fin a) (y : Fin b' × Fin b) :
    (legTwo a' P * K.map (algebraMap k B) * legOne P' b) x y ∈ crossSpan C P P' := by
  simp only [Matrix.mul_apply, one_kronecker_apply, kronecker_one_apply, Matrix.map_apply,
    Finset.sum_mul]
  refine Submodule.sum_mem _ fun t _ => Submodule.sum_mem _ fun s _ => ?_
  split_ifs <;> try simp
  rw [← Algebra.commutes, ← Algebra.smul_def, smul_mul_assoc]
  exact smul_mem_of_tower _ (mul_mem_crossSpan P P' _ _ _ _)

theorem glRDiag_ne_zero (p : kˣ) (i j : Fin N) : glRDiag p i j ≠ 0 := by
  unfold glRDiag
  split_ifs <;> simp

/-- Solving for the leading term. -/
theorem mem_of_smul_add_mem {S : Submodule C B} {α : k} (hα : α ≠ 0) {z t : B}
    (h : α • z + t ∈ S) (ht : t ∈ S) : z ∈ S := by
  have := smul_mem_of_tower α⁻¹ (sub_mem h ht)
  rwa [add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hα, one_smul] at this

variable (C) in
/-- In an edge pair `D` moves past `X`. -/
theorem mem_crossSpan_edge {X : Matrix (Fin N) (Fin M) B} {D : Matrix (Fin M) (Fin N) B}
    (h : IsEdgePair q X D) (i : Fin N) (a p : Fin M) (j : Fin N) :
    D p j * X i a ∈ crossSpan C X D := by
  induction i using Fin.strong_induction_on generalizing a p j with
  | _ i ih =>
    have e := h.dx_apply i j p a
    refine mem_of_smul_add_mem (glRDiag_ne_zero q⁻¹ i j)
      ((congrArg (· ∈ crossSpan C X D) e).mpr ?_) ?_
    · refine add_mem (add_mem (smul_mem_of_tower _ (mul_mem_crossSpan X D _ _ _ _)) ?_) ?_
      · split_ifs
        · exact smul_mem_of_tower _ (Submodule.sum_mem _ fun t _ => mul_mem_crossSpan X D _ _ _ _)
        · exact zero_mem _
      · split_ifs
        · exact one_mem_crossSpan X D
        · exact zero_mem _
    · split_ifs
      · exact smul_mem_of_tower _
          (Submodule.sum_mem _ fun s hs => ih s (Finset.mem_Iio.1 hs) a p s)
      · exact zero_mem _

variable (C) in
/-- In a loop `D` moves past `A`. -/
theorem mem_crossSpan_loop {A D : Matrix (Fin N) (Fin N) B} (h : IsLoopPair q A D)
    (i j k' l : Fin N) : D i j * A k' l ∈ crossSpan C A D := by
  have hR : (rMat21 q⁻¹ N : Matrix _ _ B) =
      ((glRMatrix q⁻¹ N).submatrix Prod.swap Prod.swap).map (algebraMap k B) :=
    Matrix.submatrix_map _ _ _ _
  have hT : (rMat21 q N : Matrix _ _ B) =
      ((glRMatrix q N).submatrix Prod.swap Prod.swap).map (algebraMap k B) :=
    Matrix.submatrix_map _ _ _ _
  have e : legOne D N * rMat q N * legTwo N A =
      rMat21 q⁻¹ N * (legTwo N A * rMat21 q N * legOne D N * rMat21 q⁻¹ N) := by
    rw [← h.da]
    simp only [← Matrix.mul_assoc, rMat21_inv_mul, Matrix.one_mul]
  have hmem : ∀ x y, (legOne D N * rMat q N * legTwo N A :
      Matrix (Fin N × Fin N) (Fin N × Fin N) B) x y ∈ crossSpan C A D := by
    intro x y
    rw [e, hR]
    refine scalar_mul_mem _ (mul_scalar_mem _ ?_) x y
    rw [hT]
    exact legTwo_scalar_legOne_mem A D _
  suffices ∀ (n : ℕ) (j : Fin N), (j.rev : ℕ) = n → ∀ i k' l, D i j * A k' l ∈ crossSpan C A D from
    this _ j rfl i k' l
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro j hj i k' l
    have e' := hmem (i, k') (j, l)
    rw [xd_apply] at e'
    refine mem_of_smul_add_mem (glRDiag_ne_zero q j k') e' ?_
    split_ifs
    · refine Submodule.sum_mem _ fun s _ => ?_
      by_cases hs : j < s
      · exact smul_mem_of_tower _ (ih _ (hj ▸ Fin.rev_lt_rev.2 hs) s rfl i s l)
      · rw [glROff, if_neg hs, zero_smul]
        exact zero_mem _
    · exact zero_mem _

variable (C) in
/-- In a braided product the second factor moves past the first. -/
theorem mem_crossSpan_braid {V : Type*} [DecidableEq V] {d : V → ℕ} {r c r' c' : V}
    {P : Matrix (Fin (d r)) (Fin (d c)) B} {P' : Matrix (Fin (d r')) (Fin (d c')) B}
    (h : IsBraidPair q d P P') (i : Fin (d r')) (j : Fin (d c')) (x : Fin (d r)) (y : Fin (d c)) :
    P' i j * P x y ∈ crossSpan C P P' := by
  have hs : ∀ (p : kˣ) (v w : V), (vertexRMatrix p d v w : Matrix _ _ B) =
      (vertexRMatrix p d v w : Matrix _ _ k).map (algebraMap k B) := fun p v w =>
    (map_vertexRMatrix (Algebra.ofId k B) d v w).symm
  have e : legTwo (d r) P' * vertexRMatrix q⁻¹ d r c' * legOne P (d c') =
      vertexRMatrix q⁻¹ d r r' * (legOne P (d r') * vertexRMatrix q d c r' * legTwo (d c) P' *
        vertexRMatrix q⁻¹ d c c') := by
    rw [Matrix.mul_assoc _ (legTwo (d c) P'), ← h]
    simp only [← Matrix.mul_assoc, vertexRMatrix_inv_mul, Matrix.one_mul]
  have hmem : ∀ s t, (legTwo (d r) P' * vertexRMatrix q⁻¹ d r c' * legOne P (d c') :
      Matrix (Fin (d r) × Fin (d r')) (Fin (d c) × Fin (d c')) B) s t ∈ crossSpan C P P' := by
    intro s t
    rw [e, hs q⁻¹ r r', hs q⁻¹ c c']
    refine scalar_mul_mem _ (mul_scalar_mem _ ?_) s t
    rw [hs q c r']
    exact legOne_scalar_legTwo_mem P P' _
  by_cases hrc : r = c'
  · subst hrc
    rw [vertexRMatrix_self] at hmem
    induction x using Fin.strong_induction_on generalizing i j y with
    | _ x ih =>
      have e' := hmem (x, i) (y, j)
      rw [dx_apply] at e'
      refine mem_of_smul_add_mem (glRDiag_ne_zero q⁻¹ x j) e' ?_
      split_ifs
      · refine Submodule.sum_mem _ fun s _ => ?_
        by_cases hs' : s < x
        · exact smul_mem_of_tower _ (ih s hs' _ _ _)
        · rw [glROff, if_neg hs', zero_smul]
          exact zero_mem _
      · exact zero_mem _
  · have e' := hmem (x, i) (y, j)
    rwa [vertexRMatrix_ne _ _ hrc, Matrix.mul_one, legTwo_mul_legOne_apply] at e'

end ShortProofs.QuiverFinite

end
