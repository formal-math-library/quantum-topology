import Canon.Lemmas.BMW.TensorRep
import Canon.Lemmas.YangBaxter.Markov
import Canon.Lemmas.YangBaxter.OneTangle
import Canon.Lemmas.YangBaxter.PureTensor
import Canon.YangBaxter.BraidWord
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin

/-!
# The matrix of a braid word and the braid group representation

For a space `V` with a basis `b` indexed by `Fin N`, the pure tensors of basis vectors form a
basis of the `m`-th tensor power of `V`, indexed by the functions `Fin m → Fin N`.  In this basis
an operator of `V ⊗ V` acting on two neighbouring factors has the matrix
`YangBaxter.letterMatrix`, and the operator that an enhanced Yang–Baxter operator attaches to the
braid of a word has the matrix `YangBaxter.wordMatrix`.  This links the state sums written with
`wordMatrix` to the representation `YangBaxter.EnhancedYangBaxterOperator.braidRep`.
-/

open TensorProduct

namespace YangBaxter

variable {F : Type*} [Field F] {N : ℕ} {V : Type*} [AddCommGroup V] [Module F V]
  [Module.Finite F V] (b : Module.Basis (Fin N) F V)

/-- A function on `Fin m` with two of its values replaced is a given function exactly when the
two new values are the values of that function and the two functions agree elsewhere. -/
theorem update_update_eq_iff {m : ℕ} {α : Type*} (g f : Fin m → α) {i₀ i₁ : Fin m}
    (h : i₀ ≠ i₁) (x x₁ : α) :
    Function.update (Function.update g i₀ x) i₁ x₁ = f ↔
      (∀ j : Fin m, j ≠ i₀ → j ≠ i₁ → f j = g j) ∧ x = f i₀ ∧ x₁ = f i₁ := by
  constructor
  · rintro rfl
    refine ⟨fun j h0 h1 => ?_, ?_, ?_⟩
    · rw [Function.update_of_ne h1, Function.update_of_ne h0]
    · rw [Function.update_of_ne h, Function.update_self]
    · rw [Function.update_self]
  · rintro ⟨h2, rfl, rfl⟩
    funext j
    by_cases h1 : j = i₁
    · subst h1
      rw [Function.update_self]
    · rw [Function.update_of_ne h1]
      by_cases h0 : j = i₀
      · subst h0
        rw [Function.update_self]
      · rw [Function.update_of_ne h0, h2 j h0 h1]

/-- The matrix, in the basis of pure tensors of basis vectors, of an operator of `V ⊗ V` with
matrix `M` acting on the neighbouring factors `i`, `i + 1` of the `m`-th tensor power of `V` is
the matrix of the letter `(i, true)`. -/
theorem toMatrix_adjacentSite (m : ℕ) (i : Fin (m - 1))
    (M M' : Matrix (Fin N × Fin N) (Fin N × Fin N) F) :
    LinearMap.toMatrix (Basis.piTensorProduct fun _ : Fin m => b)
        (Basis.piTensorProduct fun _ : Fin m => b)
        (adjacentSite F V m i (BMW.op₂ b M)) = letterMatrix M M' m (i, true) := by
  ext f g
  rw [LinearMap.toMatrix_apply, Basis.piTensorProduct_apply, adjacentSite_tprod, BMW.op₂_tmul]
  simp only [map_sum, map_smul, insertTwo_tmul]
  have hne : (⟨i.val, by omega⟩ : Fin m) ≠ ⟨i.val + 1, by omega⟩ := by simp [Fin.ext_iff]
  have key : ∀ x x₁ : Fin N, (Basis.piTensorProduct fun _ : Fin m => b).repr
      (PiTensorProduct.tprod F (Function.update (Function.update (fun l => b (g l))
        ⟨i.val, by omega⟩ (b x)) ⟨i.val + 1, by omega⟩ (b x₁))) f =
      if (∀ j : Fin m, j ≠ ⟨i.val, by omega⟩ → j ≠ ⟨i.val + 1, by omega⟩ → f j = g j) ∧
        x = f ⟨i.val, by omega⟩ ∧ x₁ = f ⟨i.val + 1, by omega⟩ then 1 else 0 := by
    intro x x₁
    have h1 : Function.update (Function.update (fun l => b (g l)) ⟨i.val, by omega⟩ (b x))
        ⟨i.val + 1, by omega⟩ (b x₁) =
        fun l => b (Function.update (Function.update g ⟨i.val, by omega⟩ x)
          ⟨i.val + 1, by omega⟩ x₁ l) := by
      funext l
      by_cases hl1 : l = ⟨i.val + 1, by omega⟩
      · subst hl1
        simp
      · by_cases hl0 : l = ⟨i.val, by omega⟩
        · subst hl0
          simp
        · simp [Function.update_of_ne hl1, Function.update_of_ne hl0]
    rw [h1, ← Basis.piTensorProduct_apply, Module.Basis.repr_self, Finsupp.single_apply]
    simp only [update_update_eq_iff g f hne]
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, key,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hcond : (∀ j : Fin m, j ≠ ⟨i.val, by omega⟩ → j ≠ ⟨i.val + 1, by omega⟩ → f j = g j) ↔
      ∀ j : Fin m, j.val ≠ i.val → j.val ≠ i.val + 1 → f j = g j := by
    simp only [ne_eq, Fin.ext_iff]
  simp only [letterMatrix, hcond, cond_true]
  by_cases hag : ∀ j : Fin m, j.val ≠ i.val → j.val ≠ i.val + 1 → f j = g j
  · simp [ite_and]
  · simp [hag]

/-- The same for the letter `(i, false)`, which uses the second matrix. -/
theorem toMatrix_adjacentSite_false (m : ℕ) (i : Fin (m - 1))
    (M M' : Matrix (Fin N × Fin N) (Fin N × Fin N) F) :
    LinearMap.toMatrix (Basis.piTensorProduct fun _ : Fin m => b)
        (Basis.piTensorProduct fun _ : Fin m => b)
        (adjacentSite F V m i (BMW.op₂ b M')) = letterMatrix M M' m (i, false) :=
  toMatrix_adjacentSite b m i M' M

omit [Module.Finite F V] in
/-- The tensor power of a diagonal operator is diagonal in the basis of pure tensors. -/
theorem piTensorProduct_map_diagonal (m : ℕ) (μ : Fin N → F) :
    (PiTensorProduct.map fun _ : Fin m => Matrix.toLin b b (Matrix.diagonal μ)) =
      Matrix.toLin (Basis.piTensorProduct fun _ : Fin m => b)
        (Basis.piTensorProduct fun _ : Fin m => b)
        (Matrix.diagonal fun f : Fin m → Fin N => ∏ j, μ (f j)) := by
  refine (Basis.piTensorProduct fun _ : Fin m => b).ext fun g => ?_
  rw [Matrix.toLin_self, Basis.piTensorProduct_apply, PiTensorProduct.map_tprod]
  have h1 : (fun j : Fin m => Matrix.toLin b b (Matrix.diagonal μ) (b (g j))) =
      fun j => μ (g j) • b (g j) := by
    funext j
    rw [Matrix.toLin_self]
    simp [Matrix.diagonal_apply]
  rw [h1, MultilinearMap.map_smul_univ]
  simp [Matrix.diagonal_apply, Basis.piTensorProduct_apply]

omit [Module.Finite F V] in
/-- The trace of a product of an operator with a diagonal operator, as a state sum. -/
theorem trace_toLin_comp_diagonal (m : ℕ) (W : Matrix (Fin m → Fin N) (Fin m → Fin N) F)
    (D : (Fin m → Fin N) → F) :
    LinearMap.trace F (⨂[F]^m V)
        (Matrix.toLin (Basis.piTensorProduct fun _ : Fin m => b)
            (Basis.piTensorProduct fun _ : Fin m => b) W ∘ₗ
          Matrix.toLin (Basis.piTensorProduct fun _ : Fin m => b)
            (Basis.piTensorProduct fun _ : Fin m => b) (Matrix.diagonal D)) =
      ∑ f, W f f * D f := by
  rw [← Matrix.toLin_mul, LinearMap.trace_eq_matrix_trace F
    (Basis.piTensorProduct fun _ : Fin m => b), LinearMap.toMatrix_toLin, Matrix.trace]
  simp [Matrix.mul_diagonal]

end YangBaxter

namespace YangBaxter

namespace EnhancedYangBaxterOperator

variable {N : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (E : EnhancedYangBaxterOperator V) (b : Module.Basis (Fin N) ℂ V)

/-- The operator of the braid of a word, for an enhanced Yang–Baxter operator whose `R`-matrix
and its inverse have the matrices `M` and `M'`, has the matrix of the word. -/
theorem braidRep_mk (M M' : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ)
    (hM : E.R.toLinearMap = BMW.op₂ b M) (hM' : E.R.symm.toLinearMap = BMW.op₂ b M') (m : ℕ)
    (w : List (Fin (m - 1) × Bool)) :
    ((E.braidRep m (Braid.BraidGroup.mk m (FreeGroup.mk w)) :
        LinearMap.GeneralLinearGroup ℂ (⨂[ℂ]^m V)) : Module.End ℂ (⨂[ℂ]^m V)) =
      Matrix.toLin (Basis.piTensorProduct fun _ : Fin m => b)
        (Basis.piTensorProduct fun _ : Fin m => b) (wordMatrix M M' m w) := by
  induction w with
  | nil =>
    have h1 : FreeGroup.mk ([] : List (Fin (m - 1) × Bool)) = 1 := rfl
    rw [h1, map_one, map_one, wordMatrix_nil, Matrix.toLin_one]
    rfl
  | cons x w ih =>
    have hx : FreeGroup.mk (x :: w) = FreeGroup.mk [x] * FreeGroup.mk w := by
      rw [FreeGroup.mul_mk]
      rfl
    rw [hx, map_mul, map_mul, Units.val_mul, ih, wordMatrix_cons, Matrix.toLin_mul
      (Basis.piTensorProduct fun _ : Fin m => b) (Basis.piTensorProduct fun _ : Fin m => b)
      (Basis.piTensorProduct fun _ : Fin m => b), Module.End.mul_eq_comp]
    congr 1
    obtain ⟨i, s⟩ := x
    cases s
    · have h1 : FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := rfl
      rw [h1, map_inv, Braid.BraidGroup.mk_of, braidRep_σ_inv, hM',
        ← toMatrix_adjacentSite_false b m i M M', Matrix.toLin_toMatrix]
    · have h1 : FreeGroup.mk [(i, true)] = FreeGroup.of i := rfl
      rw [h1, Braid.BraidGroup.mk_of, braidRep_σ, hM, ← toMatrix_adjacentSite b m i M M',
        Matrix.toLin_toMatrix]

end EnhancedYangBaxterOperator

end YangBaxter

/-!
# State sums of braid words on few strands

The state sum `∑_f (wordMatrix R R' m w) f f * ∏_j c (f j)` of a braid word, for a diagonal
operator with entries `c`, is evaluated for the empty word and for words on two strands.  The
operators `R` and `R'` are arbitrary matrices.
-/

namespace YangBaxter

variable {k : Type*} [CommSemiring k] {N : ℕ}

/-- The state sum of the empty word on `m` strands is the `m`-th power of the sum of the
diagonal entries. -/
theorem stateSum_nil (R R' : Matrix (Fin N × Fin N) (Fin N × Fin N) k) (m : ℕ) (c : Fin N → k) :
    ∑ f : Fin m → Fin N, wordMatrix R R' m [] f f * ∏ j, c (f j) = (∑ a, c a) ^ m := by
  simp only [wordMatrix_nil, Matrix.one_apply_eq, one_mul]
  have h := Finset.prod_univ_sum (fun _ : Fin m => (Finset.univ : Finset (Fin N)))
    (fun (_ : Fin m) (a : Fin N) => c a)
  simp only [Fintype.piFinset_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  exact h.symm

/-- The state sum of a word on two strands is the sum of the diagonal entries of the product of
the matrices of its letters, weighted by the diagonal operator on both factors. -/
theorem stateSum_two (R R' : Matrix (Fin N × Fin N) (Fin N × Fin N) k)
    (w : List (Fin (2 - 1) × Bool)) (c : Fin N → k) :
    ∑ f : Fin 2 → Fin N, wordMatrix R R' 2 w f f * ∏ j, c (f j) =
      ∑ a, ∑ b, ((w.map fun x => bif x.2 then R else R').prod) (a, b) (a, b) * (c a * c b) := by
  rw [wordMatrix_two, ← Finset.sum_product', Finset.univ_product_univ,
    ← (piFinTwoEquiv fun _ => Fin N).sum_comp]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp [Fin.prod_univ_two]

end YangBaxter
