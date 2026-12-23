/-
The torsion of a contractible complex of matrices over a commutative ring is a unit.
-/
import Canon.Lemmas.Torsion.Expansion
import Canon.Lemmas.Torsion.IntegralExpansion
import Canon.Lemmas.Torsion.MatrixComplex
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber

/-!
# Contractible complexes of matrices have a unit for torsion

Let `M i` be matrices over a commutative ring `R`, with rows indexed by `κ i` and columns by
`κ (i + 1)`, such that `M i * M (i + 1) = 0`: a complex `C` of based free modules
`C_i = R^(κ i)` with differentials `∂ : C_{i+1} → C_i`.  A contraction of `C` is a sequence of
matrices `S i`, that is of maps `s : C_i → C_{i+1}`, with `M 0 * S 0 = 1` and
`M (i + 1) * S (i + 1) + S i * M i = 1`: `∂ s + s ∂ = 1`.

If `C` vanishes above some degree and `ι : R → K` is a homomorphism to a field, then the complex
of the matrices `(M i).map ι` over `K` is acyclic, and its torsion in the standard bases is the
image under `ι` of a unit of `R`.

The proof folds the complex.  The fold of `(C, s)` is the complex

`⋯ → C_4 → C_3 → C_2 ⊕ C_0 → C_1`,

with `C_1` in degree `0`, whose differential on `C_2 ⊕ C_0` is `(x, y) ↦ ∂ x + s y`.  It has a
contraction again and, when `C` vanishes above degree `m + 1 ≥ 2`, it vanishes above degree
`m`.  Over a field the torsion of the fold is the inverse of the torsion of `C`: auxiliary
sequences `b_i` of `C` with `s ∂ b_1 = b_1` give the auxiliary sequences `b_2 ∪ ∂(b_1)` in
degree `1` and `b_{i+1}` in the degrees `i ≥ 2` of the fold, and the determinants of the fold
are those of `C`, moved by one degree.  A contractible complex that vanishes above degree `1`
is an invertible matrix, whose determinant is a unit.

## Main definitions and results

* `Torsion.acyclic_matrixComplex_of_contraction`: a complex of matrices over a field with a
  contraction is acyclic.
* `Torsion.foldMatrix`, `Torsion.foldContraction`: the fold of a complex of matrices with a
  contraction, and its contraction.
* `Torsion.acyclicTorsion_matrixComplex_fold`: over a field, the torsion of the fold is the
  inverse of the torsion of the complex.
* `Torsion.exists_unit_acyclicTorsion_matrixComplex_of_contraction`: the theorem, for index
  types `κ i` and any order of the standard bases.
* `Torsion.exists_unit_acyclicTorsion_of_contraction`: the theorem for the index types
  `Fin (N i)`.
-/

open CategoryTheory

namespace Torsion

section Fold

variable {R : Type*} [CommRing R] {κ : ℕ → Type} [∀ n, Fintype (κ n)]
  [∀ n, DecidableEq (κ n)]

/-- The index types of the fold of a complex with the index types `κ`: the index type of
degree `0` is added to that of degree `2`, and all the degrees are lowered by one. -/
def foldIndex (κ : ℕ → Type) : ℕ → Type
  | 0 => κ 1
  | 1 => κ 2 ⊕ κ 0
  | (i + 2) => κ (i + 3)

/-- The index types of the fold are finite. -/
instance foldIndex.instFintype : ∀ n, Fintype (foldIndex κ n)
  | 0 => inferInstanceAs (Fintype (κ 1))
  | 1 => inferInstanceAs (Fintype (κ 2 ⊕ κ 0))
  | (i + 2) => inferInstanceAs (Fintype (κ (i + 3)))

/-- The index types of the fold have decidable equality. -/
instance foldIndex.instDecidableEq : ∀ n, DecidableEq (foldIndex κ n)
  | 0 => inferInstanceAs (DecidableEq (κ 1))
  | 1 => inferInstanceAs (DecidableEq (κ 2 ⊕ κ 0))
  | (i + 2) => inferInstanceAs (DecidableEq (κ (i + 3)))

/-- The numbers of vectors of the standard bases of the fold. -/
def foldRank (N : ℕ → ℕ) : ℕ → ℕ
  | 0 => N 1
  | 1 => N 2 + N 0
  | (i + 2) => N (i + 3)

/-- The orders of the standard bases of the fold given by orders of the standard bases of the
complex: in degree `1` the basis vectors of degree `2` come first. -/
def foldEquiv {N : ℕ → ℕ} (e : ∀ n, κ n ≃ Fin (N n)) :
    ∀ n, foldIndex κ n ≃ Fin (foldRank N n)
  | 0 => e 1
  | 1 => (Equiv.sumCongr (e 2) (e 0)).trans finSumFinEquiv
  | (i + 2) => e (i + 3)

variable (M : ∀ i, Matrix (κ i) (κ (i + 1)) R) (S : ∀ i, Matrix (κ (i + 1)) (κ i) R)

/-- The matrices of the fold of a complex of matrices `M` along the matrices `S` of a
contraction: the complex `⋯ → C_4 → C_3 → C_2 ⊕ C_0 → C_1` whose differential on `C_2 ⊕ C_0`
is `M 1` on the first summand and `S 0` on the second. -/
def foldMatrix : ∀ i, Matrix (foldIndex κ i) (foldIndex κ (i + 1)) R
  | 0 => Matrix.fromCols (M 1) (S 0)
  | 1 => Matrix.fromRows (M 2) 0
  | (i + 2) => M (i + 3)

/-- The contraction of the fold: `x ↦ (S 1 x, M 0 x)` on `C_1`, and
`(x, y) ↦ S 2 x - S 2 (S 1 (S 0 y))` on `C_2 ⊕ C_0`. -/
def foldContraction : ∀ i, Matrix (foldIndex κ (i + 1)) (foldIndex κ i) R
  | 0 => Matrix.fromRows (S 1) (M 0)
  | 1 => Matrix.fromCols (S 2) (-(S 2 * S 1 * S 0))
  | (i + 2) => S (i + 3)

variable {M S}

omit [∀ n, DecidableEq (κ n)] in
/-- The fold of a complex of matrices is a complex. -/
theorem foldMatrix_mul (hM : ∀ i, M i * M (i + 1) = 0) :
    ∀ i, foldMatrix M S i * foldMatrix M S (i + 1) = 0
  | 0 => by
    have h : Matrix.fromCols (M 1) (S 0) * Matrix.fromRows (M 2) (0 : Matrix (κ 0) (κ 3) R) =
        0 := by
      rw [Matrix.fromCols_mul_fromRows, hM 1, Matrix.mul_zero, add_zero]
    exact h
  | 1 => by
    have h : Matrix.fromRows (M 2) (0 : Matrix (κ 0) (κ 3) R) * M 3 = 0 := by
      rw [Matrix.fromRows_mul, hM 2, Matrix.zero_mul, Matrix.fromRows_zero]
    exact h
  | (i + 2) => hM (i + 3)

/-- The contraction of the fold is a right inverse of its first differential. -/
theorem foldMatrix_mul_foldContraction_zero (hS : ∀ i, M (i + 1) * S (i + 1) + S i * M i = 1) :
    foldMatrix M S 0 * foldContraction M S 0 = 1 := by
  have h : Matrix.fromCols (M 1) (S 0) * Matrix.fromRows (S 1) (M 0) = 1 := by
    rw [Matrix.fromCols_mul_fromRows, hS 0]
  exact h

/-- The contraction of the fold satisfies `∂ s + s ∂ = 1` in the positive degrees. -/
theorem foldMatrix_mul_foldContraction_succ (hM : ∀ i, M i * M (i + 1) = 0) (h0 : M 0 * S 0 = 1)
    (hS : ∀ i, M (i + 1) * S (i + 1) + S i * M i = 1) :
    ∀ i, foldMatrix M S (i + 1) * foldContraction M S (i + 1) +
      foldContraction M S i * foldMatrix M S i = 1
  | 0 => by
    have e1 : M 2 * S 2 = 1 - S 1 * M 1 := eq_sub_of_add_eq (hS 1)
    have e2 : M 1 * S 1 = 1 - S 0 * M 0 := eq_sub_of_add_eq (hS 0)
    have e3 : M 2 * (S 2 * S 1 * S 0) = S 1 * S 0 := by
      calc M 2 * (S 2 * S 1 * S 0) = M 2 * S 2 * (S 1 * S 0) := by
            simp only [Matrix.mul_assoc]
        _ = S 1 * S 0 - S 1 * (M 1 * S 1) * S 0 := by
            rw [e1, Matrix.sub_mul, Matrix.one_mul]
            simp only [Matrix.mul_assoc]
        _ = S 1 * S 0 := by
            rw [e2, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, sub_sub_cancel,
              Matrix.mul_assoc, Matrix.mul_assoc, h0, Matrix.mul_one]
    have h : Matrix.fromRows (M 2) (0 : Matrix (κ 0) (κ 3) R) *
          Matrix.fromCols (S 2) (-(S 2 * S 1 * S 0)) +
        Matrix.fromRows (S 1) (M 0) * Matrix.fromCols (M 1) (S 0) = 1 := by
      rw [Matrix.fromRows_mul_fromCols, Matrix.fromRows_mul_fromCols, Matrix.fromBlocks_add,
        hS 1, Matrix.mul_neg, e3, neg_add_cancel, Matrix.zero_mul, Matrix.zero_mul, zero_add,
        zero_add, hM 0, h0, Matrix.fromBlocks_one]
    exact h
  | 1 => by
    have h : M 3 * S 3 + Matrix.fromCols (S 2) (-(S 2 * S 1 * S 0)) *
        Matrix.fromRows (M 2) (0 : Matrix (κ 0) (κ 3) R) = 1 := by
      rw [Matrix.fromCols_mul_fromRows, Matrix.mul_zero, add_zero, hS 2]
    exact h
  | (i + 2) => hS (i + 3)

end Fold

section Field

universe u

variable {F : Type u} [Field F] {κ : ℕ → Type} [∀ n, Fintype (κ n)]
  [∀ n, DecidableEq (κ n)] (A : ∀ i, Matrix (κ i) (κ (i + 1)) F)
  (hA : ∀ i, A i * A (i + 1) = 0) (B : ∀ i, Matrix (κ (i + 1)) (κ i) F)

/-- A complex of matrices over a field with a contraction `B`, that is with `A 0 * B 0 = 1` and
`A (i + 1) * B (i + 1) + B i * A i = 1`, is acyclic. -/
theorem acyclic_matrixComplex_of_contraction (h0 : A 0 * B 0 = 1)
    (hB : ∀ i, A (i + 1) * B (i + 1) + B i * A i = 1) : (matrixComplex A hA).Acyclic := by
  apply acyclic_of_subsingleton_homology
  intro i
  have hzero : ∀ ξ : (matrixComplex A hA).homology i, ξ = 0 := by
    intro ξ
    obtain ⟨y, rfl⟩ := homologyπ_surjective (matrixComplex A hA) i ξ
    rw [homologyπ_eq_zero_iff]
    cases i with
    | zero =>
      have key : ∀ x : κ 0 → F, (A 0).mulVec ((B 0).mulVec x) = x := fun x => by
        rw [Matrix.mulVec_mulVec, h0, Matrix.one_mulVec]
      exact ⟨(B 0).mulVec (((matrixComplex A hA).iCycles 0).hom y),
        (matrixComplex_d_apply A hA 0 _).trans (key _)⟩
    | succ i =>
      have key : ∀ x : κ (i + 1) → F, (A i).mulVec x = 0 →
          (A (i + 1)).mulVec ((B (i + 1)).mulVec x) = x := fun x hx => by
        have h := congrArg (fun X => X.mulVec x) (hB i)
        simp only [Matrix.add_mulVec, Matrix.one_mulVec] at h
        rw [← Matrix.mulVec_mulVec x (B i), hx, Matrix.mulVec_zero, add_zero,
          ← Matrix.mulVec_mulVec] at h
        exact h
      have hy := d_iCycles_apply (matrixComplex A hA) (i + 1) i y
      exact ⟨(B (i + 1)).mulVec (((matrixComplex A hA).iCycles (i + 1)).hom y),
        (matrixComplex_d_apply A hA (i + 1) _).trans
          (key _ ((matrixComplex_d_apply A hA i _).symm.trans hy))⟩
  exact ⟨fun a b => (hzero a).trans (hzero b).symm⟩

end Field

section Aux

universe u v

variable {F : Type u} [Field F]

/-- For a complex with empty sequences of cycles, the sequence `∂(b_{i+1}) z_i b_i` is the
sequence `∂(b_{i+1}) b_i`. -/
theorem juxtaposed_eq_append (C : ChainComplex (ModuleCat.{v} F) ℕ) {r : ℕ → ℕ}
    (b : ∀ i, Fin (r i) → C.X i) (z : ∀ i, Fin 0 → C.cycles i) (i : ℕ) :
    juxtaposed C b z (i + 1) i = Fin.append (boundarySeq C b (i + 1) i) (b i) := by
  funext x
  refine Fin.addCases (fun j => ?_) (fun j => ?_) x
  · have h1 : juxtaposed C b z (i + 1) i (Fin.castAdd (r i) j) =
        Fin.append (boundarySeq C b (i + 1) i) (fun x => (C.iCycles i).hom (z i x)) j :=
      Fin.append_left _ _ j
    have h2 : Fin.append (boundarySeq C b (i + 1) i) (fun x => (C.iCycles i).hom (z i x)) j =
        boundarySeq C b (i + 1) i j := Fin.append_left _ _ j
    have h3 : Fin.append (boundarySeq C b (i + 1) i) (b i) (Fin.castAdd (r i) j) =
        boundarySeq C b (i + 1) i j := Fin.append_left _ _ j
    exact h1.trans (h2.trans h3.symm)
  · have h1 : juxtaposed C b z (i + 1) i (Fin.natAdd (r (i + 1) + 0) j) = b i j :=
      Fin.append_right _ _ j
    have h3 : Fin.append (boundarySeq C b (i + 1) i) (b i) (Fin.natAdd (r (i + 1)) j) = b i j :=
      Fin.append_right _ _ j
    exact h1.trans h3.symm

/-- The determinant of a sequence of vectors followed by an empty sequence. -/
theorem bracket_append_of_eq_zero {V : Type v} [AddCommGroup V] [Module F V] {n N q : ℕ}
    (c : Module.Basis (Fin n) F V) (u : Fin N → V) (w : Fin q → V) (hq : q = 0) :
    bracket c (Fin.append u w) = bracket c u := by
  subst hq
  refine bracket_congr c _ _ rfl fun x => ?_
  exact Fin.append_left u w x

/-- The determinant, in the standard basis of the functions on a sum of two types, of the
standard basis vectors of the first summand followed by vectors of the second summand. -/
theorem bracket_sumElim {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {a p q : ℕ} (eα : α ≃ Fin a) (eβ : β ≃ Fin p) (u : Fin q → β → F) :
    bracket ((Pi.basisFun F (α ⊕ β)).reindex ((Equiv.sumCongr eα eβ).trans finSumFinEquiv))
        (Fin.append (fun j => Sum.elim (Pi.single (eα.symm j) (1 : F)) (0 : β → F))
          (fun j => Sum.elim (0 : α → F) (u j))) =
      bracket ((Pi.basisFun F β).reindex eβ) u := by
  by_cases hq : p = q
  · subst hq
    set c := (Pi.basisFun F (α ⊕ β)).reindex ((Equiv.sumCongr eα eβ).trans finSumFinEquiv)
      with hc
    have hc1 : ∀ j : Fin a, c (Fin.castAdd p j) =
        Sum.elim (Pi.single (eα.symm j) (1 : F)) (0 : β → F) := by
      intro j
      rw [hc, Module.Basis.reindex_apply, Pi.basisFun_apply]
      ext (x | x) <;> simp [Pi.single_apply]
    have hrepr : ∀ (x : α ⊕ β → F) (k : Fin (a + p)),
        c.repr x k = x (((Equiv.sumCongr eα eβ).trans finSumFinEquiv).symm k) := by
      intro x k
      rw [hc, Module.Basis.repr_reindex_apply, Pi.basisFun_repr]
    unfold bracket
    rw [dif_pos rfl, dif_pos rfl]
    have h1 : (fun j => Sum.elim (Pi.single (eα.symm j) (1 : F)) (0 : β → F)) =
        fun j => c (Fin.castAdd p j) := funext fun j => (hc1 j).symm
    have h2 := det_append_castAdd c (fun j => Sum.elim (0 : α → F) (u j))
    rw [← h1] at h2
    have h3 : (Fin.append (fun j => Sum.elim (Pi.single (eα.symm j) (1 : F)) (0 : β → F))
        (fun j => Sum.elim (0 : α → F) (u j))) ∘ Fin.cast rfl =
        Fin.append (fun j => Sum.elim (Pi.single (eα.symm j) (1 : F)) (0 : β → F))
          (fun j => Sum.elim (0 : α → F) (u j)) := rfl
    rw [h3, h2, Module.Basis.det_apply]
    congr 1
    ext i j
    rw [Matrix.of_apply, hrepr, Module.Basis.toMatrix_apply, Function.comp_apply,
      Module.Basis.repr_reindex_apply, Pi.basisFun_repr]
    simp
  · unfold bracket
    rw [dif_neg (by omega), dif_neg hq]

end Aux

section FoldTorsion

universe u

variable {F : Type u} [Field F] {κ : ℕ → Type} [∀ n, Fintype (κ n)]
  [∀ n, DecidableEq (κ n)] (A : ∀ i, Matrix (κ i) (κ (i + 1)) F)
  (hA : ∀ i, A i * A (i + 1) = 0) (B : ∀ i, Matrix (κ (i + 1)) (κ i) F)

/-- The lengths of the auxiliary sequences of the fold. -/
def foldSplitRank (r : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => r 2 + r 1
  | (i + 2) => r (i + 3)

/-- Auxiliary sequences of the fold of a complex of matrices from auxiliary sequences `b` of
the complex: in degree `1` the vectors of `b_2`, followed by the boundaries of the vectors of
`b_1`, which are chains of degree `0`. -/
def foldSplit {r : ℕ → ℕ} (b : ∀ i, Fin (r i) → (κ i → F)) :
    ∀ i, Fin (foldSplitRank r i) → (foldIndex κ i → F)
  | 0 => Fin.elim0
  | 1 => Fin.append (fun j => Sum.elim (b 2 j) (0 : κ 0 → F))
      (fun j => Sum.elim (0 : κ 2 → F) ((A 0).mulVec (b 1 j)))
  | (i + 2) => b (i + 3)

variable {N : ℕ → ℕ} (e : ∀ n, κ n ≃ Fin (N n)) {r : ℕ → ℕ}
  (b : ∀ i, Fin (r i) → (matrixComplex A hA).X i)
  (z : ∀ i, Fin 0 → (matrixComplex A hA).cycles i)
  (z' : ∀ i, Fin 0 → (matrixComplex (foldMatrix A B) (foldMatrix_mul hA)).cycles i)

omit [∀ n, DecidableEq (κ n)] in
/-- The determinant of the fold in a degree `i + 2` is the determinant of the complex in degree
`i + 3`. -/
theorem bracket_juxtaposed_fold_add_two (i : ℕ) :
    bracket (matrixBasis (foldMatrix A B) (foldMatrix_mul hA) (foldEquiv e) (i + 2))
        (juxtaposed (matrixComplex (foldMatrix A B) (foldMatrix_mul hA)) (foldSplit A b) z'
          (i + 3) (i + 2)) =
      bracket (matrixBasis A hA e (i + 3))
        (juxtaposed (matrixComplex A hA) b z (i + 4) (i + 3)) := by
  have h1 := juxtaposed_eq_append (matrixComplex (foldMatrix A B) (foldMatrix_mul hA))
    (foldSplit A b) z' (i + 2)
  have h2 := juxtaposed_eq_append (matrixComplex A hA) b z (i + 3)
  have h3 : boundarySeq (matrixComplex (foldMatrix A B) (foldMatrix_mul hA)) (foldSplit A b)
      (i + 3) (i + 2) = boundarySeq (matrixComplex A hA) b (i + 4) (i + 3) := by
    funext j
    exact (matrixComplex_d_apply (foldMatrix A B) (foldMatrix_mul hA) (i + 2) _).trans
      (matrixComplex_d_apply A hA (i + 3) _).symm
  have h4 : juxtaposed (matrixComplex (foldMatrix A B) (foldMatrix_mul hA)) (foldSplit A b) z'
      (i + 3) (i + 2) = juxtaposed (matrixComplex A hA) b z (i + 4) (i + 3) :=
    h1.trans ((congrArg (fun X => Fin.append X (b (i + 3))) h3).trans h2.symm)
  exact congrArg (bracket (matrixBasis A hA e (i + 3))) h4

omit [∀ n, DecidableEq (κ n)] in
/-- The determinant of the fold in degree `0` is the determinant of the complex in degree `1`,
for auxiliary sequences whose vectors of degree `1` are fixed by `B 0 * A 0`. -/
theorem bracket_juxtaposed_fold_zero
    (hb : ∀ j, (B 0).mulVec ((A 0).mulVec (b 1 j)) = b 1 j) :
    bracket (matrixBasis (foldMatrix A B) (foldMatrix_mul hA) (foldEquiv e) 0)
        (juxtaposed (matrixComplex (foldMatrix A B) (foldMatrix_mul hA)) (foldSplit A b) z'
          1 0) =
      bracket (matrixBasis A hA e 1) (juxtaposed (matrixComplex A hA) b z 2 1) := by
  have h1 := juxtaposed_eq_append (matrixComplex (foldMatrix A B) (foldMatrix_mul hA))
    (foldSplit A b) z' 0
  have h2 := juxtaposed_eq_append (matrixComplex A hA) b z 1
  have k1 : ∀ y : κ 2 → F, (Matrix.fromCols (A 1) (B 0)).mulVec (Sum.elim y (0 : κ 0 → F)) =
      (A 1).mulVec y := fun y => by
    rw [Matrix.fromCols_mulVec_sumElim, Matrix.mulVec_zero, add_zero]
  have k2 : ∀ y : κ 0 → F, (Matrix.fromCols (A 1) (B 0)).mulVec (Sum.elim (0 : κ 2 → F) y) =
      (B 0).mulVec y := fun y => by
    rw [Matrix.fromCols_mulVec_sumElim, Matrix.mulVec_zero, zero_add]
  have h3 : boundarySeq (matrixComplex (foldMatrix A B) (foldMatrix_mul hA)) (foldSplit A b)
      1 0 = Fin.append (boundarySeq (matrixComplex A hA) b 2 1) (b 1) := by
    funext j
    refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j
    · have e1 : boundarySeq (matrixComplex (foldMatrix A B) (foldMatrix_mul hA)) (foldSplit A b)
          1 0 (Fin.castAdd (r 1) j') =
          (Matrix.fromCols (A 1) (B 0)).mulVec (Sum.elim (b 2 j') (0 : κ 0 → F)) :=
        (matrixComplex_d_apply (foldMatrix A B) (foldMatrix_mul hA) 0 _).trans
          (congrArg (Matrix.fromCols (A 1) (B 0)).mulVec (Fin.append_left _ _ j'))
      have e2 : Fin.append (boundarySeq (matrixComplex A hA) b 2 1) (b 1)
          (Fin.castAdd (r 1) j') = (A 1).mulVec (b 2 j') :=
        (Fin.append_left _ _ j').trans (matrixComplex_d_apply A hA 1 _)
      exact e1.trans ((k1 _).trans e2.symm)
    · have e1 : boundarySeq (matrixComplex (foldMatrix A B) (foldMatrix_mul hA)) (foldSplit A b)
          1 0 (Fin.natAdd (r 2) j') =
          (Matrix.fromCols (A 1) (B 0)).mulVec
            (Sum.elim (0 : κ 2 → F) ((A 0).mulVec (b 1 j'))) :=
        (matrixComplex_d_apply (foldMatrix A B) (foldMatrix_mul hA) 0 _).trans
          (congrArg (Matrix.fromCols (A 1) (B 0)).mulVec (Fin.append_right _ _ j'))
      have e2 : Fin.append (boundarySeq (matrixComplex A hA) b 2 1) (b 1)
          (Fin.natAdd (r 2) j') = b 1 j' := Fin.append_right _ _ j'
      exact e1.trans ((k2 _).trans ((hb j').trans e2.symm))
  have h4 : bracket (matrixBasis (foldMatrix A B) (foldMatrix_mul hA) (foldEquiv e) 0)
      (juxtaposed (matrixComplex (foldMatrix A B) (foldMatrix_mul hA)) (foldSplit A b) z' 1 0) =
      bracket (matrixBasis (foldMatrix A B) (foldMatrix_mul hA) (foldEquiv e) 0)
        (boundarySeq (matrixComplex (foldMatrix A B) (foldMatrix_mul hA)) (foldSplit A b) 1 0) :=
    (congrArg _ h1).trans (bracket_append_of_eq_zero _ _ _ rfl)
  have h5 : bracket (matrixBasis A hA e 1)
      (boundarySeq (matrixComplex (foldMatrix A B) (foldMatrix_mul hA)) (foldSplit A b) 1 0) =
      bracket (matrixBasis A hA e 1) (juxtaposed (matrixComplex A hA) b z 2 1) :=
    congrArg (bracket (matrixBasis A hA e 1)) (h3.trans h2.symm)
  exact h4.trans h5

omit [∀ n, DecidableEq (κ n)] in
/-- The determinant of the fold in degree `1` is the product of the determinants of the complex
in the degrees `2` and `0`. -/
theorem bracket_juxtaposed_fold_one (hr : r 0 = 0)
    (hne : bracket (matrixBasis A hA e 0) (juxtaposed (matrixComplex A hA) b z 1 0) ≠ 0) :
    bracket (matrixBasis (foldMatrix A B) (foldMatrix_mul hA) (foldEquiv e) 1)
        (juxtaposed (matrixComplex (foldMatrix A B) (foldMatrix_mul hA)) (foldSplit A b) z'
          2 1) =
      bracket (matrixBasis A hA e 2) (juxtaposed (matrixComplex A hA) b z 3 2) *
        bracket (matrixBasis A hA e 0) (juxtaposed (matrixComplex A hA) b z 1 0) := by
  classical
  let f : (κ 2 → F) →ₗ[F] (κ 2 ⊕ κ 0 → F) :=
    (LinearEquiv.sumArrowLequivProdArrow (κ 2) (κ 0) F F).symm.toLinearMap ∘ₗ
      LinearMap.inl F (κ 2 → F) (κ 0 → F)
  have hf : ∀ y, f y = Sum.elim y (0 : κ 0 → F) := fun y => rfl
  let u : Fin (r 1) → κ 0 → F := fun j => (A 0).mulVec (b 1 j)
  let w : Fin (r 1) → κ 2 ⊕ κ 0 → F := fun j => Sum.elim (0 : κ 2 → F) (u j)
  let c2 : Module.Basis (Fin (N 2)) F (κ 2 → F) := (Pi.basisFun F (κ 2)).reindex (e 2)
  let c0 : Module.Basis (Fin (N 0)) F (κ 0 → F) := (Pi.basisFun F (κ 0)).reindex (e 0)
  let d1 : Module.Basis (Fin (N 2 + N 0)) F (κ 2 ⊕ κ 0 → F) :=
    (Pi.basisFun F (κ 2 ⊕ κ 0)).reindex ((Equiv.sumCongr (e 2) (e 0)).trans finSumFinEquiv)
  let b2 : Fin (r 2) → κ 2 → F := b 2
  let J2 : Fin (r 3 + r 2) → κ 2 → F := Fin.append (fun j => (A 2).mulVec (b 3 j)) b2
  have k3 : ∀ y : κ 3 → F, (Matrix.fromRows (A 2) (0 : Matrix (κ 0) (κ 3) F)).mulVec y =
      Sum.elim ((A 2).mulVec y) (0 : κ 0 → F) := fun y => by
    rw [Matrix.fromRows_mulVec, Matrix.zero_mulVec]
  -- the block of the standard basis vectors
  have hblock : bracket d1 (Fin.append (fun j => f (c2 j)) w) = bracket c0 u := by
    have h := bracket_sumElim (F := F) (e 2) (e 0) u
    have hfc : (fun j => f (c2 j)) =
        fun j => Sum.elim (Pi.single ((e 2).symm j) (1 : F)) (0 : κ 0 → F) := by
      funext j
      rw [hf, Module.Basis.reindex_apply, Pi.basisFun_apply]
    rw [hfc]
    exact h
  have hc0 : bracket (matrixBasis A hA e 0) (juxtaposed (matrixComplex A hA) b z 1 0) =
      bracket c0 u := by
    have h1 := juxtaposed_eq_append (matrixComplex A hA) b z 0
    have h2 : boundarySeq (matrixComplex A hA) b 1 0 = u :=
      funext fun j => matrixComplex_d_apply A hA 0 _
    exact (congrArg _ h1).trans
      ((bracket_append_of_eq_zero _ _ _ hr).trans (congrArg (bracket c0) h2))
  have hc2 : bracket (matrixBasis A hA e 2) (juxtaposed (matrixComplex A hA) b z 3 2) =
      bracket c2 J2 := by
    have h1 := juxtaposed_eq_append (matrixComplex A hA) b z 2
    have h2 : boundarySeq (matrixComplex A hA) b 3 2 = fun j => (A 2).mulVec (b 3 j) :=
      funext fun j => matrixComplex_d_apply A hA 2 _
    exact (congrArg _ h1).trans (congrArg (fun X => bracket c2 (Fin.append X b2)) h2)
  have h1 := juxtaposed_eq_append (matrixComplex (foldMatrix A B) (foldMatrix_mul hA))
    (foldSplit A b) z' 1
  have hbd : boundarySeq (matrixComplex (foldMatrix A B) (foldMatrix_mul hA)) (foldSplit A b)
      2 1 = fun j => f ((A 2).mulVec (b 3 j)) :=
    funext fun j => (matrixComplex_d_apply (foldMatrix A B) (foldMatrix_mul hA) 1 _).trans
      (k3 _)
  have hb1 : foldSplit A b 1 = Fin.append (fun j => f (b2 j)) w := rfl
  have h2 : juxtaposed (matrixComplex (foldMatrix A B) (foldMatrix_mul hA)) (foldSplit A b)
      z' 2 1 = Fin.append (fun j => f ((A 2).mulVec (b 3 j)))
        (Fin.append (fun j => f (b2 j)) w) :=
    h1.trans (congrArg₂ Fin.append hbd hb1)
  have h3 : List.ofFn (Fin.append (fun j => f ((A 2).mulVec (b 3 j)))
      (Fin.append (fun j => f (b2 j)) w)) = (List.ofFn J2).map f ++ List.ofFn w := by
    have hJ : List.ofFn J2 = List.ofFn (fun j => (A 2).mulVec (b 3 j)) ++ List.ofFn b2 :=
      List.ofFn_fin_append _ _
    rw [hJ, List.map_append, List.map_ofFn, List.map_ofFn, List.ofFn_fin_append,
      List.ofFn_fin_append, List.append_assoc]
    rfl
  have hd1 : bracket (matrixBasis (foldMatrix A B) (foldMatrix_mul hA) (foldEquiv e) 1)
      (juxtaposed (matrixComplex (foldMatrix A B) (foldMatrix_mul hA)) (foldSplit A b) z' 2 1) =
      bracket d1 (Fin.append (fun j => f ((A 2).mulVec (b 3 j)))
        (Fin.append (fun j => f (b2 j)) w)) :=
    congrArg (bracket d1) h2
  have hdet : bracket d1 (Fin.append (fun j => f (c2 j)) w) ≠ 0 := by
    rw [hblock, ← hc0]
    exact hne
  rw [hc2, hc0, hd1, bracket_eq_bracket_ofFn d1, h3,
    bracket_map_append f c2 d1 w hdet (List.ofFn J2), ← bracket_eq_bracket_ofFn, hblock]


omit [∀ n, Fintype (κ n)] [∀ n, DecidableEq (κ n)] in
/-- Sequences `b` with `b_0` empty for which the sequences `∂(b_{i+1}) b_i` have non-zero
determinants are auxiliary choices for the torsion of an acyclic complex. -/
theorem isSplitting_of_bracket_ne_zero {C : ChainComplex (ModuleCat.{u} F) ℕ} {n : ℕ → ℕ}
    (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i))
    (h : ∀ i, Module.Basis (Fin 0) F (C.homology i)) {r : ℕ → ℕ}
    (b : ∀ i, Fin (r i) → C.X i)
    (z : ∀ i, Fin 0 → C.cycles i) (hr : r 0 = 0)
    (hne : ∀ i, bracket (c i) (juxtaposed C b z (i + 1) i) ≠ 0) : IsSplitting C h b z := by
  have hbasis := fun i => linearIndependent_and_span_of_bracket_ne_zero (c i) _ (hne i)
  exact ⟨hr, fun i => linearIndependent_boundary_of_adapted (b := b) (z := z)
      (fun i => (hbasis i).1) i,
    fun i => range_d_le_span_of_adapted (b := b) (z := z) (fun i => (hbasis i).2) i,
    fun i j => j.elim0⟩

omit [∀ n, DecidableEq (κ n)] in
/-- The torsion of the fold of an acyclic complex of matrices, from auxiliary sequences of the
complex whose vectors of degree `1` are fixed by `B 0 * A 0`. -/
theorem torsion_matrixComplex_fold_of_isSplitting
    (hC : (matrixComplex A hA).Acyclic)
    (hD : (matrixComplex (foldMatrix A B) (foldMatrix_mul hA)).Acyclic) (m : ℕ) (hm : 1 ≤ m)
    (hN : ∀ i, m + 1 < i → N i = 0) {r : ℕ → ℕ}
    (b : ∀ i, Fin (r i) → (matrixComplex A hA).X i)
    (z : ∀ i, Fin 0 → (matrixComplex A hA).cycles i)
    (hs : IsSplitting (matrixComplex A hA) (emptyHomologyBasis (matrixComplex A hA) hC) b z)
    (hb1 : ∀ j, (B 0).mulVec ((A 0).mulVec (b 1 j)) = b 1 j) :
    torsion (matrixComplex (foldMatrix A B) (foldMatrix_mul hA))
        (matrixBasis (foldMatrix A B) (foldMatrix_mul hA) (foldEquiv e))
        (emptyHomologyBasis _ hD) =
      (torsion (matrixComplex A hA) (matrixBasis A hA e) (emptyHomologyBasis _ hC))⁻¹ := by
  have hN' : ∀ i, m < i → foldRank N i = 0 := by
    intro i hi
    match i with
    | 0 => omega
    | 1 => omega
    | (i + 2) => exact hN (i + 3) (by omega)
  let z' : ∀ i, Fin 0 → (matrixComplex (foldMatrix A B) (foldMatrix_mul hA)).cycles i :=
    fun _ j => j.elim0
  have hbr0 := bracket_juxtaposed_fold_zero A hA B e b z z' hb1
  have hbr1 := bracket_juxtaposed_fold_one A hA B e b z z' hs.1
    (hs.bracket_ne_zero (matrixBasis A hA e) 0)
  have hbr2 := bracket_juxtaposed_fold_add_two A hA B e b z z'
  have hne : ∀ i, bracket (matrixBasis (foldMatrix A B) (foldMatrix_mul hA) (foldEquiv e) i)
      (juxtaposed (matrixComplex (foldMatrix A B) (foldMatrix_mul hA)) (foldSplit A b) z'
        (i + 1) i) ≠ 0 := by
    intro i
    match i with
    | 0 =>
      rw [hbr0]
      exact hs.bracket_ne_zero (matrixBasis A hA e) 1
    | 1 =>
      rw [hbr1]
      exact mul_ne_zero (hs.bracket_ne_zero (matrixBasis A hA e) 2)
        (hs.bracket_ne_zero (matrixBasis A hA e) 0)
    | (i + 2) =>
      rw [hbr2]
      exact hs.bracket_ne_zero (matrixBasis A hA e) (i + 3)
  have hsD : IsSplitting (matrixComplex (foldMatrix A B) (foldMatrix_mul hA))
      (emptyHomologyBasis _ hD) (foldSplit A b) z' :=
    isSplitting_of_bracket_ne_zero (matrixBasis (foldMatrix A B) (foldMatrix_mul hA) (foldEquiv e))
      (emptyHomologyBasis _ hD) (foldSplit A b) z' rfl hne
  have hterm : ∀ i, bracket (matrixBasis (foldMatrix A B) (foldMatrix_mul hA) (foldEquiv e) i)
      (juxtaposed (matrixComplex (foldMatrix A B) (foldMatrix_mul hA)) (foldSplit A b) z'
        (i + 1) i) ^ ((-1 : ℤ) ^ (i + 1)) =
      (bracket (matrixBasis A hA e (i + 1)) (juxtaposed (matrixComplex A hA) b z (i + 1 + 1)
        (i + 1)) ^ ((-1 : ℤ) ^ (i + 1 + 1)))⁻¹ *
        if i = 1 then bracket (matrixBasis A hA e 0) (juxtaposed (matrixComplex A hA) b z 1 0)
        else 1 := by
    intro i
    match i with
    | 0 =>
      rw [hbr0]
      norm_num
    | 1 =>
      rw [hbr1]
      norm_num
    | (i + 2) =>
      rw [hbr2, if_neg (by omega), mul_one, ← zpow_neg, pow_succ (-1 : ℤ) (i + 2 + 1)]
      norm_num
  rw [torsion_eq_prod hsD _ m hN', torsion_eq_prod hs _ (m + 1) hN,
    Finset.prod_range_succ' _ (m + 1), Finset.prod_congr rfl fun i _ => hterm i,
    Finset.prod_mul_distrib, Finset.prod_ite_eq' (Finset.range (m + 1)) 1
      (fun _ => bracket (matrixBasis A hA e 0) (juxtaposed (matrixComplex A hA) b z 1 0)),
    if_pos (Finset.mem_range.2 (by omega)), mul_inv, Finset.prod_inv_distrib]
  norm_num

/-- **The torsion of the fold.**  The fold of a contractible complex of matrices over a field
that vanishes above degree `m + 1`, for `m ≥ 1`, has the inverse torsion. -/
theorem acyclicTorsion_matrixComplex_fold (h0 : A 0 * B 0 = 1)
    (hB : ∀ i, A (i + 1) * B (i + 1) + B i * A i = 1) (m : ℕ) (hm : 1 ≤ m)
    (hκ : ∀ i, m + 1 < i → IsEmpty (κ i)) :
    acyclicTorsion (matrixComplex (foldMatrix A B) (foldMatrix_mul hA))
        (matrixBasis (foldMatrix A B) (foldMatrix_mul hA) (foldEquiv e)) =
      (acyclicTorsion (matrixComplex A hA) (matrixBasis A hA e))⁻¹ := by
  have hC : (matrixComplex A hA).Acyclic := acyclic_matrixComplex_of_contraction A hA B h0 hB
  have hD : (matrixComplex (foldMatrix A B) (foldMatrix_mul hA)).Acyclic :=
    acyclic_matrixComplex_of_contraction _ _ (foldContraction A B)
      (foldMatrix_mul_foldContraction_zero hB) (foldMatrix_mul_foldContraction_succ hA h0 hB)
  have hN : ∀ i, m + 1 < i → N i = 0 := fun i hi => by
    have := hκ i hi
    have h := Fintype.card_congr (e i)
    rwa [Fintype.card_eq_zero, Fintype.card_fin, eq_comm] at h
  have : ∀ i, Module.Finite F ((matrixComplex A hA).X i) := fun i =>
    Module.Finite.of_basis (matrixBasis A hA e i)
  obtain ⟨r, b₀, z, hs₀⟩ := exists_isSplitting (matrixComplex A hA)
    (emptyHomologyBasis (matrixComplex A hA) hC)
  -- auxiliary sequences whose vectors of degree `1` lie in the image of the contraction
  let b1 : Fin (r 1) → (matrixComplex A hA).X 1 := fun j => (B 0).mulVec ((A 0).mulVec (b₀ 1 j))
  let b : ∀ i, Fin (r i) → (matrixComplex A hA).X i := Function.update b₀ 1 b1
  have hb1' : ∀ j, b 1 j = (B 0).mulVec ((A 0).mulVec (b₀ 1 j)) := fun j =>
    congrFun (Function.update_self 1 b1 b₀) j
  have key : ∀ x : κ 0 → F, (A 0).mulVec ((B 0).mulVec x) = x := fun x => by
    rw [Matrix.mulVec_mulVec, h0, Matrix.one_mulVec]
  have hb1 : ∀ j, (B 0).mulVec ((A 0).mulVec (b 1 j)) = b 1 j := fun j =>
    (congrArg (fun x => (B 0).mulVec ((A 0).mulVec x)) (hb1' j)).trans
      ((congrArg (B 0).mulVec (key _)).trans (hb1' j).symm)
  have hbd : ∀ i, boundarySeq (matrixComplex A hA) b (i + 1) i =
      boundarySeq (matrixComplex A hA) b₀ (i + 1) i := by
    intro i
    funext j
    cases i with
    | zero =>
      exact (matrixComplex_d_apply A hA 0 _).trans
        (((congrArg (A 0).mulVec (hb1' j)).trans (key _)).trans
          (matrixComplex_d_apply A hA 0 _).symm)
    | succ i =>
      exact congrArg ((matrixComplex A hA).d (i + 2) (i + 1)).hom
        (congrFun (Function.update_of_ne (by omega : i + 2 ≠ 1) b1 b₀) j)
  have hs : IsSplitting (matrixComplex A hA) (emptyHomologyBasis (matrixComplex A hA) hC) b z :=
    ⟨hs₀.1, fun i => by rw [hbd]; exact hs₀.2.1 i, fun i => by rw [hbd]; exact hs₀.2.2.1 i,
      hs₀.2.2.2⟩
  rw [acyclicTorsion_eq_torsion _ (emptyHomologyBasis _ hD),
    acyclicTorsion_eq_torsion _ (emptyHomologyBasis _ hC)]
  exact torsion_matrixComplex_fold_of_isSplitting A hA B e hC hD m hm hN b z hs hb1

end FoldTorsion

/-- The image under a ring homomorphism of a sequence of matrices with vanishing consecutive
products has vanishing consecutive products. -/
theorem map_mul_map_eq_zero {R : Type*} [CommRing R] {K : Type*} [Field K] (ι : R →+* K)
    {κ : ℕ → Type*} [∀ n, Fintype (κ n)] {M : ∀ i, Matrix (κ i) (κ (i + 1)) R}
    (hM : ∀ i, M i * M (i + 1) = 0) (i : ℕ) : (M i).map ι * (M (i + 1)).map ι = 0 := by
  rw [← Matrix.map_mul, hM i, Matrix.map_zero _ (map_zero ι)]

section Base

variable {R : Type*} [CommRing R] {K : Type*} [Field K] (ι : R →+* K)
  {κ : ℕ → Type} [∀ n, Fintype (κ n)] [∀ n, DecidableEq (κ n)]

/-- A contractible complex of matrices over a commutative ring that vanishes above degree `1`
becomes acyclic over a field, and its torsion is the image of a unit. -/
theorem exists_unit_acyclicTorsion_of_contraction_of_isEmpty
    (M : ∀ i, Matrix (κ i) (κ (i + 1)) R) (hM : ∀ i, M i * M (i + 1) = 0)
    (S : ∀ i, Matrix (κ (i + 1)) (κ i) R) (h0 : M 0 * S 0 = 1)
    (hS : ∀ i, M (i + 1) * S (i + 1) + S i * M i = 1) (hκ : ∀ i, 2 ≤ i → IsEmpty (κ i))
    {N : ℕ → ℕ} (e : ∀ n, κ n ≃ Fin (N n)) :
    (matrixComplex (fun i => (M i).map ι) (map_mul_map_eq_zero ι hM)).Acyclic ∧
      ∃ u : Rˣ,
        acyclicTorsion (matrixComplex (fun i => (M i).map ι) (map_mul_map_eq_zero ι hM))
          (matrixBasis _ _ e) = ι u := by
  have hR : Nontrivial R := ι.domain_nontrivial
  have hN : ∀ i, 2 ≤ i → N i = 0 := fun i hi => by
    have := hκ i hi
    have h := Fintype.card_congr (e i)
    rwa [Fintype.card_eq_zero, Fintype.card_fin, eq_comm] at h
  have h10 : S 0 * M 0 = 1 := by
    have h : M 1 * S 1 + S 0 * M 0 = 1 := hS 0
    have hz : M 1 * S 1 = 0 := by
      have := hκ 2 le_rfl
      ext a b
      simp [Matrix.mul_apply]
    rwa [hz, zero_add] at h
  have h01 : N 0 = N 1 := by
    have h := Matrix.square_of_invertible (M 0) (S 0) h0 h10
    rwa [Fintype.card_congr (e 0), Fintype.card_congr (e 1), Fintype.card_fin,
      Fintype.card_fin] at h
  let g : Fin (N 0) ≃ κ 1 := (finCongr h01).trans (e 1).symm
  have hdet : ((M 0).submatrix (e 0).symm g).det * ((S 0).submatrix g (e 0).symm).det = 1 := by
    rw [← Matrix.det_mul, Matrix.submatrix_mul_equiv, h0, Matrix.submatrix_one_equiv,
      Matrix.det_one]
  refine ⟨acyclic_matrixComplex_of_contraction _ _ (fun i => (S i).map ι) ?_ ?_,
    (Units.mkOfMulEqOne _ _ hdet)⁻¹, ?_⟩
  · rw [← Matrix.map_mul, h0, Matrix.map_one _ (map_zero ι) (map_one ι)]
  · intro i
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add ι), hS i,
      Matrix.map_one _ (map_zero ι) (map_one ι)]
  · rw [acyclicTorsion_matrixComplex _ _ e hN h01, map_units_inv, Units.val_mkOfMulEqOne,
      RingHom.map_det]
    rfl


omit [∀ n, Fintype (κ n)] [∀ n, DecidableEq (κ n)] in
/-- The image of the fold of a complex of matrices under a ring homomorphism is the fold of the
image. -/
theorem map_foldMatrix (M : ∀ i, Matrix (κ i) (κ (i + 1)) R)
    (S : ∀ i, Matrix (κ (i + 1)) (κ i) R) :
    (fun i => (foldMatrix M S i).map ι) =
      foldMatrix (fun i => (M i).map ι) (fun i => (S i).map ι) := by
  funext i
  match i with
  | 0 => exact Matrix.fromCols_map (M 1) (S 0) ι
  | 1 =>
    have h : (Matrix.fromRows (M 2) (0 : Matrix (κ 0) (κ 3) R)).map ι =
        Matrix.fromRows ((M 2).map ι) (0 : Matrix (κ 0) (κ 3) K) := by
      rw [Matrix.fromRows_map, Matrix.map_zero _ (map_zero ι)]
    exact h
  | (i + 2) => rfl

/-- **A contractible complex of based free modules has a unit for torsion.**  Let `M i` be
matrices over a commutative ring `R` with `M i * M (i + 1) = 0`, indexed by finite types `κ i`
that are empty above `m`, let `S i` be the matrices of a contraction, `M 0 * S 0 = 1` and
`M (i + 1) * S (i + 1) + S i * M i = 1`, and let `ι : R → K` be a ring homomorphism to a field.
Then the complex of the matrices `(M i).map ι` is acyclic, and its torsion in the standard
bases, in any order, is the image under `ι` of a unit of `R`. -/
theorem exists_unit_acyclicTorsion_matrixComplex_of_contraction
    (M : ∀ i, Matrix (κ i) (κ (i + 1)) R) (hM : ∀ i, M i * M (i + 1) = 0)
    (S : ∀ i, Matrix (κ (i + 1)) (κ i) R) (h0 : M 0 * S 0 = 1)
    (hS : ∀ i, M (i + 1) * S (i + 1) + S i * M i = 1) (m : ℕ)
    (hm : ∀ i, m < i → IsEmpty (κ i))
    {N : ℕ → ℕ} (e : ∀ n, κ n ≃ Fin (N n)) :
    (matrixComplex (fun i => (M i).map ι) (map_mul_map_eq_zero ι hM)).Acyclic ∧
      ∃ u : Rˣ,
        acyclicTorsion (matrixComplex (fun i => (M i).map ι) (map_mul_map_eq_zero ι hM))
          (matrixBasis _ _ e) = ι u := by
  induction m generalizing κ N with
  | zero =>
    exact exists_unit_acyclicTorsion_of_contraction_of_isEmpty ι M hM S h0 hS
      (fun i hi => hm i (by omega)) e
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · exact exists_unit_acyclicTorsion_of_contraction_of_isEmpty ι M hM S h0 hS
        (fun i hi => hm i (by omega)) e
    · have hA0 : (M 0).map ι * (S 0).map ι = 1 := by
        rw [← Matrix.map_mul, h0, Matrix.map_one _ (map_zero ι) (map_one ι)]
      have hAS : ∀ i,
          (M (i + 1)).map ι * (S (i + 1)).map ι + (S i).map ι * (M i).map ι = 1 := by
        intro i
        rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add ι), hS i,
          Matrix.map_one _ (map_zero ι) (map_one ι)]
      refine ⟨acyclic_matrixComplex_of_contraction _ _ (fun i => (S i).map ι) hA0 hAS, ?_⟩
      have hfold : ∀ i, m < i → IsEmpty (foldIndex κ i) := by
        intro i hi
        match i with
        | 0 => omega
        | 1 => omega
        | (i + 2) => exact hm (i + 3) (by omega)
      obtain ⟨-, u, hu⟩ := ih (foldMatrix M S) (foldMatrix_mul hM) (foldContraction M S)
        (foldMatrix_mul_foldContraction_zero hS) (foldMatrix_mul_foldContraction_succ hM h0 hS)
        hfold (foldEquiv e)
      have h1 := acyclicTorsion_matrixComplex_fold (fun i => (M i).map ι)
        (map_mul_map_eq_zero ι hM) (fun i => (S i).map ι) e hA0 hAS m hpos
        (fun i hi => hm i (by omega))
      have h2 : ∀ (X Y : ∀ i, Matrix (foldIndex κ i) (foldIndex κ (i + 1)) K)
          (hX : ∀ i, X i * X (i + 1) = 0) (hY : ∀ i, Y i * Y (i + 1) = 0), X = Y →
          acyclicTorsion (matrixComplex X hX) (matrixBasis X hX (foldEquiv e)) =
            acyclicTorsion (matrixComplex Y hY) (matrixBasis Y hY (foldEquiv e)) := by
        rintro X Y hX hY rfl
        rfl
      rw [h2 _ _ _ (foldMatrix_mul (map_mul_map_eq_zero ι hM)) (map_foldMatrix ι M S), h1] at hu
      refine ⟨u⁻¹, ?_⟩
      rw [map_units_inv, ← hu, inv_inv]

end Base

/-- **A contractible complex of based free modules has a unit for torsion**: the complex of the
images under a ring homomorphism `ι : R → K` to a field of matrices `M i` over a commutative
ring `R`, with `M i * M (i + 1) = 0`, that have a contraction `S` and vanish above degree `m`,
is acyclic, and its torsion in the standard bases is the image of a unit of `R`. -/
theorem exists_unit_acyclicTorsion_of_contraction {R : Type*} [CommRing R] {K : Type*} [Field K]
    (ι : R →+* K) {N : ℕ → ℕ}
    (M : ∀ i, Matrix (Fin (N i)) (Fin (N (i + 1))) R) (hM : ∀ i, M i * M (i + 1) = 0)
    (S : ∀ i, Matrix (Fin (N (i + 1))) (Fin (N i)) R) (h0 : M 0 * S 0 = 1)
    (hS : ∀ i, M (i + 1) * S (i + 1) + S i * M i = 1) (m : ℕ) (hm : ∀ i, m < i → N i = 0) :
    (matrixComplex (fun i => (M i).map ι) (map_mul_map_eq_zero ι hM)).Acyclic ∧
      ∃ u : Rˣ,
        acyclicTorsion (matrixComplex (fun i => (M i).map ι) (map_mul_map_eq_zero ι hM))
          (matrixBasis _ _ fun _ => Equiv.refl _) = ι u :=
  exists_unit_acyclicTorsion_matrixComplex_of_contraction ι M hM S h0 hS m
    (fun i hi => by rw [hm i hi]; infer_instance) fun _ => Equiv.refl _

end Torsion
