import Canon.Lemmas.PlanarAlgebra.TensorOperations
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.FieldTheory.Finite.Basic

/-!
# The determinant of the tensor evaluation

The determinant of the tensor evaluation of a tangle is multiplicative for stacking.  Adding a
string raises it to the power of the number of colours, so with two colours over the integers
modulo two it is a family of characters of the monoids of tangles that is compatible with adding
a string.  It is not compatible with closing a string: a cup above a cap has determinant zero,
and closing its last string gives the identity tangle, of determinant one.  The kernels of these
characters are therefore not stable under annular tangles.
-/

namespace PlanarAlgebraB.Tensor

open WordCalc

universe u

variable {K : Type*} [CommRing K] {I : Type*} [Fintype I] [DecidableEq I] {L : ℕ → Type u}

/-- The determinant of a matrix with one more string is the power of its determinant by the
number of colours. -/
theorem det_addStrandMat {k : ℕ} (M : Matrix (Fin k → I) (Fin k → I) K) :
    (addStrandMat M).det = M.det ^ Fintype.card I := by
  have e : addStrandMat M = Matrix.reindex (Fin.snocEquiv fun _ => I) (Fin.snocEquiv fun _ => I)
      (Matrix.kroneckerMap (· * ·) (1 : Matrix I I K) M) := by
    ext α β
    rw [addStrandMat_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply]
    show _ = (if α (Fin.last k) = β (Fin.last k) then 1 else 0) * M (Fin.init α) (Fin.init β)
    split_ifs <;> simp
  rw [e, Matrix.det_reindex_self, Matrix.det_kronecker, Matrix.det_one, one_pow, one_mul]

variable (τ : ∀ k, L k → Matrix (Fin k → I) (Fin k → I) K)

/-- The determinant of the tensor evaluation, as a homomorphism from the monoid of tangles with
`k` end points on both edges to the scalars. -/
noncomputable def detHom (k : ℕ) : TangleB L false k k →* K :=
  Matrix.detMonoidHom.comp (evalHom τ false k)

/-- The determinant homomorphism takes a tangle to the determinant of its tensor evaluation. -/
theorem detHom_apply (k : ℕ) (T : TangleB L false k k) : detHom τ k T = (eval τ T).det :=
  rfl

/-- Adding a string raises the determinant of the evaluation to the power of the number of
colours. -/
theorem detHom_addStrand (k : ℕ) (T : TangleB L false k k) :
    detHom τ (k + 1) T.addStrand = detHom τ k T ^ Fintype.card I := by
  rw [detHom_apply, detHom_apply, eval_addStrand, det_addStrandMat]

/-- A cup above a cap at two neighbouring strings has determinant zero, when there are two
colours: its matrix has a column of zeros. -/
theorem det_toMat_cup_cap {p q : I} (hpq : p ≠ q) {j k : ℕ} (hj : j + 2 ≤ k) :
    (toMat k k (wordOp τ [(j, Sum.inl false), (j, Sum.inl true)])).det = 0 := by
  obtain ⟨β, hβ⟩ := exists_ofFn_of_length (w := List.replicate j q ++ [p, q] ++
    List.replicate (k - (j + 2)) q) (d := k) (by simp; omega)
  refine Matrix.det_eq_zero_of_column_eq_zero β fun α => ?_
  rw [toMat_apply, ← hβ, wordOp_cup_cap_wd τ (by simp), if_neg hpq, cf_zero]

/-- The generators `E i` of Temperley and Lieb evaluate to matrices of determinant zero, when
there are two colours. -/
theorem detHom_jonesE {p q : I} (hpq : p ≠ q) {k i : ℕ} (hi : 1 ≤ i) (hk : i + 1 ≤ k) :
    detHom τ k (TangleB.jonesE k i) = 0 := by
  rw [detHom_apply]
  unfold TangleB.jonesE
  rw [dif_pos ⟨hi, hk⟩]
  exact det_toMat_cup_cap τ hpq (by omega)

omit [Fintype I] [DecidableEq I] in
/-- Closing the last string of the last `E` gives the identity tangle: the closing string
straightens. -/
theorem closeRight_jonesE_last (s : Bool) (j : ℕ) :
    (TangleB.jonesE (j + 2) (j + 1) : TangleB L s (j + 2) (j + 2)).closeRight = 1 := by
  have h₁ : Valid (L := L) s (j + 2) [Slice.cup j, Slice.cap j] (j + 2) :=
    valid_cup_cap s (Nat.le_refl _)
  have e : (TangleB.jonesE (j + 2) (j + 1) : TangleB L s (j + 2) (j + 2)) =
      TangleB.ofWord [Slice.cup j, Slice.cap j] h₁ := by
    unfold TangleB.jonesE
    rw [dif_pos ⟨Nat.le_add_left 1 j, Nat.le_refl _⟩]
    rfl
  rw [e]
  have v₀ : Valid (L := L) s (j + 1)
      [Slice.cap (j + 1), Slice.cup j, Slice.cap j, Slice.cup (j + 1)] (j + 1) := by
    simp only [Valid, Slice.Fits, Slice.cup, Slice.cap, Slice.top, Slice.bot]
    omega
  have v₁ : Valid (L := L) s (j + 1) [Slice.cap j, Slice.cup (j + 1)] (j + 1) := by
    simp only [Valid, Slice.Fits, Slice.cup, Slice.cap, Slice.top, Slice.bot]
    omega
  exact (TangleB.ofWord_eq_of_step v₀ v₁
    ⟨[], [Slice.cap j, Slice.cup (j + 1)], _, [], rfl, rfl,
      Or.inl ⟨⟨j, Or.inr rfl⟩, rfl⟩⟩).trans
    (TangleB.ofWord_eq_of_step (w' := []) v₁ rfl
      ⟨[], [], _, [], rfl, rfl, Or.inl ⟨⟨j, Or.inl rfl⟩, rfl⟩⟩)

/-- The determinant character does not vanish on the last `E` with its last string closed,
though it vanishes on the last `E`. -/
theorem detHom_closeRight_jonesE (j : ℕ) :
    detHom τ (j + 1) (TangleB.jonesE (j + 2) (j + 1) : TangleB L false (j + 2) (j + 2)).closeRight =
      1 := by
  rw [closeRight_jonesE_last, map_one]

end PlanarAlgebraB.Tensor
