/-
The moment map factors of the Frobenius matrices are invertible.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.FrobeniusMatrix

/-!
# The moment map factors of the Frobenius matrices

At a loop they are the images of `C`, at an edge `1 + c^ℓ X^(ℓ) D^(ℓ)` and `1 + c^ℓ D^(ℓ) X^(ℓ)`.

* `QuantumGroup.QuiverFrobenius.isUnit_factor_loop`, `isUnit_factor_edge`: invertibility.
-/

noncomputable section

universe u v

open Matrix SourceTargetQuiver

namespace QuantumGroup.QuiverFrobenius

variable {k : Type*} [CommRing k] {q : kˣ} {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀]
  [LinearOrder Q.I₁] {d : Q.I₀ → ℕ} {ℓ : ℕ}
  {C : ∀ N, Matrix (Fin N) (Fin N) (ReflectionAlgebra q N)}

/-- Relabelling a matrix by an equality of sizes keeps it invertible. -/
theorem isUnit_submatrix_cast {B : Type*} [Ring B] {a b : ℕ} (h : a = b)
    {X : Matrix (Fin b) (Fin b) B} (hX : IsUnit X) :
    IsUnit (X.submatrix (Fin.cast h) (Fin.cast h)) := by
  subst h; exact hX

/-- At a loop both factors are invertible if `C` is. -/
theorem isUnit_factor_loop (e : Q.I₁) (he : Q.s e = Q.t e) (hC : IsUnit (C (d (Q.s e)))) :
    IsUnit (sourceFactor (1 : k) (frobMatrix q Q d ℓ C) e) ∧
      IsUnit (targetFactor (1 : k) (frobMatrix q Q d ℓ C) e) := by
  refine ⟨?_, ?_⟩
  · have h := hC.map (loopHomLeft q Q d e he).mapMatrix
    rw [AlgHom.mapMatrix_apply] at h
    convert h using 1
    rw [sourceFactor, dif_pos he]
    ext i j
    simp [frobMatrix, he]
    rfl
  · have h := isUnit_submatrix_cast (congrArg d he.symm)
      (hC.map (loopHomRight q Q d e he).mapMatrix)
    rw [AlgHom.mapMatrix_apply] at h
    convert h using 1
    rw [targetFactor, dif_pos he]
    ext i j
    simp [frobMatrix, he]

/-- The matrix of `ℓ`-th powers of the entries of an arrow. -/
def arrowPow (ℓ : ℕ) (e : Q.I₁) :
    Matrix (Fin (d (Q.s e))) (Fin (d (Q.t e))) (LocalizedQuantumQuiverAlgebra q Q d) :=
  Matrix.of fun i j => LocalizedQuantumQuiverAlgebra.gen q Q d (.inl e) i j ^ ℓ

/-- The matrix of `ℓ`-th powers of the entries of a reversed arrow. -/
def coarrowPow (ℓ : ℕ) (e : Q.I₁) :
    Matrix (Fin (d (Q.t e))) (Fin (d (Q.s e))) (LocalizedQuantumQuiverAlgebra q Q d) :=
  Matrix.of fun i j => LocalizedQuantumQuiverAlgebra.gen q Q d (.inr e) i j ^ ℓ

/-- At an edge the factors are invertible if the two products of powers give units. -/
theorem isUnit_factor_edge (e : Q.I₁) (he : Q.s e ≠ Q.t e)
    (h : IsUnit ((1 : Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e)))
        (LocalizedQuantumQuiverAlgebra q Q d)) +
      ((q : k) - ↑q⁻¹) ^ ℓ • (arrowPow ℓ e * coarrowPow ℓ e)))
    (h' : IsUnit ((1 : Matrix (Fin (d (Q.t e))) (Fin (d (Q.t e)))
        (LocalizedQuantumQuiverAlgebra q Q d)) +
      ((q : k) - ↑q⁻¹) ^ ℓ • (coarrowPow ℓ e * arrowPow ℓ e))) :
    IsUnit (sourceFactor (1 : k) (frobMatrix q Q d ℓ C) e) ∧
      IsUnit (targetFactor (1 : k) (frobMatrix q Q d ℓ C) e) := by
  have hX : frobMatrix q Q d ℓ C (.inl e) =
      ((q : k) - ↑q⁻¹) ^ ℓ • arrowPow (q := q) (d := d) ℓ e := by
    simp only [frobMatrix, dif_neg he]
    rfl
  have hD : frobMatrix q Q d ℓ C (.inr e) = coarrowPow (q := q) (d := d) ℓ e := by
    simp only [frobMatrix, dif_neg he]
    rfl
  refine ⟨?_, ?_⟩
  · rw [sourceFactor, dif_neg he]
    simp only [hX, hD, one_smul, Matrix.smul_mul]
    exact h
  · rw [targetFactor, dif_neg he]
    simp only [hX, hD, one_smul, Matrix.mul_smul]
    exact h'

end QuantumGroup.QuiverFrobenius

end
