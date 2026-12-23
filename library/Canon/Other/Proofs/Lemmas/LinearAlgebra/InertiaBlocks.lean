import Canon.Other.Proofs.Manifold.IntegralForm
import Canon.Other.Proofs.Lemmas.LinearAlgebra.SignatureReduction
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.QuadraticForm.Real

/-!
# Indices of inertia of a block diagonal form

The indices of inertia of an orthogonal sum are the sums of those of the summands, so those of a
block diagonal integer matrix add up.
-/

open Matrix QuadraticMap

namespace Canon

namespace IntegralForm

/-- Transporting a matrix by a bijection of the index types keeps its form up to equivalence. -/
theorem equivalent_realForm_reindex {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] (e : n ≃ m) (A : Matrix n n ℤ) :
    (realForm A).Equivalent (realForm (reindex e e A)) := by
  refine ⟨⟨LinearEquiv.funCongrLeft ℝ ℝ e.symm, fun x => ?_⟩⟩
  simp [realForm, Matrix.toQuadraticForm', Matrix.toLinearMap₂'_apply,
    LinearEquiv.funCongrLeft, ← e.symm.sum_comp]

/-- The indices of inertia of a block diagonal matrix are sums. -/
theorem sigPos_fromBlocks {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℤ) (B : Matrix m m ℤ) :
    sigPos (realForm (fromBlocks A 0 0 B)) = sigPos (realForm A) + sigPos (realForm B) ∧
      sigNeg (realForm (fromBlocks A 0 0 B)) = sigNeg (realForm A) + sigNeg (realForm B) := by
  have h : (realForm (fromBlocks A 0 0 B)).Equivalent ((realForm A).prod (realForm B)) :=
    ⟨⟨LinearEquiv.sumArrowLequivProdArrow n m ℝ ℝ, fun x => by
      simp [realForm, Matrix.toQuadraticForm', Matrix.toLinearMap₂'_apply,
        Fintype.sum_sum_type, LinearEquiv.sumArrowLequivProdArrow,
        Equiv.sumArrowEquivProdArrow]⟩⟩
  rw [h.sigPos_eq, h.sigNeg_eq]
  exact QuadraticForm.sigPos_prod_and_sigNeg_prod _ _

end IntegralForm

end Canon
