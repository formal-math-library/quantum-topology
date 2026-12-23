/-
Graded vector spaces over the complex numbers in the matrix model: square roots.
-/
import Canon.Lemmas.TensorCat.VecG.Adjoint
import Mathlib.Analysis.Matrix.Order

/-!
# Square roots in `Vec_G^ω` over the complex numbers

For every group `G`, finite or not, and every 3-cocycle `ω`, every `f ≫ f†` of `Vec_G^ω` over
the complex numbers is `g ≫ g†` for a self-adjoint endomorphism `g`: the positive square root of
the matrix of `f ≫ f†`, which preserves degrees because it commutes with the projections on the
degrees.

* `TensorCat.VecG.exists_adjoint_eq_self_sqrt`: the endomorphism `g`.
-/

universe v

open CategoryTheory
open scoped ComplexOrder MatrixOrder

namespace TensorCat

namespace VecG

variable {G : Type v} [Group G] {ω : groupCohomology.mulCocycles₃ G ℂˣ}

/-- Every `f ≫ f†` for a morphism `f` of `Vec_G^ω` is `g ≫ g†` for a self-adjoint endomorphism `g`
of the source of `f`. -/
theorem exists_adjoint_eq_self_sqrt {X Y : VecG ℂ ω} (f : X ⟶ Y) :
    ∃ g : X ⟶ X, adjoint g = g ∧ f ≫ adjoint f = g ≫ adjoint g := by
  classical
  let A : Matrix X.ι X.ι ℂ := mat f * (mat f).conjTranspose
  have hA : (0 : Matrix X.ι X.ι ℂ) ≤ A :=
    (Matrix.posSemidef_self_mul_conjTranspose (mat f)).nonneg
  have hdeg : PreservesDeg X.deg X.deg (CFC.sqrt A) := by
    intro i j hij
    let P : Matrix X.ι X.ι ℂ := Matrix.diagonal fun l => if X.deg l = X.deg i then 1 else 0
    have hP : Commute A P := by
      change A * P = P * A
      ext a b
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      by_cases hab : X.deg a = X.deg b
      · rw [hab, mul_comm]
      · have h0 : A a b = 0 := mat_eq_zero (f ≫ adjoint f) hab
        rw [h0, zero_mul, mul_zero]
    have h := congrFun (congrFun (hP.cfc_nnreal NNReal.sqrt).eq i) j
    rw [← CFC.sqrt_eq_cfc, Matrix.mul_diagonal, Matrix.diagonal_mul, if_pos rfl,
      if_neg (Ne.symm hij), mul_zero, one_mul] at h
    exact h.symm
  have hsa : (CFC.sqrt A).conjTranspose = CFC.sqrt A :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  refine ⟨ofMat (CFC.sqrt A) hdeg, mat_injective hsa, mat_injective ?_⟩
  change A = CFC.sqrt A * (CFC.sqrt A).conjTranspose
  rw [hsa, CFC.sqrt_mul_sqrt_self A hA]

end VecG

end TensorCat
