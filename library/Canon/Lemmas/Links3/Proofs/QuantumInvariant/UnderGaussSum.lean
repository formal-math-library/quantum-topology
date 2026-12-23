import Canon.Lemmas.Links3.Proofs.Diagram.UnderMatrix
import Canon.Other.Proofs.Lemmas.QuantumInvariant.TauSix
import Canon.QuantumInvariant.MOO

/-!
# The Gauss sum at three of a link diagram

The sum `Canon.LinkDiagram.underGaussSum` over the colourings of the components of a diagram by
residues modulo three is the official Gauss sum `MurakamiOhtsukiOkada.gaussSum`, for `N = 3` and the
root of unity `exp (2πi / 3)`, of the linking matrix of the diagram.

## Main results

* `Published3.Links.GaussSum.underGaussSum_eq_gaussSum`: the sum is the Gauss sum of the matrix that
  counts the passages of one component under another.
* `Published3.Links.GaussSum.underGaussSum_toLinkDiagram`: for the code of an oriented diagram this
  is the Gauss sum of its linking matrix, with the self-writhes on the diagonal.
-/

open Diagram Finset

namespace Published3.Links.GaussSum

/-- The official root of unity for `N = 3`, raised to an integer, is the standard character of the
residues modulo three at this integer. -/
theorem root_three_zpow (n : ℤ) :
    MurakamiOhtsukiOkada.root 3 ^ n = ZMod.stdAddChar (n : ZMod 3) := by
  rw [MurakamiOhtsukiOkada.root, if_pos (by decide), ← Complex.exp_int_mul, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

/-- The form of the matrix of the passages under a component is a sum over the crossings. -/
theorem dotProduct_underMatrix_mulVec (D : Canon.LinkDiagram) (y : D.Component → ℤ) :
    y ⬝ᵥ D.underMatrix.mulVec y =
      ∑ c, D.sign c * y (D.componentAt (c, false)) * y (D.componentAt (c, true)) := by
  classical
  simp only [dotProduct, Matrix.mulVec, Canon.LinkDiagram.underMatrix, mul_sum, sum_mul]
  rw [sum_congr rfl fun i _ => sum_comm, sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_eq_single (D.componentAt (c, false)) (fun i _ hi => sum_eq_zero fun j _ => by
      rw [if_neg fun h => hi h.1.symm, zero_mul, mul_zero]) (fun h => absurd (mem_univ _) h),
    sum_eq_single (D.componentAt (c, true)) (fun j _ hj => by
      rw [if_neg fun h => hj h.2.symm, zero_mul, mul_zero]) (fun h => absurd (mem_univ _) h),
    if_pos ⟨rfl, rfl⟩]
  ring

/-- **The Gauss sum at three.** For every diagram the sum over the colourings of the components by
residues modulo three is the official Gauss sum of the matrix of the signed passages of one
component under another. -/
theorem underGaussSum_eq_gaussSum (D : Canon.LinkDiagram) [DecidableEq D.Component] :
    D.underGaussSum =
      MurakamiOhtsukiOkada.gaussSum 3 (MurakamiOhtsukiOkada.root 3) D.underMatrix := by
  refine sum_congr (congrArg (@univ _) (Subsingleton.elim _ _)) fun Y _ => ?_
  rw [root_three_zpow, dotProduct_underMatrix_mulVec]
  refine congrArg _ ?_
  push_cast
  simp only [ZMod.natCast_val, ZMod.cast_id', id]

/-- The official Gauss sum does not depend on the names of the rows and columns. -/
theorem gaussSum_submatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (N : ℕ) [NeZero N] (q : ℂ) (A : Matrix ι ι ℤ) (e : κ ≃ ι) :
    MurakamiOhtsukiOkada.gaussSum N q (A.submatrix e e) = MurakamiOhtsukiOkada.gaussSum N q A := by
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl (ZMod N))) _ _ fun x => congrArg (q ^ ·) ?_
  simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply]
  refine Fintype.sum_equiv e _ _ fun i => ?_
  rw [Equiv.arrowCongr_apply, Function.comp_apply, Function.comp_apply, e.symm_apply_apply]
  exact congrArg _ (Fintype.sum_equiv e _ _ fun j => by simp)

/-- **The Gauss sum at three of an oriented diagram** is the official Gauss sum of its linking
matrix. -/
theorem underGaussSum_toLinkDiagram (P : PD) (o : P.Orientation) [DecidableEq P.Component] :
    (P.toLinkDiagram o).underGaussSum =
      MurakamiOhtsukiOkada.gaussSum 3 (MurakamiOhtsukiOkada.root 3) (P.linkingMatrix o) := by
  classical
  rw [underGaussSum_eq_gaussSum, ← underMatrix_submatrix_componentEquiv]
  exact (gaussSum_submatrix 3 _ _ (P.componentEquiv o)).symm

end Published3.Links.GaussSum
