/-
The product spin-c structure of the flat four-torus.
-/
import Canon.Lemmas.Manifold.SpincFour.FlatMatrix
import Canon.Manifold.SpincFour.Structure

/-!
# The product structure in one frame

The flat Clifford matrices on `ℝ⁴ / ℤ⁴`, read in one frame over the whole torus, make a spin-c
structure for the flat metric and the standard orientation.  No connection enters here.

## Main definition

* `Manifold.SpincStructureFour.flatTorus`: the spin-c structure.
-/

open Matrix Module Set
open scoped Manifold ContDiff Matrix

noncomputable section

namespace Manifold.SpincStructureFour

/-- The product spin-c structure of the flat four-torus. -/
def flatTorus : SpincStructureFour (FlatTorus.metric 4) (FlatTorus.orientation 4) where
  Index := Unit
  baseSet _ := univ
  isOpen_baseSet _ := isOpen_univ
  indexAt _ := ()
  mem_baseSet_at _ := mem_univ _
  coordPlus _ _ _ := 1
  coordMinus _ _ _ := 1
  coordPlus_mem_unitaryGroup _ _ _ _ := one_mem _
  coordMinus_mem_unitaryGroup _ _ _ _ := one_mem _
  coordPlus_mul _ _ _ _ _ := one_mul 1
  coordMinus_mul _ _ _ _ _ := one_mul 1
  contMDiffOn_coordPlus _ _ a b := contMDiffOn_const
  contMDiffOn_coordMinus _ _ a b := contMDiffOn_const
  clifford _ _ := flatMatrix
  contMDiffOn_clifford _ a b := (contMDiff_flatMatrix a b).contMDiffOn
  clifford_coordChange _ _ _ _ v := by simp
  conjTranspose_clifford_mul _ _ _ v := conjTranspose_flatMatrix_mul v
  clifford_orientation _ x _ b hb ho := by
    refine flatMatrix_orientation b hb ((_root_.Orientation.reindex ℝ _
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm)).injective ?_)
    exact (Basis.orientation_reindex b _).symm.trans ho

end Manifold.SpincStructureFour
