import Canon.Lemmas.DerivedGeometry.DGModule.GroundDual
import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyLinear
import Canon.Lemmas.DerivedGeometry.GroundModules

/-!
# Maps into shifts of the field in the homotopy category

In the homotopy category of modules over the ground algebra of a field, maps from a module `M`
into the field shifted by `n` are the functionals on `Hₙ(M)`, multiplication by a scalar on the
target being multiplication of the functional.

## Main results

* `DerivedGeometry.GroundDual.homFunctional_smul`: the functional is linear.
-/

universe u

open CategoryTheory Limits InfinityCat

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

namespace GroundDual

open _root_.DerivedGeometry.GroundDual
open DerivedGeometry.DGModule (homClass homHomology)

variable {k : Type u} [Field k]

/-- The functional of a class is linear in the class. -/
theorem homFunctional_smul (M : DGModule (groundAlgebra k).obj) (n : ℤ)
    [Module k (M.homology n)]
    (hsmul : ∀ (c : k) (z : M.homology n),
      c • z = algebraMap k (CommDGAlgCat.zeroHomology (groundAlgebra k)) c • z)
    (c : k) (y : homHomology M (shiftedField n) 0) :
    homFunctional M n hsmul (algebraMap k (CommDGAlgCat.zeroHomology (groundAlgebra k)) c • y) =
      c • homFunctional M n hsmul y := by
  obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective y
  refine LinearMap.ext fun z => ?_
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  exact coef_smul n c _

end GroundDual

end SatakeTheory.RankOne.DerivedGeometry

end
