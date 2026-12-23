import Canon.Other.Proofs.Floer.Heegaard.Diagram
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The rank of the homology of a diagram
-/

open Module

namespace Canon.Floer.Heegaard.PointedHeegaardDiagram

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

instance (H : PointedHeegaardDiagram) (hn : H.IsNice) (ha : H.IsAdmissible) :
    Module.Finite (ZMod 2) (H.combinatorialHFHat hn ha) :=
  inferInstanceAs (Module.Finite (ZMod 2) (H.curves.polygonHomology H.orientation))

/-- When no coefficient of the boundary map is non-zero, the homology has the generators as
basis. -/
theorem finrank_combinatorialHFHat_of_boundaryCoeff_eq_zero (H : PointedHeegaardDiagram)
    (hn : H.IsNice) (ha : H.IsAdmissible)
    (h : ∀ x y, H.curves.boundaryCoeff H.orientation x y = 0) :
    finrank (ZMod 2) (H.combinatorialHFHat hn ha) = Nat.card H.curves.Generator := by
  have hb : H.curves.polygonBoundary H.orientation = 0 := by
    refine LinearMap.ext fun v => funext fun y => ?_
    simp only [CurveSystem.polygonBoundary, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Matrix.of_apply, LinearMap.zero_apply, Pi.zero_apply]
    exact Finset.sum_eq_zero fun x _ => mul_eq_zero_of_left (h x y) _
  let e : H.combinatorialHFHat hn ha ≃ₗ[ZMod 2] (H.curves.Generator → ZMod 2) :=
    (Submodule.quotEquivOfEqBot _ (by simp [hb, LinearMap.range_zero])).trans
      (LinearEquiv.ofTop _ (by simp [hb]))
  rw [e.finrank_eq, Module.finrank_pi, ← Nat.card_eq_fintype_card]

open scoped Classical in
/-- When some coefficient of the boundary map is non-zero, the homology has rank less than the
number of generators. -/
theorem finrank_combinatorialHFHat_lt_of_boundaryCoeff_ne_zero (H : PointedHeegaardDiagram)
    (hn : H.IsNice) (ha : H.IsAdmissible) {x y : H.curves.Generator}
    (h : H.curves.boundaryCoeff H.orientation x y ≠ 0) :
    finrank (ZMod 2) (H.combinatorialHFHat hn ha) < Nat.card H.curves.Generator := by
  have hb : LinearMap.ker (H.curves.polygonBoundary H.orientation) ≠ ⊤ := fun htop => h (by
    have := congrFun (LinearMap.congr_fun (LinearMap.ker_eq_top.1 htop) (Pi.single x 1)) y
    simpa [CurveSystem.polygonBoundary, Matrix.mulVec_single_one] using this)
  refine (Submodule.finrank_quotient_le _).trans_lt ((Submodule.finrank_lt hb).trans_le ?_)
  rw [Module.finrank_pi, ← Nat.card_eq_fintype_card]

end Canon.Floer.Heegaard.PointedHeegaardDiagram
