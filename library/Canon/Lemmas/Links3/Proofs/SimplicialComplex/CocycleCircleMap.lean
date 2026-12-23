import Canon.Manifold3.TopologicalHaken.Proofs.CoverTest.IntegerRoot
import Canon.Published3.SimplicialComplex.CocycleCircleMap

/-!
# The winding function of an integral cocycle

The decision procedure for Haken manifolds attaches to an integral cocycle a function without zeros.
It is the official map of the cocycle to the circle, read in the complex numbers.
-/

namespace Published3.Links.CocycleCircleMap

/-- **Winding functions.** The function without zeros of an integral cocycle has the values of the
official map to the circle. -/
theorem windingFun_eq_cocycleCircleMap {m : ℕ} (n : Fin m → Fin m → ℤ) (x : Fin m → ℝ) :
    NormalSurfaces.Haken.windingFun n x = cocycleCircleMap n x := by
  rw [NormalSurfaces.Haken.windingFun, cocycleCircleMap]
  split_ifs with h
  · rw [Circle.coe_exp, NormalSurfaces.Haken.phase]
    push_cast
    ring_nf
  · rfl

end Published3.Links.CocycleCircleMap
