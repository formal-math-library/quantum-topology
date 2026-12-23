import Canon.Geometry.Hyperbolic.ThickThin
import Canon.Lemmas.Hyperbolic.Rigidity.ModelSpace

/-!
# The two Lorentz forms of the hyperboloid model

The form `Hyperboloid.minkowskiForm` on vectors with `n + 1` coordinates is negative on the first
coordinate axis, and `Hyperbolic.HyperboloidCoord.lorentzProd` on pairs of a number and a vector is
positive on it. They are the negatives of each other when the first coordinate is split off.
-/

open scoped RealInnerProductSpace

namespace SharedLemmasB

/-- The Lorentz product of two vectors with the first coordinate split off is the negative of their
Minkowski form. -/
theorem lorentzProd_cons {n : ℕ} (v w : Fin (n + 1) → ℝ) :
    Hyperbolic.HyperboloidCoord.lorentzProd
        (v 0, (WithLp.toLp 2 fun i => v i.succ : EuclideanSpace ℝ (Fin n)))
        (w 0, WithLp.toLp 2 fun i => w i.succ) =
      -Hyperboloid.minkowskiForm v w := by
  rw [Hyperbolic.HyperboloidCoord.lorentzProd_apply, Hyperboloid.minkowskiForm, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm (w _)]
  ring

end SharedLemmasB
