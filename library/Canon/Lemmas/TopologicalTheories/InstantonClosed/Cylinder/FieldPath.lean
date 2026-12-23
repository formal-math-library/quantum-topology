/-
Paths of smooth pairs on the cylinder, bounded with all their derivatives.
-/
import Canon.InstantonFloer.Closed.Trajectory
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.BoundedSmooth
import Canon.Lemmas.SpectralFlow.RegularScale.Completion

/-!
# Bounded paths of pairs and of fields

A path of pairs is bounded smooth when it is smooth on the cylinder, imaginary, and each of its
derivatives in time and along the frame is bounded.  A path of smooth vectors of a scale is
bounded smooth when it is so in every order.  The two notions are the two sides of the bridge
between the sections of the definitions and the paths of the linear theory.

## Main definitions

* `FarTopology.InstantonClosed.Cylinder.IsBddPairPath e u`: paths of pairs.
* `FarTopology.InstantonClosed.Cylinder.IsBddFieldPath hT p`: paths of vectors.
-/

open InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The path of pairs is smooth, imaginary, and bounded with all its derivatives. -/
structure IsBddPairPath (e : OrientedFrame o) (u : PairPath M) : Prop where
  /-- The function is smooth on the cylinder. -/
  smooth_fst : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × M => (u p.1).1 p.2
  /-- The forms are smooth on the cylinder. -/
  smooth_snd : ∀ a, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
    fun p : ℝ × M => (u p.1).2 a p.2
  /-- The values are imaginary. -/
  re_eq_zero : ∀ t x, ((u t).1 x).re = 0 ∧ ∀ a, ((u t).2 a x).re = 0
  /-- Every derivative is bounded. -/
  exists_bound : ∀ (j : ℕ) (w : List (Fin 3)), ∃ C : ℝ, ∀ t x,
    ‖e.iteratedDeriv w (timeDeriv^[j] u t).1 x‖ ≤ C ∧
      ∀ a, ‖e.iteratedDeriv w ((timeDeriv^[j] u t).2 a) x‖ ≤ C

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : Module.End ℝ S}

/-- The path of vectors is bounded smooth in every order of the scale. -/
def IsBddFieldPath (hT : SpectralFlow.SolvableOperator T) (p : ℝ → S) : Prop :=
  ∀ n j, IsBddSmooth j fun t => hT.embed n (p t)

end FarTopology.InstantonClosed.Cylinder

end
