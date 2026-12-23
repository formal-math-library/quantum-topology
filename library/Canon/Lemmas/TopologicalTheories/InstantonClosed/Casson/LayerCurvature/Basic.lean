/-
Connections pulled back to the coordinates of a solid torus, and their curvature.
-/
import Canon.InstantonFloer.Closed.Connection
import Canon.Lemmas.InstantonFloer.Closed.HolonomyLoop

/-!
# The Jacobian of a map from time and disc in a frame

* `FarTopology.InstantonClosed.Casson.layerCoeff`: the coefficient in the frame of the image of a
  vector.
* `FarTopology.InstantonClosed.Casson.layerVec`: the coordinate vectors `∂τ, ∂u, ∂v` of time and
  disc.
* `FarTopology.InstantonClosed.Casson.layerJacobian`: the Jacobian of a map from time and disc in
  the frame.
* `FarTopology.InstantonClosed.Casson.contDiff_layerCoeff`: the coefficients along a smooth map are
  smooth.
-/

noncomputable section

open InstantonFloer.Closed Module
open scoped Manifold ContDiff Quaternion

namespace FarTopology.InstantonClosed.Casson

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The coefficient in the frame of the image of a vector. -/
def layerCoeff (φ : P → M) (t v : P) (a : Fin 3) : ℝ :=
  e.isFrame.coeff a (φ t) (mfderiv 𝓘(ℝ, P) (𝓡 3) φ t v)

/-- The coordinate vectors `∂τ, ∂u, ∂v` of time and disc. -/
def layerVec : Fin 3 → ℝ × EuclideanSpace ℝ (Fin 2) :=
  ![(1, 0), (0, EuclideanSpace.single 0 1), (0, EuclideanSpace.single 1 1)]

/-- The Jacobian of a map from time and disc in the frame. -/
def layerJacobian (φ : ℝ × EuclideanSpace ℝ (Fin 2) → M) (t : ℝ × EuclideanSpace ℝ (Fin 2)) :
    ℝ :=
  (Matrix.of fun a i => layerCoeff e φ t (layerVec i) a).det

variable {e} {φ : P → M} {A : Form M}

/-- The coefficients along a smooth map are smooth. -/
theorem contDiff_layerCoeff [FiniteDimensional ℝ P] (hφ : ContMDiff 𝓘(ℝ, P) (𝓡 3) ∞ φ) (v : P)
    (a : Fin 3) : ContDiff ℝ ∞ fun t => layerCoeff e φ t v a :=
  Manifold.contDiff_coeff_mfderiv e.isFrame hφ a v

end FarTopology.InstantonClosed.Casson

end
