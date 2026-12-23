/-
Coordinates on holomorphic curves of a moving unit field, with a frame of the normal planes.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveChart
import Canon.Lemmas.SeibergWitten.VortexSurface.ReebFrame

/-!
# Charts of holomorphic curves

The left multiplication by a moving unit field is an almost complex structure on the product of the
line and a three-manifold. A part of a holomorphic curve has coordinates, and its normal planes have
a frame. Together they turn the linearised equation of the curve into a differential operator of
order one for functions on the plane.

## Main definitions

* `SeibergWitten.VortexSurface.IsComplexChart`: the almost complex structure in coordinates.
* `SeibergWitten.VortexSurface.IsSurfaceChart`: charts of holomorphic curves.
-/

open Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- In the coordinates `G` on the open set `N` the left multiplication by the moving field `v` is
`J`. -/
structure IsComplexChart (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (v : ℝ → Y → Fin 3 → ℝ) (N : Set (ℂ × ℂ)) (G : ℂ × ℂ → ℝ × Y)
    (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) : Prop where
  isOpen : IsOpen N
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ G N
  contDiffOn : ContDiffOn ℝ ∞ J N
  leftMul_apply (x : ℂ × ℂ) (hx : x ∈ N) (a : ℂ × ℂ) : leftMul he (v (G x).1) (G x).2
    (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G x a) =
      mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G x (J x a)

/-- The map `F` on the open set `U` is a part of a holomorphic curve for the moving field `v`, with
the frame `E` of a complement of its tangent planes. In this frame the linearised equation has the
coefficients `A`, `A'`, `C`. Lengths on `U` and on the product agree up to the factor `K`. -/
structure IsSurfaceChart (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (v : ℝ → Y → Fin 3 → ℝ) (K : ℝ) (U : Set ℂ) (F : ℂ → ℝ × Y) (E : ℂ → ℂ →L[ℝ] ℍ[ℝ])
    (A A' C : ℂ → ℂ →L[ℝ] ℂ) : Prop where
  isOpen : IsOpen U
  injOn : InjOn F U
  exists_isComplexChart (z : ℂ) (hz : z ∈ U) : ∃ N G J, IsComplexChart he v N G J ∧ (z, 0) ∈ N ∧
    ∀ x, (x, 0) ∈ N → x ∈ U ∧ G (x, 0) = F x ∧
      (∀ b : ℂ, mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (x, 0) ((0 : ℂ), b) =
        tangentVector e (F x) (E x b)) ∧
      A x = curveLead J x ∧ A' x = curveTurn J x ∧ C x = curveTerm J x
  norm_le (z : ℂ) (hz : z ∈ U) (a b : ℂ) (h : ℍ[ℝ])
    (ha : mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F z a = tangentVector e (F z) h) :
    ‖(a, b)‖ ≤ K * ‖h + E z b‖ ∧ ‖h + E z b‖ ≤ K * ‖(a, b)‖

end SeibergWitten.VortexSurface
