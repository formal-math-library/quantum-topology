/-
Coordinates along the points of the tuples of a holomorphic disc.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscSurface
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveChart

/-!
# Charts of the sheets of a disc

The points of the tuples of a holomorphic disc in a symmetric product of the surface `S` are a
holomorphic curve in the product of the strip and `S`. We consider coordinates on this product in
which a part of the curve is a part of the plane. They give the linearised equation of the curve.

## Main definitions

* `SeibergWitten.HeegaardPlug.narrowPoint`: the strip is made narrower.
* `SeibergWitten.HeegaardPlug.IsSheetChart`: coordinates near a part of the curve.
-/

open Complex HeegaardFloer Manifold Set SymmetricProductSpace
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The edges of the strip `0 ≤ re ζ ≤ 1` are moved to `re ζ = ε - μ` and `re ζ = 1 - ε + μ`. -/
def narrowPoint (ε μ : ℝ) (x : ℂ × S) : ℂ × S :=
  ((ε - μ : ℝ) + (1 - 2 * ε + 2 * μ : ℝ) * x.1, x.2)

/-- In the coordinates `G` on the open set `N` the points of the tuples `q` are the points `(z, 0)`,
and the complex structure of the product of the strip and the surface is `J`. -/
structure IsSheetChart {d : ℕ} (q : ℂ → SymmetricProductSpace S d) (N : Set (ℂ × ℂ))
    (G : ℂ × ℂ → ℂ × S) (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) : Prop where
  isOpen : IsOpen N
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ G N
  contDiffOn : ContDiffOn ℝ ∞ J N
  injective_mfderiv (x : ℂ × ℂ) (hx : x ∈ N) :
    Function.Injective (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) G x)
  smul_mfderiv (x : ℂ × ℂ) (hx : x ∈ N) (a : ℂ × ℂ) :
    (show ℂ × ℂ from mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) G x (J x a)) =
      I • (show ℂ × ℂ from mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) G x a)
  injOn : InjOn (fun z => G (z, 0)) {z | (z, 0) ∈ N}
  mem_points (z : ℂ) (hz : (z, 0) ∈ N) : (G (z, 0)).2 ∈ points (q (G (z, 0)).1)

end SeibergWitten.HeegaardPlug
