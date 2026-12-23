/-
A root limit with trees of bubbles at its points.
-/
import Canon.Lemmas.Symplectic.GromovCompactness.BubbleTree
import Canon.Lemmas.Symplectic.GromovCompactness.Root.Reading

/-!
# The datum of a limit

The limit of a sequence of discs is a root limit together with a tree of bubbles at each of its
points of concentration: on the half plane at a point of the edge, on the plane at one inside.

## Main definitions

* `Symplectic.GromovCompactness.nodeSide`: the side at a point of the root.
* `Symplectic.GromovCompactness.RootTrees`: the datum.
-/

open Set Filter
open scoped Manifold ContDiff

noncomputable section

namespace Symplectic.GromovCompactness

/-- The side of the curves at a point of the half plane. -/
def nodeSide (z : ℝ × ℝ) : Set (ℝ × ℝ) := if z.1 = 0 then halfPlane else univ

/-- At a point of the edge it is the half plane. -/
theorem nodeSide_of_eq_zero {z : ℝ × ℝ} (hz : z.1 = 0) : nodeSide z = halfPlane := if_pos hz

/-- At any other point it is the plane. -/
theorem nodeSide_of_ne_zero {z : ℝ × ℝ} (hz : z.1 ≠ 0) : nodeSide z = univ := if_neg hz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A root limit of the discs `F n` with a tree of bubbles of the translated readings at each of
its points, all along the whole sequence. -/
structure RootTrees (L : Set X) (e : X → W) (Ω : X → W →L[ℝ] W →L[ℝ] ℝ)
    (J₀ : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (ħ : ℝ)
    (F : ℕ → OnePoint ℂ → X) (E₀ : ℕ → ℝ) where
  /-- The limit on the half plane. -/
  limit : ℝ × ℝ → X
  /-- The limit about infinity. -/
  limitInv : ℝ × ℝ → X
  /-- The points of concentration. -/
  points : Finset (ℝ × ℝ)
  /-- The amounts there. -/
  mass : ℝ × ℝ → ℝ
  /-- It is a root limit. -/
  isRootLimit : IsRootLimit L e Ω J₀ ħ F E₀ limit limitInv points mass
  /-- The tree at each point. -/
  tree : ∀ z : points, BubbleTree L e Ω J₀ ħ (nodeSide z)
    (fun n => halfReading (F n) 1 ∘ affineMap (z : ℝ × ℝ) 1) (limit ∘ affineMap (z : ℝ × ℝ) 1)
    (mass z)

end Symplectic.GromovCompactness
