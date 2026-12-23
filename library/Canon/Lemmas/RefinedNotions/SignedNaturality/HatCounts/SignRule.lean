/-
Signs of the rigid discs and triangles of families of circles on a surface.
-/
import Canon.Lemmas.FloerTheory.SignedRectangles.Configurations
import Canon.Lemmas.FloerAnalysis.SURG.Plus.WeightedSums
import Canon.Lemmas.FloerAnalysis.TRI.Assembly.Core

/-!
# Sign rules

A sign rule on a surface gives each rigid disc of two families of circles and each rigid triangle of
three families an integer, and each common point of the tori of two families a parity.  On a
multi-diagram it makes the matrices of the discs and of the triangles that avoid the basepoint.

## Main definitions

* `RefinedNotions.SignedNaturality.SignRule`: signs of discs and triangles.
* `RefinedNotions.SignedNaturality.SignRule.discCount`: the numbers of discs that avoid a point.
* `RefinedNotions.SignedNaturality.SignRule.discs`, `RefinedNotions.SignedNaturality.SignRule.triangles`:
  the numbers of those that avoid the basepoint.
-/

open Set HeegaardFloer FloerAnalysis
open FloerTheory.SignedRectangles (levelCount)
open FloerAnalysis.Degeneration (Gen Disc)
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- Signs of the rigid discs and triangles of the families of `d` circles on a surface, and parities
of the common points of their tori. -/
structure SignRule (S : Type*) [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] (d : ℕ) where
  /-- The parity of a common point. -/
  parity (a b : Fin d → Circle → S) : Gen a b → ZMod 2
  /-- The sign of a rigid disc. -/
  disc {a b : Fin d → Circle → S}
    {P : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} {x x' : Gen a b} :
    Disc a b P x x' → ℤ
  /-- The sign of a rigid triangle. -/
  triangle {a b c : Fin d → Circle → S}
    {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} {x : Gen a b}
    {y : Gen b c} {v : Gen a c} : Weighted.Triangle a b c K x y v → ℤ

namespace SignRule

/-- The signed number of the rigid discs from `x` to `x'` that avoid the point `w`. -/
def discCount {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
    {d : ℕ} (σ : SignRule S d) (w : S) {a b : Fin d → Circle → S}
    (P : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) (x x' : Gen a b) : ℤ :=
  levelCount (fun t : Disc a b P x x' => σ.disc t)
    (fun t => IsClassMultiplicity (range ∘ a) (range ∘ b) w t.1.1) 0

variable {N : ℕ} {D : MultiDiagram N} (σ : SignRule D.Surface D.d) (m : Fin D.k) {i j l : Fin N}

/-- The signed number of the rigid discs from `x` to `x'` that avoid the basepoint. -/
def discs (P : D.PathOn) (x x' : D.Generator i j) : ℤ :=
  σ.discCount (D.w m) P x x'

/-- The signed number of the rigid triangles at `x`, `y` and `v` that avoid the basepoint. -/
def triangles (K : D.FamilyOn) (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l) :
    ℤ :=
  levelCount (fun t : Weighted.Triangle (D.curve i) (D.curve j) (D.curve l) K x y v =>
    σ.triangle t) (fun t => IsTriangleMultiplicity (D.w m) t.1.1) 0

end SignRule

end RefinedNotions.SignedNaturality
