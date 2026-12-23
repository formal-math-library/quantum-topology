import Canon.Other.Proofs.Knot.Sphere.Basic
import Canon.Other.Proofs.Knot.Unknot
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Concordance of knots

Two oriented knots are concordant when an annulus joins them, neatly and smoothly embedded in
`S³ × [0, 1]`.
-/

noncomputable section

open scoped ContDiff

namespace Canon

/-- A smooth concordance from the oriented knot `K` to `K'`: a smooth map of the strip, of period
one in the first variable, that embeds the annulus `S¹ × [0, 1]` in `S³ × [0, 1]`, with interior
in the interior, transverse to both ends, and equal to the two knots there, directions included.

-/
structure Concordance (K K' : Knot) where
  /-- The annulus, as a map of the strip into `ℝ⁴ × ℝ`. -/
  toFun : ℝ × ℝ → EuclideanSpace ℝ (Fin 4) × ℝ
  smooth : ContDiff ℝ ∞ toFun
  periodic : ∀ s t, toFun (s + 1, t) = toFun (s, t)
  mem_cylinder : ∀ s, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    ‖(toFun (s, t)).1‖ = 1 ∧ (toFun (s, t)).2 ∈ Set.Icc (0 : ℝ) 1
  mem_interior : ∀ s, ∀ t ∈ Set.Ioo (0 : ℝ) 1, (toFun (s, t)).2 ∈ Set.Ioo (0 : ℝ) 1
  map_zero : ∀ i s, toFun (s, 0) = ((toSphereThree (K.1.curve i s)).1, 0)
  map_one : ∀ i s, toFun (s, 1) = ((toSphereThree (K'.1.curve i s)).1, 1)
  eq_imp : ∀ s s', ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ t' ∈ Set.Icc (0 : ℝ) 1,
    toFun (s, t) = toFun (s', t') → t = t' ∧ ∃ k : ℤ, s' = s + k
  immersion : ∀ s, ∀ t ∈ Set.Icc (0 : ℝ) 1, Function.Injective (fderiv ℝ toFun (s, t))
  transverse_zero : ∀ s, 0 < deriv (fun t => (toFun (s, t)).2) 0
  transverse_one : ∀ s, 0 < deriv (fun t => (toFun (s, t)).2) 1

namespace Knot

/-- Two oriented knots are concordant when some smooth concordance joins them.

-/
def IsConcordant (K K' : Knot) : Prop := Nonempty (Concordance K K')

end Knot

end Canon
