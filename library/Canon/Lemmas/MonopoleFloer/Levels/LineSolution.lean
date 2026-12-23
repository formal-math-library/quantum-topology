/-
Monopoles on cylinders whose metrics move along a path of data.
-/
import Canon.Lemmas.MonopoleFloer.Levels.Line

/-!
# Monopoles on moving cylinders

A pair on a moving cylinder is a path of pairs on the slices, and the monopole equations are
perturbed by maps of pairs on the slices, which may depend on the time.

## Main definitions

* `FurtherProofs.MonopoleKnot.DataPath.IsLineSolution`: the monopoles.
* `FurtherProofs.MonopoleKnot.DataPath.IsNearForm`: values of perturbations near those of the
  path.
* `FurtherProofs.MonopoleKnot.DataPath.slope`,
  `FurtherProofs.MonopoleKnot.DataPath.slopeNorm`: the gradient of the functional.
* `FurtherProofs.MonopoleKnot.DataPath.IsRest`: the times at which nothing changes.
-/

open Manifold MeasureTheory MonopoleFloer
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]

section Path

variable (P : DataPath Y)

/-- The pair `v` on the moving cylinder as a path of pairs on the slices. -/
def slice (v : ℝ × Y → PairSpace) : ℝ → MonopoleFloer.Field Y := ((P.datum 0).pathEquiv.symm v).2

/-- The pair `v` on the moving cylinder solves the monopole equations.  At the time `τ` the
perturbation is `p τ`. -/
structure IsLineSolution (p : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y)
    (v : ℝ × Y → PairSpace) : Prop where
  isField : P.lineSpinors.theory.IsField v
  equation_eq_zero (z : ℝ × Y) : P.lineSpinors.theory.equation 1 v z +
    (P.datum 0).pathEquiv (0, fun τ => p τ (P.slice v τ)) z = 0

end Path

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (P : DataPath Y V)

/-- The value `w` of a perturbation at the pair `x` is near that of the datum at the time `t`. -/
def IsNearForm (t : V) (ρ : ℝ) (x w : MonopoleFloer.Field Y) : Prop :=
  letI : MeasurableSpace Y := borel Y
  haveI : BorelSpace Y := ⟨rfl⟩
  fieldNorm (P.frame t) 0 (w - (P.form t, 0)) ≤
    ρ * (√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume (P.frame t)) + 1)

/-- The gradient of the functional at the time `t`, if the perturbation has the value `w`. -/
def slope (t : V) (x w : MonopoleFloer.Field Y) : MonopoleFloer.Field Y :=
  gradient (P.isLocalFrameOn t) (P.datum t).field (fun _ => w) x

/-- The norm of the gradient at the time `t`, if the perturbation has the value `w`. -/
def slopeNorm (t : V) (x w : MonopoleFloer.Field Y) : ℝ :=
  letI : MeasurableSpace Y := borel Y
  haveI : BorelSpace Y := ⟨rfl⟩
  fieldNorm (P.frame t) 0 (P.slope t x w)

/-- At the times in `I` the line `σ` rests at the time `s`, and the perturbation is the map `q`. -/
def IsRest (σ : ℝ → V) (p : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y) (s : V)
    (q : MonopoleFloer.Field Y → MonopoleFloer.Field Y) (I : Set ℝ) : Prop :=
  (letI : MeasurableSpace Y := borel Y
  haveI : BorelSpace Y := ⟨rfl⟩
  IsTame (P.datum s).isLocalFrameOn (P.datum s).field q) ∧ ∀ τ ∈ I, σ τ = s ∧ p τ = q

end FurtherProofs.MonopoleKnot.DataPath
