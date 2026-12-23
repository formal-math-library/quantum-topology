import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Crossed.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.Data

/-!
# Witnesses below the top arcs of slides

A witness of a ray is a two sided set that starts in the gap below its top level; a planar one lies
in the copy of the part of the base square under the top arc. A core with a planar witness is
good: after the slide no piece beside its screen is negative.

## Main definitions

* `Canon.Sutured.Frame.Slides.topArc`, `Canon.Sutured.Frame.Slides.belowTop`,
  `Canon.Sutured.Frame.Slides.baseSquare`
* `Canon.Sutured.Frame.Slides.HasWitness`, `Canon.Sutured.Frame.Slides.HasPlanarWitness`
* `Canon.Sutured.Frame.Slides.HasSuturesBelowLevels`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable {O : Set N} {P : Piece N}

namespace Frame.Slides

variable {F : Frame O P} {φ : N → ℂ} (S : F.Slides φ)

/-- The top arc of the ray of slope `m`. -/
def topArc (b : S.Index) (m : ℝ) : Set N :=
  connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1})
    (S.chart b ((-2 * m : ℝ) + 2 * Complex.I, S.top b))

/-- The part of the disc of a ray under its top arc. -/
def belowTop (b : S.Index) (m : ℝ) : Set N :=
  let D := connectedComponentIn (discSet P F.core F.disc)
    (S.chart b ((-2 * m : ℝ) + 2 * Complex.I, S.top b))
  D \ (S.topArc b m ∪ connectedComponentIn (D \ S.topArc b m)
    (S.chart b ((-2 * m : ℝ) + 2 * Complex.I, 3 / 4)))

/-- A two sided set of the sheet of `ψ` relative to `T` in `X` starts on the ray of slope `m` in
the gap below the top level. -/
def HasWitness (ψ : N → ℂ) (X T : Set N) (b : S.Index) (m : ℝ) : Prop :=
  ∃ V ⊆ X, P.IsTwoSided ψ T V ∧ ∃ x ∈ Ico 0 (S.top b),
    (∀ l ∈ S.levels b, l < S.top b → l < x) ∧ S.point b m (5 / 2, x) ∈ V

/-- Below each arc at a level that reaches the edge lies a suture. -/
def HasSuturesBelowLevels : Prop :=
  ∀ b, ∀ m ∈ S.slopes b, ∀ l ∈ S.levels b,
    let A := connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1})
      (S.chart b ((-2 * m : ℝ) + 2 * Complex.I, l))
    (A ∩ P.edge).Nonempty →
      (connectedComponentIn (discSet P F.core F.disc \ A)
        (S.chart b ((-2 * m : ℝ) + 2 * Complex.I, 0)) ∩ P.sutures).Nonempty

/-- The copy in the box of the square of the base under its top arc. -/
def baseSquare (b : S.Index) : Set N :=
  S.chart b '' {p ∈ slideBox (S.len b) | p.1.im = 0 ∧ p.1.re ∈ Icc 1 (S.reach b) ∧
    p.2 ∈ Icc 0 (S.arc b p.1.re)}

/-- A two sided set relative to the copy of the top arc, in the copy of the square of the base
under it, starts just below the top and crosses only arcs that come to the edge there. -/
def HasPlanarWitness (b : S.Index) : Prop :=
  ∃ V ⊆ S.baseSquare b, P.IsTwoSided φ (S.chart b '' {p | p.1.im = 0 ∧
      p.1.re ∈ Icc 1 (S.reach b) ∧ p.2 = S.arc b p.1.re}) V ∧
    (∀ z ∈ V, φ z = 1 →
      (connectedComponentIn (S.baseSquare b ∩ φ ⁻¹' {1}) z ∩ P.edge).Nonempty) ∧
    ∃ x ∈ Ico 0 (S.top b), (∀ l ∈ S.levels b, l < S.top b → l < x) ∧ S.chart b (1, x) ∈ V

end Frame.Slides

end Canon.Sutured

end
