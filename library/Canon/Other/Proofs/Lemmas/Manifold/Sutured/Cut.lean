import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece
import Mathlib.Analysis.Complex.Basic

/-!
# A sutured piece cut along a sheet

A sheet is given by a smooth map `φ` to the plane with values on the unit circle over the piece: it
is `φ = 1` there, transversal to the edge and to the sutures. The cut is made without corners: the
children are the components of `ε ≤ |φ - 1|² height` for small `ε`, with the suture function
`|φ - 1|² sign - height · Im φ`. So the copy of the sheet seen from `Im φ < 0` lies in `R₊` and
the other copy in `R₋`.

A suture of a child is filled when, followed to `ε = 0`, it ends on a filled suture or on a
boundary circle of the sheet that is parallel to one.

## Main definitions

* `Canon.Sutured.Piece.IsSheet`, `Canon.Sutured.Piece.MeetsEdge`
* `Canon.Sutured.Piece.IsAdmissibleWidth`
* `Canon.Sutured.Piece.IsChildOfWidth`, `Canon.Sutured.Piece.IsChild`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable (P : Piece N)

/-- A map to the plane whose value one cuts out a properly embedded sheet that crosses the edge and
the sutures transversally and misses the filled sutures. -/
structure IsSheet (φ : N → ℂ) : Prop where
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ
  norm_eq_one : ∀ x, 0 ≤ P.height x → ‖φ x‖ = 1
  regular : ∀ x, 0 ≤ P.height x → φ x = 1 →
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x ≠ 0
  transverse : ∀ x, P.height x = 0 → φ x = 1 →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, (φ y).im)) x)
  transverse_sutures : ∀ x, P.height x = 0 → P.sign x = 0 → φ x = 1 →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun y => (P.height y, P.sign y, (φ y).im)) x)
  ne_one_of_filled : ∀ x ∈ P.filled, φ x ≠ 1

variable (φ : N → ℂ)

/-- The sheet. -/
def sheet : Set N := {x | 0 ≤ P.height x ∧ φ x = 1}

/-- The boundary of the sheet. -/
def rim : Set N := {x | P.height x = 0 ∧ φ x = 1}

/-- Every component of the sheet meets the edge. -/
def MeetsEdge (φ : N → ℂ) : Prop :=
  ∀ x ∈ P.sheet φ, (connectedComponentIn (P.sheet φ) x ∩ P.edge).Nonempty

/-- The squared distance of the value from one. -/
def cutGauge (x : N) : ℝ := Complex.normSq (φ x - 1)

/-- The height of the rounded cut of width `ε`. -/
def cutHeight (ε : ℝ) (x : N) : ℝ := cutGauge φ x * P.height x - ε

/-- The suture function of the rounded cut. -/
def cutSign (x : N) : ℝ := cutGauge φ x * P.sign x - P.height x * (φ x).im

/-- All cuts of width at most `ε` are compact sides with transversal sutures. -/
def IsAdmissibleWidth (ε : ℝ) : Prop :=
  0 < ε ∧ ∀ δ ∈ Ioc 0 ε, Chartwise.IsCompactSide (P.cutHeight φ δ) ∧
    ∀ x, P.cutHeight φ δ x = 0 → P.cutSign φ x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
        (fun y => (P.cutHeight φ δ y, P.cutSign φ y)) x)

/-- A boundary circle of the sheet that cobounds, in `R₊` or in `R₋`, an annulus with a filled
suture. -/
def IsParallelToFilled (x : N) : Prop :=
  x ∈ P.rim φ ∧ ∃ c : Circle × ℝ → N, ContinuousOn c (univ ×ˢ Icc 0 1) ∧
    InjOn c (univ ×ˢ Icc 0 1) ∧ MapsTo c (univ ×ˢ Icc 0 1) P.edge ∧
    c '' (univ ×ˢ {0}) = connectedComponentIn (P.rim φ) x ∧
    (∀ z, c (z, 1) ∈ P.filled) ∧ ∀ z, ∀ t ∈ Ico (0 : ℝ) 1, P.sign (c (z, t)) ≠ 0

/-- The surface swept by the sutures of the cuts of width at most `ε`. -/
def sutureFilm (ε : ℝ) : Set N :=
  {x | cutGauge φ x * P.height x ∈ Ioc 0 ε ∧ P.cutSign φ x = 0}

/-- `P'` is a component of `P` cut along the sheet with the admissible width `ε`. -/
def IsChildOfWidth (ε : ℝ) (P' : Piece N) : Prop :=
  P.IsAdmissibleWidth φ ε ∧
    (∃ x₀ ∈ {x | 0 ≤ P.cutHeight φ ε x},
      P'.side = connectedComponentIn {x | 0 ≤ P.cutHeight φ ε x} x₀) ∧
    (∃ U, IsOpen U ∧ P'.side ⊆ U ∧ EqOn P'.height (P.cutHeight φ ε) U) ∧
    (∀ x ∈ P'.edge, (0 < P'.sign x ↔ 0 < P.cutSign φ x) ∧
      (P'.sign x = 0 ↔ P.cutSign φ x = 0)) ∧
    ∀ x ∈ P'.sutures, x ∈ P'.filled ↔
      ∃ y ∈ closure (connectedComponentIn (P.sutureFilm φ ε) x),
        y ∈ P.filled ∨ P.IsParallelToFilled φ y

/-- `P'` is a component of `P` cut along the sheet with some admissible width. -/
def IsChild (P' : Piece N) : Prop :=
  ∃ ε, P.IsChildOfWidth φ ε P'

end Canon.Sutured.Piece

end
