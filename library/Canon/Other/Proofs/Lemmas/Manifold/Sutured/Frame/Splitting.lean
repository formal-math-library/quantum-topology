import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CutRetreat
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Basic

/-!
# Splittings of a piece along discs

A disc system of a piece is a map of unit modulus whose ones in the side are discs with rims in the
edge. What it leaves of the open piece is read against the cores of a frame: a part is free of
stages, or its compact sets are moved into a core by a diffeomorphism homotopic to the identity in
the piece. A cut sorts the parts when each is free, or lies at a core and either some class that
is not zero on the core dies on it or it is the only part kept at this core and all its classes
come from the piece.

## Main definitions

* `Canon.Chartwise.IsDiscCut`: a compact side shrunk and cut along a meridian disc.
* `Canon.Sutured.Piece.IsDiscSystem`, `Canon.Sutured.Piece.IsDiscSystem.IsTransversal`
* `Canon.Sutured.Piece.IsStageFree`, `Canon.Sutured.Piece.CutsOffPart`
* `Canon.Sutured.Frame.MovesInto`, `Canon.Sutured.Frame.Splits`
* `Canon.Sutured.Frame.IsLoweredOn`, `Canon.Sutured.Frame.Sorts`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The side `0 ≤ h₁` is the side `0 ≤ h` lowered by a small `ε` and cut along a meridian disc of
it, and a diffeomorphism carries the lowered side to the side. -/
def Chartwise.IsDiscCut (h h₁ : N → ℝ) : Prop :=
  ∃ (ε : ℝ) (e : OpenPartialHomeomorph (ℂ × ℝ) N) (τ : ℝ), 0 < ε ∧
    Chartwise.IsShrinkHeight h ε ∧
    (∃ Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N,
      ∀ x, (0 < h (Φ x) ↔ 0 < h x - ε) ∧ (h (Φ x) = 0 ↔ h x - ε = 0)) ∧
    Chartwise.IsCompactSide (fun x => h x - ε) ∧
    Chartwise.IsMeridianChart (fun x => h x - ε) e ∧
    Chartwise.IsHandleCut (fun x => h x - ε) e τ h₁

namespace Sutured

variable {O : Set N} {P : Piece N}

/-- The ones of `ψ` in the side are discs, transversal to the edge. -/
structure Piece.IsDiscSystem (P : Piece N) (ψ : N → ℂ) : Prop where
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ ψ
  norm_eq_one : ∀ x ∈ P.side, ‖ψ x‖ = 1
  regular : ∀ x ∈ P.sheet ψ, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (ψ y).im) x ≠ 0
  transverse_edge : ∀ x ∈ P.sheet ψ, P.height x = 0 →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, (ψ y).im)) x)
  isDisc : ∀ x ∈ P.sheet ψ,
    Nonempty (connectedComponentIn (P.sheet ψ) x ≃ₜ closedBall (0 : ℂ) 1)

/-- The discs in a piece are the ones of the map outside no cores. -/
theorem Piece.sheet_eq_discSet (P : Piece N) (ψ : N → ℂ) :
    P.sheet ψ = discSet P (fun i : Fin 0 => i.elim0) ψ := by
  ext x
  simp [Piece.sheet, discSet, offCores]

/-- The sheet of `φ` crosses the discs of `ψ` transversally, in arcs with ends on the edge. -/
structure Piece.IsDiscSystem.IsTransversal (P : Piece N) (ψ φ : N → ℂ) : Prop where
  transverse : ∀ x ∈ P.sheet ψ, φ x = 1 →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((φ y).im, (ψ y).im)) x)
  transverse_edge : ∀ x ∈ P.sheet ψ, P.height x = 0 → φ x = 1 →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun y => (P.height y, (φ y).im, (ψ y).im)) x)
  /-- No circle of the sheet lies in a disc. -/
  arcs : ∀ x ∈ P.sheet ψ, φ x = 1 →
    (connectedComponentIn (P.sheet ψ ∩ φ ⁻¹' {1}) x ∩ P.edge).Nonempty

/-- No stage lies in `V` into which discs retreat from the side of the piece. -/
def Piece.IsStageFree (P : Piece N) (V : Set N) : Prop :=
  ∀ k : N → ℝ, Chartwise.IsStage {x | 0 ≤ k x} k → {x | 0 ≤ k x} ⊆ V →
    ¬ Chartwise.DiscsRetreat P.side {x | 0 ≤ k x}

/-- `g` cuts the part `0 < g` off the open piece along whole discs of `ψ`. The edge of the closed
part is connected and discs of the piece retreat into it. -/
structure Piece.CutsOffPart (P : Piece N) (ψ : N → ℂ) (g : N → ℝ) : Prop where
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g
  regular : ∀ x, g x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x ≠ 0
  transverse_edge : ∀ x, P.height x = 0 → g x = 0 →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, g y)) x)
  eq_one : ∀ x ∈ P.side, g x = 0 → ψ x = 1
  ne_one : ∀ x, 0 < P.height x → 0 < g x → ψ x ≠ 1
  eq_zero_component : ∀ x ∈ P.side, g x = 0 →
    ∀ y ∈ connectedComponentIn (P.sheet ψ) x, g y = 0
  isConnected_edge : IsConnected {x | min (P.height x) (g x) = 0}
  discsRetreat : Chartwise.DiscsRetreat P.side {x | min (P.height x) (g x) = 0}

namespace Frame

variable (F : Frame O P)

/-- Compact sets of `V` go into the part of the core `i` in the open piece by diffeomorphisms
that are homotopic to the identity in the side. -/
def MovesInto (i : Fin F.card) (V : Set N) : Prop :=
  ∀ K ⊆ V, IsCompact K → ∃ (G : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (H : ℝ × N → N),
    G '' K ⊆ {x | 0 < P.height x ∧ 0 < F.core i x} ∧
    ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ P.side) ∧ MapsTo H (Icc (0 : ℝ) 1 ×ˢ P.side) P.side ∧
    ∀ x ∈ P.side, H (0, x) = x ∧ H (1, x) = G x

/-- The discs of `ψ` miss the cores, and each part they leave of the open piece is free of stages
and off the cores, or is cut off by a function, moves into one core and holds it and no other. -/
def Splits (ψ : N → ℂ) : Prop :=
  (∀ i x, 0 ≤ P.height x → 0 ≤ F.core i x → ψ x ≠ 1) ∧
    ∀ x, 0 < P.height x → ψ x ≠ 1 →
      let V := connectedComponentIn {y | 0 < P.height y ∧ ψ y ≠ 1} x
      (P.IsStageFree V ∧ ∀ i, Disjoint V {y | 0 ≤ F.core i y}) ∨
        ∃ i, F.MovesInto i V ∧ {y | 0 < P.height y ∧ 0 ≤ F.core i y} ⊆ V ∧
          (∀ j, j ≠ i → Disjoint V {y | 0 ≤ F.core j y}) ∧
          ∃ g : N → ℝ, P.CutsOffPart ψ g ∧ V = {y | 0 < P.height y ∧ 0 < g y}

/-- A class of the piece that is not zero on the core `i` dies on `X`. -/
def IsLoweredOn (i : Fin F.card) (X : Set N) : Prop :=
  ∃ g : N → Circle, ContinuousOn g P.side ∧ HasLiftOn g X ∧
    ¬ HasLiftOn g {x | 0 ≤ P.height x ∧ 0 ≤ F.core i x}

/-- The cut of `φ` of width `ε` off the discs of `ψ` is sorted at the cores: each component is
free of stages, or lies at a core at which nothing is kept and is lowered there, or is what is kept
at a core and has only classes of the piece. At some core nothing is kept. -/
def Sorts (φ ψ : N → ℂ) (ε : ℝ) : Prop :=
  ∃ keep : Fin F.card → Set N, (∃ i, keep i = ∅) ∧
    ∀ x ∈ {y | 0 ≤ P.cutHeight φ ε y ∧ ψ y ≠ 1},
      let C := connectedComponentIn {y | 0 ≤ P.cutHeight φ ε y ∧ ψ y ≠ 1} x
      P.IsStageFree C ∨ ∃ i, F.MovesInto i C ∧ (keep i = ∅ ∧ F.IsLoweredOn i C ∨
        keep i = C ∧ ∀ g : N → Circle, ContinuousOn g C → ∀ X ⊆ C, IsCompact X →
          ∃ G : N → Circle, ContinuousOn G P.side ∧ HasLiftOn (fun y => G y / g y) X)

end Frame

end Sutured

end Canon

end
