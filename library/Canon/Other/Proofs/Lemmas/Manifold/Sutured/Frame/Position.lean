import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Basic

/-!
# Frames in position for a sheet

A frame is in position for a sheet when the sheet misses the cores, is transversal to the discs off
the sutures, meets them in arcs with ends on the edge, and the pieces into which the cuts of small
width divide the discs cross the new sutures at least twice unless they reach a core.

## Main definitions

* `Canon.Sutured.Frame.IsTransversal`, `Canon.Sutured.Frame.IsPositioned`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable {O : Set N} {P : Piece N}

/-- The sheet of `φ` misses the cores, is transversal to the discs off the sutures and meets them
in arcs with ends on the edge. -/
structure Frame.IsTransversal (F : Frame O P) (φ : N → ℂ) : Prop where
  off_cores : ∀ i x, 0 ≤ P.height x → 0 ≤ F.core i x → φ x ≠ 1
  transverse : ∀ x ∈ discSet P F.core F.disc, φ x = 1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
    (fun y => ((φ y).im, (F.disc y).im)) x)
  transverse_edge : ∀ x ∈ discSet P F.core F.disc, P.height x = 0 → φ x = 1 →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun y => (P.height y, (φ y).im, (F.disc y).im)) x)
  off_sutures : ∀ x ∈ discSet P F.core F.disc, x ∈ P.sutures → φ x ≠ 1
  /-- No circle of the sheet lies in a disc. -/
  arcs : ∀ x ∈ discSet P F.core F.disc, φ x = 1 →
    (connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) x ∩ P.edge).Nonempty

/-- The frame is in position for the sheet of `φ`. -/
structure Frame.IsPositioned (F : Frame O P) (φ : N → ℂ) : Prop extends F.IsTransversal φ where
  /-- No piece of a disc that reaches no core has negative index. -/
  two_le_crossings : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
    ∀ x ∈ discSet P F.core F.disc ∩ {y | 0 ≤ P.cutHeight φ δ y},
      (∀ i, Disjoint (connectedComponentIn
        (discSet P F.core F.disc ∩ {y | 0 ≤ P.cutHeight φ δ y}) x) {y | F.core i y = 0}) →
      2 ≤ (connectedComponentIn (discSet P F.core F.disc ∩ {y | 0 ≤ P.cutHeight φ δ y}) x ∩
        {y | P.cutHeight φ δ y = 0 ∧ P.cutSign φ y = 0}).ncard

end Canon.Sutured

end
