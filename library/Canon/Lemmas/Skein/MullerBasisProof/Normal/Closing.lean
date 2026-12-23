/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.MullerBasisProof.Class.Within

/-!
# The normal closing

Curves and arcs of a glued space of ideal triangles are closed up in the fans by a curve system
of the closure, and this is normalised by U-turn moves in the surface: the normal system closes
curves and arcs of the surface by the same strands.

## Main statements

* `Surface.ClosurePattern.IsFanInput.exists_isClosing_normal`: the two closings.
-/

universe u t

open scoped Manifold ContDiff
open Set Skein

noncomputable section

namespace Surface.ClosurePattern

open IdealRealization

variable {F : Type u} {E : Type t} {side₀ : F → Fin 3 → E} [hs₀ : Fact (SideLeTwo side₀)]
  [Finite F] {P : ClosurePattern side₀} {n m : ℕ} {e : Fin m × Bool ≃ P.End}
  {c : Fin n → ℝ → IdealRealization side₀} {γ : Fin m → ℝ → IdealRealization side₀}

/-- **The normal closing.**  An input of fans is closed by a curve system `U`, and, unless an arc
is homotopic with fixed ends into a boundary side or a closed curve is null-homotopic in the
surface, `U` is freely homotopic curve by curve to a normal system `U'` of the closure which
closes curves and arcs of the surface by the same strands, the arcs with the same ends. -/
theorem IsFanInput.exists_isClosing_normal {hsurj : ∀ e, ∃ f k, side₀ f k = e}
    (h : P.IsFanInput hsurj c γ e)
    (harc : ¬ ∃ (k : Fin m) (b : BoundarySide side₀) (G : ℝ × ℝ → IdealRealization side₀),
      ContinuousOn G (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, G (0, x) = γ k x) ∧ (∀ x ∈ Icc (0 : ℝ) 1, G (1, x) ∈ sideSet b) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, G (u, 0) = γ k 0 ∧ G (u, 1) = γ k 1)
    (hloop : ¬ ∃ (j : Fin n) (x : IdealRealization side₀), LoopHomotopic (c j) fun _ => x) :
    ∃ (N : ℕ) (U U' : Fin N → ℝ → IdealRealization P.side)
      (β : P.StrandArc → ℝ → ModelTriangle.{u}) (c' : Fin n → ℝ → IdealRealization side₀)
      (γ' : Fin m → ℝ → IdealRealization side₀),
      P.IsClosing e c γ U β ∧ P.IsClosing e c' γ' U' β ∧
      (P.triangulation hsurj).IsNormalSystem U' ∧ (∀ i, LoopHomotopic (U i) (U' i)) ∧
      (∀ k b, γ' k (endParam b) = γ k (endParam b)) ∧ ∀ k,
        (∃ (i : Fin N) (s₀ d : ℝ), d ≠ 0 ∧
          ∀ x ∈ Icc (0 : ℝ) 1, P.incl (γ' k x) = U' i (s₀ + x * d)) ∧
        ∃ G : ℝ × ℝ → IdealRealization side₀, ContinuousOn G (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
          (∀ x ∈ Icc (0 : ℝ) 1, G (0, x) = γ k x) ∧ (∀ x ∈ Icc (0 : ℝ) 1, G (1, x) = γ' k x) ∧
          ∀ u ∈ Icc (0 : ℝ) 1, G (u, 0) = γ k 0 ∧ G (u, 1) = γ k 1 := by
  obtain ⟨A, N, U, hA, hC, hrange, hwall, -⟩ := h.exists_isClosing
  obtain ⟨U', -, -, hn, hH, -⟩ :=
    ((h.exists_normal_or_trivial hA hC.isCurveSystem hrange fun i s l hs hl =>
      hwall i s l hl (mem_wall_of_mem_fanFaces hs hl)).resolve_right fun h' => h'.elim harc hloop)
  obtain ⟨c', γ', hC', hend, hhom⟩ :=
    hC.exists_isClosing_of_loopHomotopicWithin hsurj hn.toIsCurveSystem hH
  exact ⟨N, U, U', _, c', γ', hC, hC', hn, fun i => (hH i).loopHomotopic, hend,
    hhom⟩

end Surface.ClosurePattern
