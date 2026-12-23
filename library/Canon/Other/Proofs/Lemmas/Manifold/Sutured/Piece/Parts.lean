import Canon.Other.Proofs.Lemmas.Manifold.Regular.Pair
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Basic

/-!
# The parts of the edge of a piece

Both parts of the edge are surfaces with boundary, the sutures.

## Main results

* `Canon.Sutured.Piece.isTopologicalManifoldWithBoundary_rPlus`
* `Canon.Sutured.Piece.isTopologicalManifoldWithBoundary_rMinus`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] (P : Piece N)

/-- `R₊` is a surface with the sutures as boundary. -/
theorem isTopologicalManifoldWithBoundary_rPlus :
    IsTopologicalManifoldWithBoundary 2 P.rPlus ∧
      manifoldBoundary 2 P.rPlus = {x : P.rPlus | (x : N) ∈ P.sutures} := by
  obtain ⟨h₁, h₂⟩ := isTopologicalManifoldWithBoundary_halfLevel P.isCompactSide.contMDiff
    P.contMDiff_sign P.isCompactSide.regular fun x h h' =>
      P.transverse x h (by rw [h', abs_zero]; exact zero_le_one)
  refine ⟨h₁, h₂.trans ?_⟩
  ext x
  exact ⟨fun h => ⟨x.2.1, h⟩, fun h => h.2⟩

/-- `R₋` is a surface with the sutures as boundary. -/
theorem isTopologicalManifoldWithBoundary_rMinus :
    IsTopologicalManifoldWithBoundary 2 P.rMinus ∧
      manifoldBoundary 2 P.rMinus = {x : P.rMinus | (x : N) ∈ P.sutures} := by
  have htr : ∀ x, P.height x = 0 → -P.sign x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, -P.sign y)) x) := by
    intro x h h'
    let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, P.sign y)) x :=
      ((P.isCompactSide.contMDiff.prodMk_space P.contMDiff_sign) x).mdifferentiableAt (by simp)
    have hc : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, -P.sign y)) x
        (L.comp (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, P.sign y)) x)) :=
      HasMFDerivAt.comp x (g := L) L.hasFDerivAt.hasMFDerivAt hd.hasMFDerivAt
    rw [hc.mfderiv]
    exact Surjective.comp (g := L) (fun v => ⟨(v.1, -v.2), by simp [L]⟩)
      (P.transverse x h (by rw [neg_eq_zero.1 h', abs_zero]; exact zero_le_one))
  obtain ⟨h₁, h₂⟩ := isTopologicalManifoldWithBoundary_halfLevel P.isCompactSide.contMDiff
    P.contMDiff_sign.neg P.isCompactSide.regular htr
  rw [show P.rMinus = {x | P.height x = 0 ∧ 0 ≤ -P.sign x} by ext; simp [rMinus]]
  refine ⟨h₁, h₂.trans ?_⟩
  ext x
  exact ⟨fun h => ⟨x.2.1, neg_eq_zero.1 h⟩, fun h => neg_eq_zero.2 h.2⟩

end Canon.Sutured.Piece

end
