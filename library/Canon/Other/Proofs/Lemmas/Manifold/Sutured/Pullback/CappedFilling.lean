import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Filling.Invariance
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Normal.Moved
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.MovedSheet
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.StraightCapped
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.StraightChildren
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.StraightFilling
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.TurnedSheet

/-!
# A filling has a capped sheet

The sheet of a piece moved and capped over the handles of a filling. The children of the capped
sheet of small width are fillings of children of the piece.

## Main results

* `Canon.Sutured.IsFilling.exists_cappedSheet`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N M : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
variable {ι : N → M} {γ : ℝ → M} {P : Piece N} {φ : N → ℂ} {Q : Piece M}

omit [SigmaCompactSpace M] in
/-- A filling has a capped sheet over a moved sheet, and the children of the capped sheet of
small width fill children of the piece. -/
theorem IsFilling.exists_cappedSheet {ε : ℝ} (hQ : IsFilling ι γ P Q)
    (hφ : P.IsSheet φ) (hb : P.HasBandRim φ) (hε : P.IsAdmissibleWidth φ ε) :
    ∃ (P₁ : Piece N) (φ₁ : N → ℂ) (Q₁ : Piece M) (ψ : M → ℂ) (ε₁ : ℝ),
      Piece.HasSameSets P P₁ ∧ P₁.IsSheet φ₁ ∧ P₁.HasBandRim φ₁ ∧
      (P.MeetsEdge φ → P₁.MeetsEdge φ₁) ∧ (P.IsNormal φ → P₁.IsNormal φ₁) ∧
      (IsProductSheet P φ → IsProductSheet P₁ φ₁) ∧ IsCappedSheet ι γ P₁ φ₁ Q₁ ψ ∧
      Q₁.side = Q.side ∧
      (∀ x ∈ Q.edge, (0 < Q₁.sign x ↔ 0 < Q.sign x) ∧ (Q₁.sign x = 0 ↔ Q.sign x = 0)) ∧
      Q₁.IsAdmissibleWidth ψ ε₁ ∧
      ∀ δ ∈ Ioc 0 ε₁, ∀ Q', Q₁.IsChildOfWidth ψ δ Q' →
        ∃ (P' : Piece N) (ι' : N → M), P.IsChildOfWidth φ ε P' ∧ IsFilling ι' γ P' Q' := by
  obtain ⟨φ₁, Ψ, e, τ, θ, ρ, hρ, hmoved, hΨ, hrim, hgerm, hch, hconst, hdisj, hcov, hpar⟩ :=
    hQ.exists_levelSheet hφ hb
  obtain ⟨P₁, Q₁, ψ, hsets, hb₁, hcap, hside, hsign⟩ :=
    hQ.exists_straightCap hmoved.isSheet hρ hch hconst hdisj hcov hpar
  have hmoved₁ : P.IsMovedSheet φ P₁ φ₁ := hmoved.trans (Piece.IsMovedSheet.of_path hsets
    (Piece.IsSheetPath.const hmoved.isSheet) (F := 0) continuousOn_const fun x _ => by simp)
  obtain ⟨ε₁, hε₁, hchild⟩ := hcap.exists_children
  refine ⟨P₁, φ₁, Q₁, ψ, ε₁, hsets, hmoved₁.isSheet, hb₁, hmoved₁.meetsEdge, fun hn =>
    hn.of_diffeomorph hφ (hΨ.symm.trans hsets) hmoved₁.isSheet hb₁ ?_ fun y hy hny => ?_,
    hmoved₁.isProductSheet, hcap.isCappedSheet, hside, hsign, hε₁, fun δ hδ Q' hQ' => ?_⟩
  · simp only [hsets.rim_eq, hsets.isParallelToFilled_iff]
    exact hrim
  · rw [hsets.rim_eq] at hy
    exact hgerm y hy fun h => hny (hsets.isParallelToFilled_iff.2 h)
  · obtain ⟨P'', hP'', hfill⟩ := hchild δ hδ Q' hQ'
    obtain ⟨d, P', hP', hsets'⟩ := hmoved₁.exists_child P'' ⟨δ, hP''⟩ ε hε
    exact ⟨P', ι ∘ d, hP', (hfill.comap d).hasSameSets hsets'⟩

end Canon.Sutured

end
