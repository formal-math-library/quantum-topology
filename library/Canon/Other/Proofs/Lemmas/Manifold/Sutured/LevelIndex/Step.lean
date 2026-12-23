import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.CornerCollar
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.CornerLevel
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.CutStep
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.Finite
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.OuterDiscs
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.Position
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.Rounding.Children

/-!
# The step of the index along a sheet

At a level in position the thin cornered cut is a cut level, whose outer pattern rounds to the
children and whose collar has non-negative index. So at all small widths the level is regular in
the children and their indices add up to no more than that of the piece.

Original argument: the step lemma in the level argument for the genus bound in zero surgery.

## Main results

* `Canon.Sutured.Piece.exists_sum_levelIndex_children_le`
-/

noncomputable section

open Set Metric Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {P : Piece N} {φ : N → ℂ} {z : N → ℝ} {r : ℝ}

/-- The step: at all small widths the level is regular in the children and the indices of the
children add up to no more than that of the piece. -/
theorem exists_sum_levelIndex_children_le (hN : IsOrientableManifold 3 N)
    (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z)
    (hsphere : Nonempty ((z ⁻¹' {r} : Set N) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hout : ¬ z ⁻¹' {r} ⊆ P.side) (hφ : P.IsSheet φ) (hpos : P.IsLevelPosition φ z r)
    (hrim : NoTrivialCircle (P.edge \ P.filled) (P.rim φ))
    (hdisc : ∀ x ∈ P.sheet φ,
      Nonempty (connectedComponentIn (P.sheet φ) x ≃ₜ closedBall (0 : ℂ) 1) →
        (connectedComponentIn (P.sheet φ) x ∩ P.sutures).Nonempty)
    (htaut : ∀ P', P.IsChild φ P' → P'.IsTaut) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, ∀ {n : ℕ} (Q : Fin n → Piece N),
      (∀ i, P.IsChildOfWidth φ ε (Q i)) → Pairwise (Disjoint on fun i => (Q i).side) →
      ⋃ i, (Q i).side = {x | 0 ≤ P.cutHeight φ ε x} →
      (∀ i, (Q i).IsRegularLevel z r) ∧ ∑ i, (Q i).levelIndex z r ≤ P.levelIndex z r := by
  obtain ⟨C, hC⟩ := hpos.exists_collar hz hφ
  obtain ⟨B⟩ := C.nonempty_bounds hφ
  obtain ⟨c, hc, hthin⟩ := B.exists_isThin
  obtain ⟨ε₁, hε₁, hthin⟩ := hthin c ⟨hc, le_rfl⟩
  obtain ⟨ε₂, hε₂, hcut⟩ :=
    hpos.exists_isCutLevel hz hsphere hout hφ hrim hdisc hC hε₁ hthin
  obtain ⟨ε₃, hε₃, hreg⟩ := hpos.exists_isRegularLevel_children hz hφ
  refine ⟨min ε₁ (min ε₂ ε₃), lt_min hε₁ (lt_min hε₂ hε₃), fun ε hε n Q hQ hd hcover => ?_⟩
  simp only [mem_Ioc, le_min_iff] at hε
  obtain ⟨hε0, he₁, he₂, he₃⟩ := hε
  have hl : ∀ i, (Q i).IsRegularLevel z r := fun i => hreg ε ⟨hε0, he₃⟩ (Q i) (hQ i)
  have hB := hthin ε ⟨hε0, he₁⟩
  obtain ⟨f, g, hT⟩ := hB.exists_isTransport_children hφ hC
    (fun δ hδ => hthin δ ⟨hδ.1, hδ.2.trans he₁⟩) Q hQ hcover
  have hq := hcut ε ⟨hε0, he₂⟩
    (outerDiscsClean_of_isTransport hN (fun i => htaut _ ⟨ε, hQ i⟩) hd hT)
  refine ⟨hl, ?_⟩
  have h1 : ∑ i, (Q i).levelIndex z r = (P.cornerCut φ c ε false).index (z ⁻¹' {r}) :=
    ((Pattern.index_iUnion (isSum_iUnion Q hd) (fun i => (hl i).finite_essentialCurves hz)
      (fun i => (hl i).finite_keptFaces hz)).symm.trans hT.index_eq.symm)
  have h2 := hB.index_collar_nonneg hφ hq
  have h3 := hq.index_add_index_le
  rw [h1]
  show _ ≤ P.pattern.index (z ⁻¹' {r})
  linarith

end Canon.Sutured.Piece

end
