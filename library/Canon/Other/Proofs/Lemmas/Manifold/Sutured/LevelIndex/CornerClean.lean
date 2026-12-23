import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.CornerCut
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.CutLevel
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.Finite

/-!
# Clean discs at a cornered cut

The clean discs of the finitely many trivial curves of a level in position have a positive gauge,
as they miss the rim. So at all small widths they miss the seams of the cornered cut.

## Main results

* `Canon.Sutured.Piece.IsLevelPosition.exists_trivial_clean_cornerCut`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece.IsLevelPosition

variable {N : Type} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {P : Piece N} {φ : N → ℂ} {z : N → ℝ} {r c : ℝ}

/-- At all small widths a trivial curve of the level bounds a disc in the edge free of sutures and
seams. -/
theorem exists_trivial_clean_cornerCut (hpos : P.IsLevelPosition φ z r)
    (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z) (hφ : P.IsSheet φ) (hc : 0 < c) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, ∀ K ∈ P.pattern.curves (z ⁻¹' {r}), P.pattern.IsTrivial K →
      ∃ f : ℂ → N, IsDiscMap f ∧ MapsTo f (closedBall 0 1)
        (P.edge \ (P.sutures ∪ seam P.pattern (P.cornerCut φ c ε))) ∧ f '' sphere 0 1 = K := by
  have hfin : {K ∈ P.pattern.curves (z ⁻¹' {r}) | P.pattern.IsTrivial K}.Finite :=
    (hpos.level.finite_levelCurves hz).subset fun _ h => h.1
  choose f hf hfE hfK using hpos.trivial_clean
  have := hfin.to_subtype
  set A : Set N := ⋃ K : {K ∈ P.pattern.curves (z ⁻¹' {r}) | P.pattern.IsTrivial K},
    f K.1 K.2.1 K.2.2 '' closedBall 0 1
  have hA : IsCompact A := isCompact_iUnion fun K =>
    (isCompact_closedBall 0 1).image_of_continuousOn (hf K.1 K.2.1 K.2.2).continuousOn
  obtain ⟨m, hm, hmA⟩ := hA.exists_forall_le' (f := cutGauge φ) (a := 0)
    (Complex.continuous_normSq.comp (hφ.contMDiff.continuous.sub continuous_const)).continuousOn
    fun x hx => by
      obtain ⟨⟨K, hK⟩, w, hw, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨he, hr⟩ := hfE K hK.1 hK.2 hw
      exact Complex.normSq_pos.2 (sub_ne_zero.2 fun h => hr (Or.inr ⟨he, h⟩))
  refine ⟨m * c / 2, by positivity, fun ε hε K hK ht => ⟨f K hK ht, hf K hK ht, fun w hw => ?_,
    hfK K hK ht⟩⟩
  obtain ⟨he, hr⟩ := hfE K hK ht hw
  refine ⟨he, fun h => ?_⟩
  rcases h with h | ⟨-, h⟩
  · exact hr (Or.inl h)
  have hg : cutGauge φ (f K hK ht w) * max (P.height (f K hK ht w)) c = ε :=
    (cornerCut_inter_side.subset h).2
  rw [show P.height (f K hK ht w) = 0 from he, max_eq_right hc.le] at hg
  have h' : m * c ≤ ε := hg ▸ mul_le_mul_of_nonneg_right
    (hmA _ (mem_iUnion.2 ⟨⟨K, hK, ht⟩, mem_image_of_mem _ hw⟩)) hc.le
  linarith [hε.2, mul_pos hm hc]

end Canon.Sutured.Piece.IsLevelPosition

end
