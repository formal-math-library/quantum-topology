/-
Gauge fixings of two pieces that do not agree at the seam.
-/
import Canon.Lemmas.StatementNotions.SeamAgreement.ImageSingularity
import Canon.Lemmas.StatementNotions.SeamAgreement.SeamComparison
import Canon.Lemmas.StatementNotions.SeamAgreement.SeamEmbedding
import Canon.Lemmas.StatementNotions.SeamAgreement.Stretched

/-!
# Gauge fixings that do not agree at a seam

A propagator with image charges at a seam determines the solid angle in the directions of the seam.
For two pieces glued along a seam there are therefore two pairs of gauge fixings that agree at the
seam, while the first of one pair and the second of the other do not.

## Main results

* `StatementNotions.exists_not_agreeAtSeam`
-/

open Set Filter Function
open scoped Manifold ContDiff Topology
open BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions

variable {m : ℕ} {P₁ P₂ P : PolarisedManifold (m + 1)}

/-- **Gauge fixings of two pieces that do not agree**, although each of the two belongs to a
pair that does. -/
theorem exists_not_agreeAtSeam (G : BoundaryGluing P₁ P₂ P) [Nonempty G.S] :
    ∃ (g₁ g₁' : GaugeFixing P₁) (g₂ g₂' : GaugeFixing P₂), AgreeAtSeam G g₁ g₂ ∧
      AgreeAtSeam G g₁' g₂' ∧ ¬AgreeAtSeam G g₁ g₂' := by
  obtain ⟨N, e, r, h⟩ := exists_hasProductShape G
  obtain ⟨e', h', hee'⟩ := h.exists_stretched
  obtain ⟨g₁, g₂, hW⟩ := h.exists_gaugeFixing
  obtain ⟨g₁', g₂', hW'⟩ := h'.exists_gaugeFixing
  refine ⟨g₁, g₁', g₂, g₂', ⟨N, e, r, h, hW⟩, ⟨N, e', r, h', hW'⟩, ?_⟩
  rintro ⟨N'', e'', r'', h'', hW''⟩
  obtain ⟨s⟩ := ‹Nonempty G.S›
  obtain ⟨-, -, -, -, -, ⟨hfold, -, -, -⟩, ⟨hjp, hjm, -, -⟩, -⟩ := G.isCutAlong
  have h1 := h.solidAngle_eq_fst h'' (hfold.comp ContMDiff.inl)
    (P₁.smooth_incl.comp G.seam₁_spec.1) (fun _ => isBoundaryPoint_incl P₁ _) (congrFun hjp)
    (bijective_foldTangentFst G _).2 (hW s).1 (hW'' s).1
  have h2 := h'.solidAngle_eq_snd h'' (hfold.comp ContMDiff.inr)
    (P₂.smooth_incl.comp G.seam₂_spec.1) (fun _ => isBoundaryPoint_incl P₂ _) (congrFun hjm)
    (bijective_foldTangentSnd G _).2 (hW' s).2 (hW'' s).2
  rw [hee', ← h1] at h2
  have hw : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (m + 1))) ≠ 0 := by simp
  have h3 : 0 < solidAngle (differentialAt e (G.seam s))
      (seamTangent G s (EuclideanSpace.single 0 1)) :=
    solidAngle_pos (h.2.2.1 _)
      ((map_ne_zero_iff (seamTangent G s) (G.isCutAlong.2.1.2.2.1 s)).2 hw)
  linarith

end StatementNotions
