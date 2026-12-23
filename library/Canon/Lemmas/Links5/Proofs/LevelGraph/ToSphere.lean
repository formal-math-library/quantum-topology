import Canon.Lemmas.Links5.Proofs.LevelGraph.FromSphere
import Canon.Lemmas.Links5.Proofs.LevelGraph.Innermost
import Canon.Lemmas.Links5.Proofs.LevelGraph.Symm

/-!
# Good levels of knots in the three-sphere from good levels in closed manifolds

Levels of two knots in the three-sphere with transverse traces are good as soon as they are good
levels of the gluing of closed manifolds: there no arc cuts off a disc, not even one that other arcs
enter.
-/

noncomputable section

open Set Topology Function
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Links5.LevelGraph

open Canon

/-- An arc that is trivial on a level in the three-sphere cuts off a disc of the one in a closed
manifold. -/
theorem exists_isCutOff_toLevel {f : Circle × ℂ → SphereThree} (hf : Continuous f)
    {L : GordonLuecke.SphereLevel f} {A B : Set SphereThree} {D : ℂ → SphereThree}
    (h : L.IsTrivialArc A D) (hAB : A ⊆ B) : ∃ D', IsCutOff (toLevel hf L) B D' := by
  choose! D' hD' using fun w (hw : w ∈ Metric.closedBall (0 : ℂ) 1) =>
    (L.side_eq_zero_iff _).1 (h.side_eq_zero w hw)
  have hcont : ContinuousOn (fun w => (D' w, (0 : ℝ))) (Metric.closedBall 0 1) :=
    L.collar_isOpenEmbedding.isInducing.continuousOn_iff.2 (h.continuousOn.congr hD')
  refine ⟨D', continuous_fst.comp_continuousOn hcont, fun w hw w' hw' e => h.injOn hw hw' ?_,
    fun w hw => ?_, fun w hw hw' => hAB ?_⟩
  · rw [← hD' w hw, ← hD' w' hw', e]
  · exact (congrArg (· ∈ _) (hD' w hw)).to_iff.trans (h.mem_tube_iff w hw)
  · exact (congrArg (· ∈ A) (hD' w (by simp [hw]))).mpr (h.upper w hw hw')

variable {S : GordonLuecke.SurgeryPair}

/-- Levels of two knots in the three-sphere with transverse traces are good levels when they are
good levels in closed manifolds. -/
def ofGoodLevels (level : GordonLuecke.SphereLevel S.tube)
    (dualLevel : GordonLuecke.SphereLevel S.dualTube)
    (transverse : ∀ x ∉ coreCircle S.tube, level.side x = 0 → dualLevel.side (S.map x) = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (level.side y, dualLevel.side (S.map y))) x))
    (L : (toGluing S).GoodLevels)
    (h : L.level = toLevel S.seifert.1.isOpenEmbedding.continuous level)
    (h' : L.dualLevel = toLevel S.dual_seifert.1.isOpenEmbedding.continuous dualLevel) :
    S.GoodLevels where
  level := level
  dualLevel := dualLevel
  transverse := transverse
  no_trivialArc D hD := by
    obtain ⟨D', hD'⟩ := exists_isCutOff_toLevel S.seifert.1.isOpenEmbedding.continuous hD
      (B := (coreCircle S.tube)ᶜ ∩ {x | L.dualLevel.side (S.map x) = 0}) fun x hx =>
        ⟨hx.1, h' ▸ (side_toLevel_eq_zero_iff _ dualLevel _).2 hx.2⟩
    exact not_isCutOff L D' (h ▸ hD')
  no_dual_trivialArc D hD := by
    obtain ⟨D', hD'⟩ := exists_isCutOff_toLevel S.dual_seifert.1.isOpenEmbedding.continuous hD
      (B := (coreCircle S.dualTube)ᶜ ∩ {x | L.level.side ((toGluing S).invMap x) = 0}) <| by
        rintro _ ⟨x, hx, rfl⟩
        refine ⟨S.image_map.subset (mem_image_of_mem _ hx.1), ?_⟩
        change L.level.side ((toGluing S).invMap ((toGluing S).map x)) = 0
        rw [(toGluing S).invMap_map hx.1, h]
        exact (side_toLevel_eq_zero_iff _ level _).2 hx.2
    rw [← h'] at hD'
    exact not_isCutOff (symm L) D' hD'

end Links5.LevelGraph

end
