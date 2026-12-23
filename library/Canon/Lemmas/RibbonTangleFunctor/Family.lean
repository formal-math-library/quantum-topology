/-
Deformations of the ribbon diagrams of framed curves in the slab.
-/
import Canon.Lemmas.RibbonTangleFunctor.Drawing
import Canon.RibbonGraph.Deformation

/-!
# Deformations of framed strands

A smooth family of framed strands in the slab, seen in a smooth family of charts, is a deformation
of ribbon diagrams.

## Main results

* `RibbonTangle.isDeformationStep_diagram`
-/

open Set Topology RibbonGraphB CategoryTheory MonoidalCategory
open scoped ContDiff

noncomputable section

universe v u

namespace ComparisonTheorems.RibbonTangleFunctor.RibbonTangle

open ComparisonTheorems.RibbonTangleFunctor

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  (T : RibbonTangle V) {A B : Boundary V}

/-- A smooth family of charts is a smooth family of maps of space. -/
theorem contDiff_slabMap_family {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → ℝ × ℝ → ℝ} (hu : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => u p.1 p.2) {s : E → ℝ}
    {f : E → ℝ × ℝ × ℝ} (hs : ContDiff ℝ ∞ s) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun p => slabMap (u (s p)) (f p) :=
  (contDiff_slabDepth.comp hf.snd.fst).prodMk
    ((hu.comp (hs.prodMk (hf.fst.prodMk hf.snd.snd))).prodMk hf.snd.snd)

/-- **A smooth family of framed strands gives a deformation of ribbon diagrams.** -/
theorem isDeformationStep_diagram {u : ℝ → ℝ × ℝ → ℝ}
    {γ ν : ℝ → Fin T.bands ⊕ Fin T.annuli → ℝ → ℝ × ℝ × ℝ}
    (hu : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => u p.1 p.2)
    (hγ : ∀ c, ContDiff ℝ ∞ fun p : ℝ × ℝ => γ p.1 c p.2)
    (hν : ∀ c, ContDiff ℝ ∞ fun p : ℝ × ℝ => ν p.1 c p.2)
    (hc : ∀ s ∈ Icc (0 : ℝ) 1, IsChart T.source T.target A B (u s))
    (hs : ∀ s ∈ Icc (0 : ℝ) 1, T.IsFramedStrands (γ s) (ν s)) :
    (T.diagram (hc 0 (left_mem_Icc.2 zero_le_one)) (hs 0 (left_mem_Icc.2 zero_le_one))
      ).IsDeformationStep
      (T.diagram (hc 1 (right_mem_Icc.2 zero_le_one)) (hs 1 (right_mem_Icc.2 zero_le_one))) := by
  refine ⟨fun r p => slabMap (u p.1) (γ p.1 (T.comp r) p.2),
    fun r p => fderiv ℝ (slabMap (u p.1)) (γ p.1 (T.comp r) p.2) (ν p.1 (T.comp r) p.2),
    fun c => c.elim0, fun r => ?_, fun r => ?_, fun c => c.elim0, fun t ht =>
      ⟨T.diagram (hc t ht) (hs t ht), ?_⟩, ?_, ?_⟩
  · exact (contDiff_slabMap_family hu contDiff_fst (hγ _)).contDiffOn
  · refine (ContDiff.clm_apply (ContDiff.fderiv (m := ∞) (f := fun p q => slabMap (u p.1) q) ?_
      (hγ _) (by simp)) (hν _)).contDiffOn
    exact contDiff_slabMap_family hu contDiff_fst.fst contDiff_snd
  all_goals
    refine Sigma.ext rfl (heq_of_eq (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))))
    funext c
    exact c.elim0

end ComparisonTheorems.RibbonTangleFunctor.RibbonTangle
