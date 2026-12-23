/-
A small banded loop in the annulus, away from the hole.
-/
import Canon.Lemmas.Skein.StripGraphExamples

/-!
# A small loop in the annulus

The loop of the annulus `1 < ‖x‖ < 3`, shrunk four times and moved to `(2, 0)`, is again a
banded loop in the annulus.  It lies in the right half plane, so it does not go around the hole.

## Main definitions

* `Skein.SmallRingGraph.graph`: the small loop.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.SmallRingGraph

/-- The shrinking of the plane towards `(2, 0)`. -/
def shrinkPlane (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[2, 0] + (1 / 4 : ℝ) • x

/-- The shrunk annulus lies in the annulus. -/
def shrink (x : RingGraph.region) : RingGraph.region :=
  ⟨shrinkPlane x, by
    have hx : ‖(x : EuclideanSpace ℝ (Fin 2))‖ < 3 := x.2.2
    have h2 : ‖(!₂[2, 0] : EuclideanSpace ℝ (Fin 2))‖ = 2 := by
      simp [EuclideanSpace.norm_eq]
    have h4 : ‖(1 / 4 : ℝ) • (x : EuclideanSpace ℝ (Fin 2))‖ < 3 / 4 := by
      rw [norm_smul]; norm_num; linarith
    have hu := norm_add_le (!₂[2, 0] : EuclideanSpace ℝ (Fin 2)) ((1 / 4 : ℝ) • x.1)
    have hl := norm_sub_le (shrinkPlane x) ((1 / 4 : ℝ) • x.1)
    rw [shrinkPlane, add_sub_cancel_right] at hl
    show 1 < ‖shrinkPlane x.1‖ ∧ ‖shrinkPlane x.1‖ < 3
    simp only [shrinkPlane]
    exact ⟨by linarith, by linarith⟩⟩

/-- The shrinking is an embedding. -/
theorem isEmbedding_shrink : Topology.IsEmbedding shrink := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    (Homeomorph.smulOfNeZero (1 / 4 : ℝ) (by norm_num)).trans
      (Homeomorph.addLeft (!₂[2, 0] : EuclideanSpace ℝ (Fin 2)))
  have hc : Continuous shrink := by
    refine Continuous.subtype_mk ?_ _
    exact e.continuous.comp continuous_subtype_val
  exact Topology.IsEmbedding.of_comp hc continuous_subtype_val
    (e.isEmbedding.comp Topology.IsEmbedding.subtypeVal)

/-- The small half rings are smooth. -/
theorem contMDiff_shrink_half (b : Bool) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ fun q => shrink (RingGraph.half b q) := by
  have h : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ fun q => shrinkPlane (RingGraph.halfPlane b q) :=
    (contDiff_const.add ((RingGraph.contMDiff_halfPlane b).contDiff.const_smul _)).contMDiff
  exact fun q => (ContMDiffWithinAt.subtypeVal_comp_iff RingGraph.region _ univ q).1 (h q)

/-- The small half rings are immersed. -/
theorem mfderivWithin_shrink_half_injective (b : Bool) :
    ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q => shrink (RingGraph.half b q))
        (Icc 0 1 ×ˢ Icc (-1) 1) q) := by
  intro q hq
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) q :=
    ((uniqueDiffOn_Icc one_pos).prod (uniqueDiffOn_Icc (by norm_num)) q hq).uniqueMDiffWithinAt
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q => shrink (RingGraph.half b q)) q :=
    (contMDiff_shrink_half b q).mdifferentiableAt (by simp)
  have hval : MDifferentiableAt (𝓡 2) (𝓡 2) (Subtype.val : RingGraph.region → _)
      (shrink (RingGraph.half b q)) :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  rw [mfderivWithin_eq_mfderiv hu hd]
  refine Function.Injective.of_comp
    (f := mfderiv (𝓡 2) (𝓡 2) (Subtype.val : RingGraph.region → _) _) ?_
  rw [← ContinuousLinearMap.coe_comp, ← mfderiv_comp q hval hd]
  show Function.Injective
    (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun p => shrinkPlane (RingGraph.halfPlane b p)) q)
  rw [mfderiv_eq_fderiv]
  have hdiff := ((RingGraph.contMDiff_halfPlane b).contDiff.differentiable (by simp) q)
  have hder : fderiv ℝ (fun p => shrinkPlane (RingGraph.halfPlane b p)) q =
      (1 / 4 : ℝ) • fderiv ℝ (RingGraph.halfPlane b) q :=
    (((hdiff.hasFDerivAt.const_smul (1 / 4 : ℝ)).const_add _)).fderiv
  rw [hder]
  exact (smul_right_injective _ (by norm_num : (1 / 4 : ℝ) ≠ 0)).comp
    (RingGraph.fderiv_halfPlane_injective b q)

/-- The small loop. -/
def graph : StripGraph RingGraph.region 1 1 where
  ends _ _ := 0
  disc _ := shrink '' (RingGraph.half true '' (Icc 0 1 ×ˢ Icc (-1) 1))
  strip _ q := shrink (RingGraph.half false q)
  valence_le := by decide
  disc_homeomorph _ := (RingGraph.nonempty_homeomorph_image_half true).map fun e =>
    (isEmbedding_shrink.homeomorphImage _).symm.trans e
  disjoint_disc v w h := absurd (Subsingleton.elim v w) h
  contMDiffOn_strip _ := (contMDiff_shrink_half false).contMDiffOn
  mfderivWithin_strip_injective _ := mfderivWithin_shrink_half_injective false
  strip_injective e e' q hq q' hq' h :=
    ⟨Subsingleton.elim e e',
      (RingGraph.half_eq_half hq.1 hq'.1 (isEmbedding_shrink.injective h)).1⟩
  strip_inter_disc e v := by
    rw [← image_image shrink, ← image_inter isEmbedding_shrink.injective,
      RingGraph.image_half_inter]
    ext x
    constructor
    · rintro ⟨_, ⟨b, s, hs, rfl⟩, rfl⟩
      exact ⟨b, Subsingleton.elim _ _, s, hs, rfl⟩
    · rintro ⟨b, -, s, hs, rfl⟩
      exact ⟨_, ⟨b, s, hs, rfl⟩, rfl⟩

/-- The small loop lies in the right half plane. -/
theorem zero_lt_of_mem_support {x : RingGraph.region} (hx : x ∈ graph.support) :
    0 < (x : EuclideanSpace ℝ (Fin 2)) 0 := by
  have key : ∀ y : RingGraph.region, 0 < (shrink y : EuclideanSpace ℝ (Fin 2)) 0 := fun y => by
    have h3 : ‖(y : EuclideanSpace ℝ (Fin 2))‖ < 3 := y.2.2
    have h := (abs_le.1 (PiLp.norm_apply_le (y : EuclideanSpace ℝ (Fin 2)) 0)).1
    simp [shrink, shrinkPlane]
    linarith
  simp only [StripGraph.support, graph, iUnion_const] at hx
  rcases hx with ⟨y, -, rfl⟩ | ⟨q, -, rfl⟩ <;> exact key _

end Skein.SmallRingGraph
