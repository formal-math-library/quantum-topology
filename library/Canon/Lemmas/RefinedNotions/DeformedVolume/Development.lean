/-
The developing map of a cone metric along a hyperbolic knot.
-/
import Canon.Lemmas.RefinedNotions.DeformedVolume.Basic
import Canon.Lemmas.RefinedNotions.DeformedVolume.ConeCover
import Canon.Lemmas.RefinedNotions.DeformedVolume.Orientation

/-!
# The developing map of a cone metric

Let a cone manifold have a locus whose complement carries a complete hyperbolic structure with an
oriented group.  The cone metric has a developing map on the universal cover of the complement, a
local homeomorphism, and its holonomy consists of Möbius transformations.

## Main result

* `RefinedNotions.exists_dev_moebius`
-/

noncomputable section

open Hyperbolic Hyperbolic.Branched Set Topology Metric
open scoped MatrixGroups

namespace RefinedNotions

/-- A developing map of a lifted covering is a local homeomorphism. -/
theorem isLocalHomeomorph_of_dist_eq {E Y : Type*} [TopologicalSpace E] [MetricSpace Y]
    {π : E → Y} (h : IsLiftCover π) {dev : E → Hyperbolic.UpperHalfSpace}
    (hdev : ∀ p, ∃ U ∈ 𝓝 p, ∀ q ∈ U, ∀ q' ∈ U, dist (dev q) (dev q') = dist (π q) (π q')) :
    IsLocalHomeomorph dev := by
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun p => ?_
  obtain ⟨W, hW, hd⟩ := hdev p
  obtain ⟨r, hr, f, hf, himg⟩ := h.smooth p
  obtain ⟨g, hg⟩ := exists_germ h hW hd hf himg (mem_ball_self hr)
  obtain ⟨δ, hδ, V, hV, hpV, -, hinj, -, -⟩ := exists_sheet h p
  obtain ⟨U, hU, hUo, hpU⟩ := mem_nhds_iff.1 (Filter.inter_mem (Filter.inter_mem hW hg)
    (Filter.inter_mem (hV.mem_nhds hpV)
      (h.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds (π p) hr))))
  have hdU : ∀ q ∈ U, ∀ q' ∈ U, dist (dev q) (dev q') = dist (π q) (π q') :=
    fun q hq q' hq' => hd q (hU hq).1.1 q' (hU hq').1.1
  refine ⟨U, hUo.mem_nhds hpU, IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_⟩
  · refine continuous_iff_continuousAt.2 fun q => ?_
    refine tendsto_iff_dist_tendsto_zero.2 ?_
    refine (tendsto_iff_dist_tendsto_zero.1
      (h.continuous.comp continuous_subtype_val).continuousAt).congr fun q' => ?_
    exact (hdU _ q'.2 _ q.2).symm
  · intro q q' e
    refine Subtype.ext (hinj (hU q.2).2.1 (hU q'.2).2.1 (dist_eq_zero.1 ?_))
    rw [← hdU _ q.2 _ q'.2]
    exact dist_eq_zero.2 e
  · intro O hO
    have hO' : IsOpen (Subtype.val '' O) := hUo.isOpenMap_subtype_val O hO
    have himgO : (U.domRestrict dev) '' O = g '' ((fun q => f (π q)) '' (Subtype.val '' O)) := by
      rw [image_image, image_image]
      exact image_congr fun q _ => (hU q.2).1.2
    rw [himgO]
    exact g.toHomeomorph.isOpenMap _ (isOpen_image_chart h hf himg hO' (by
      rintro _ ⟨q, -, rfl⟩
      exact (hU q.2).2.2))

variable {N : Type*} [MetricSpace N] {K : Set N} {S : CompleteStructure ↥Kᶜ} {θ : ℝ}

/-- **A cone metric has a developing map whose holonomy consists of Möbius transformations.** -/
theorem exists_dev_moebius (hΓ : S.IsOriented) (hK : IsClosed K)
    (hcone : IsConeManifold N K fun _ => θ) :
    ∃ dev : Hyperbolic.UpperHalfSpace → Hyperbolic.UpperHalfSpace,
      (∀ p, ∃ U ∈ 𝓝 p, ∀ q ∈ U, ∀ q' ∈ U,
        dist (dev q) (dev q') = dist (S.proj q : N) (S.proj q')) ∧
      ∀ γ : S.Γ, ∃ A : SL(2, ℂ), ∀ p, dev (γ.1 p) = moebius A (dev p) := by
  have h := isLiftCover_coverMap S hK hcone
  obtain ⟨dev, hdev⟩ := exists_dev h
  refine ⟨dev, hdev, fun γ => ?_⟩
  have hproj : ∀ p, coverMap S (γ.1 p) = coverMap S p := fun p =>
    congrArg Subtype.val (S.proj_apply_of_mem γ.2 p)
  obtain ⟨g, hg⟩ := exists_isometry_dev_eq h hdev (dev' := fun p => dev (γ.1 p)) fun p => by
    obtain ⟨U, hU, hd⟩ := hdev (γ.1 p)
    refine ⟨γ.1 ⁻¹' U, γ.1.continuous.continuousAt.preimage_mem_nhds hU, fun q hq q' hq' => ?_⟩
    rw [hd _ hq _ hq', hproj, hproj]
  obtain ⟨A, rfl⟩ := mem_orientationPreserving_of_isLocalHomeomorph
    (isLocalHomeomorph_of_dist_eq h hdev) (hΓ γ.2) hg
  exact ⟨A, hg⟩

end RefinedNotions
