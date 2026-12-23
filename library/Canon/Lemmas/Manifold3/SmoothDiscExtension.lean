/-
Smooth embeddings of the closed disc in a three-manifold extend to a neighbourhood of the disc.
-/
import Canon.Manifold3.WeakReducibility
import Canon.Lemmas.Manifold.BallIsotopyExtension
import Canon.Lemmas.StableMappingClass.Recon.Structures.CompactRetraction

/-!
# Smooth discs and the closed disc as a manifold with boundary

## Main results

* `Manifold3.isSmoothDisc_iff_contMDiffOn`: the smoothly embedded discs are the images of the smooth
  injective immersions of the closed unit disc, smooth up to its boundary circle.
-/

open scoped Manifold ContDiff Topology
open Set Metric Function

noncomputable section

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- A map of the closed disc into a three-manifold that is smooth up to the boundary extends to a
map that is smooth near the closed disc. -/
theorem exists_contMDiffOn_eqOn_closedBall [IsManifold (𝓡 3) ∞ M] [T2Space M] {f : ℂ → M}
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ f (closedBall 0 1)) :
    ∃ (g : ℂ → M) (U : Set ℂ), IsOpen U ∧ closedBall 0 1 ⊆ U ∧ ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ g U ∧
      EqOn g f (closedBall 0 1) := by
  obtain ⟨M', hM', N, ι, V, r, hι, hV, hr, hιV, hrι⟩ :=
    StableMappingClass.Recon.exists_smooth_retraction_near_compact (n := 3) (M := M)
      ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hf.continuousOn)
      ((nonempty_closedBall.2 zero_le_one).image f)
  have hmem : ∀ z ∈ closedBall (0 : ℂ) 1, f z ∈ M' := fun z hz => hM' ⟨z, hz, rfl⟩
  -- the embedding of the neighbourhood, as a function on the manifold
  let e : M → EuclideanSpace ℝ (Fin N) := extend Subtype.val ι 0
  have heι : ∀ x : M', e x = ι x := fun x => Subtype.val_injective.extend_apply ι 0 x
  have he : ∀ x : M', ContMDiffAt (𝓡 3) (𝓡 N) ∞ e x := fun x =>
    contMDiffAt_subtype_iff.1 ((hι x).congr_of_eventuallyEq (.of_forall heι))
  have hef : ContDiffOn ℝ ∞ (fun z => e (f z)) (closedBall 0 1) := contMDiffOn_iff_contDiffOn.1
    fun z hz => (he ⟨f z, hmem z hz⟩).comp_contMDiffWithinAt z (hf z hz)
  obtain ⟨G, hG, hGe⟩ := Manifold.exists_contDiff_eqOn_univ_prod_closedBall
    (f := fun p : ℝ × ℂ => e (f p.2)) (hef.comp contDiff_snd.contDiffOn fun p hp => hp.2)
  have hG0 : ContDiff ℝ ∞ fun z => G (0, z) := hG.comp (contDiff_const.prodMk contDiff_id)
  have hGf : ∀ z (hz : z ∈ closedBall (0 : ℂ) 1), G (0, z) = ι ⟨f z, hmem z hz⟩ := fun z hz =>
    (hGe ⟨mem_univ _, hz⟩).trans (heι ⟨f z, hmem z hz⟩)
  refine ⟨fun z => r (G (0, z)), (fun z => G (0, z)) ⁻¹' V, hV.preimage hG0.continuous,
    fun z hz => ?_, ?_, fun z hz => ?_⟩
  · rw [mem_preimage, hGf z hz]
    exact hιV _
  · exact contMDiff_subtype_val.comp_contMDiffOn
      (hr.comp hG0.contMDiff.contMDiffOn fun z hz => hz)
  · simp only [hGf z hz, hrι]

/-- **The smoothly embedded discs** of a three-manifold are the images of the smooth injective
immersions of the closed unit disc, a manifold with boundary: smoothness and differential are those
within the disc. -/
theorem isSmoothDisc_iff_contMDiffOn [IsManifold (𝓡 3) ∞ M] [T2Space M] {D C : Set M} :
    IsSmoothDisc D C ↔ ∃ f : ℂ → M, ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ f (closedBall 0 1) ∧
      InjOn f (closedBall 0 1) ∧ (∀ z ∈ closedBall (0 : ℂ) 1,
        Injective (mfderivWithin 𝓘(ℝ, ℂ) (𝓡 3) f (closedBall 0 1) z)) ∧
      f '' closedBall 0 1 = D ∧ f '' sphere 0 1 = C := by
  have hu : UniqueMDiffOn 𝓘(ℝ, ℂ) (closedBall (0 : ℂ) 1) :=
    (uniqueDiffOn_convex (convex_closedBall _ _)
      ⟨0, by simp [interior_closedBall _ one_ne_zero]⟩).uniqueMDiffOn
  have hd : ∀ {g : ℂ → M} {U : Set ℂ}, IsOpen U → closedBall 0 1 ⊆ U →
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ g U → ∀ z ∈ closedBall (0 : ℂ) 1,
        mfderivWithin 𝓘(ℝ, ℂ) (𝓡 3) g (closedBall 0 1) z = mfderiv 𝓘(ℝ, ℂ) (𝓡 3) g z :=
    fun hU hs hg z hz => mfderivWithin_eq_mfderiv (hu z hz)
      ((hg.contMDiffAt (hU.mem_nhds (hs hz))).mdifferentiableAt (by simp))
  constructor
  · rintro ⟨f, ⟨U, hU, hs, hf⟩, hi, hf', hD, hC⟩
    exact ⟨f, hf.mono hs, hi, fun z hz => by rw [hd hU hs hf z hz]; exact hf' z hz, hD, hC⟩
  · rintro ⟨f, hf, hi, hf', hD, hC⟩
    obtain ⟨g, U, hU, hs, hg, hgf⟩ := exists_contMDiffOn_eqOn_closedBall hf
    refine ⟨g, ⟨U, hU, hs, hg⟩, hi.congr hgf.symm, fun z hz => ?_, by rw [hgf.image_eq, hD],
      by rw [(hgf.mono sphere_subset_closedBall).image_eq, hC]⟩
    rw [← hd hU hs hg z hz, mfderivWithin_congr hgf (hgf hz)]
    exact hf' z hz

end Manifold3

end
