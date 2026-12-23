import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.CurveIsotopy
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.BandTools
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Equivalence

/-!
# Isotopy extension for curves inside an open set

A smooth family of simple closed curves in an open set of an oriented surface is followed,
parameter by parameter, by maps isotopic to the identity inside the set: the bands about its
members may be squeezed into the set.

## Main results

* `Canon.exists_isIsotopicToIdIn_of_family`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- Every simple closed curve of an oriented surface is the core of a band. -/
theorem exists_annularBand (o : ManifoldOrientation (𝓡 2) F) (γ : SimpleClosedCurve (𝓡 2) F) :
    ∃ e : ℝ × ℝ → F, IsAnnularBand (𝓡 2) e ∧ ∀ t, e (t, 0) = γ t := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨e, he, hc, -⟩ := γ.exists_band o (Module.finBasis ℝ (ℝ × ℝ)).orientation
  exact ⟨e, he, hc⟩

/-- A smooth family of simple closed curves in an open set of an oriented surface is followed by
maps isotopic to the identity inside the set, parameter by parameter. -/
theorem exists_isIsotopicToIdIn_of_family (o : ManifoldOrientation (𝓡 2) F) {H : ℝ × ℝ → F}
    (hH : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ H)
    (hfam : ∀ u ∈ Icc (0 : ℝ) 1, ∃ γ : SimpleClosedCurve (𝓡 2) F, ∀ t, γ t = H (u, t))
    (hper : ∀ u t, H (u, t + 1) = H (u, t))
    {U : Set F} (hU : IsOpen U) (hHU : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, H (u, t) ∈ U) :
    ∃ h, IsIsotopicToIdIn (𝓡 2) U h ∧ ∀ t, h (H (0, t)) = H (1, t) := by
  refine isPreconnected_Icc.induction₂'
    (fun a b => ∃ h, IsIsotopicToIdIn (𝓡 2) U h ∧ ∀ t, h (H (a, t)) = H (b, t)) (fun a ha => ?_)
    (fun a b c _ _ _ ⟨g, hg, hab⟩ ⟨g', hg', hbc⟩ => ⟨g' ∘ g, hg'.comp hg, fun t => by
      simp [hab, hbc]⟩)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  obtain ⟨γ, hγ⟩ := hfam a ha
  obtain ⟨e, he, hcore⟩ := exists_annularBand o γ
  obtain ⟨w, hw, -, hwU⟩ := (he.isBandOn (w := 1) one_pos).exists_image_subset hU
    (fun x => by rw [hcore, hγ]; exact hHU a ha x)
  obtain ⟨he', hrange⟩ := (he.isBandOn hw).isBand_squeezeLine
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    (he'.eventually_exists_isotopy finrank_euclideanSpace_fin hH hper fun t => by
      simp [squeezeLine, hcore, hγ])] with b ⟨h, hh, hab, _⟩
  obtain ⟨g, hg, hl, -⟩ := hh.exists_inverse
  exact ⟨⟨h, hh.mono (hrange ▸ hwU), hab⟩, g, hg.mono (hrange ▸ hwU),
    fun t => by rw [← hab t]; exact hl _⟩

end Canon
