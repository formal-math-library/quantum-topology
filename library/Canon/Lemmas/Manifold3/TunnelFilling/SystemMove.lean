/-
A tunnel system read in the charts of any tube of the knot.
-/
import Canon.Lemmas.Knot.TubeAmbient
import Canon.Lemmas.Manifold3.TunnelFilling.NormalForm

/-!
# Moving a tunnel system to a given tube

The neighbourhood of a knot with tunnels is built on some tube of the knot.  Two tubes of a knot
differ by an ambient diffeomorphism, so the same tunnels exist over every tube.

## Main results

* `Manifold3.TunnelFilling.exists_diffeomorph_image_closedTube`: closed tubes of one link correspond
  under a diffeomorphism of the manifold.
* `Manifold3.TunnelFilling.exists_tunnelCharts_of_isTunnelNeighbourhood`: the tunnels over a given
  tube.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Manifold3.TunnelFilling

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y]

/-- The closed tubes of one link correspond under a diffeomorphism of the manifold. -/
theorem exists_diffeomorph_image_closedTube {n : ℕ} {L : Knot.Link (𝓡 3) Y n}
    (A B : Knot.Tube L) :
    ∃ Ξ : Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y, Ξ '' A.closedTube = B.closedTube := by
  obtain ⟨_, _, k, ε, Ξ, -, -, -, -, -, hΞ⟩ := A.exists_diffeomorph_twist B
  refine ⟨Ξ, ?_⟩
  simp only [Knot.Tube.closedTube, image_iUnion]
  refine iUnion_congr fun i => ?_
  have hn : ∀ t : ℝ, ‖Complex.exp (k i * t * Complex.I)‖ = 1 := fun t => by
    exact_mod_cast Complex.norm_exp_ofReal_mul_I ((k i : ℝ) * t)
  apply subset_antisymm
  · rintro _ ⟨_, ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩, rfl⟩
    rw [mem_closedBall_zero_iff] at hw
    set v := (Complex.exp (k i * t * Complex.I))⁻¹ * w with hv
    have hvn : ‖v‖ = ‖w‖ := by simp [hv, hn]
    have he : Complex.exp (k i * t * Complex.I) * v = w := by
      rw [hv, ← mul_assoc, mul_inv_cancel₀ (Complex.exp_ne_zero _), one_mul]
    cases h : ε i with
    | true =>
      refine ⟨(t, v), ⟨mem_univ _, mem_closedBall_zero_iff.2 (hvn.trans_le hw)⟩, ?_⟩
      rw [← hΞ i t v (hvn.trans_le hw), if_pos h, he]
    | false =>
      have hc : ‖(starRingEnd ℂ) v‖ ≤ 1 := (Complex.norm_conj v).trans_le (hvn.trans_le hw)
      refine ⟨(t, (starRingEnd ℂ) v), ⟨mem_univ _, mem_closedBall_zero_iff.2 hc⟩, ?_⟩
      rw [← hΞ i t _ hc, if_neg (by simp [h]), Complex.conj_conj, he]
  · rintro _ ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    rw [mem_closedBall_zero_iff] at hw
    rw [← hΞ i t w hw]
    refine mem_image_of_mem _ (mem_image_of_mem _ ⟨mem_univ _, mem_closedBall_zero_iff.2 ?_⟩)
    rw [norm_mul, hn, one_mul]
    split_ifs
    · exact hw
    · rwa [Complex.norm_conj]

/-- The tunnels of a tunnel neighbourhood can be drawn over any given tube of the knot, with a
handlebody as closed complement. -/
theorem exists_tunnelCharts_of_isTunnelNeighbourhood {K : Knot.Link (𝓡 3) Y 1} {t g : ℕ}
    (T : Knot.Tube K) {τ : Fin t → ℝ → Y} {N : Set Y} (hN : K.IsTunnelNeighbourhood τ N)
    (hH : IsSmoothHandlebody g (closure Nᶜ)) :
    ∃ φ : Fin t → E3 → Y, IsTunnelCharts T.closedTube φ ∧
      IsSmoothHandlebody g (closure (T.closedTube ∪ ⋃ i, φ i '' tunnelModel)ᶜ) := by
  obtain ⟨-, -, T₀, φ₀, hloc, hdisj, hpre, -, rfl⟩ := hN
  obtain ⟨Ξ, hΞ⟩ := exists_diffeomorph_image_closedTube T₀ T
  have himg : T.closedTube ∪ ⋃ i, (Ξ ∘ φ₀ i) '' tunnelModel =
      Ξ '' (T₀.closedTube ∪ ⋃ i, φ₀ i '' tunnelModel) := by
    simp only [image_union, image_iUnion, image_image, hΞ, comp_def]
  refine ⟨fun i => Ξ ∘ φ₀ i, ⟨fun i => ⟨?_, Ξ.injective.comp (hloc i).2⟩, fun i j hij => ?_,
    fun i => ?_⟩, ?_⟩
  · exact fun q => ((hloc i).1 q).comp _ _ (Ξ.isLocalDiffeomorph _)
  · show Disjoint (range (Ξ ∘ φ₀ i)) (range (Ξ ∘ φ₀ j))
    rw [range_comp, range_comp]
    exact (hdisj hij).image (f := Ξ) (u := univ) (injOn_univ.2 Ξ.injective) (subset_univ _)
      (subset_univ _)
  · show (Ξ ∘ φ₀ i) ⁻¹' T.closedTube = _
    rw [preimage_comp, ← hΞ]
    exact (congrArg _ (preimage_image_eq _ Ξ.injective)).trans (hpre i)
  · rw [himg]
    have hc : closure (Ξ '' (T₀.closedTube ∪ ⋃ i, φ₀ i '' tunnelModel))ᶜ =
        Ξ '' closure (T₀.closedTube ∪ ⋃ i, φ₀ i '' tunnelModel)ᶜ := by
      show closure (Ξ.toHomeomorph '' _)ᶜ = Ξ.toHomeomorph '' _
      rw [← image_compl_eq Ξ.toHomeomorph.bijective, Ξ.toHomeomorph.image_closure]
    rw [hc]
    obtain ⟨f, hf, hfi, hfe⟩ := hH
    refine ⟨Ξ ∘ f, fun x => (hf x).comp _ _ (Ξ.isLocalDiffeomorph _),
      Ξ.injective.injOn.comp hfi (mapsTo_univ _ _), ?_⟩
    rw [image_comp, hfe]

end Manifold3.TunnelFilling
