/-
Small neighbourhoods of discs in a surface.
-/
import Canon.Lemmas.Jordan.DiscNormal
import Canon.Lemmas.Surface.PlaneCoveredCurves

/-!
# Neighbourhoods of discs in a surface

An embedded closed disc in a chart of a surface, perhaps with boundary, has arbitrarily small open
neighbourhoods in which every Jordan curve bounds a disc: by the Schoenflies theorem the disc is
round in the plane, and round open discs that are a bit larger do.

## Main results

* `PL.exists_disc_neighbourhood`
-/

open Set Metric Topology Jordan

namespace PL

/-- A disc of the plane has small open neighbourhoods that hold the cells of their Jordan
curves. -/
theorem exists_plane_neighbourhood {κ : closedBall (0 : ℂ) 1 → ℂ} (hκc : Continuous κ)
    (hκi : Function.Injective κ) {U : Set ℂ} (hU : IsOpen U) (h : range κ ⊆ U) :
    ∃ V ⊆ U, IsOpen V ∧ range κ ⊆ V ∧ ∀ J ⊆ V, IsCompact J → cell J ⊆ V := by
  let γ : ℂ → ℂ := Function.extend Subtype.val κ 0
  have hγ : ∀ z : closedBall (0 : ℂ) 1, γ z = κ z := Subtype.val_injective.extend_apply _ _
  have hγc : ContinuousOn γ (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hκc.congr fun z => (hγ z).symm
  have hγi : InjOn γ (closedBall 0 1) := fun a ha b hb h => by
    rw [hγ ⟨a, ha⟩, hγ ⟨b, hb⟩] at h
    exact congrArg Subtype.val (hκi h)
  obtain ⟨R, h1R, hR⟩ :=
    ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hγc).isBounded.subset_ball_lt 1 0
  obtain ⟨Ψ, -, hΨ⟩ := exists_homeomorph_image_ball one_pos h1R hγc hγi
    fun z hz => hR (mem_image_of_mem γ hz)
  have hΨ' : Ψ '' range κ = closedBall 0 1 := by
    rw [show range κ = γ '' closedBall 0 1 by
      ext w
      exact ⟨fun ⟨z, hz⟩ => ⟨z, z.2, (hγ z).trans hz⟩,
        fun ⟨z, hz, h⟩ => ⟨⟨z, hz⟩, (hγ _).symm.trans h⟩⟩,
      image_closedBall_eq_closure hγc, Ψ.image_closure, hΨ, closure_ball _ one_ne_zero]
  -- a round disc that is a bit larger
  obtain ⟨ε, hε, hεU⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open
    (hU.preimage Ψ.symm.continuous) (by
      rw [← hΨ']
      rintro _ ⟨w, hw, rfl⟩
      simpa using h hw)
  rw [thickening_closedBall hε zero_le_one] at hεU
  refine ⟨Ψ ⁻¹' ball 0 (ε + 1), fun w hw => ?_, isOpen_ball.preimage Ψ.continuous, fun w hw => ?_,
    fun J hJ hJc => ?_⟩
  · simpa using hεU hw
  · exact closedBall_subset_ball (by linarith) (hΨ'.subset (mem_image_of_mem Ψ hw))
  · refine union_subset (fun w hw => ?_) hJ
    refine inside_subset_of_convex (convex_ball 0 (ε + 1)) (hJc.image Ψ.continuous)
      (image_subset_iff.2 hJ) ?_
    rw [inside_image]
    exact mem_image_of_mem Ψ hw

variable {X : Type*} [TopologicalSpace X]

/-- **Small neighbourhoods of discs.** -/
theorem exists_disc_neighbourhood {H : Set ℂ} (hH : Convex ℝ H) {ψ : H → X}
    (hψ : IsOpenEmbedding ψ) {δ : C((closedBall (0 : ℂ) 1), X)} (hδ : Function.Injective δ)
    (hr : range δ ⊆ range ψ) {U : Set X} (hU : IsOpen U) (h : range δ ⊆ U) :
    ∃ V ⊆ U, IsOpen V ∧ range δ ⊆ V ∧ ∀ J ⊆ V, IsJordanCurve J →
      ∃ D : C((closedBall (0 : ℂ) 1), X), Function.Injective D ∧ range D ⊆ V ∧
        D '' {z | ‖(z : ℂ)‖ = 1} = J := by
  -- the disc in the chart
  choose κ hκ using fun z => hr (mem_range_self z)
  have hκc : Continuous κ := hψ.isInducing.continuous_iff.2 (by
    rw [show ψ ∘ κ = δ from funext hκ]
    exact δ.continuous)
  have hκi : Function.Injective κ := fun a b h => hδ (by rw [← hκ, h, hκ])
  obtain ⟨U', hU', hUU'⟩ := isOpen_induced_iff.1 (hU.preimage hψ.continuous)
  obtain ⟨V, hVU, hV, hκV, hVJ⟩ := exists_plane_neighbourhood
    (continuous_subtype_val.comp hκc) (Subtype.val_injective.comp hκi) hU' (by
      rintro _ ⟨z, rfl⟩
      exact hUU'.superset (show ψ (κ z) ∈ U from hκ z ▸ h (mem_range_self z)))
  refine ⟨ψ '' (Subtype.val ⁻¹' V), ?_, hψ.isOpenMap _ (hV.preimage continuous_subtype_val), ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact hUU'.subset (hVU hw)
  · rintro _ ⟨z, rfl⟩
    exact ⟨κ z, hκV (mem_range_self z), hκ z⟩
  rintro J hJ ⟨γJ, hγJ, hγJi, rfl⟩
  choose β hβ hβJ using fun ζ => hJ (mem_range_self ζ)
  have hβc : Continuous β := hψ.isInducing.continuous_iff.2 (by
    rw [show ψ ∘ β = γJ from funext hβJ]
    exact hγJ)
  have hβi : Function.Injective β := fun a b h => hγJi (by rw [← hβJ, h, hβJ])
  have hβc' : Continuous fun ζ => (β ζ : ℂ) := continuous_subtype_val.comp hβc
  obtain ⟨f, hf, hfS, hfr⟩ := exists_isEmbedding_closedBall hβc' (Subtype.val_injective.comp hβi)
  have hcell : ∀ z, f z ∈ V ∧ f z ∈ H := fun z => by
    have hz : f z ∈ cell (range fun ζ => (β ζ : ℂ)) := hfr.subset (mem_range_self z)
    refine ⟨hVJ _ (range_subset_iff.2 hβ) (isCompact_range hβc') hz, ?_⟩
    exact union_subset (inside_subset_of_convex hH (isCompact_range hβc')
      (range_subset_iff.2 fun ζ => (β ζ).2)) (range_subset_iff.2 fun ζ => (β ζ).2) hz
  refine ⟨⟨fun z => ψ ⟨f z, (hcell z).2⟩, hψ.continuous.comp (hf.continuous.subtype_mk _)⟩,
    fun a b h => hf.injective (congrArg Subtype.val (hψ.injective h)), ?_, ?_⟩
  · rintro _ ⟨z, rfl⟩
    exact ⟨_, (hcell z).1, rfl⟩
  · ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨ζ, hζ⟩ := hfS.subset (mem_image_of_mem f hz)
      exact ⟨ζ, (hβJ ζ).symm.trans (congrArg ψ (Subtype.ext hζ))⟩
    · rintro ⟨ζ, rfl⟩
      obtain ⟨z, hz, hzζ⟩ := hfS.superset (mem_range_self ζ)
      exact ⟨z, hz, (congrArg ψ (Subtype.ext hzζ)).trans (hβJ ζ)⟩

end PL
