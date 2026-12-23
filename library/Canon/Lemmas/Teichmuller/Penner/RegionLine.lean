/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Teichmuller.Penner.PantsPlaneLine
import Mathlib.Analysis.Convex.PathConnected

/-!
# The two sides of a line of the half-plane

A line is the image of the imaginary axis under a homeomorphism of the half-plane.  It has two
open connected sides, each of which touches it everywhere, and near each of its points a side is
connected.

## Main definitions and statements

* `Teichmuller.IsLine`: the lines.
* `Teichmuller.beyond`: the points separated by a line from a set.
* `Teichmuller.IsLine.exists_sides`: the two sides.
* `Teichmuller.beyond_eq_of_sides`: the part beyond a line is a side.
-/

open UpperHalfPlane Topology Filter Set Metric

noncomputable section

namespace Teichmuller

/-- A homeomorphism of the half-plane carries the set onto the imaginary axis. -/
def IsLine (L : Set ℍ) : Prop :=
  ∃ Ψ : ℍ ≃ₜ ℍ, Ψ '' L = {z | z.re = 0}

/-- The points off `L` that `L` separates from `R`. -/
def beyond (L R : Set ℍ) : Set ℍ :=
  {z | z ∉ L ∧ Disjoint (connectedComponentIn Lᶜ z) R}

/-- The points of a convex set of the plane that lie in the half-plane form a preconnected set. -/
theorem isPreconnected_preimage_coe {K : Set ℂ} (hK : Convex ℝ K)
    (him : ∀ z ∈ K, 0 < z.im) : IsPreconnected (UpperHalfPlane.coe ⁻¹' K) := by
  rw [← UpperHalfPlane.isEmbedding_coe.isInducing.isPreconnected_image,
    image_preimage_eq_inter_range, inter_eq_left.2 fun z hz => by exact ⟨⟨z, him z hz⟩, rfl⟩]
  exact hK.isPreconnected

/-- A line has two sides, which are open, preconnected and disjoint, and each of which touches it
everywhere; near a point of the line each side is preconnected. -/
theorem IsLine.exists_sides {L : Set ℍ} (hL : IsLine L) :
    ∃ V W : Set ℍ, IsOpen V ∧ IsOpen W ∧ IsPreconnected V ∧ IsPreconnected W ∧ Disjoint V W ∧
      V ∪ W = Lᶜ ∧ L ⊆ closure V ∧ L ⊆ closure W ∧
      ∀ z ∈ L, ∀ N ∈ 𝓝 z, ∃ B ⊆ N, B ∈ 𝓝 z ∧ IsPreconnected (B ∩ V) ∧ IsPreconnected (B ∩ W) := by
  obtain ⟨Ψ, hΨ⟩ := hL
  have hmem : ∀ z, z ∈ L ↔ (Ψ z).re = 0 := fun z => by
    rw [← Ψ.injective.mem_set_image, hΨ]
    rfl
  have hpre : ∀ {K : Set ℍ}, IsPreconnected K → IsPreconnected (Ψ ⁻¹' K) := fun h => by
    rw [← Ψ.image_symm]
    exact h.image _ Ψ.symm.continuous.continuousOn
  have hcl : ∀ {s : Set ℂ}, IsOpen s → ∀ {z : ℍ}, z ∈ L →
      (Ψ z : ℂ) ∈ closure s → z ∈ closure (Ψ ⁻¹' (UpperHalfPlane.coe ⁻¹' s)) := by
    intro s hs z _ h
    rw [← Ψ.preimage_closure, mem_preimage]
    exact UpperHalfPlane.isOpenEmbedding_coe.isOpenMap.preimage_closure_subset_closure_preimage h
  refine ⟨Ψ ⁻¹' {z | 0 < z.re}, Ψ ⁻¹' {z | z.re < 0},
    (isOpen_lt continuous_const UpperHalfPlane.continuous_re).preimage Ψ.continuous,
    (isOpen_lt UpperHalfPlane.continuous_re continuous_const).preimage Ψ.continuous,
    hpre ?_, hpre ?_, disjoint_left.2 fun z h h' => lt_asymm (α := ℝ) h h', ?_, ?_, ?_,
    fun z hz N hN => ?_⟩
  · have h := isPreconnected_preimage_coe
      ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)) fun z hz => hz.2
    convert h using 1
    ext z
    simp [UpperHalfPlane.im_pos]
  · have h := isPreconnected_preimage_coe
      ((convex_halfSpace_re_lt 0).inter (convex_halfSpace_im_gt 0)) fun z hz => hz.2
    convert h using 1
    ext z
    simp [UpperHalfPlane.im_pos]
  · ext z
    simp only [mem_union, mem_preimage, mem_ofPred_eq, mem_compl_iff, hmem]
    exact ⟨fun h => h.elim ne_of_gt ne_of_lt, fun h => (lt_or_gt_of_ne h).symm⟩
  · intro z hz
    refine hcl (s := {w : ℂ | 0 < w.re}) (isOpen_lt continuous_const Complex.continuous_re) hz ?_
    rw [Complex.closure_setOfPred_lt_re]
    exact ((hmem z).1 hz).ge
  · intro z hz
    refine hcl (s := {w : ℂ | w.re < 0}) (isOpen_lt Complex.continuous_re continuous_const) hz ?_
    rw [Complex.closure_setOfPred_re_lt]
    exact ((hmem z).1 hz).le
  · obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.1 (IsOpen.mem_nhds
      (UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _
        (isOpen_interior.preimage Ψ.symm.continuous))
      (mem_image_of_mem _ (show Ψ z ∈ Ψ.symm ⁻¹' interior N by
        simpa using mem_interior_iff_mem_nhds.2 hN)))
    have him : ∀ w ∈ ball (Ψ z : ℂ) r, 0 < w.im := fun w hw => by
      obtain ⟨u, -, rfl⟩ := hrN hw
      exact u.im_pos
    refine ⟨Ψ ⁻¹' (UpperHalfPlane.coe ⁻¹' ball (Ψ z : ℂ) r), fun u hu => ?_,
      ((isOpen_ball.preimage UpperHalfPlane.continuous_coe).preimage Ψ.continuous).mem_nhds
        (mem_ball_self hr), ?_, ?_⟩
    · obtain ⟨v, hv, hvu⟩ := hrN (mem_preimage.1 hu)
      rw [mem_preimage, UpperHalfPlane.ext hvu, Ψ.symm_apply_apply] at hv
      exact interior_subset hv
    · rw [← preimage_inter]
      refine hpre ?_
      have h := isPreconnected_preimage_coe ((convex_ball (Ψ z : ℂ) r).inter
        (convex_halfSpace_re_gt 0)) fun w hw => him w hw.1
      exact h
    · rw [← preimage_inter]
      refine hpre ?_
      have h := isPreconnected_preimage_coe ((convex_ball (Ψ z : ℂ) r).inter
        (convex_halfSpace_re_lt 0)) fun w hw => him w hw.1
      exact h

/-- A preconnected set off a line lies in one of its sides. -/
theorem subset_or_subset_of_sides {L V W A : Set ℍ} (hV : IsOpen V) (hW : IsOpen W)
    (hd : Disjoint V W) (hVW : V ∪ W = Lᶜ) (hA : IsPreconnected A) (hAL : Disjoint A L) :
    A ⊆ V ∨ A ⊆ W :=
  isPreconnected_iff_subset_of_disjoint.1 hA V W hV hW
    (hVW ▸ subset_compl_iff_disjoint_right.2 hAL)
    (by rw [hd.inter_eq, inter_empty])

/-- The part beyond a line is the side away from the set. -/
theorem beyond_eq_of_sides {L V W R : Set ℍ} (hV : IsOpen V) (hW : IsOpen W)
    (hVp : IsPreconnected V) (hd : Disjoint V W) (hVW : V ∪ W = Lᶜ) (hR : R.Nonempty)
    (hRV : R ⊆ V) : beyond L R = W := by
  have hVL : V ⊆ Lᶜ := hVW ▸ subset_union_left
  ext z
  constructor
  · rintro ⟨hz, hzR⟩
    rcases (hVW ▸ hz : z ∈ V ∪ W) with h | h
    · obtain ⟨r, hr⟩ := hR
      exact absurd hr (disjoint_left.1 hzR (hVp.subset_connectedComponentIn h hVL (hRV hr)))
    · exact h
  · intro hz
    have hzL : z ∈ Lᶜ := hVW ▸ Or.inr hz
    refine ⟨hzL, disjoint_left.2 fun a ha haR => ?_⟩
    rcases subset_or_subset_of_sides hV hW hd hVW isPreconnected_connectedComponentIn
      (disjoint_compl_left.mono_left (connectedComponentIn_subset _ _)) with h | h
    · exact disjoint_left.1 hd (h (mem_connectedComponentIn hzL)) hz
    · exact disjoint_left.1 hd (hRV haR) (h ha)

end Teichmuller
