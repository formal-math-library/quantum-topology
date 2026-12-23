import Canon.Other.Proofs.Lemmas.Manifold.Compressing.SurfaceAtlas
import Canon.Other.Proofs.Lemmas.Manifold.OpensDifferential
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# A height with the two half levels of a slab as its regular zero set

For a product neighbourhood of a surface in a topological 3-manifold there is a height, negative
on the open slab of half width and positive outside the closed one, and near a given compact set
a smooth structure in which it is smooth and its zeros are regular.

## Main results

* `Canon.exists_smooth_slabHeight`.
-/

noncomputable section

open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A smooth function of one variable, negative inside `(-1/2, 1/2)`, positive outside, with
regular zeros, and one beyond `3/4`. -/
theorem exists_slabProfile :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ u, 3 / 4 ≤ |u| → ψ u = 1) ∧
      (∀ u, ψ u = 0 ↔ |u| = 1 / 2) ∧ (∀ u, 0 ≤ ψ u ↔ 1 / 2 ≤ |u|) ∧
      ∀ u, ψ u = 0 → deriv ψ u ≠ 0 := by
  let φ : ContDiffBump (0 : ℝ) := ⟨5 / 8, 3 / 4, by norm_num, by norm_num⟩
  let ψ : ℝ → ℝ := fun u => φ u * (u ^ 2 - 1 / 4) + (1 - φ u)
  have hin : ∀ u : ℝ, |u| ≤ 5 / 8 → ψ u = u ^ 2 - 1 / 4 := fun u hu => by
    simp [ψ, φ.one_of_mem_closedBall (show u ∈ Metric.closedBall (0 : ℝ) (5 / 8) by simpa using hu)]
  have hout : ∀ u : ℝ, 5 / 8 ≤ |u| → 0 < ψ u := fun u hu => by
    have h : 9 / 64 ≤ u ^ 2 - 1 / 4 := by nlinarith [abs_nonneg u, sq_abs u]
    show 0 < φ u * (u ^ 2 - 1 / 4) + (1 - φ u)
    nlinarith [mul_le_mul_of_nonneg_left h (φ.nonneg (x := u)), φ.le_one (x := u),
      φ.nonneg (x := u)]
  have hsign : ∀ u : ℝ, (ψ u = 0 ↔ |u| = 1 / 2) ∧ (0 ≤ ψ u ↔ 1 / 2 ≤ |u|) := fun u => by
    rcases le_or_gt |u| (5 / 8) with hu | hu
    · rw [hin u hu, show u ^ 2 - 1 / 4 = (|u| - 1 / 2) * (|u| + 1 / 2) by
        rw [← sq_abs u]; ring]
      have h2 : 0 < |u| + 1 / 2 := by positivity
      rw [mul_eq_zero, mul_nonneg_iff_of_pos_right h2, sub_eq_zero, sub_nonneg]
      exact ⟨⟨fun h => h.resolve_right h2.ne', Or.inl⟩, Iff.rfl⟩
    · exact ⟨⟨fun h => absurd h (hout u hu.le).ne', fun h => by linarith⟩,
        ⟨fun _ => by linarith, fun _ => (hout u hu.le).le⟩⟩
  refine ⟨ψ, (φ.contDiff.mul ((contDiff_id.pow 2).sub contDiff_const)).add
    (contDiff_const.sub φ.contDiff), fun u hu => ?_, fun u => (hsign u).1, fun u => (hsign u).2,
    fun u hu => ?_⟩
  · simp [ψ, φ.zero_of_le_dist (show (3 / 4 : ℝ) ≤ dist u 0 by simpa using hu)]
  · have h : |u| = 1 / 2 := (hsign u).1.1 hu
    have he : ψ =ᶠ[𝓝 u] fun v => v ^ 2 - 1 / 4 :=
      eventually_of_mem ((isOpen_Iio.preimage continuous_abs).mem_nhds
        (show |u| < 5 / 8 by rw [h]; norm_num)) fun v hv => hin v (le_of_lt hv)
    rw [he.deriv_eq]
    simp only [deriv_sub_const_fun, deriv_pow_field]
    intro h0
    simp at h0
    simp [h0] at h

variable {X T : Type*} [TopologicalSpace X] [TopologicalSpace T]

/-- Near a compact set, a 3-manifold with a product neighbourhood of a surface has a smooth
structure and a height that is smooth there, negative exactly on the slab of half width, with
zeros exactly at the two levels of absolute value one half, all regular. -/
theorem exists_smooth_slabHeight (H : ∀ k ≤ 3, Smoothing.HandleStraightens k) [T2Space X]
    [T2Space T] [LocallyCompactSpace T] (hX : ∀ x : X, ∃ φ : OpenPartialHomeomorph X E3,
      x ∈ φ.source)
    (hT : HasPlaneCharts T) {c : T × Ioo (-1 : ℝ) 1 → X} (hc : IsOpenEmbedding c)
    (hcl : IsClosed (c '' {p | |(p.2 : ℝ)| ≤ 3 / 4})) {C : Set X} (hC : IsCompact C) :
    ∃ h : X → ℝ, (∀ x, h x = 0 ↔ ∃ p, c p = x ∧ |(p.2 : ℝ)| = 1 / 2) ∧
      (∀ x, 0 ≤ h x ↔ x ∉ c '' {p | |(p.2 : ℝ)| < 1 / 2}) ∧
      ∃ (W : Opens X) (_ : ChartedSpace E3 W) (O : Set W), IsManifold (𝓡 3) ∞ W ∧ IsOpen O ∧
        C ⊆ Subtype.val '' O ∧ ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun w : W => h w) O ∧
        ∀ w ∈ O, h w = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun w : W => h w) w ≠ 0 := by
  obtain ⟨ψ, hψ, hψ1, hψ0, hψn, hψd⟩ := exists_slabProfile
  let τ : X → ℝ := Function.extend c (fun p => (p.2 : ℝ)) 1
  have hτ : ∀ p, τ (c p) = p.2 := hc.injective.extend_apply _ _
  have hτ1 : ∀ x ∉ range c, τ x = 1 := fun x hx => Function.extend_apply' _ _ _ fun ⟨p, hp⟩ =>
    hx ⟨p, hp⟩
  let slab := c '' {p | |(p.2 : ℝ)| ≤ 3 / 4}
  have hfar : ∀ x ∉ slab, ψ (τ x) = 1 := fun x hx => hψ1 _ <| by
    by_cases hr : x ∈ range c
    · obtain ⟨p, rfl⟩ := hr
      rw [hτ]
      exact le_of_not_ge fun h => hx ⟨p, h, rfl⟩
    · rw [hτ1 x hr]; norm_num
  -- the smooth product near the part of the compact set in the slab
  have hslab : slab ⊆ range c := image_subset_range _ _
  have hK : IsCompact (Prod.fst '' (c ⁻¹' (C ∩ slab))) :=
    ((hc.isInducing.isCompact_preimage_iff (inter_subset_right.trans hslab)).2
      (hC.inter_right hcl)).image continuous_fst
  obtain ⟨P, _, hPm, hKP, hPc, hτs, hτd⟩ := exists_smooth_product hT hc hτ hK
  have hCP : C ∩ slab ⊆ P := fun x hx => hKP <| by
    obtain ⟨p, hp⟩ := hslab hx.2
    exact ⟨p, ⟨⟨p, show c p ∈ C ∩ slab by rw [hp]; exact hx, rfl⟩, mem_univ _⟩, hp⟩
  have hKP' : IsCompact (Subtype.val ⁻¹' (C ∩ slab) : Set P) :=
    (IsEmbedding.subtypeVal.isInducing.isCompact_preimage_iff
      (hCP.trans Subtype.range_coe.superset)).2 (hC.inter_right hcl)
  obtain ⟨W, _, hWm, hCW, V, g, hKV, hgj, hg⟩ := Smoothing.exists_smoothNeighbourhood H
    P.isOpen.isOpenEmbedding_subtypeVal hKP' hC fun x _ => hX x
  refine ⟨fun x => ψ (τ x), fun x => ?_, fun x => ?_, W, inferInstance,
    range g ∪ (Subtype.val ⁻¹' slabᶜ), hWm,
    hg.isOpen_range.union (hcl.isOpen_compl.preimage continuous_subtype_val),
    fun x hx => ?_, ?_, ?_⟩
  · rw [hψ0]
    refine ⟨fun h => ?_, fun ⟨p, hp, h⟩ => by rw [← hp, hτ, h]⟩
    by_cases hr : x ∈ range c
    · obtain ⟨p, rfl⟩ := hr
      exact ⟨p, rfl, hτ p ▸ h⟩
    · norm_num [hτ1 x hr] at h
  · rw [hψn]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rintro ⟨p, hp, rfl⟩
      rw [hτ] at h
      exact absurd h (not_le.2 hp)
    · by_cases hr : x ∈ range c
      · obtain ⟨p, rfl⟩ := hr
        rw [hτ]
        exact le_of_not_gt fun hp => h ⟨p, hp, rfl⟩
      · norm_num [hτ1 x hr]
  · by_cases hs : x ∈ slab
    · exact ⟨⟨x, hCW hx⟩, .inl ⟨⟨⟨x, hCP ⟨hx, hs⟩⟩, hKV ⟨hx, hs⟩⟩, Subtype.ext (hgj _)⟩, rfl⟩
    · exact ⟨⟨x, hCW hx⟩, .inr hs, rfl⟩
  all_goals
    have hcomp : (fun w : W => ψ (τ w)) ∘ g = ψ ∘ fun v : V => τ v.1 :=
      funext fun v => by simp [hgj]
    have hτV : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun v : V => τ v.1 :=
      hτs.comp contMDiff_subtype_val
    have hsm : ∀ v : V, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun w : W => ψ (τ w)) (g v) := fun v => by
      have hl := hg v
      refine (((hψ.comp_contMDiff hτV).contMDiffAt.comp (g v) hl.localInverse_contMDiffAt)
        ).congr_of_eventuallyEq ?_
      filter_upwards [hl.localInverse_eventuallyEq_right] with w hw
      simp only [Function.comp_apply, id_eq] at hw ⊢
      rw [← hgj]
      exact (congrArg (fun w : W => ψ (τ w)) hw).symm
  · intro w hw
    rcases hw with ⟨v, rfl⟩ | hw
    · exact (hsm v).contMDiffWithinAt
    · refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_ |>.contMDiffWithinAt
      filter_upwards [(hcl.isOpen_compl.preimage continuous_subtype_val).mem_nhds hw] with z hz
      exact hfar _ hz
  · rintro w (⟨v, rfl⟩ | hw) h0 hd
    · refine hτd v.1 ?_
      have hψv : ψ (τ v.1) = 0 := by rw [← hgj]; exact h0
      have hsub : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun v : V => τ v.1) v =
          mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z : P => τ z) v.1 :=
        ((mfderiv_comp v ((hτs v.1).mdifferentiableAt (by simp))
          ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp) :
            MDifferentiableAt (𝓡 3) (𝓡 3) (Subtype.val : V → P) v)).trans
              (congrArg _ (mfderiv_subtypeVal_opens V v))).trans
          (ContinuousLinearMap.comp_id _)
      have h1 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (ψ ∘ fun v : V => τ v.1) v = 0 := by
        rw [← hcomp, mfderiv_comp v ((hsm v).mdifferentiableAt (by simp))
          ((hg v).mdifferentiableAt (by simp)), hd]
        rfl
      rw [mfderiv_comp v (hψ.contDiffAt.differentiableAt (by simp)).mdifferentiableAt
        (hτV.mdifferentiableAt (by simp)), mfderiv_eq_fderiv, hsub] at h1
      have hlin : ∀ a : ℝ, fderiv ℝ ψ (τ v.1) a = 0 → a = 0 := fun a ha => by
        rw [fderiv_eq_smul_deriv, smul_eq_mul] at ha
        exact (mul_eq_zero.1 ha).resolve_right (hψd _ hψv)
      exact ContinuousLinearMap.ext fun u => hlin _ (DFunLike.congr_fun h1 u)
    · exact one_ne_zero ((hfar _ hw).symm.trans h0)

end Canon

end
