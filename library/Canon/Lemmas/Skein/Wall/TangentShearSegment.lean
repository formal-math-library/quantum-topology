/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Skein.TangleLift
import Canon.Lemmas.Skein.Cut.StraightDefs
import Canon.Lemmas.Skein.Wall.TangentShearChart
import Canon.Lemmas.Skein.Wall.TangentShearModel
import Canon.Lemmas.Skein.Wall.TangentShearProfile
import Canon.Lemmas.Skein.Wall.WallTrace
import Canon.Lemmas.Skein.Wall.XShear

/-!
# The shear at one straight crossing of the wall

A band of a tangle may cross the wall *straight* (`Skein.IsStraightCrossing`): in a vertical
segment across the band, the curves along the band passing from one side of the wall to the
other, possibly tangent to it.  This file makes one such crossing transverse by an interior
diffeotopy of the thickened surface with support in a given neighbourhood of the segment, which
fixes the points of the tangle over the wall and creates no new ones.

The diffeotopy is a family of shears along the coordinate across the wall, in a wall chart in
which the piece of band is a band of the model (`Skein.exists_isWallChart_isHalfBand`), with the
coefficient of `Skein.exists_shearCoeff_of_twoSided` and the cutoff of
`Skein.exists_isXShearFamily_mul_sub`, implanted by
`Skein.KRel.IsWallChart.exists_diffeomorph_family_xShear`.

## Main result

* `Skein.exists_isInteriorDiffeotopy_of_isStraightCrossing`: the diffeotopy for one segment.
-/

open scoped Manifold ContDiff Topology
open Set Function

universe u

namespace Skein

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {W : Set S}

/-- **The shear at one straight crossing.**  Let the piece of band `b` on the rectangle
`[t₀ - τ₁, t₀ + τ₁] × [-1, 1]` cross the wall straight along the segment `t = t₀` and have no
other point over the wall, and let `N` be an open neighbourhood of the segment in which the set
`B` is contained in the piece.  Then there is an interior diffeotopy with support in `N` which
fixes the points of `B` over the wall, sends no other point of `B` over the wall at the times of
`[0, 1]`, and makes the curves along the band transverse to the wall on the segment at the time
`1`. -/
theorem exists_isInteriorDiffeotopy_of_isStraightCrossing [T2Space S]
    (o : Manifold.Orientation (𝓡∂ 2) S) (hW : IsWallCurve (𝓡∂ 2) W) {B : Set (S × ℝ)}
    {b : ℝ × ℝ → S × ℝ} {t₀ τ₁ : ℝ} (hτ₁ : 0 < τ₁)
    (hb : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ b
      (Icc (t₀ - τ₁) (t₀ + τ₁) ×ˢ Icc (-1 : ℝ) 1))
    (hinj : ∀ s ∈ Icc (-1 : ℝ) 1, Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) b
      (Icc (t₀ - τ₁) (t₀ + τ₁) ×ˢ Icc (-1 : ℝ) 1) (t₀, s)))
    (hbW : (b (t₀, 0)).1 ∈ W)
    (hstr : ∀ s ∈ Icc (-1 : ℝ) 1, IsStraightCrossing W b (t₀, s))
    (hoff : ∀ p ∈ Icc (t₀ - τ₁) (t₀ + τ₁) ×ˢ Icc (-1 : ℝ) 1, (b p).1 ∈ W → p.1 = t₀)
    {N : Set (S × ℝ)} (hN : IsOpen N) (hVN : ∀ s ∈ Icc (-1 : ℝ) 1, b (t₀, s) ∈ N)
    (hBN : B ∩ N ⊆ b '' (Icc (t₀ - τ₁) (t₀ + τ₁) ×ˢ Icc (-1 : ℝ) 1)) :
    ∃ Φ : ℝ → S × ℝ → S × ℝ, IsInteriorDiffeotopy ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ ∧
      (∀ u y, y ∉ N → Φ u y = y) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ y ∈ B, y.1 ∈ W → Φ u y = y) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ y ∈ B, (Φ u y).1 ∈ W → y.1 ∈ W) ∧
      ∀ s ∈ Icc (-1 : ℝ) 1, IsTransverseAtB (𝓡∂ 2) W (fun t => (Φ 1 (b (t, s))).1) t₀ := by
  obtain ⟨e, ψ, p, σ, y₀, lo, hi, τ₂, hψ, hσ, hτ₂, h₁, h₂, hpb⟩ :=
    exists_isWallChart_isHalfBand o hW hτ₁ hb hinj hbW hstr hoff
  obtain ⟨c, hc, hd, τ₀, hτ₀, hsign⟩ := exists_shearCoeff_of_twoSided hτ₂.1 h₁ h₂
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσabs : ∀ x : ℝ, |σ * x| = |x| := by
    rcases hσ with rfl | rfl <;> intro x <;> simp
  have hback : ∀ t : ℝ, t₀ + σ * (σ * (t - t₀)) = t := fun t => by
    rw [← mul_assoc, hσσ]; ring
  have h0I : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hsegW : ∀ s ∈ Icc (-1 : ℝ) 1, (b (t₀, s)).1 ∈ W := fun s hs => by
    rw [(hstr 0 h0I).1 s hs]
    exact hbW
  set R : Set (ℝ × ℝ) := Icc (t₀ - τ₁) (t₀ + τ₁) ×ˢ Icc (-1 : ℝ) 1 with hR
  set Far : Set (ℝ × ℝ) := R ∩ {q | τ₀ ≤ |q.1 - t₀|} with hFar
  have hFarc : IsCompact (b '' Far) := by
    have h1 : IsCompact Far := (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le continuous_const (by fun_prop))
    exact h1.image_of_continuousOn (hb.continuousOn.mono inter_subset_left)
  have hψc : Continuous ψ := hψ.isFibreChart.contMDiff.continuous
  set N' : Set (EuclideanSpace ℝ (Fin 3)) := ψ ⁻¹' (N \ b '' Far) with hN'
  have hN'o : IsOpen N' := (hN.sdiff hFarc.isClosed).preimage hψc
  -- the end of the half-bands is the segment
  have hend : ∀ s ∈ Icc (-1 : ℝ) 1, ψ (p (0, s)) = b (t₀, s) := by
    intro s hs
    have := hpb 0 ⟨by linarith [hτ₂.1], hτ₂.1.le⟩ s hs
    simpa using this
  have hp0 : ∀ s ∈ Icc (-1 : ℝ) 1, p (0, s) = !₂[0, y₀, p (0, s) 2] := by
    intro s hs
    have h1 := KRel.eq_vec3 (p (0, s))
    rw [h₁.apply_zero s hs, h₁.apply_one s hs] at h1
    exact h1
  have hseg : ∀ z ∈ Icc lo hi, ∃ s ∈ Icc (-1 : ℝ) 1, p (0, s) = !₂[0, y₀, z] := by
    obtain ⟨r, -, -, hr⟩ := h₁.exists_contDiff_param
    intro z hz
    obtain ⟨hrz, hpz⟩ := hr z hz
    refine ⟨r z, hrz, ?_⟩
    rw [hp0 _ hrz, hpz]
  have hVN' : ∀ z ∈ Icc lo hi, (!₂[0, y₀, z] : EuclideanSpace ℝ (Fin 3)) ∈ N' := by
    intro z hz
    obtain ⟨s, hs, hps⟩ := hseg z hz
    rw [← hps]
    refine ⟨?_, ?_⟩
    · rw [hend s hs]
      exact hVN s hs
    · rintro ⟨q, hq, hqe⟩
      rw [hend s hs] at hqe
      have hqW : (b q).1 ∈ W := by
        rw [hqe]
        exact hsegW s hs
      have h2 : τ₀ ≤ |q.1 - t₀| := hq.2
      rw [hoff q hq.1 hqW, sub_self, abs_zero] at h2
      exact absurd h2 (not_le.2 hτ₀.1)
  have hlh : lo ≤ hi := (h₁.height_mem h0I).1.trans (h₁.height_mem h0I).2
  obtain ⟨g, K, l, hg, hKN, hgl, hl01, hl0, hl1⟩ :=
    exists_isXShearFamily_mul_sub hc y₀ hlh hN'o hVN'
  obtain ⟨Ξ, hΞs, hΞψ, hΞout, hΞbd⟩ := hψ.exists_diffeomorph_family_xShear hg
  -- the shears fix the points over `y₀`
  have hfixq : ∀ u (q : EuclideanSpace ℝ (Fin 3)), q 1 = y₀ →
      KRel.xShear (fun q => g (u, q)) q = q := by
    intro u q hq
    refine KRel.xShear_of_eq ?_
    rw [hgl, hq, sub_self, mul_zero, mul_zero, add_zero]
  -- the points of `B` in the support lie on the piece, near the segment
  have hmoved : ∀ y ∈ B, y ∈ ψ '' K →
      ∃ τ s, |τ| < τ₀ ∧ s ∈ Icc (-1 : ℝ) 1 ∧ y = ψ (p (τ, s)) := by
    rintro y hyB ⟨q, hqK, rfl⟩
    have hqN : ψ q ∈ N \ b '' Far := hKN hqK
    obtain ⟨⟨t, s⟩, hts, hbts⟩ := hBN ⟨hyB, hqN.1⟩
    have hlt : |t - t₀| < τ₀ := by
      by_contra hge
      exact hqN.2 ⟨(t, s), ⟨hts, not_lt.1 hge⟩, hbts⟩
    have hmem : σ * (t - t₀) ∈ Icc (-τ₂) τ₂ := by
      have : |σ * (t - t₀)| ≤ τ₂ := by
        rw [hσabs]
        exact hlt.le.trans hτ₀.2
      exact abs_le.1 this
    refine ⟨σ * (t - t₀), s, by rwa [hσabs], hts.2, ?_⟩
    rw [hpb _ hmem s hts.2, hback, hbts]
  have hΦ : IsInteriorDiffeotopy ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) fun u y => Ξ u y := by
    refine isInteriorDiffeotopy_of_diffeomorph hΞs (fun x => ?_) fun v x hx => ?_
    · by_cases hx : x ∈ ψ '' K
      · obtain ⟨q, -, rfl⟩ := hx
        rw [hΞψ]
        congr 1
        refine KRel.xShear_of_eq ?_
        rw [hgl, hl0, zero_mul, add_zero]
      · exact hΞout 0 x hx
    · refine hΞbd v x ?_
      rw [ModelWithCorners.boundary_of_boundaryless_right] at hx
      exact hx.1
  refine ⟨fun u y => Ξ u y, hΦ, fun u y hy => ?_, fun u hu y hyB hyW => ?_,
    fun u hu y hyB hyW => ?_, fun s hs => ?_⟩
  · -- the support
    refine hΞout u y ?_
    rintro ⟨q, hq, rfl⟩
    exact hy (hKN hq).1
  · -- the points over the wall are fixed
    by_cases hyK : y ∈ ψ '' K
    · obtain ⟨τ, s, hτ, hs, rfl⟩ := hmoved y hyB hyK
      have hx0 : p (τ, s) 0 = 0 := (hψ.fst_mem_wall_iff _).1 hyW
      have hτ0 : τ = 0 := by
        rcases lt_trichotomy τ 0 with hneg | h0 | hpos
        · have := h₂.side (-τ) ⟨by linarith, by linarith [abs_lt.1 hτ, hτ₀.2]⟩ s hs
          simp only [neg_neg] at this
          rw [hx0] at this
          simp at this
        · exact h0
        · have := h₁.side τ ⟨hpos, by linarith [abs_lt.1 hτ, hτ₀.2]⟩ s hs
          rw [hx0] at this
          simp at this
      subst hτ0
      show Ξ u (ψ (p (0, s))) = _
      rw [hΞψ, hfixq u _ (h₁.apply_one s hs)]
    · exact hΞout u y hyK
  · -- no new point over the wall
    by_cases hyK : y ∈ ψ '' K
    · obtain ⟨τ, s, hτ, hs, rfl⟩ := hmoved y hyB hyK
      have hx0 : g (u, p (τ, s)) = 0 := by
        have h1 : (Ξ u (ψ (p (τ, s)))).1 ∈ W := hyW
        rw [hΞψ, hψ.fst_mem_wall_iff] at h1
        simpa using h1
      rw [hgl] at hx0
      rcases lt_trichotomy τ 0 with hneg | h0 | hpos
      · have := (hsign (-τ) ⟨by linarith, by linarith [abs_lt.1 hτ]⟩ s hs _
          (hl01 u (p (τ, s)))).2
        rw [neg_neg] at this
        linarith
      · subst h0
        rw [hψ.fst_mem_wall_iff]
        exact h₁.apply_zero s hs
      · have := (hsign τ ⟨hpos, (abs_lt.1 hτ).2.le⟩ s hs _ (hl01 u (p (τ, s)))).1
        linarith
    · have h1 : (Ξ u y).1 ∈ W := hyW
      rwa [hΞout u y hyK] at h1
  · -- transversality at the time `1`
    set G : ℝ → ℝ := fun τ => p (τ, s) 0 + c (p (τ, s) 2) * (p (τ, s) 1 - y₀) with hG
    have hcoord : ∀ i : Fin 3, HasDerivAt (fun τ => p (τ, s) i)
        (deriv (fun τ => p (τ, s) i) 0) 0 := fun i =>
      (((h₁.contDiff_coord i).comp (contDiff_id.prodMk contDiff_const)).differentiable
        (by simp) 0).hasDerivAt
    have hcH : HasDerivAt (fun τ => c (p (τ, s) 2))
        (deriv c (p (0, s) 2) * deriv (fun τ => p (τ, s) 2) 0) 0 :=
      ((hc.differentiable (by simp) _).hasDerivAt).comp 0 (hcoord 2)
    have hGd : HasDerivAt G (deriv (fun τ => p (τ, s) 0) 0 +
        c (p (0, s) 2) * deriv (fun τ => p (τ, s) 1) 0) 0 := by
      have h3 := (hcoord 0).add (hcH.mul ((hcoord 1).sub_const y₀))
      rw [h₁.apply_one s hs, sub_self, mul_zero, zero_add] at h3
      exact h3
    have hγ0 : (Ξ 1 (b (t₀, s))).1 ∈ e.source := by
      rw [← hend s hs, hΞψ]
      exact hψ.isFibreChart.proj_mem_source _
    refine ⟨e.source, e.open_source.mem_nhds hγ0, fun z => e z 0, hψ.contMDiffOn_chart_zero, ?_,
      (deriv (fun τ => p (τ, s) 0) 0 + c (p (0, s) 2) * deriv (fun τ => p (τ, s) 1) 0) * σ,
      ?_, ?_⟩
    · ext z
      exact ⟨fun hz => ⟨hz.2, (hψ.mem_wall_iff z hz.2).1 hz.1⟩,
        fun hz => ⟨(hψ.mem_wall_iff z hz.1).2 hz.2, hz.1⟩⟩
    · exact mul_ne_zero (hd s hs).ne' (by rcases hσ with rfl | rfl <;> norm_num)
    · have hcomp : HasDerivAt (fun t : ℝ => G (σ * (t - t₀)))
          ((deriv (fun τ => p (τ, s) 0) 0 + c (p (0, s) 2) * deriv (fun τ => p (τ, s) 1) 0) * σ)
          t₀ := by
        have h4 : HasDerivAt (fun t : ℝ => σ * (t - t₀)) σ t₀ := by
          simpa using ((hasDerivAt_id t₀).sub_const t₀).const_mul σ
        have h5 : HasDerivAt G (deriv (fun τ => p (τ, s) 0) 0 +
            c (p (0, s) 2) * deriv (fun τ => p (τ, s) 1) 0) (σ * (t₀ - t₀)) := by
          rw [sub_self, mul_zero]
          exact hGd
        exact h5.comp t₀ h4
      refine hcomp.congr_of_eventuallyEq ?_
      have hl1' : ∀ᶠ τ in 𝓝 (0 : ℝ), l (1, p (τ, s)) = 1 := by
        have hcont : ContinuousAt (fun τ : ℝ => p (τ, s)) 0 :=
          (h₁.contDiff.continuous.comp (by fun_prop)).continuousAt
        have := hl1 _ (h₁.height_mem hs)
        rw [← hp0 s hs] at this
        exact hcont.eventually this
      have hτev : ∀ᶠ t in 𝓝 t₀, σ * (t - t₀) ∈ Icc (-τ₂) τ₂ ∧
          l (1, p (σ * (t - t₀), s)) = 1 := by
        have hcont : ContinuousAt (fun t : ℝ => σ * (t - t₀)) t₀ := by fun_prop
        have h0 : σ * (t₀ - t₀) = 0 := by ring
        have hI : ∀ᶠ τ in 𝓝 (σ * (t₀ - t₀)), τ ∈ Icc (-τ₂) τ₂ := by
          rw [h0]
          exact Icc_mem_nhds (by linarith [hτ₂.1]) hτ₂.1
        have hL : ∀ᶠ τ in 𝓝 (σ * (t₀ - t₀)), l (1, p (τ, s)) = 1 := by
          rw [h0]
          exact hl1'
        exact (hcont.eventually hI).and (hcont.eventually hL)
      filter_upwards [hτev] with t ht
      obtain ⟨htm, htl⟩ := ht
      show e (Ξ 1 (b (t, s))).1 0 = G (σ * (t - t₀))
      have hbt : b (t, s) = ψ (p (σ * (t - t₀), s)) := by
        rw [hpb _ htm s hs, hback]
      rw [hbt, hΞψ, hψ.isFibreChart.chart_proj, Reidemeister.shadowL_apply_zero,
        KRel.xShear_apply_zero, hgl, htl, one_mul]

end Skein
