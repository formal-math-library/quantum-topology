import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscPieces.Caps
import Canon.Other.Proofs.Lemmas.Manifold.Surface.NullhomotopicCurve

/-!
# The disc of the edge beside a slab

When the rim of a meridian disc bounds a disc in the edge, so does the circle at height `τ` on the
side of that disc, inside it, and this smaller disc meets the bands beside the rim exactly from
the height `τ` on.

## Main results

* `Canon.Chartwise.IsMeridianChart.exists_nestedDisc`
* `Canon.Chartwise.IsMeridianChart.exists_sideDisc`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon.Chartwise

/-- The open disc has plane charts. -/
theorem hasPlaneCharts_ball : HasPlaneCharts (ball (0 : ℂ) 1) := fun x =>
  have : Nonempty (ball (0 : ℂ) 1) := ⟨x⟩
  ⟨isOpen_ball.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph, mem_univ x⟩

/-- A simple closed curve in the open disc bounds a disc in it. -/
theorem exists_isDiscMap_ball {w : ℂ → ℂ} (hw : ContinuousOn w (sphere 0 1))
    (hwi : InjOn w (sphere 0 1)) (hwm : MapsTo w (sphere 0 1) (ball 0 1)) :
    ∃ ψ : ℂ → ℂ, IsDiscMap ψ ∧ MapsTo ψ (closedBall 0 1) (ball 0 1) ∧
      ψ '' sphere 0 1 = w '' sphere 0 1 := by
  classical
  let c : ℂ → ℂ := fun z => ‖z‖ • w (‖z‖⁻¹ • z)
  have hdir : ∀ z : ℂ, z ≠ 0 → ‖z‖⁻¹ • z ∈ sphere (0 : ℂ) 1 := fun z hz => by simp [hz]
  have hle : ∀ z, ‖c z‖ ≤ ‖z‖ := fun z => by
    rcases eq_or_ne z 0 with rfl | hz
    · simp [c]
    · rw [norm_smul, norm_norm]
      exact mul_le_of_le_one_right (norm_nonneg z) (mem_ball_zero_iff.1 (hwm (hdir z hz))).le
  have hcm : MapsTo c (closedBall 0 1) (ball 0 1) := fun z hz => by
    rw [mem_ball_zero_iff]
    rcases eq_or_ne z 0 with rfl | hz0
    · simp [c]
    · rw [norm_smul, norm_norm]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (mem_closedBall_zero_iff.1 hz))
        (mem_ball_zero_iff.1 (hwm (hdir z hz0)))
  have hcc : Continuous c := continuous_iff_continuousAt.2 fun z => by
    rcases eq_or_ne z 0 with rfl | hz
    · rw [ContinuousAt, show c 0 = 0 by simp [c]]
      exact squeeze_zero_norm hle (by simpa using (continuous_norm (E := ℂ)).tendsto 0)
    · have h1 : ContinuousOn (fun v : ℂ => ‖v‖⁻¹ • v) {0}ᶜ :=
        (continuousOn_id.norm.inv₀ fun v hv => norm_ne_zero_iff.2 hv).smul continuousOn_id
      exact ((continuous_norm.continuousOn.smul (hw.comp h1 fun v hv => hdir v hv)).continuousAt
        (isOpen_compl_singleton.mem_nhds hz))
  let F : ℂ → ball (0 : ℂ) 1 := fun z =>
    if hz : z ∈ closedBall (0 : ℂ) 1 then ⟨c z, hcm hz⟩ else ⟨0, mem_ball_self one_pos⟩
  have hF : ∀ z ∈ closedBall (0 : ℂ) 1, (F z : ℂ) = c z := fun z hz => by simp only [F, dif_pos hz]
  have hrim : ∀ z ∈ sphere (0 : ℂ) 1, (F z : ℂ) = w z := fun z hz => by
    rw [hF z (sphere_subset_closedBall hz)]
    simp [c, mem_sphere_zero_iff_norm.1 hz]
  obtain ⟨G, hG, hGs⟩ := exists_isDiscMap_of_injOn_sphere hasPlaneCharts_ball (F := F)
    (Topology.IsInducing.subtypeVal.continuousOn_iff.2 (hcc.continuousOn.congr hF))
    fun z hz v hv e => hwi hz hv (by rw [← hrim z hz, e, hrim v hv])
  refine ⟨fun z => G z, ⟨continuous_subtype_val.comp_continuousOn hG.continuousOn,
    fun z hz v hv e => hG.injOn hz hv (Subtype.ext e)⟩, fun z _ => (G z).2, ?_⟩
  rw [← image_image (fun y : ball (0 : ℂ) 1 => (y : ℂ)) G, hGs, image_image]
  exact image_congr hrim

variable {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {f : N → ℝ} {e : OpenPartialHomeomorph (ℂ × ℝ) N} {τ : ℝ}

/-- If the rim of a meridian disc bounds a disc in the edge, there is a side on which the circle
at height `τ` bounds one, off the rim and not beyond it. -/
theorem IsMeridianChart.exists_nestedDisc (he : IsMeridianChart f e)
    (hX : HasPlaneCharts {x // f x = 0}) (hτ : 0 < τ) {δ : ℝ} (hδ : τ ≤ δ)
    (hsrc : ∀ u : ℂ, ∀ t : ℝ, ‖u‖ = 1 → |t| ≤ δ → (u, t) ∈ e.source)
    {q : ℂ → N} (hq : IsDiscMap q) (hqz : MapsTo q (closedBall 0 1) {x | f x = 0})
    (hrim : q '' sphere 0 1 = (fun u => e (u, (0 : ℝ))) '' sphere 0 1) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∃ q₁ : ℂ → N, IsDiscMap q₁ ∧
      MapsTo q₁ (closedBall 0 1) {x | f x = 0} ∧
      q₁ '' sphere 0 1 = (fun u => e (u, s * τ)) '' sphere 0 1 ∧
      (∀ u : ℂ, ‖u‖ = 1 → e (u, (0 : ℝ)) ∉ q₁ '' closedBall 0 1) ∧
      ∀ u : ℂ, ∀ t : ℝ, ‖u‖ = 1 → |t| ≤ δ → e (u, t) ∈ q₁ '' closedBall 0 1 → 0 ≤ s * t := by
  obtain ⟨s, hs, hside⟩ := he.exists_side hX hq hqz (a := 0) (hτ.trans_le hδ) hrim
    fun u t hu ht => hsrc u t hu (by simpa using ht)
  simp only [sub_zero] at hside
  have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  have hss : s * s = 1 := by rw [← abs_mul_abs_self, hs1, one_mul]
  have hst : |s * τ| ≤ δ := by rw [abs_mul, hs1, abs_of_pos hτ]; linarith
  -- the circle at height `τ` read in the disc
  set w : ℂ → ℂ := fun u => invFunOn q (closedBall 0 1) (e (u, s * τ))
  have hwq : ∀ u ∈ sphere (0 : ℂ) 1, e (u, s * τ) ∈ q '' closedBall 0 1 := fun u hu =>
    (hside u _ (mem_sphere_zero_iff_norm.1 hu) hst).2
      (by rw [← mul_assoc, hss, one_mul]; exact hτ.le)
  have hw : ∀ u ∈ sphere (0 : ℂ) 1, w u ∈ closedBall (0 : ℂ) 1 ∧ q (w u) = e (u, s * τ) :=
    fun u hu => ⟨invFunOn_mem (hwq u hu), invFunOn_eq (hwq u hu)⟩
  have hwb : MapsTo w (sphere 0 1) (ball 0 1) := fun u hu => by
    refine mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 (hw u hu).1).lt_of_ne fun h1 => ?_)
    obtain ⟨v, hv, hve⟩ := hrim.subset ⟨_, mem_sphere_zero_iff_norm.2 h1, (hw u hu).2⟩
    have h2 : (0 : ℝ) = s * τ := congrArg Prod.snd (e.injOn
      (hsrc v 0 (mem_sphere_zero_iff_norm.1 hv) (by simpa using hτ.le.trans hδ))
      (hsrc u _ (mem_sphere_zero_iff_norm.1 hu) hst) hve)
    have h3 := abs_eq_zero.2 h2.symm
    rw [abs_mul, hs1, one_mul, abs_of_pos hτ] at h3
    exact hτ.ne' h3
  have hwc : ContinuousOn w (sphere 0 1) :=
    (continuousOn_invFunOn (isCompact_closedBall 0 1) hq.continuousOn hq.injOn).comp
      (e.continuousOn.comp (by fun_prop) fun u hu => hsrc u _ (mem_sphere_zero_iff_norm.1 hu) hst)
      hwq
  have hwi : InjOn w (sphere 0 1) := fun u hu v hv h => congrArg Prod.fst (e.injOn
    (hsrc u _ (mem_sphere_zero_iff_norm.1 hu) hst) (hsrc v _ (mem_sphere_zero_iff_norm.1 hv) hst)
    (by rw [← (hw u hu).2, h, (hw v hv).2]))
  obtain ⟨ψ, hψ, hψm, hψs⟩ := exists_isDiscMap_ball hwc hwi hwb
  have hψc : MapsTo ψ (closedBall 0 1) (closedBall 0 1) := hψm.mono_right ball_subset_closedBall
  refine ⟨s, hs, q ∘ ψ, hq.comp hψ hψc, fun z hz => hqz (hψc hz), ?_, ?_, fun u t hu ht hm => ?_⟩
  · rw [image_comp, hψs, image_image]
    exact image_congr fun u hu => (hw u hu).2
  · rintro u hu ⟨z, hz, hze⟩
    obtain ⟨y, hy, hye⟩ : e (u, (0 : ℝ)) ∈ q '' sphere 0 1 :=
      hrim.symm ▸ mem_image_of_mem (fun u => e (u, (0 : ℝ))) (mem_sphere_zero_iff_norm.2 hu)
    have := hq.injOn (hψc hz) (sphere_subset_closedBall hy) (hze.trans hye.symm)
    exact (mem_ball_zero_iff.1 (hψm hz)).ne (this ▸ mem_sphere_zero_iff_norm.1 hy)
  · obtain ⟨z, hz, hze⟩ := hm
    exact (hside u t hu ht).1 (hze ▸ mem_image_of_mem q (hψc hz))

/-- If the rim of a meridian disc bounds a disc in the edge, there is a side on which the circle
at height `τ` bounds one, which meets the bands beside the rim exactly from that height on. -/
theorem IsMeridianChart.exists_sideDisc (he : IsMeridianChart f e)
    (hX : HasPlaneCharts {x // f x = 0}) (hτ : 0 < τ) (hsrc : slab (2 * τ) ⊆ e.source)
    {q : ℂ → N} (hq : IsDiscMap q) (hqz : MapsTo q (closedBall 0 1) {x | f x = 0})
    (hrim : q '' sphere 0 1 = (fun u => e (u, (0 : ℝ))) '' sphere 0 1) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∃ q₁ : ℂ → N, IsDiscMap q₁ ∧
      MapsTo q₁ (closedBall 0 1) {x | f x = 0} ∧
      q₁ '' sphere 0 1 = (fun u => e (u, s * τ)) '' sphere 0 1 ∧
      ∀ u : ℂ, ∀ t : ℝ, ‖u‖ = 1 → |t| ≤ 2 * τ →
        (e (u, t) ∈ q₁ '' closedBall 0 1 ↔ τ ≤ s * t) := by
  have hmem : ∀ u : ℂ, ∀ t : ℝ, ‖u‖ = 1 → |t| ≤ 2 * τ → (u, t) ∈ e.source := fun u t hu ht =>
    hsrc ⟨mem_closedBall_zero_iff.2 (by linarith), abs_le.1 ht⟩
  obtain ⟨s, hs, q₁, hq₁, hqz₁, hrim₁, hnot, hle⟩ :=
    he.exists_nestedDisc hX hτ (δ := 2 * τ) (by linarith) hmem hq hqz hrim
  have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  have hss : s * s = 1 := by rw [← abs_mul_abs_self, hs1, one_mul]
  obtain ⟨s', hs', hside'⟩ := he.exists_side hX hq₁ (a := s * τ) (δ := τ) hqz₁ hτ hrim₁ fun u t hu ht => hmem u t hu (by
      have := abs_le.1 ht
      rw [abs_le]
      rcases hs with rfl | rfl <;> constructor <;> linarith)
  have hss' : s' = s := by
    rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> first
      | rfl
      | exact absurd ((hside' 1 0 (by simp) (by simp [abs_of_pos hτ])).2 (by nlinarith))
          (hnot 1 (by simp))
  subst hss'
  refine ⟨s', hs, q₁, hq₁, hqz₁, hrim₁, fun u t hu ht => ?_⟩
  have hsub : s' * (t - s' * τ) = s' * t - τ := by rw [mul_sub, ← mul_assoc, hss, one_mul]
  by_cases h : 0 ≤ s' * t
  · rw [hside' u t hu ?_, hsub, sub_nonneg]
    have h1 : |t - s' * τ| = |s' * (t - s' * τ)| := by rw [abs_mul, hs1, one_mul]
    have h2 : s' * t ≤ 2 * τ := (le_abs_self _).trans (by rw [abs_mul, hs1, one_mul]; exact ht)
    rw [h1, hsub, abs_le]
    constructor <;> linarith
  · exact iff_of_false (fun hm => h (hle u t hu ht hm)) (by linarith)

end Canon.Chartwise
