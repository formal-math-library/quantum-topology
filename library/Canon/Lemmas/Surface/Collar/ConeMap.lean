/-
Maps on the angles and levels of the cone, read above the graph of a height.
-/
import Canon.Lemmas.Surface.Collar.ConeAngle

/-!
# Maps read on the cone

A map of the angle in `ℝ` and the share in `[0, 1]` of the top level which has one value at the
share `0` is read at the points above the graph of a height through the angle and the level.  It
stays continuous down to the level `0`, because the angles of nearby points are bounded.

These are auxiliary definitions for the proof of the classification of mapping classes; none of
them is a notion of a source.

* `Surface.Collar.coneRead`, `Surface.Collar.IsHeight.continuousOn_coneRead`.
-/

noncomputable section

open Set Function Filter MeasureTheory
open scoped Topology

namespace Surface.Collar

variable {W H : ℝ} {δ : ℝ → ℝ} {Z : Type*}

/-- The value of `f` at the angle and the share of the level of a point above the graph. -/
def coneRead (f : ℝ → ℝ → Z) (δ : ℝ → ℝ) (H u s : ℝ) : Z :=
  f (angle δ H u s) (s / H)

namespace IsHeight

/-- The cone over a point is narrow. -/
theorem abs_coneX_le (h : IsHeight W δ) (u : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    |coneX δ u s| ≤ (|u| + W) * s := by
  rw [coneX, max_eq_left hs]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := s)
    (C := |u| + W) (f := levelMid δ u) fun σ hσ => by
      rw [uIoc_of_le hs] at hσ
      have h1 := h.abs_levelMid_sub_le u hσ.1.le
      have h2 := abs_sub_abs_le_abs_sub (levelMid δ u σ) u
      rw [Real.norm_eq_abs]
      linarith
  rwa [Real.norm_eq_abs, sub_zero, abs_of_nonneg hs] at this

variable (h : IsHeight W δ) (hH : ∀ u, δ u < H)

include h hH

/-- A map on angles and shares with one value at the share `0` is continuous above the graph. -/
theorem continuousOn_coneRead [TopologicalSpace Z] {f : ℝ → ℝ → Z}
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (univ ×ˢ Icc 0 1))
    (h0 : ∀ θ θ', f θ 0 = f θ' 0) :
    ContinuousOn (fun p : ℝ × ℝ => coneRead f δ H p.1 p.2) (univ ×ˢ Icc 0 H) := by
  have hpos := h.top_pos hH
  have hmap : ∀ p ∈ (univ : Set ℝ) ×ˢ Icc 0 H, (p : ℝ × ℝ).2 / H ∈ Icc (0 : ℝ) 1 := fun p hp =>
    ⟨div_nonneg hp.2.1 hpos.le, (div_le_one hpos).2 hp.2.2⟩
  rintro ⟨u₀, s₀⟩ hp₀
  rcases (hp₀.2.1 : 0 ≤ s₀).eq_or_lt with rfl | hs₀
  swap
  · refine ContinuousWithinAt.comp (g := fun p : ℝ × ℝ => f p.1 p.2)
      (f := fun p : ℝ × ℝ => (angle δ H p.1 p.2, p.2 / H)) (hf _ ⟨trivial, hmap _ hp₀⟩)
      (ContinuousAt.continuousWithinAt ?_) fun p hp => ⟨trivial, hmap p hp⟩
    exact ((h.continuousOn_angle hH).continuousAt
      ((isOpen_ne_fun continuous_snd continuous_const).mem_nhds hs₀.ne')).prodMk
        (continuousAt_snd.div_const H)
  rw [ContinuousWithinAt, coneRead, zero_div, h0 _ 0]
  intro O hO
  -- the angles near the point are bounded
  set M := H * (|u₀| + 1 + W)
  obtain ⟨a, ha⟩ := h.surjective_top hH (-M)
  obtain ⟨b, hb⟩ := h.surjective_top hH M
  simp only at ha hb
  obtain ⟨V, hV, hVO⟩ : ∃ V ∈ 𝓝 (0 : ℝ), ∀ σ ∈ V, σ ∈ Icc (0 : ℝ) 1 →
      ∀ θ ∈ Icc a b, f θ σ ∈ O := by
    have key : ∀ θ ∈ Icc a b, ∀ᶠ z in 𝓝 θ ×ˢ 𝓝 (0 : ℝ),
        z.2 ∈ Icc (0 : ℝ) 1 → f z.1 z.2 ∈ O := fun θ _ => by
      rw [← nhds_prod_eq]
      have : {z : ℝ × ℝ | f z.1 z.2 ∈ O} ∈ 𝓝[univ ×ˢ Icc 0 1] (θ, 0) :=
        hf (θ, 0) ⟨trivial, le_rfl, zero_le_one⟩ (show O ∈ 𝓝 (f θ 0) by rwa [h0 θ 0])
      exact (eventually_nhdsWithin_iff.1 this).mono fun z hz h1 => hz ⟨trivial, h1⟩
    have h1 : ∀ᶠ z in 𝓝ˢ (Icc a b) ×ˢ 𝓝 (0 : ℝ), z.2 ∈ Icc (0 : ℝ) 1 → f z.1 z.2 ∈ O :=
      (isCompact_Icc.mem_nhdsSet_prod_of_forall key)
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 h1
    exact ⟨B, hB, fun σ hσ h01 θ hθ => hAB (mk_mem_prod (subset_of_mem_nhdsSet hA hθ) hσ) h01⟩
  rw [mem_map]
  filter_upwards [nhdsWithin_le_nhds ((continuous_snd.div_const H).continuousAt.preimage_mem_nhds
    (show V ∈ 𝓝 (((u₀, (0 : ℝ)) : ℝ × ℝ).2 / H) by simpa using hV)),
    nhdsWithin_le_nhds (continuous_fst.continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds u₀ one_pos)), self_mem_nhdsWithin] with p hpV hpu hp
  rcases (hp.2.1 : 0 ≤ p.2).eq_or_lt with e | e
  · show f _ (p.2 / H) ∈ O
    rw [← e, zero_div, h0 _ 0]
    exact mem_of_mem_nhds hO
  refine hVO _ hpV (hmap p hp) _ ?_
  have hb' : |p.1| ≤ |u₀| + 1 := by
    rw [mem_preimage, Metric.mem_ball, Real.dist_eq] at hpu
    linarith [abs_sub_abs_le_abs_sub p.1 u₀]
  have hx : |H * coneX δ p.1 p.2 / p.2| ≤ M := by
    rw [abs_div, abs_mul, abs_of_pos hpos, abs_of_pos e, div_le_iff₀ e, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((h.abs_coneX_le p.1 e.le).trans
      (mul_le_mul_of_nonneg_right (by linarith) e.le)) hpos.le
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  rw [← h.coneX_rayAngle hH (coneX δ p.1 p.2) p.2] at h1 h2
  rw [← ha] at h1
  rw [← hb] at h2
  exact ⟨(h.strictMono_top hH).le_iff_le.1 h1, (h.strictMono_top hH).le_iff_le.1 h2⟩

end IsHeight

end Surface.Collar

end
