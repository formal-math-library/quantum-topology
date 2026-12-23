import Canon.Lemmas.Links3.Proofs.MarkedDiagram.RadialMap
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# A star-shaped domain whose boundary meets given curves once

Finitely many curves leave the closed unit ball at different points of the unit sphere, possibly
touching it to any order.  Then there is a smooth function `ρ` on the sphere, as small as one likes,
such that each of the curves, followed for a fixed short time, meets the boundary of the star-shaped
domain `‖y‖ ≤ 1 + ρ (direction y)` exactly once.

## Main results

* `Published3.Links.MarkedDiagram.exists_radius`.
-/

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace Published3.Links.MarkedDiagram

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The curve `c` starts on the unit sphere with non-zero velocity and then stays outside the closed
unit ball up to the time `δ`. -/
structure IsTail (δ : ℝ) (c : ℝ → W) : Prop where
  norm_start : ‖c 0‖ = 1
  one_lt_norm : ∀ t ∈ Ioc 0 δ, 1 < ‖c t‖
  contDiffAt : ∀ t ∈ Icc 0 δ, ContDiffAt ℝ ∞ c t
  deriv_ne_zero : deriv c 0 ≠ 0

namespace IsTail

variable {δ : ℝ} {c : ℝ → W}

/-- A tail stays outside the open unit ball. -/
lemma one_le_norm (h : IsTail δ c) {t : ℝ} (ht : t ∈ Icc 0 δ) : 1 ≤ ‖c t‖ := by
  rcases ht.1.eq_or_lt with h0 | h0
  · rw [← h0, h.norm_start]
  · exact (h.one_lt_norm t ⟨h0, ht.2⟩).le

/-- A tail avoids the origin. -/
lemma ne_zero (h : IsTail δ c) {t : ℝ} (ht : t ∈ Icc 0 δ) : c t ≠ 0 :=
  norm_pos_iff.1 (one_pos.trans_le (h.one_le_norm ht))

/-- The distance of a tail from the origin is smooth. -/
lemma contDiffAt_norm (h : IsTail δ c) {t : ℝ} (ht : t ∈ Icc 0 δ) :
    ContDiffAt ℝ ∞ (fun t => ‖c t‖) t :=
  (h.contDiffAt t ht).norm ℝ (h.ne_zero ht)

/-- The direction of a tail is smooth. -/
lemma contDiffAt_direction (h : IsTail δ c) {t : ℝ} (ht : t ∈ Icc 0 δ) :
    ContDiffAt ℝ ∞ (fun t => direction (c t)) t :=
  ((h.contDiffAt_norm ht).inv (norm_ne_zero_iff.2 (h.ne_zero ht))).smul (h.contDiffAt t ht)

/-- A smooth function with positive derivative at a point has positive derivative nearby. -/
lemma exists_pos_forall_deriv_pos {f : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f 0) (hpos : 0 < deriv f 0)
    (hδ : 0 < δ) : ∃ δ₀, 0 < δ₀ ∧ δ₀ ≤ δ ∧ ∀ t ∈ Icc 0 δ₀, 0 < deriv f t := by
  have h1 : ContinuousAt (fderiv ℝ f) 0 := (hf.fderiv_right (m := 0) (by simp)).continuousAt
  have h2 : ContinuousAt (deriv f) 0 := h1.clm_apply continuousAt_const
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (h2.eventually (lt_mem_nhds hpos))
  refine ⟨min (ε / 2) δ, lt_min (half_pos hε) hδ, min_le_right _ _, fun t ht => hball ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
  have := ht.2.trans (min_le_left _ _)
  linarith

/-- A smooth function with positive derivative on an interval grows there. -/
lemma strictMonoOn_of_forall_deriv_pos {f : ℝ → ℝ} {δ₀ : ℝ}
    (hf : ∀ t ∈ Icc 0 δ₀, ContDiffAt ℝ ∞ f t) (hpos : ∀ t ∈ Icc 0 δ₀, 0 < deriv f t) :
    StrictMonoOn f (Icc 0 δ₀) :=
  strictMonoOn_of_deriv_pos (convex_Icc 0 δ₀)
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
    fun t ht => hpos t (interior_subset ht)

/-- Close to its start a tail moves away from the origin, or its direction turns monotonically. -/
lemma exists_alternative (hδ : 0 < δ) (h : IsTail δ c) :
    ∃ δ₀, 0 < δ₀ ∧ δ₀ ≤ δ ∧ (StrictMonoOn (fun t => ‖c t‖) (Icc 0 δ₀) ∨
      ∃ L : W →L[ℝ] ℝ, ∀ t ∈ Icc 0 δ₀, 0 < deriv (fun t => L (direction (c t))) t) := by
  have h0 : (0 : ℝ) ∈ Icc 0 δ := ⟨le_rfl, hδ.le⟩
  have hn := h.contDiffAt_norm h0
  have hd := h.contDiffAt_direction h0
  have hd' := (hd.differentiableAt (by simp)).hasDerivAt
  by_cases hw : deriv (fun t => direction (c t)) 0 = 0
  · have h1 : (fun t => ‖c t‖ • direction (c t)) = c := funext fun t => norm_smul_direction (c t)
    have h2 := (hn.differentiableAt (by simp)).hasDerivAt.smul hd'
    rw [hw, smul_zero, zero_add] at h2
    have h3 : deriv (fun t => ‖c t‖) 0 ≠ 0 := fun h4 => by
      rw [h4, zero_smul] at h2
      exact h.deriv_ne_zero (h1 ▸ h2.deriv)
    have h4 : 0 < deriv (fun t => ‖c t‖) 0 := by
      by_contra h5
      have h6 : 0 < deriv (fun t => -‖c t‖) 0 := by
        rw [deriv.fun_neg]
        exact neg_pos.2 (lt_of_le_of_ne (not_lt.1 h5) h3)
      obtain ⟨δ₀, hδ₀, hle, hpos⟩ := exists_pos_forall_deriv_pos hn.neg h6 hδ
      have h7 := strictMonoOn_of_forall_deriv_pos
        (fun t ht => (h.contDiffAt_norm ⟨ht.1, ht.2.trans hle⟩).neg) hpos ⟨le_rfl, hδ₀.le⟩
        ⟨hδ₀.le, le_rfl⟩ hδ₀
      have h8 := h.one_lt_norm δ₀ ⟨hδ₀, hle⟩
      simp only [h.norm_start] at h7
      linarith
    obtain ⟨δ₀, hδ₀, hle, hpos⟩ := exists_pos_forall_deriv_pos hn h4 hδ
    exact ⟨δ₀, hδ₀, hle, .inl (strictMonoOn_of_forall_deriv_pos
      (fun t ht => h.contDiffAt_norm ⟨ht.1, ht.2.trans hle⟩) hpos)⟩
  · set w := deriv (fun t => direction (c t)) 0 with hwdef
    have h1 : HasDerivAt (fun t => innerSL ℝ w (direction (c t))) (innerSL ℝ w w) 0 :=
      (innerSL ℝ w).hasFDerivAt.comp_hasDerivAt 0 hd'
    obtain ⟨δ₀, hδ₀, hle, hpos⟩ := exists_pos_forall_deriv_pos
      ((innerSL ℝ w).contDiff.contDiffAt.comp 0 hd) (by
        rw [show ((innerSL ℝ w) ∘ fun t => direction (c t)) = fun t => innerSL ℝ w (direction (c t))
          from rfl, h1.deriv, innerSL_apply_apply]
        exact real_inner_self_pos.2 hw) hδ
    exact ⟨δ₀, hδ₀, hle, .inr ⟨innerSL ℝ w, hpos⟩⟩

end IsTail

section Radius

variable {ι : Type*} {δ ε : ℝ} {c : ι → ℝ → W} {τ : ι → ℝ}

/-- The radii `1 + r` in the direction `y` that let every curve, up to the time `δ`, be inside
before the time `τ k`, on the boundary at this time and outside later. -/
def allowed (δ ε : ℝ) (c : ι → ℝ → W) (τ : ι → ℝ) (y : W) : Set ℝ :=
  {r | 0 < r ∧ r < ε ∧ ∀ k, ∀ s ∈ Icc 0 δ, direction (c k s) = y →
    (s < τ k → ‖c k s‖ < 1 + r) ∧ (s = τ k → ‖c k s‖ = 1 + r) ∧ (τ k < s → 1 + r < ‖c k s‖)}

/-- The allowed radii in a direction are an interval. -/
lemma convex_allowed (y : W) : Convex ℝ (allowed δ ε c τ y) := by
  rw [convex_iff_ordConnected]
  refine ⟨fun r hr r' hr' q hq => ⟨hr.1.trans_le hq.1, hq.2.trans_lt hr'.2.1, fun k s hs hy => ?_⟩⟩
  obtain ⟨h1, h2, -⟩ := hr.2.2 k s hs hy
  obtain ⟨-, h2', h3'⟩ := hr'.2.2 k s hs hy
  refine ⟨fun h => (h1 h).trans_le (by linarith [hq.1]), fun h => ?_,
    fun h => lt_of_le_of_lt (by linarith [hq.2]) (h3' h)⟩
  have e1 := h2 h
  have e2 := h2' h
  linarith [hq.1, hq.2]

/-- A function with negative derivative at a zero is positive just before it and negative just after
it. -/
lemma eventually_sign {f : ℝ → ℝ} {d t : ℝ} (hf : HasDerivAt f d t) (hd : d < 0) (h0 : f t = 0) :
    ∀ᶠ s in 𝓝 t, (s < t → 0 < f s) ∧ (t < s → f s < 0) := by
  have h1 := (hasDerivAt_iff_tendsto_slope.1 hf).eventually (gt_mem_nhds hd)
  rw [eventually_nhdsWithin_iff] at h1
  filter_upwards [h1] with s hs
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h2 := hs h.ne
    rw [slope_def_field, h0, sub_zero] at h2
    by_contra h3
    exact absurd h2 (not_lt.2 (div_nonneg_of_nonpos (not_lt.1 h3) (by linarith)))
  · have h2 := hs h.ne'
    rw [slope_def_field, h0, sub_zero] at h2
    by_contra h3
    exact absurd h2 (not_lt.2 (div_nonneg (not_lt.1 h3) (by linarith)))

/-- **Local choice of the radius.** -/
lemma exists_local [Finite ι] (hε : 0 < ε) (h : ∀ k, IsTail δ (c k))
    (hsep : ∀ k l, ∀ s ∈ Icc 0 δ, ∀ t ∈ Icc 0 δ, direction (c k s) = direction (c l t) → k = l)
    (halt : ∀ k, StrictMonoOn (fun t => ‖c k t‖) (Icc 0 δ) ∨
      ∃ L : W →L[ℝ] ℝ, ∀ t ∈ Icc 0 δ, 0 < deriv (fun t => L (direction (c k t))) t)
    (hτ : ∀ k, τ k ∈ Ioo 0 δ) (hτε : ∀ k, ∀ t ∈ Icc 0 (τ k), ‖c k t‖ < 1 + ε) (y : W) :
    ∃ U ∈ 𝓝 y, ∃ g : W → ℝ, ContDiff ℝ ∞ g ∧ ∀ z ∈ U, g z ∈ allowed δ ε c τ z := by
  classical
  have hcont : ∀ k, ContinuousOn (fun t => direction (c k t)) (Icc 0 δ) := fun k t ht =>
    ((h k).contDiffAt_direction ht).continuousAt.continuousWithinAt
  -- the directions of a compact set of times of the curves are a closed set
  have hclosed : ∀ S : ι → Set ℝ, (∀ k, IsCompact (S k) ∧ S k ⊆ Icc 0 δ) →
      IsClosed (⋃ k, (fun t => direction (c k t)) '' S k) := fun S hS =>
    (isCompact_iUnion fun k => (hS k).1.image_of_continuousOn ((hcont k).mono (hS k).2)).isClosed
  by_cases hy : ∃ k, ∃ s ∈ Icc 0 δ, direction (c k s) = y
  swap
  · have hC := hclosed (fun _ => Icc 0 δ) fun k => ⟨isCompact_Icc, subset_rfl⟩
    refine ⟨(⋃ k, (fun t => direction (c k t)) '' Icc 0 δ)ᶜ,
      hC.isOpen_compl.mem_nhds fun hmem => hy ?_, fun _ => ε / 2, contDiff_const,
      fun z hz => ⟨half_pos hε, half_lt_self hε,
        fun k s hs hks => (hz (mem_iUnion.2 ⟨k, s, hs, hks⟩)).elim⟩⟩
    obtain ⟨k, s, hs, hks⟩ := mem_iUnion.1 hmem
    exact ⟨k, s, hs, hks⟩
  obtain ⟨k, s₀, hs₀, hy⟩ := hy
  -- only the curve `k` is near the direction `y`, at times near those with this direction
  have hnear : ∀ T : Set ℝ, (∀ s ∈ Icc 0 δ, direction (c k s) = y → T ∈ 𝓝 s) →
      ∃ U ∈ 𝓝 y, ∀ z ∈ U, ∀ l, ∀ s ∈ Icc 0 δ, direction (c l s) = z → l = k ∧ s ∈ T := by
    intro T hT
    have hS : IsClosed (⋃ l, (fun t => direction (c l t)) ''
        if l = k then Icc 0 δ \ interior T else Icc 0 δ) := hclosed _ fun l => by
      split_ifs
      · exact ⟨isCompact_Icc.diff isOpen_interior, sdiff_subset⟩
      · exact ⟨isCompact_Icc, subset_rfl⟩
    refine ⟨_, hS.isOpen_compl.mem_nhds fun hmem => ?_, fun z hz l s hs hls => ?_⟩
    · obtain ⟨l, s, hs, hls⟩ := mem_iUnion.1 hmem
      have hsI : s ∈ Icc 0 δ := by
        split_ifs at hs
        · exact hs.1
        · exact hs
      obtain rfl : l = k := hsep l k s hsI s₀ hs₀ (hls.trans hy.symm)
      rw [if_pos rfl] at hs
      exact hs.2 (mem_interior_iff_mem_nhds.2 (hT s hsI hls))
    · by_contra hcon
      refine hz (mem_iUnion.2 ⟨l, s, ?_, hls⟩)
      split_ifs with hl
      · exact ⟨hs, fun hT' => hcon ⟨hl, interior_subset hT'⟩⟩
      · exact hs
  have hh := h k
  have hτI : τ k ∈ Icc 0 δ := ⟨(hτ k).1.le, (hτ k).2.le⟩
  have hτ1 : 1 < ‖c k (τ k)‖ := hh.one_lt_norm _ ⟨(hτ k).1, (hτ k).2.le⟩
  have hτ2 : ‖c k (τ k)‖ < 1 + ε := hτε k _ ⟨(hτ k).1.le, le_rfl⟩
  rcases halt k with hmono | ⟨L, hL⟩
  · obtain ⟨U, hU, hUk⟩ := hnear univ fun _ _ _ => univ_mem
    refine ⟨U, hU, fun _ => ‖c k (τ k)‖ - 1, contDiff_const, fun z hz => ⟨by linarith, by linarith,
      fun l s hs hls => ?_⟩⟩
    obtain ⟨rfl, -⟩ := hUk z hz l s hs hls
    rw [add_sub_cancel]
    exact ⟨fun h' => hmono hs hτI h', fun h' => by rw [h'], fun h' => hmono hτI hs h'⟩
  have hℓ : StrictMonoOn (fun t => L (direction (c k t))) (Icc 0 δ) :=
    IsTail.strictMonoOn_of_forall_deriv_pos
      (fun t ht => L.contDiff.contDiffAt.comp t (hh.contDiffAt_direction ht)) hL
  have huniq : ∀ s ∈ Icc 0 δ, direction (c k s) = y → s = s₀ := fun s hs hks =>
    hℓ.injOn hs hs₀ (congrArg L (hks.trans hy.symm))
  have hnorm : ContinuousAt (fun t => ‖c k t‖) s₀ := (hh.contDiffAt_norm hs₀).continuousAt
  rcases lt_trichotomy s₀ (τ k) with hlt | heq | hgt
  · have h1 := hτε k s₀ ⟨hs₀.1, hlt.le⟩
    have h2 := hh.one_le_norm hs₀
    obtain ⟨U, hU, hUk⟩ := hnear {s | s < τ k ∧ ‖c k s‖ < 1 + (‖c k s₀‖ - 1 + ε) / 2}
      fun s hs hks => by
        rw [huniq s hs hks]
        exact (gt_mem_nhds hlt).and (hnorm.eventually (gt_mem_nhds (by linarith)))
    refine ⟨U, hU, fun _ => (‖c k s₀‖ - 1 + ε) / 2, contDiff_const, fun z hz => ⟨by linarith,
      by linarith, fun l s hs hls => ?_⟩⟩
    obtain ⟨rfl, h3, h4⟩ := hUk z hz l s hs hls
    exact ⟨fun _ => h4, fun h' => absurd h' h3.ne, fun h' => absurd h' h3.not_gt⟩
  · rw [heq] at huniq hnorm hs₀ hy
    have ha := hL (τ k) hτI
    have h1 : HasDerivAt (fun t => L (direction (c k t))) _ (τ k) :=
      ((L.contDiff.contDiffAt.comp (τ k) (hh.contDiffAt_direction hτI)).differentiableAt
        (by simp)).hasDerivAt
    have h2 := ((hh.contDiffAt_norm hτI).differentiableAt (by simp)).hasDerivAt
    set a := deriv (fun t => L (direction (c k t))) (τ k)
    set b := deriv (fun t => ‖c k t‖) (τ k)
    set M := (|b| + 1) / a with hM
    have hMa : M * a = |b| + 1 := div_mul_cancel₀ _ ha.ne'
    let g : W → ℝ := fun z => ‖c k (τ k)‖ - 1 - M * (L z - L y)
    have hg : ContDiff ℝ ∞ g :=
      contDiff_const.sub (contDiff_const.mul (L.contDiff.sub contDiff_const))
    have hgy : g y = ‖c k (τ k)‖ - 1 := by simp [g]
    have h3 : HasDerivAt (fun t => 1 + g (direction (c k t)) - ‖c k t‖) (-(M * a) - b) (τ k) := by
      refine (((((h1.sub_const (L y)).const_mul M).const_sub (‖c k (τ k)‖ - 1)).const_add 1).sub
        h2).congr_deriv rfl
    have h4 := eventually_sign h3 (by rw [hMa]; linarith [neg_abs_le b]) (by
      show 1 + g (direction (c k (τ k))) - ‖c k (τ k)‖ = 0
      rw [hy, hgy]
      ring)
    obtain ⟨U, hU, hUk⟩ := hnear _ fun s hs hks => by
      rw [huniq s hs hks]
      exact h4
    have h5 : ∀ᶠ z in 𝓝 y, 0 < g z ∧ g z < ε := by
      have h6 : ContinuousAt g y := hg.continuous.continuousAt
      exact (h6.eventually (lt_mem_nhds (by rw [hgy]; linarith))).and
        (h6.eventually (gt_mem_nhds (by rw [hgy]; linarith)))
    refine ⟨U ∩ {z | 0 < g z ∧ g z < ε}, inter_mem hU h5, g, hg, fun z hz => ⟨hz.2.1, hz.2.2,
      fun l s hs hls => ?_⟩⟩
    obtain ⟨rfl, h6, h7⟩ := hUk z hz.1 l s hs hls
    subst hls
    exact ⟨fun h' => by linarith [h6 h'], fun h' => by
      rw [h', hy, hgy]
      ring, fun h' => by linarith [h7 h']⟩
  · have h2 := hh.one_lt_norm s₀ ⟨(hτ k).1.trans hgt, hs₀.2⟩
    set r := min ((‖c k s₀‖ - 1) / 2) (ε / 2) with hr
    have hr0 : 0 < r := lt_min (by linarith) (by linarith)
    have hr1 : r ≤ (‖c k s₀‖ - 1) / 2 := min_le_left _ _
    have hr2 : r ≤ ε / 2 := min_le_right _ _
    obtain ⟨U, hU, hUk⟩ := hnear {s | τ k < s ∧ 1 + r < ‖c k s‖}
      fun s hs hks => by
        rw [huniq s hs hks]
        exact (lt_mem_nhds hgt).and (hnorm.eventually (lt_mem_nhds (by linarith)))
    refine ⟨U, hU, fun _ => r, contDiff_const, fun z hz => ⟨hr0, by linarith,
      fun l s hs hls => ?_⟩⟩
    obtain ⟨rfl, h3, h4⟩ := hUk z hz l s hs hls
    exact ⟨fun h' => absurd h' h3.not_gt, fun h' => absurd h' h3.ne', fun _ => h4⟩

/-- **A star-shaped domain whose boundary meets every tail once.** -/
theorem exists_radius [Finite ι] [FiniteDimensional ℝ W] (hδ : 0 < δ) (h : ∀ k, IsTail δ (c k))
    (hinj : Function.Injective fun k => c k 0) :
    ∃ δ₀, 0 < δ₀ ∧ δ₀ ≤ δ ∧
      (∀ k l, ∀ s ∈ Icc 0 δ₀, ∀ t ∈ Icc 0 δ₀, c k s = c l t → k = l ∧ s = t) ∧
      ∀ ε > 0, ∃ (ρ : W → ℝ) (τ : ι → ℝ), ContDiff ℝ ∞ ρ ∧ (∀ y, 0 < ρ y ∧ ρ y < ε) ∧
        ∀ k, τ k ∈ Ioo 0 δ₀ ∧ ∀ t ∈ Icc 0 δ₀,
          (‖c k t‖ < 1 + ρ (direction (c k t)) ↔ t < τ k) ∧
          (‖c k t‖ ≤ 1 + ρ (direction (c k t)) ↔ t ≤ τ k) := by
  choose δ₁ hδ₁ hle₁ halt using fun k => IsTail.exists_alternative hδ (h k)
  obtain ⟨U, hU, hUd⟩ := (finite_range fun k => c k 0).t2_separation
  have h0 : (0 : ℝ) ∈ Icc 0 δ := ⟨le_rfl, hδ.le⟩
  have hev : ∀ k, ∀ᶠ t in 𝓝 (0 : ℝ), direction (c k t) ∈ U (c k 0) := fun k =>
    ((h k).contDiffAt_direction h0).continuousAt.eventually ((hU (c k 0)).2.mem_nhds (by
      show direction (c k 0) ∈ _
      rw [direction_of_norm_eq_one (h k).norm_start]
      exact (hU _).1))
  choose δ₂ hδ₂ hball using fun k => Metric.eventually_nhds_iff.1 (hev k)
  obtain ⟨δ₀, hδ₀, hle, hle₁', hle₂⟩ :
      ∃ δ₀, 0 < δ₀ ∧ δ₀ ≤ δ ∧ (∀ k, δ₀ ≤ δ₁ k) ∧ ∀ k, δ₀ < δ₂ k := by
    have e1 : ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < d := eventually_mem_nhdsWithin
    have e2 : ∀ᶠ d in 𝓝[>] (0 : ℝ), d ≤ δ := (ge_mem_nhds hδ).filter_mono nhdsWithin_le_nhds
    have e3 : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ k, d ≤ δ₁ k := eventually_all.2 fun k =>
      (ge_mem_nhds (hδ₁ k)).filter_mono nhdsWithin_le_nhds
    have e4 : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ k, d < δ₂ k := eventually_all.2 fun k =>
      (gt_mem_nhds (hδ₂ k)).filter_mono nhdsWithin_le_nhds
    exact ((e1.and e2).and (e3.and e4)).exists.imp fun d hd => ⟨hd.1.1, hd.1.2, hd.2.1, hd.2.2⟩
  have hmemU : ∀ k, ∀ t ∈ Icc 0 δ₀, direction (c k t) ∈ U (c k 0) := fun k t ht => hball k (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact ht.2.trans_lt (hle₂ k))
  have h' : ∀ k, IsTail δ₀ (c k) := fun k => ⟨(h k).norm_start,
    fun t ht => (h k).one_lt_norm t ⟨ht.1, ht.2.trans hle⟩,
    fun t ht => (h k).contDiffAt t ⟨ht.1, ht.2.trans hle⟩, (h k).deriv_ne_zero⟩
  have hsep : ∀ k l, ∀ s ∈ Icc 0 δ₀, ∀ t ∈ Icc 0 δ₀,
      direction (c k s) = direction (c l t) → k = l := by
    intro k l s hs t ht hst
    by_contra hkl
    exact (hUd (mem_range_self k) (mem_range_self l) fun h => hkl (hinj h)).le_bot
      ⟨hmemU k s hs, hst ▸ hmemU l t ht⟩
  have halt' : ∀ k, StrictMonoOn (fun t => ‖c k t‖) (Icc 0 δ₀) ∨
      ∃ L : W →L[ℝ] ℝ, ∀ t ∈ Icc 0 δ₀, 0 < deriv (fun t => L (direction (c k t))) t := fun k =>
    (halt k).imp (fun h => h.mono (Icc_subset_Icc_right (hle₁' k)))
      fun ⟨L, hL⟩ => ⟨L, fun t ht => hL t ⟨ht.1, ht.2.trans (hle₁' k)⟩⟩
  refine ⟨δ₀, hδ₀, hle, fun k l s hs t ht hst => ?_, fun ε hε => ?_⟩
  · obtain rfl := hsep k l s hs t ht (congrArg direction hst)
    refine ⟨rfl, ?_⟩
    rcases halt' k with hm | ⟨L, hL⟩
    · exact hm.injOn hs ht (congrArg norm hst)
    · exact (IsTail.strictMonoOn_of_forall_deriv_pos
        (fun t ht => L.contDiff.contDiffAt.comp t ((h' k).contDiffAt_direction ht)) hL).injOn hs ht
          (congrArg (fun y => L (direction y)) hst)
  · have hτ : ∀ k, ∃ τ ∈ Ioo 0 δ₀, ∀ t ∈ Icc 0 τ, ‖c k t‖ < 1 + ε := by
      intro k
      have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), ‖c k t‖ < 1 + ε :=
        ((h k).contDiffAt_norm h0).continuousAt.eventually (gt_mem_nhds (by
          show ‖c k 0‖ < _
          rw [(h k).norm_start]
          linarith))
      obtain ⟨η, hη, hb⟩ := Metric.eventually_nhds_iff.1 h1
      refine ⟨min η δ₀ / 2, ⟨by positivity, ?_⟩, fun t ht => hb ?_⟩
      · have := min_le_right η δ₀
        linarith
      · rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
        have := min_le_left η δ₀
        have := ht.2
        have : 0 < min η δ₀ := lt_min hη hδ₀
        linarith
    choose τ hτ hτε using hτ
    obtain ⟨ρ, hρ⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n := ⊤)
      (t := allowed δ₀ ε c τ) (modelWithCornersSelf ℝ W) convex_allowed fun y => by
        obtain ⟨V, hV, g, hg, hgV⟩ := exists_local hε h' hsep halt' hτ hτε y
        exact ⟨V, hV, g, hg.contMDiff.contMDiffOn, hgV⟩
    refine ⟨ρ, τ, ρ.contMDiff.contDiff, fun y => ⟨(hρ y).1, (hρ y).2.1⟩, fun k => ⟨hτ k,
      fun t ht => ?_⟩⟩
    obtain ⟨h1, h2, h3⟩ := (hρ (direction (c k t))).2.2 k t ht rfl
    rcases lt_trichotomy t (τ k) with h4 | h4 | h4
    · exact ⟨iff_of_true (h1 h4) h4, iff_of_true (h1 h4).le h4.le⟩
    · exact ⟨iff_of_false (h2 h4).not_lt h4.not_lt, iff_of_true (h2 h4).le h4.le⟩
    · exact ⟨iff_of_false (h3 h4).not_gt h4.not_gt, iff_of_false (h3 h4).not_ge h4.not_ge⟩

end Radius

end Published3.Links.MarkedDiagram
