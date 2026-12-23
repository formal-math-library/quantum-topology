/-
The spliced paths move with the length.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.GluedFamily.Neck
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Topology.Algebra.Order.Archimedean

/-!
# The speed of the spliced paths

The translates of a path which tends to a point and whose velocity is not zero everywhere are
apart in proportion to the translation, up to a fixed distance.  So spliced paths of different
lengths are apart in proportion to the difference of the lengths, whether they are compared around
the neck or in the time of one of the pieces.

## Main results

* `FarTopology.InstantonClosed.exists_translation_lower_bound`: translates of one path.
* `FarTopology.InstantonClosed.preglue_neg`: the mirror of a spliced path.
* `FarTopology.InstantonClosed.exists_preglue_lower_bound`: around the neck.
* `FarTopology.InstantonClosed.exists_preglue_lower_bound_left`: in the time of the first piece.
-/

open Set Filter Topology

noncomputable section

namespace FarTopology.InstantonClosed

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- **Translates of a path are apart** in proportion to the translation, up to a fixed distance,
somewhere in a bounded interval of time. -/
theorem exists_translation_lower_bound {p d : ℝ → Z} {b : Z} (hd : ∀ s, HasDerivAt p (d s) s)
    (hlim : Tendsto p atTop (𝓝 b)) (hne : ∃ s, d s ≠ 0) :
    ∃ k a c : ℝ, 0 < k ∧ ∀ h, 0 < h → ∃ u ∈ Icc a c, k * min 1 h ≤ ‖p (u + h) - p u‖ := by
  obtain ⟨u₀, hu₀⟩ := hne
  have hpc : Continuous p := continuous_iff_continuousAt.2 fun s => (hd s).continuousAt
  have hd₀ : 0 < ‖d u₀‖ := norm_pos_iff.2 hu₀
  obtain ⟨h₀, hh₀, hsmall⟩ : ∃ h₀ > 0, ∀ h, 0 < h → h < h₀ →
      ‖d u₀‖ / 2 * h ≤ ‖p (u₀ + h) - p u₀‖ := by
    have hlin := (Asymptotics.isLittleO_iff.1 (hasDerivAt_iff_isLittleO_nhds_zero.1 (hd u₀)))
      (half_pos hd₀)
    obtain ⟨h₀, hh₀, hball⟩ := Metric.eventually_nhds_iff.1 hlin
    refine ⟨h₀, hh₀, fun h hh hlt => ?_⟩
    have h1 := hball (y := h) (by simpa [abs_of_pos hh] using hlt)
    rw [Real.norm_eq_abs, abs_of_pos hh] at h1
    have h2 : h * ‖d u₀‖ = ‖h • d u₀‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh]
    have h3 := norm_sub_norm_le (h • d u₀) (p (u₀ + h) - p u₀)
    rw [norm_sub_rev (h • d u₀)] at h3
    nlinarith
  obtain ⟨u₁, hu₁⟩ : ∃ u, p u ≠ b := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    have h := hd u₀
    rw [show p = fun _ => b from funext hall] at h
    exact hu₀ (h.unique (hasDerivAt_const u₀ b))
  have hb₁ : 0 < ‖p u₁ - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hu₁)
  obtain ⟨H, hH⟩ : ∃ H, ∀ h, H ≤ h → ‖p u₁ - b‖ / 2 ≤ ‖p (u₁ + h) - p u₁‖ := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hlim _ (half_pos hb₁))
    refine ⟨N - u₁, fun h hh => ?_⟩
    have h1 := hN (u₁ + h) (by linarith)
    rw [dist_eq_norm] at h1
    have h2 := norm_sub_le_norm_sub_add_norm_sub (p u₁) (p (u₁ + h)) b
    rw [norm_sub_rev (p u₁) (p (u₁ + h))] at h2
    linarith
  -- In between, no translation fixes the path, and compactness gives a bound.
  obtain ⟨k, a, c, hk, hmid⟩ : ∃ k a c : ℝ, 0 < k ∧
      ∀ h ∈ Icc h₀ H, ∃ u ∈ Icc a c, k ≤ ‖p (u + h) - p u‖ := by
    refine isCompact_Icc.induction_on (p := fun s => ∃ k a c : ℝ, 0 < k ∧
      ∀ h ∈ s, ∃ u ∈ Icc a c, k ≤ ‖p (u + h) - p u‖) ⟨1, 0, 0, one_pos, fun h hh => hh.elim⟩
      (fun s t hst ⟨k, a, c, hk, h⟩ => ⟨k, a, c, hk, fun x hx => h x (hst hx)⟩) ?_ ?_
    · rintro s t ⟨k, a, c, hk, h⟩ ⟨k', a', c', hk', h'⟩
      refine ⟨min k k', min a a', max c c', lt_min hk hk', fun x hx => ?_⟩
      rcases hx with hx | hx
      · obtain ⟨u, hu, hle⟩ := h x hx
        exact ⟨u, ⟨(min_le_left _ _).trans hu.1, hu.2.trans (le_max_left _ _)⟩,
          (min_le_left _ _).trans hle⟩
      · obtain ⟨u, hu, hle⟩ := h' x hx
        exact ⟨u, ⟨(min_le_right _ _).trans hu.1, hu.2.trans (le_max_right _ _)⟩,
          (min_le_right _ _).trans hle⟩
    · intro h hh
      obtain ⟨u, hu⟩ : ∃ u, p (u + h) ≠ p u := by
        by_contra hall
        simp only [not_exists, not_not] at hall
        have hper : Function.Periodic p h := hall
        have hp₀ : 0 < h := hh₀.trans_le hh.1
        refine hu₁ (tendsto_nhds_unique (tendsto_const_nhds (f := (atTop : Filter ℕ))) ?_)
        have h1 : Tendsto (fun n : ℕ => u₁ + n * h) atTop atTop :=
          tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hp₀)
        refine (hlim.comp h1).congr fun n => ?_
        exact hper.nat_mul n u₁
      have hpos : 0 < ‖p (u + h) - p u‖ := norm_pos_iff.2 (sub_ne_zero.2 hu)
      refine ⟨{x | ‖p (u + h) - p u‖ / 2 < ‖p (u + x) - p u‖},
        mem_nhdsWithin_of_mem_nhds ?_, _, u, u, half_pos hpos,
        fun x hx => ⟨u, ⟨le_rfl, le_rfl⟩, le_of_lt hx⟩⟩
      exact (isOpen_lt continuous_const
        ((hpc.comp (continuous_const_add u)).sub continuous_const).norm).mem_nhds
        (half_lt_self hpos)
  refine ⟨min (‖d u₀‖ / 2) (min k (‖p u₁ - b‖ / 2)), min u₀ (min a u₁), max u₀ (max c u₁),
    lt_min (half_pos hd₀) (lt_min hk (half_pos hb₁)), fun h hh => ?_⟩
  rcases lt_or_ge h h₀ with h1 | h1
  · exact ⟨u₀, ⟨min_le_left _ _, le_max_left _ _⟩, (mul_le_mul (min_le_left _ _) (min_le_right _ _)
      (le_min zero_le_one hh.le) (half_pos hd₀).le).trans (hsmall h hh h1)⟩
  · have hle : min (‖d u₀‖ / 2) (min k (‖p u₁ - b‖ / 2)) * min 1 h ≤
        min k (‖p u₁ - b‖ / 2) :=
      (mul_le_of_le_one_right (le_min (half_pos hd₀).le (le_min hk.le (half_pos hb₁).le))
        (min_le_left _ _)).trans (min_le_right _ _)
    rcases le_or_gt h H with h2 | h2
    · obtain ⟨u, hu, hle'⟩ := hmid h ⟨h1, h2⟩
      exact ⟨u, ⟨((min_le_right _ _).trans (min_le_left _ _)).trans hu.1,
        hu.2.trans ((le_max_left _ _).trans (le_max_right _ _))⟩,
        (hle.trans (min_le_left _ _)).trans hle'⟩
    · exact ⟨u₁, ⟨(min_le_right _ _).trans (min_le_right _ _),
        (le_max_right _ _).trans (le_max_right _ _)⟩,
        (hle.trans (min_le_right _ _)).trans (hH h h2.le)⟩

/-- Reversed, the cut-off becomes its complement. -/
theorem spliceCutOff_neg (t : ℝ) : spliceCutOff (-t) = 1 - spliceCutOff t := by
  have h : (1 : ℝ) - (1 - t) / 2 = (1 - -t) / 2 := by ring
  have h' : (1 : ℝ) - (1 - -t) / 2 = (1 - t) / 2 := by ring
  have hne := (Real.smoothTransition.pos_denom ((1 - t) / 2)).ne'
  rw [spliceCutOff, spliceCutOff, Real.smoothTransition, Real.smoothTransition, h', h] at *
  generalize expNegInvGlue ((1 - t) / 2) = x at *
  generalize expNegInvGlue ((1 - -t) / 2) = y at *
  rw [add_comm y x, one_sub_div hne, add_sub_cancel_left]

/-- **The mirror of a spliced path** is the spliced path of the mirrored pieces. -/
theorem preglue_neg (b : Z) (p p' : ℝ → Z) (T t : ℝ) :
    preglue b p p' T (-t) = preglue b (fun s => p' (-s)) (fun s => p (-s)) T t := by
  simp only [preglue_eq, spliceCutOff_neg, neg_add, neg_sub, sub_sub_cancel, ← sub_eq_add_neg]
  rw [add_comm, show T - t = -t + T by ring]

variable {p d p' d' : ℝ → Z} {b : Z} {C δ : ℝ}

/-- A piece tends to its point. -/
theorem IsDecayingPiece.tendsto (h : IsDecayingPiece p d b C δ) (hδ : 0 < δ) :
    Tendsto p atTop (𝓝 b) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun s => norm_nonneg _)
    ((eventually_ge_atTop 0).mono fun s hs => h.norm_sub_le s hs) ?_
  have h0 : Tendsto (fun s : ℝ => Real.exp (-δ * s)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))
  simpa using h0.const_mul C

/-- **Around the neck spliced paths of different lengths are apart.** -/
theorem exists_preglue_lower_bound (hp : IsDecayingPiece p d b C δ) (hδ : 0 < δ)
    (hne : ∃ s, d s ≠ 0) :
    ∃ k T₀ : ℝ, 0 < k ∧ ∀ T T', T₀ ≤ T → T₀ ≤ T' →
      ∃ t, k * min 1 |T - T'| ≤ ‖preglue b p p' T t - preglue b p p' T' t‖ := by
  obtain ⟨k, a, c, hk, hkey⟩ := exists_translation_lower_bound hp.hasDerivAt (hp.tendsto hδ) hne
  refine ⟨k, c + 1, hk, fun T T' hT hT' => ?_⟩
  wlog hle : T ≤ T' generalizing T T'
  · obtain ⟨t, ht⟩ := this T' T hT' hT (le_of_not_ge hle)
    exact ⟨t, le_of_le_of_eq (by rwa [abs_sub_comm]) (norm_sub_rev _ _)⟩
  rcases hle.eq_or_lt with rfl | hlt
  · exact ⟨0, by simp⟩
  obtain ⟨u, hu, h⟩ := hkey (T' - T) (sub_pos.2 hlt)
  refine ⟨u - T, ?_⟩
  rw [preglue_eq, preglue_eq, spliceCutOff_of_le (t := u - T) (by linarith [hu.2]), abs_sub_comm,
    abs_of_pos (sub_pos.2 hlt), norm_sub_rev]
  rw [show u + (T' - T) = u - T + T' by ring] at h
  simpa using h

/-- **In the time of the first piece spliced paths of different lengths are apart**, if the second
piece moves. -/
theorem exists_preglue_lower_bound_left (hp : IsDecayingPiece p d b C δ)
    (hp' : IsDecayingPiece (fun s => p' (-s)) (fun s => -d' (-s)) b C δ) (hδ : 0 < δ)
    (hne : ∃ s, d' s ≠ 0) :
    ∃ k T₀ : ℝ, 0 < k ∧ ∀ T T', T₀ ≤ T → T₀ ≤ T' →
      ∃ t, k * min 1 |T - T'| ≤ ‖preglue b p p' T (t - T) - preglue b p p' T' (t - T')‖ := by
  obtain ⟨k, a, c, hk, hkey⟩ := exists_translation_lower_bound hp'.hasDerivAt (hp'.tendsto hδ)
    (hne.imp' (fun s => -s) fun s hs => by simpa using hs)
  obtain ⟨u₁, hu₁⟩ : ∃ u, p' u ≠ b := by
    obtain ⟨h, hh⟩ := hkey 1 one_pos
    by_contra hall
    simp only [not_exists, not_not] at hall
    simp [hall] at hh
    linarith
  have hb₁ : 0 < ‖p' u₁ - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hu₁)
  obtain ⟨N, hN⟩ := exists_neck_bounds hp hp' hδ.le
  -- Beyond the time `m` the pieces and the neck are near the point.
  have hexp : Tendsto (fun m : ℝ => (C + N) * Real.exp (-δ * m)) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul (C + N))
  obtain ⟨m, hm1, hm⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (hexp.eventually_le_const (half_pos hb₁))).exists
  refine ⟨min k (‖p' u₁ - b‖ / 2), m + |u₁| + |a| + |c| + 1 + (m + |u₁|),
    lt_min hk (half_pos hb₁), fun T T' hT hT' => ?_⟩
  wlog hle : T ≤ T' generalizing T T'
  · obtain ⟨t, ht⟩ := this T' T hT' hT (le_of_not_ge hle)
    exact ⟨t, le_of_le_of_eq (by rwa [abs_sub_comm]) (norm_sub_rev _ _)⟩
  rcases hle.eq_or_lt with rfl | hlt
  · exact ⟨0, by simp⟩
  rw [abs_sub_comm, abs_of_pos (sub_pos.2 hlt)]
  have habs := And.intro (And.intro (neg_abs_le u₁) (le_abs_self u₁))
    (And.intro (And.intro (neg_abs_le a) (le_abs_self a))
      (And.intro (neg_abs_le c) (le_abs_self c)))
  have hright : ∀ {T t : ℝ}, 1 ≤ t → preglue b p p' T t = p' (t - T) := fun ht => by
    simp [preglue_eq, spliceCutOff_of_ge ht]
  rcases le_or_gt (2 * (T' - T)) (m + |u₁|) with hsmall | hbig
  · obtain ⟨u, hu, h⟩ := hkey (2 * (T' - T)) (by linarith)
    refine ⟨2 * T - u, le_trans (mul_le_mul (min_le_left _ _)
      (min_le_min le_rfl (by linarith)) (le_min zero_le_one (by linarith)) hk.le) (h.trans ?_)⟩
    obtain ⟨⟨-, hc⟩, ⟨-, ha⟩, hc', -⟩ := habs
    rw [hright (by linarith [hu.2, le_abs_self c, abs_nonneg a, abs_nonneg u₁]),
      hright (by linarith [hu.2, le_abs_self c, abs_nonneg a, abs_nonneg u₁]),
      norm_sub_rev (p' (2 * T - u - T - T)), show 2 * T - u - T - T = -u by ring,
      show 2 * T - u - T' - T' = -(u + 2 * (T' - T)) by ring]
  · obtain ⟨⟨hl, hr⟩, -⟩ := habs
    refine ⟨2 * T + u₁, le_trans ((mul_le_mul (min_le_right _ _) (min_le_left _ _)
      (le_min zero_le_one (by linarith)) (half_pos hb₁).le).trans_eq (mul_one _)) ?_⟩
    rw [hright (T := T) (by linarith [abs_nonneg a, abs_nonneg c]),
      show 2 * T + u₁ - T - T = u₁ by ring]
    have hnear : ‖preglue b p p' T' (2 * T + u₁ - T') - b‖ ≤ (C + N) * Real.exp (-δ * m) := by
      have hN0 := hN.1
      have hC := hp.nonneg
      have he : ∀ {x r}, m ≤ r → x ≤ C * Real.exp (-δ * r) →
          x ≤ (C + N) * Real.exp (-δ * m) := fun hr hx => hx.trans
        (mul_le_mul (le_add_of_nonneg_right hN0) (Real.exp_le_exp.2 (by nlinarith))
          (Real.exp_pos _).le (by linarith))
      set t' := 2 * T + u₁ - T' with ht'
      rcases le_or_gt 1 t' with h | h
      · rw [hright h]
        have h' := hp'.norm_sub_le (-(t' - T')) (by linarith)
        simp only [neg_neg] at h'
        exact he (by linarith) h'
      rcases le_or_gt t' (-1) with g | g
      · rw [preglue_eq, spliceCutOff_of_le g]
        simp only [one_smul, sub_self, zero_smul, add_zero]
        exact he (by linarith [abs_nonneg a, abs_nonneg c])
          (hp.norm_sub_le (t' + T') (by linarith [abs_nonneg a, abs_nonneg c]))
      · exact ((hN.2 m T' T' t' t' hm1 (by linarith [abs_nonneg a, abs_nonneg c, abs_nonneg u₁])
          (by linarith [abs_nonneg a, abs_nonneg c, abs_nonneg u₁]) (abs_le.2 ⟨g.le, h.le⟩)
          (abs_le.2 ⟨g.le, h.le⟩)).1.2.2).trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) (Real.exp_pos _).le)
    have h := norm_sub_le_norm_sub_add_norm_sub (p' u₁) (preglue b p p' T' (2 * T + u₁ - T')) b
    linarith

end FarTopology.InstantonClosed

end
