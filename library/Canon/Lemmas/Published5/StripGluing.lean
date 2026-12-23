/-
Gluing two maps of the disk along a long strip.
-/
import Canon.Lemmas.FloerAnalysis.CPT.StripPath

/-!
# Gluing along a long strip

Two maps of the disk, seen as maps of the strip `[0, 1] × ℝ`, that agree at the upper end of the
first and the lower end of the second can be glued to a map of the strip that is the first one far
below the middle of `[0, r]` and the second one, moved up by `r`, far above it.

## Main results

* `Published5.exists_glued`: the glued map.
-/

noncomputable section

open Set Filter Metric
open FloerAnalysis.StripPath
open scoped Topology unitInterval

namespace Published5

/-- An increasing function on `t < r / 2` that is `t` for `t ≤ r / 4` and tends to infinity. -/
def stretch (r t : ℝ) : ℝ := t + max 0 (t - r / 4) / (r / 2 - t)

/-- Its values. -/
theorem stretch_of_le {r t : ℝ} (h : t ≤ r / 4) : stretch r t = t := by
  rw [stretch, max_eq_left (by linarith), zero_div, add_zero]

/-- It moves points up. -/
theorem le_stretch {r t : ℝ} (h : t < r / 2) : t ≤ stretch r t :=
  le_add_of_nonneg_right (div_nonneg (le_max_left _ _) (by linarith))

/-- It is continuous where it is used. -/
theorem continuousAt_stretch {r t : ℝ} (h : t < r / 2) : ContinuousAt (stretch r) t := by
  unfold stretch
  exact ContinuousAt.add (by fun_prop) (ContinuousAt.div (by fun_prop) (by fun_prop)
    (by linarith))

/-- It tends to infinity. -/
theorem tendsto_stretch {r : ℝ} (hr : 0 < r) : Tendsto (stretch r) (𝓝[<] (r / 2)) atTop := by
  have h1 : Tendsto (fun t : ℝ => max 0 (t - r / 4)) (𝓝[<] (r / 2)) (𝓝 (max 0 (r / 2 - r / 4))) :=
    (by fun_prop : Continuous fun t : ℝ => max 0 (t - r / 4)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have h2 : Tendsto (fun t : ℝ => (r / 2 - t)⁻¹) (𝓝[<] (r / 2)) atTop := by
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact (Continuous.tendsto' (by fun_prop) _ _ (sub_self _)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht using sub_pos.2 (mem_Iio.1 ht)
  have h3 : Tendsto (fun t : ℝ => t) (𝓝[<] (r / 2)) (𝓝 (r / 2)) := nhdsWithin_le_nhds
  exact h3.add_atTop (h1.pos_mul_atTop (lt_max_of_lt_right (by linarith)) h2)

variable {X : Type*} [TopologicalSpace X]

/-- Two maps of the disk that agree at the upper and the lower end can be glued along a strip of
length `r`. -/
theorem exists_glued {f g : C(closedBall (0 : ℂ) 1, X)} (hfg : f topPoint = g bottomPoint) {r : ℝ}
    (hr : 0 < r) : ∃ u : C(closedBall (0 : ℂ) 1, X), u bottomPoint = f bottomPoint ∧
      u topPoint = g topPoint ∧
      (∀ t < r / 2, stripArc u t = stripArc f (stretch r t)) ∧
      (∀ t > r / 2, stripArc u t = stripArc g (-stretch r (r - t))) ∧
      stripArc u (r / 2) = ContinuousMap.const I (f topPoint) := by
  set F : ℝ → C(I, X) := fun t => if t < r / 2 then stripArc f (stretch r t) else
    if t = r / 2 then ContinuousMap.const I (f topPoint) else stripArc g (-stretch r (r - t))
    with hF
  have F1 : ∀ t < r / 2, F t = stripArc f (stretch r t) := fun t ht => if_pos ht
  have F2 : ∀ t > r / 2, F t = stripArc g (-stretch r (r - t)) := fun t ht => by
    rw [hF]
    simp only
    rw [if_neg ht.not_gt, if_neg ht.ne']
  have F3 : F (r / 2) = ContinuousMap.const I (f topPoint) := by
    rw [hF]
    simp
  have hc : Continuous F := continuous_iff_continuousAt.2 fun t => by
    rcases lt_trichotomy t (r / 2) with ht | rfl | ht
    · exact ((stripArc f).continuous.continuousAt.comp (continuousAt_stretch ht)).congr
        (by filter_upwards [Iio_mem_nhds ht] with a ha using (F1 a ha).symm)
    · rw [continuousAt_iff_continuous_left'_right', ContinuousWithinAt, ContinuousWithinAt, F3]
      refine ⟨((tendsto_stripArc_atTop f).comp (tendsto_stretch hr)).congr' ?_, ?_⟩
      · filter_upwards [self_mem_nhdsWithin] with a ha using (F1 a ha).symm
      · rw [hfg]
        have h1 : Tendsto (fun t : ℝ => r - t) (𝓝[>] (r / 2)) (𝓝[<] (r / 2)) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · exact (Continuous.tendsto' (by fun_prop) _ _ (sub_half r)).mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with a ha
            rw [mem_Iio]
            linarith [show r / 2 < a from ha]
        refine ((tendsto_stripArc_atBot g).comp
          (tendsto_neg_atTop_atBot.comp ((tendsto_stretch hr).comp h1))).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with a ha using (F2 a ha).symm
    · have h1 : ContinuousAt (fun t => -stretch r (r - t)) t :=
        (ContinuousAt.comp (g := stretch r) (f := fun t => r - t)
          (continuousAt_stretch (by linarith)) (by fun_prop)).neg
      exact ((stripArc g).continuous.continuousAt.comp h1).congr
        (by filter_upwards [Ioi_mem_nhds ht] with a ha using (F2 a ha).symm)
  have hb : Tendsto F atBot (𝓝 (ContinuousMap.const I (f bottomPoint))) := by
    refine (tendsto_stripArc_atBot f).congr' ?_
    filter_upwards [eventually_le_atBot (r / 4)] with t ht
    exact ((F1 t (by linarith)).trans (by rw [stretch_of_le ht])).symm
  have ht : Tendsto F atTop (𝓝 (ContinuousMap.const I (g topPoint))) := by
    refine ((tendsto_stripArc_atTop g).comp
      (tendsto_atTop_add_const_right _ (-r) tendsto_id)).congr' ?_
    filter_upwards [eventually_ge_atTop (3 * r / 4)] with t ht
    refine (congrArg (stripArc g) ?_).trans (F2 t (by linarith)).symm
    rw [stretch_of_le (by linarith)]
    simp [sub_eq_add_neg]
  obtain ⟨u, h1, h2, h3⟩ := exists_stripArc_eq ⟨F, hc⟩ hb ht
  exact ⟨u, h2, h3, fun t ht => by rw [h1]; exact F1 t ht, fun t ht => by rw [h1]; exact F2 t ht,
    by rw [h1]; exact F3⟩

/-! ### Convergence off an end -/

/-- A compact set of points other than the upper end lies below some height. -/
theorem exists_below {K : Set (closedBall (0 : ℂ) 1)} (hK : IsCompact K) (h : topPoint ∉ K) :
    ∃ R : ℝ, ∀ z ∈ K, z = bottomPoint ∨ ∃ t ≤ R, ∃ s, z = stripPoint (t, s) := by
  obtain ⟨R, hR⟩ := exists_forall_mem_top (hK.isClosed.isOpen_compl.mem_nhds h)
  refine ⟨R, fun z hz => ?_⟩
  rcases eq_or_mem_range z with rfl | rfl | ⟨p, rfl⟩
  · exact Or.inl rfl
  · exact absurd hz h
  · exact Or.inr ⟨p.1, le_of_not_ge fun hp => hR p hp hz, p.2, rfl⟩

/-- A compact set of points other than the lower end lies above some height. -/
theorem exists_above {K : Set (closedBall (0 : ℂ) 1)} (hK : IsCompact K) (h : bottomPoint ∉ K) :
    ∃ R : ℝ, ∀ z ∈ K, z = topPoint ∨ ∃ t ≥ R, ∃ s, z = stripPoint (t, s) := by
  obtain ⟨R, hR⟩ := exists_forall_mem_bottom (hK.isClosed.isOpen_compl.mem_nhds h)
  refine ⟨R, fun z hz => ?_⟩
  rcases eq_or_mem_range z with rfl | rfl | ⟨p, rfl⟩
  · exact absurd hz h
  · exact Or.inl rfl
  · exact Or.inr ⟨p.1, le_of_not_ge fun hp => hR p hp hz, p.2, rfl⟩

/-- Maps that agree with `f` up to larger and larger heights converge to `f` off the upper end. -/
theorem tendsto_restrict_top {u : ℕ → C(closedBall (0 : ℂ) 1, X)} {f : C(closedBall (0 : ℂ) 1, X)}
    (hb : ∀ᶠ n in atTop, u n bottomPoint = f bottomPoint)
    (h : ∀ R, ∀ᶠ n in atTop, ∀ t ≤ R, stripArc (u n) t = stripArc f t) :
    Tendsto (fun n => (u n).restrict {z : closedBall (0 : ℂ) 1 | (z : ℂ) ≠ Complex.I}) atTop
      (𝓝 (f.restrict {z : closedBall (0 : ℂ) 1 | (z : ℂ) ≠ Complex.I})) := by
  refine ContinuousMap.tendsto_nhds_compactOpen.2 fun K hK U _ hKU => ?_
  obtain ⟨R, hR⟩ := exists_below (hK.image continuous_subtype_val)
    (by rintro ⟨z, -, hz⟩; exact z.2 (congrArg Subtype.val hz))
  filter_upwards [hb, h R] with n h1 h2 z hz
  have h3 : u n z = f z := by
    rcases hR z (mem_image_of_mem _ hz) with h3 | ⟨t, ht, s, h3⟩
    · rw [h3, h1]
    · rw [h3]
      exact DFunLike.congr_fun (h2 t ht) s
  change u n z ∈ U
  rw [h3]
  exact hKU hz

/-- Maps that agree with `f` down to lower and lower heights converge to `f` off the lower end. -/
theorem tendsto_restrict_bottom {u : ℕ → C(closedBall (0 : ℂ) 1, X)}
    {f : C(closedBall (0 : ℂ) 1, X)} (hb : ∀ᶠ n in atTop, u n topPoint = f topPoint)
    (h : ∀ R, ∀ᶠ n in atTop, ∀ t ≥ R, stripArc (u n) t = stripArc f t) :
    Tendsto (fun n => (u n).restrict {z : closedBall (0 : ℂ) 1 | (z : ℂ) ≠ -Complex.I}) atTop
      (𝓝 (f.restrict {z : closedBall (0 : ℂ) 1 | (z : ℂ) ≠ -Complex.I})) := by
  refine ContinuousMap.tendsto_nhds_compactOpen.2 fun K hK U _ hKU => ?_
  obtain ⟨R, hR⟩ := exists_above (hK.image continuous_subtype_val)
    (by rintro ⟨z, -, hz⟩; exact z.2 (congrArg Subtype.val hz))
  filter_upwards [hb, h R] with n h1 h2 z hz
  have h3 : u n z = f z := by
    rcases hR z (mem_image_of_mem _ hz) with h3 | ⟨t, ht, s, h3⟩
    · rw [h3, h1]
    · rw [h3]
      exact DFunLike.congr_fun (h2 t ht) s
  change u n z ∈ U
  rw [h3]
  exact hKU hz

/-- The values of converging maps at converging points converge. -/
theorem tendsto_eval {p : ℂ} {u : ℕ → C(closedBall (0 : ℂ) 1, X)} {f : C(closedBall (0 : ℂ) 1, X)}
    (h : Tendsto (fun n => (u n).restrict {z : closedBall (0 : ℂ) 1 | (z : ℂ) ≠ p}) atTop
      (𝓝 (f.restrict {z : closedBall (0 : ℂ) 1 | (z : ℂ) ≠ p})))
    {z : ℕ → closedBall (0 : ℂ) 1} {z₀ : closedBall (0 : ℂ) 1} (hz : Tendsto z atTop (𝓝 z₀))
    (hp : (z₀ : ℂ) ≠ p) : Tendsto (fun n => u n (z n)) atTop (𝓝 (f z₀)) := by
  have ho : IsOpen {z : closedBall (0 : ℂ) 1 | (z : ℂ) ≠ p} :=
    isOpen_ne_fun continuous_subtype_val continuous_const
  refine tendsto_nhds.2 fun U hU hf => ?_
  obtain ⟨K, hK, hKs, hKc⟩ := LocallyCompactSpace.local_compact_nhds z₀
    ({z : closedBall (0 : ℂ) 1 | (z : ℂ) ≠ p} ∩ f ⁻¹' U)
    (inter_mem (ho.mem_nhds hp) ((hU.preimage f.continuous).mem_nhds hf))
  have h1 := ContinuousMap.tendsto_nhds_compactOpen.1 h (Subtype.val ⁻¹' K)
    (Topology.IsInducing.subtypeVal.isCompact_preimage_iff
      (by rw [Subtype.range_coe]; exact fun z hz => (hKs hz).1) |>.2 hKc) U hU
    fun z hz => (hKs hz).2
  filter_upwards [h1, hz hK] with n h2 h3
  exact h2 (show (⟨z n, (hKs h3).1⟩ : {z : closedBall (0 : ℂ) 1 | (z : ℂ) ≠ p}) ∈ _ from h3)

end Published5

end
