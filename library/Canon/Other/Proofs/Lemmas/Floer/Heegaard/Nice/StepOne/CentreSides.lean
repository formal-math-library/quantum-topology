import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.DiagramMap
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.StepOne.Capping
import Canon.Other.Proofs.Lemmas.Manifold.Circle.Classification

/-!
# The sides of the alpha circles at their centres

In the union of spheres made from the surface, the centre of a side of an alpha circle is where
the beta edges run to that end there, and a region near the centre has a dart on that side.

## Main results

* `Canon.Floer.Heegaard.CurveSystem.CurveFrame.DartAt.eventually_side_box`: the two sides at a
  crossing;
* `Canon.Floer.Heegaard.CurveSystem.CurveFrame.SphereFilling.tendsto_beta`: the end of a beta
  edge;
* `Canon.Floer.Heegaard.CurveSystem.CurveFrame.SphereFilling.exists_dart_of_mem_closure`.
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace Canon.Floer.Heegaard.CurveSystem.CurveFrame

open Nice

section

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {m k : ℕ} {H : CurveSystem S m k}
  {o : ManifoldOrientation (𝓡 2) S} {F : H.CurveFrame o}

/-- Near a crossing the side of the alpha band is the side of the quadrant in its chart. -/
theorem DartAt.eventually_side_box {j : Fin m} {s : ℝ} {σ b : Bool} {d : H.Dart}
    (h : F.DartAt true j s σ b d) :
    ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ),
      F.band true j q ∈ (dartChart F.isTransverse d.1).chart.source ∧
      (q.2 ≠ 0 → (0 < sgn b * q.2 ↔
        0 < (dartChart F.isTransverse d.1).chart (F.band true j q) 1 * quadrant d.2 1)) := by
  set c := dartChart F.isTransverse d.1
  set A : Set S := (⋃ i : {i // i ≠ j}, H.circle true i)ᶜ
  have hA : IsOpen A :=
    (isClosed_iUnion_of_finite fun i : {i // i ≠ j} =>
      (F.isCompact_circle true i).isClosed).isOpen_compl
  have hW : IsOpen (F.band true j ⁻¹' (c.chart.source ∩ A)) :=
    (c.chart.open_source.inter hA).preimage (F.continuous_band true j)
  have hmem : ((s, 0) : ℝ × ℝ) ∈ F.band true j ⁻¹' (c.chart.source ∩ A) := by
    refine ⟨?_, fun hh => ?_⟩
    · show F.core true j s ∈ c.chart.source
      rw [← h.1]
      exact c.mem_source
    · obtain ⟨⟨i, hi⟩, hij⟩ := mem_iUnion.1 hh
      exact Set.disjoint_left.1 (F.disjoint true hi) hij (F.core_mem_circle true j s)
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 hW _ hmem
  set f : ℝ × ℝ → ℝ := fun q => c.chart (F.band true j q) 1
  have hf : ContinuousOn f (ball (s, 0) δ) :=
    (PiLp.continuous_apply 2 _ 1).comp_continuousOn
      (c.chart.continuousOn.comp (F.continuous_band true j).continuousOn fun q hq => (hsub hq).1)
  have hne : ∀ q ∈ ball ((s, 0) : ℝ × ℝ) δ, q.2 ≠ 0 → f q ≠ 0 := fun q hq h0 hf0 => by
    obtain ⟨i, t, ht⟩ := F.exists_core_eq (a := true) ((c.alpha_iff _ (hsub hq).1).2 hf0)
    by_cases hij : i = j
    · subst hij
      exact h0 (F.eq_of_band_eq ht).1.symm
    · exact (hsub hq).2 (mem_iUnion.2 ⟨⟨i, hij⟩, ht ▸ F.core_mem_circle true i t⟩)
  -- a point of the quadrant on either side
  have hsample : ∀ (v : Bool) (e : H.Dart), F.DartAt true j s σ v e → e.1 = d.1 →
      ∃ q ∈ ball ((s, 0) : ℝ × ℝ) δ, 0 < sgn v * q.2 ∧ 0 < f q * quadrant e.2 1 := by
    intro v e he hed
    obtain ⟨u, ⟨hu, hupos⟩, huδ⟩ := (((tendsto_sgn_mul σ).eventually he.2).and
      (eventually_sgn_mul_pos σ) |>.and
      (((tendsto_sgn_mul σ).mono_right nhdsWithin_le_nhds).eventually
        (ball_mem_nhds (0 : ℝ) hδ))).exists
    obtain ⟨w, ⟨hw, hwpos⟩, hwδ⟩ := (((tendsto_sgn_mul v).eventually hu).and
      (eventually_sgn_mul_pos v) |>.and
      (((tendsto_sgn_mul v).mono_right nhdsWithin_le_nhds).eventually
        (ball_mem_nhds (0 : ℝ) hδ))).exists
    refine ⟨(s + sgn σ * u, sgn v * w), ?_, hwpos, ?_⟩
    · rw [dist_zero_right] at huδ hwδ
      simp only [mem_ball, Prod.dist_eq, dist_zero_right, dist_self_add_left, max_lt_iff]
      exact ⟨huδ, hwδ⟩
    · have h1 := (hw hupos hwpos).2.2
      rw [hed] at h1
      exact h1
  have hsign : ∀ v : Bool, ∀ e : H.Dart, F.DartAt true j s σ v e → e.1 = d.1 →
      ∀ q ∈ ball ((s, 0) : ℝ × ℝ) δ, 0 < sgn v * q.2 → 0 < f q * quadrant e.2 1 := by
    intro v e he hed q hq hpos
    obtain ⟨q₀, hq₀, hpos₀, hf₀⟩ := hsample v e he hed
    set T := ball ((s, 0) : ℝ × ℝ) δ ∩ {q | 0 < sgn v * q.2}
    have hT : IsPreconnected T := by
      refine ((convex_ball _ δ).inter ?_).isPreconnected
      exact (convex_Ioi (0 : ℝ)).linear_preimage
        ((sgn v) • LinearMap.snd ℝ ℝ ℝ)
    by_contra! hle
    obtain ⟨q₁, hq₁, hz⟩ := hT.intermediate_value (f := fun q => f q * quadrant e.2 1)
      ⟨hq, hpos⟩ ⟨hq₀, hpos₀⟩ ((hf.mul continuousOn_const).mono inter_subset_left)
      ⟨hle, hf₀.le⟩
    refine mul_ne_zero (hne q₁ hq₁.1 fun h0 => ?_) ?_ hz
    · have := hq₁.2
      simp [h0] at this
    · generalize e.2 = r
      fin_cases r <;> simp [quadrant]
  filter_upwards [ball_mem_nhds _ hδ] with q hq
  refine ⟨(hsub hq).1, fun h0 => ⟨hsign b d h rfl q hq, fun hpos => ?_⟩⟩
  by_contra! hle
  have hb : 0 < sgn (!b) * q.2 := by
    rw [sgn_not]
    rcases lt_or_eq_of_le hle with h' | h'
    · linarith
    · exact absurd ((mul_eq_zero.1 h').resolve_left (by cases b <;> simp)) h0
  have h' := hsign (!b) _ h.flip_side rfl q hq hb
  have e : quadrant (H.flipDart true d).2 1 = -quadrant d.2 1 := by
    show quadrant (flipSide true d.2) 1 = _
    generalize d.2 = r
    fin_cases r <;> simp [quadrant, flipSide]
  rw [e] at h'
  change 0 < f q * quadrant d.2 1 at hpos
  linarith

omit [T2Space S] in
/-- Two quadrants on one side of the alpha axis are equal or neighbours across the beta axis. -/
theorem eq_or_eq_flipSide {q q' : Fin 4} {x : ℝ} (h : 0 < x * quadrant q 1)
    (h' : 0 < x * quadrant q' 1) : q' = q ∨ q' = flipSide false q := by
  fin_cases q <;> fin_cases q' <;> simp [quadrant, flipSide] at h h' ⊢ <;> linarith

omit [T2Space S] in
theorem isOpenMap_band (a : Bool) (i : Fin m) : IsOpenMap (F.band a i) :=
  (isLocalDiffeomorph_of_bijective_mfderiv (F.isOrientedBand a i).1.contMDiff
    (F.isOrientedBand a i).1.bijective_mfderiv).isOpenMap

end

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {m k : ℕ} {H : CurveSystem S m k}
  {o : ManifoldOrientation (𝓡 2) S} {F : H.CurveFrame o}

namespace SphereFilling

variable (D : F.SphereFilling)

/-- A beta edge runs into the centre of the side of its end. -/
theorem tendsto_beta {i : Fin m} {t : ℝ} {σ v : Bool} {d : H.Dart}
    (h : F.DartAt false i t σ v d) :
    Tendsto (fun u => D.toFun (F.core false i (t + sgn σ * u))) (𝓝[>] 0)
      (𝓝 (D.centre (F.sideOf true d))) := by
  obtain ⟨j, s, σ', b, hA⟩ := F.exists_dartAt true d
  rw [hA.sideOf_eq]
  set c := dartChart F.isTransverse d.1
  intro U hU
  obtain ⟨P, hP, hPU⟩ := mem_prod_iff.1 (D.tendsto_band j b hU)
  rw [mem_top] at hP
  obtain ⟨Q, hQ, hPQ⟩ := hPU
  obtain ⟨δ, hδ, hδU⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hQ
  set N := {q : ℝ × ℝ | F.band true j q ∈ c.chart.source ∧
    (q.2 ≠ 0 → (0 < sgn b * q.2 ↔ 0 < c.chart (F.band true j q) 1 * quadrant d.2 1))} ∩
    {q | |q.2| < δ}
  have hN : N ∈ 𝓝 ((s, 0) : ℝ × ℝ) := inter_mem hA.eventually_side_box
    ((isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).mem_nhds
      (by simpa using hδ))
  have hp : F.core false i t = F.core true j s := h.1.symm.trans hA.1
  have hg : Tendsto (fun u : ℝ => F.core false i (t + sgn σ * u)) (𝓝[>] 0)
      (𝓝 (F.core true j s)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds (((F.continuous_band false i).comp
      (Continuous.prodMk_left 0)).comp (by fun_prop : Continuous fun u => t + sgn σ * u)
      |>.tendsto' 0 _ ?_)
    simpa using hp
  refine mem_map.2 ?_
  filter_upwards [hg ((F.isOpenMap_band true j).image_mem_nhds hN),
    (tendsto_sgn_mul σ).eventually (h.2.and (F.eventually_notMem_times false i t)),
    eventually_sgn_mul_pos σ] with u ⟨q, hqN, hq⟩ ⟨hquad, hnt⟩ hupos
  set z := F.core false i (t + sgn σ * u)
  replace hq : F.band true j q = z := hq
  have hzs : z ∈ c.chart.source := hq ▸ hqN.1.1
  have hzA : z ∉ H.alphaUnion := fun hh =>
    hnt ((mem_crossings_iff false).2 ⟨F.core_mem_circleUnion false i _, hh⟩)
  have hq0 : q.2 ≠ 0 := fun h0 => hzA <| by
    rw [← hq, show q = (q.1, 0) from Prod.ext rfl h0]
    exact F.core_mem_circleUnion true j q.1
  have hge : 0 ≤ c.chart z 1 * quadrant d.2 1 := by
    have hlim : Tendsto (fun w : ℝ => c.chart (F.band false i (t + sgn σ * u, sgn v * w)) 1 *
        quadrant d.2 1) (𝓝[>] 0) (𝓝 (c.chart z 1 * quadrant d.2 1)) := by
      refine Tendsto.mul_const _ (((PiLp.continuous_apply 2 _ 1).continuousAt.comp
        (c.chart.continuousAt hzs)).tendsto.comp ?_)
      exact tendsto_nhdsWithin_of_tendsto_nhds (((F.continuous_band false i).comp
        (continuous_const.prodMk (continuous_const.mul continuous_id))).tendsto' 0 z
        (by simp [z]))
    refine ge_of_tendsto hlim ?_
    filter_upwards [(tendsto_sgn_mul v).eventually hquad, eventually_sgn_mul_pos v] with w hw hwp
    exact ((hw hupos hwp).2.2).le
  have hpos : 0 < c.chart z 1 * quadrant d.2 1 := by
    refine hge.lt_of_ne (Ne.symm (mul_ne_zero (fun h0 => hzA ((c.alpha_iff z hzs).2 h0)) ?_))
    generalize d.2 = r
    fin_cases r <;> simp [quadrant]
  have hb : 0 < sgn b * q.2 := (hqN.1.2 hq0).2 (by rwa [hq])
  have hlt : sgn b * q.2 < δ := by
    refine lt_of_abs_lt ?_
    rw [abs_mul, show |sgn b| = 1 by cases b <;> simp, one_mul]
    exact hqN.2
  have hmem : ((q.1, sgn b * q.2) : ℝ × ℝ) ∈ P ×ˢ Ioo 0 δ :=
    ⟨hP ▸ trivial, hb, hlt⟩
  have := hPQ ⟨hmem.1, hδU hmem.2⟩
  simp only [mem_preimage, ← mul_assoc, sgn_mul_self, one_mul] at this
  show D.toFun z ∈ U
  rwa [← hq]

omit [T2Space S] in
/-- The centre of the side of a dart is in the closure of its region. -/
theorem centre_mem_closure (d : H.Dart) : D.centre (F.sideOf true d) ∈
    closure (D.toFun '' H.regionSet (dartRegion F.isTransverse d)) := by
  obtain ⟨j, s, σ, b, hA⟩ := F.exists_dartAt true d
  rw [hA.sideOf_eq]
  obtain ⟨u, hu, hupos⟩ :=
    (((tendsto_sgn_mul σ).eventually hA.eventually_sideMem).and (eventually_sgn_mul_pos σ)).exists
  refine mem_closure_of_tendsto ((D.tendsto_band j b).comp
    ((tendsto_const_nhds (x := s + sgn σ * u)).mono_right le_top |>.prodMk
      (tendsto_id : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝[>] 0)))) ?_
  filter_upwards [hu hupos] with w hw
  exact ⟨_, hw, rfl⟩

/-- A region which comes near a centre has a dart on that side, if the circle is crossed. -/
theorem exists_dart_of_mem_closure {R : H.Region} {j : Fin m} {b : Bool}
    (hne : (F.times true j).Nonempty)
    (h : D.centre (j, b) ∈ closure (D.toFun '' H.regionSet R)) :
    ∃ d, dartRegion F.isTransverse d = R ∧ F.sideOf true d = (j, b) := by
  set g : ℝ × ℝ → S := fun q => F.band true j (q.1, sgn b * q.2)
  have hg : Continuous g := (F.continuous_band true j).comp
    (continuous_fst.prodMk (continuous_const.mul continuous_snd))
  set T : Set (ℝ × ℝ) := {q | q.1 ∈ Icc (0 : ℝ) 1 ∧ 0 < q.2 ∧ g q ∈ H.regionSet R}
  have hR : H.regionSet R ⊆ H.alphaUnionᶜ := fun z hz =>
    ((mem_complement_iff true).1 (regionSet_subset_complement R hz)).1
  have hex : ∀ δ > 0, ∃ q ∈ T, q.2 < δ := by
    intro δ hδ
    obtain ⟨y, hy, x, hx, rfl⟩ :=
      mem_closure_iff_nhds.1 h _ (D.exists_band_of_near j b δ hδ)
    obtain ⟨t, ht, w, hw, hA, hwy⟩ :=
      hy fun he => D.mapsTo_toFun (hR hx) (he ▸ mem_range_self (j, b))
    refine ⟨(t, w), ⟨ht, hw.1, ?_⟩, hw.2⟩
    show F.band true j (t, sgn b * w) ∈ H.regionSet R
    rw [← D.leftInvOn hA, hwy, D.leftInvOn (hR hx)]
    exact hx
  obtain ⟨t, ht, htT⟩ : ∃ t ∈ Icc (0 : ℝ) 1, ((t, 0) : ℝ × ℝ) ∈ closure T := by
    by_contra! hcon
    obtain ⟨δ, hδ, hth⟩ := (isCompact_Icc.prod (isCompact_singleton (x := (0 : ℝ))))
      |>.exists_thickening_subset_open (isClosed_closure (s := T)).isOpen_compl
        (by rintro ⟨t, w⟩ ⟨ht, rfl : w = 0⟩; exact hcon t ht)
    obtain ⟨q, hq, hqδ⟩ := hex δ hδ
    refine hth (mem_thickening_iff.2 ⟨(q.1, 0), ⟨hq.1, rfl⟩, ?_⟩) (subset_closure hq)
    simp only [Prod.dist_eq, dist_self, dist_zero_right, Real.norm_eq_abs, abs_of_pos hq.2.1,
      max_lt_iff]
    exact ⟨hδ, hqδ⟩
  by_cases htt : t ∈ F.times true j
  · obtain ⟨s, hs⟩ := F.exists_sign true j htt
    set d₀ : H.Dart := (⟨_, htt⟩, quad true (s == true) (s == b)) with hd₀
    have hA : F.DartAt true j t true b d₀ := hs true b
    have hev : ∀ᶠ q in 𝓝 ((t, 0) : ℝ × ℝ), g q ∈ (dartChart F.isTransverse d₀.1).chart.source ∧
        (0 < q.2 → 0 < (dartChart F.isTransverse d₀.1).chart (g q) 1 * quadrant d₀.2 1) := by
      have hmap : Tendsto (fun q : ℝ × ℝ => (q.1, sgn b * q.2)) (𝓝 (t, 0)) (𝓝 (t, 0)) :=
        ((continuous_fst.prodMk (continuous_const.mul continuous_snd)).tendsto' _ _ (by simp))
      filter_upwards [hmap.eventually hA.eventually_side_box] with q ⟨hq1, hq2⟩
      refine ⟨hq1, fun hpos => (hq2 ?_).1 ?_⟩
      · exact mul_ne_zero (by cases b <;> simp) hpos.ne'
      · rwa [← mul_assoc, sgn_mul_self, one_mul]
    obtain ⟨q, ⟨hqs, hqc⟩, hq⟩ := mem_closure_iff_nhds.1 htT _ hev
    set c := dartChart F.isTransverse d₀.1
    have hzc := regionSet_subset_complement R hq.2.2
    obtain ⟨r, hr⟩ := exists_mem_openQuadrant
      (fun h0 => ((mem_complement_iff false).1 hzc).1 ((c.beta_iff _ hqs).2 h0))
      (fun h0 => ((mem_complement_iff true).1 hzc).1 ((c.alpha_iff _ hqs).2 h0))
    refine ⟨(d₀.1, r), eq_of_mem_regionSet (mem_regionSet_dartRegion F.isTransverse (d₀.1, r)
      hqs hr) hq.2.2, ?_⟩
    rcases eq_or_eq_flipSide (hqc hq.2.1) hr.2 with e | e
    · rw [e]
      exact hA.sideOf_eq
    · rw [e]
      exact (F.sideOf_flipDart true d₀).trans hA.sideOf_eq
  · obtain ⟨ε, hε, hbox⟩ := F.exists_box htt isOpen_univ (mem_univ _)
    set B := g '' (Ioo (t - ε) (t + ε) ×ˢ Ioo 0 ε)
    have hB : IsPreconnected B :=
      (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ hg.continuousOn
    have hsub : B ⊆ H.complement := by
      rintro _ ⟨⟨u, w⟩, ⟨⟨h1, h2⟩, hw, hwε⟩, rfl⟩
      refine F.band_mem_complement (mul_ne_zero (by cases b <;> simp) hw.ne')
        (hbox u _ (abs_lt.2 ⟨by linarith, by linarith⟩) ?_).2
      rwa [abs_mul, show |sgn b| = 1 by cases b <;> simp, one_mul, abs_of_pos hw]
    obtain ⟨q, hqn, hq⟩ := mem_closure_iff_nhds.1 htT _
      (prod_mem_nhds (Ioo_mem_nhds (by linarith : t - ε < t) (by linarith : t < t + ε))
        (Ioo_mem_nhds (by linarith : -ε < (0 : ℝ)) hε))
    have hside : F.SideMem true j t b R := by
      filter_upwards [Ioo_mem_nhdsGT hε] with w hw
      exact subset_regionSet_of_isPreconnected hB hsub
        ⟨q, ⟨hqn.1, hq.2.1, hqn.2.2⟩, rfl⟩ hq.2.2
        ⟨(t, w), ⟨⟨by linarith, by linarith⟩, hw⟩, rfl⟩
    obtain ⟨d, hd⟩ := F.exists_onEdge htt hne b
    refine ⟨d, F.sideMem_unique hd.dartRegion hside, ?_⟩
    obtain ⟨-, _, _, -, -, hd'⟩ := hd
    exact hd'.sideOf_eq

end SphereFilling

end Canon.Floer.Heegaard.CurveSystem.CurveFrame

end
