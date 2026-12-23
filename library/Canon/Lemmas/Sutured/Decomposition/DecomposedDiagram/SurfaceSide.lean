/-
The side from which trajectories meet an adapted surface.
-/
import Canon.Lemmas.Sutured.Decomposition.DecomposedDiagram.HeightPoint
import Canon.Lemmas.Sutured.Decomposition.DecomposedDiagram.PieceCurves
import Canon.Lemmas.Sutured.Decomposition.Outer.AdaptedTrajectory
import Canon.Lemmas.Sutured.Decomposition.Outer.SurfaceCoordinates
import Canon.Lemmas.Sutured.LevelNearBoundary

/-!
# The side of an approach

In the product neighbourhood of an adapted surface a trajectory that is about to meet the surface
is on the negative side and one that has just met it on the positive side, also where it meets it
on the boundary: there it is a limit of trajectories crossing the interior of the surface.

## Main results

* `Sutured.BalancedDiagram.IsAdaptedTo.mul_side_neg`
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Manifold

noncomputable section

namespace Sutured.BalancedDiagram

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {C : SurfaceCut D.Surface}
  {S : DecomposingSurface γ}

/-- The coordinate across the surface along a curve in the product neighbourhood. -/
theorem continuousOn_level_comp {ρ : M → S.Surface × ℝ} (hρ : ∀ p, ρ (S.tube p) = p) {c : ℝ → M}
    {s : Set ℝ} (hc : ContinuousOn c s) (hin : MapsTo c s (range S.tube)) :
    ContinuousOn (fun r => (ρ (c r)).2) s := by
  refine continuous_snd.comp_continuousOn ((?_ : ContinuousOn ρ (range S.tube)).comp hc hin)
  rintro _ ⟨p, rfl⟩
  refine ContinuousAt.continuousWithinAt ?_
  rw [← S.isDecomposingTube.2.1.continuousAt_iff, show ρ ∘ S.tube = id from funext hρ]
  exact continuousAt_id

namespace IsAdaptedTo

variable (ha : D.IsAdaptedTo C S)

include ha

/-- A curve that ends on the surface has one side, that of any of its points. -/
theorem mul_side_neg_of_point {ρ : M → S.Surface × ℝ} (hρ : ∀ p, ρ (S.tube p) = p) {c : ℝ → M}
    {τ r₀ : ℝ} (hc : IsMIntegralCurveOn c D.field (uIcc 0 τ)) (hy : c τ ∈ S.carrier)
    (hin : MapsTo c (uIcc 0 τ) (range S.tube)) (hr₀ : r₀ ∈ uIcc 0 τ) (hne : r₀ ≠ τ)
    (h : τ * (ρ (c r₀)).2 < 0) : τ * (ρ (c 0)).2 < 0 := by
  by_contra hcon
  obtain ⟨r, hr, hr0⟩ := intermediate_value_uIcc
    (((continuousOn_const.mul (continuousOn_level_comp hρ hc.continuousOn hin)).mono
      (uIcc_subset_uIcc_left hr₀) : ContinuousOn (fun r => τ * (ρ (c r)).2) (uIcc 0 r₀)))
    (show (0 : ℝ) ∈ uIcc (τ * (ρ (c 0)).2) (τ * (ρ (c r₀)).2) from
      mem_uIcc.2 (Or.inr ⟨h.le, not_lt.1 hcon⟩))
  have hrI : r ∈ uIcc 0 τ := uIcc_subset_uIcc_left hr₀ hr
  have hcr : c r ∈ S.carrier := by
    obtain ⟨p, hp⟩ := hin hrI
    refine ⟨p, ?_, hp⟩
    have hτ : τ ≠ 0 := fun h0 => hne (by
      subst h0
      simpa using hr₀)
    have h0 : (ρ (c r)).2 = 0 := (mul_eq_zero.1 hr0).resolve_left hτ
    rwa [← hp, hρ] at h0
  have hrτ := (ha.crossing_unique hy hcr
    (CurveReaches.of_curve hc ordConnected_uIcc left_mem_uIcc right_mem_uIcc)
    (CurveReaches.of_curve hc ordConnected_uIcc left_mem_uIcc hrI)).1
  simp only [sub_zero] at hrτ
  subst hrτ
  rcases le_total 0 τ with h' | h'
  · rw [uIcc_of_le h'] at hr₀
    rcases mem_uIcc.1 hr with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      exact hne (le_antisymm hr₀.2 (by linarith [hr₀.1]))
  · rw [uIcc_of_ge h'] at hr₀
    rcases mem_uIcc.1 hr with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      exact hne (le_antisymm (by linarith [hr₀.2]) hr₀.1)

/-- The side of a curve that ends at an interior point of the surface. -/
theorem mul_side_neg_of_interior {ρ : M → S.Surface × ℝ} (hρ : ∀ p, ρ (S.tube p) = p)
    {c : ℝ → M} {τ : ℝ} (hτ : τ ≠ 0) (hc : IsMIntegralCurveOn c D.field (uIcc 0 τ))
    (hy : c τ ∈ S.carrier) (hyi : c τ ∈ (𝓡∂ 3).interior M)
    (hin : MapsTo c (uIcc 0 τ) (range S.tube)) : τ * (ρ (c 0)).2 < 0 := by
  have hw := D.isGradientLike.1
  obtain ⟨⟨x, t⟩, (ht : t = 0), hx⟩ := id hy
  subst ht
  have hxi : x ∈ (𝓡∂ 2).interior S.Surface := (S.tube_mem_interior_iff x).1 (hx ▸ hyi)
  obtain ⟨ε, hε, ⟨z₁, hz₁⟩, z₂, hz₂⟩ := D.exists_step hyi
  -- a curve going on beyond the surface
  obtain ⟨e, he, z, hz⟩ : ∃ e : ℝ, 0 < e * τ ∧ ∃ z, CurveReaches D.field (c τ) e z := by
    rcases lt_or_gt_of_ne hτ with h | h
    · exact ⟨-ε, mul_pos_of_neg_of_neg (neg_lt_zero.2 hε) h, z₂, hz₂⟩
    · exact ⟨ε, mul_pos hε h, z₁, hz₁⟩
  have hr : CurveReaches D.field (c 0) τ (c τ) := ⟨c, hc, rfl, rfl⟩
  obtain ⟨c', hc', h0, -⟩ := hr.trans hw hz
  have hlt : uIcc 0 τ ⊆ uIcc 0 (τ + e) ∧ uIcc 0 (τ + e) ∈ 𝓝 τ := by
    rcases lt_or_gt_of_ne hτ with h | h
    · have : e < 0 := neg_of_mul_pos_left he h.le
      rw [uIcc_of_ge h.le, uIcc_of_ge (by linarith : τ + e ≤ 0)]
      exact ⟨Icc_subset_Icc_left (by linarith), Icc_mem_nhds (by linarith) h⟩
    · have : 0 < e := pos_of_mul_pos_left he h.le
      rw [uIcc_of_le h.le, uIcc_of_le (by linarith : 0 ≤ τ + e)]
      exact ⟨Icc_subset_Icc_right (by linarith), Icc_mem_nhds h (by linarith)⟩
  have heq : EqOn c' c (uIcc 0 τ) := fun r hr' =>
    Manifold.eqOn_uIcc_of_isMIntegralCurveOn hw (hc'.mono hlt.1) hc (by rw [h0]) hr'
  have hd : HasDerivAt (fun s => (ρ (c' s)).2) (S.normalPart x (D.field (S.tube (x, 0)))) τ := by
    refine S.hasDerivAt_level hρ hxi ((heq right_mem_uIcc).trans hx.symm) ?_
    have h := (hc'.isMIntegralCurveAt hlt.2).self_of_nhds
    rwa [show c' τ = S.tube (x, 0) from (heq right_mem_uIcc).trans hx.symm] at h
  have hpos := ha.normalPart_field_pos hxi
  have h0' : (ρ (c' τ)).2 = 0 := by rw [heq right_mem_uIcc, ← hx, hρ]
  have hev : ∀ᶠ s in 𝓝[≠] τ, 0 < (s - τ) * (ρ (c' s)).2 := by
    filter_upwards [(hasDerivAt_iff_tendsto_slope.1 hd).eventually (eventually_gt_nhds hpos),
      self_mem_nhdsWithin] with s hs hne
    rw [slope_def_field, h0', sub_zero] at hs
    have hne' : s - τ ≠ 0 := sub_ne_zero.2 hne
    calc (0 : ℝ) < (ρ (c' s)).2 / (s - τ) * (s - τ) ^ 2 := mul_pos hs (by positivity)
      _ = (s - τ) * (ρ (c' s)).2 := by field_simp
  obtain ⟨l, hl, hlsub, hlne, hl0⟩ : ∃ l : Filter ℝ, l.NeBot ∧ l ≤ 𝓝[≠] τ ∧
      (∀ᶠ s in l, s ∈ uIcc 0 τ) ∧ ∀ᶠ s in l, τ * (s - τ) < 0 := by
    rcases lt_or_gt_of_ne hτ with h | h
    · refine ⟨𝓝[>] τ, inferInstance, nhdsWithin_mono _ fun s hs => ne_of_gt hs, ?_, ?_⟩
      · filter_upwards [Ioo_mem_nhdsGT h] with s hs
        rw [uIcc_of_ge h.le]
        exact ⟨hs.1.le, hs.2.le⟩
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact mul_neg_of_neg_of_pos h (sub_pos.2 hs)
    · refine ⟨𝓝[<] τ, inferInstance, nhdsWithin_mono _ fun s hs => ne_of_lt hs, ?_, ?_⟩
      · filter_upwards [Ioo_mem_nhdsLT h] with s hs
        rw [uIcc_of_le h.le]
        exact ⟨hs.1.le, hs.2.le⟩
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact mul_neg_of_pos_of_neg h (sub_neg.2 hs)
  obtain ⟨r₀, hr₀, hr₀I, hr₀s⟩ := ((hev.filter_mono hlsub).and (hlne.and hl0)).exists
  rw [heq hr₀I] at hr₀
  refine ha.mul_side_neg_of_point hρ hc hy hin hr₀I (fun e => by simp [e] at hr₀s) ?_
  by_contra hcon
  nlinarith [mul_neg_of_neg_of_pos hr₀s hr₀, mul_nonneg (not_lt.1 hcon) (sq_nonneg (r₀ - τ))]

/-- **The side of an approach.**  A curve in the product neighbourhood that ends on the surface
starts on the negative side when it ends in positive time, and on the positive side otherwise. -/
theorem mul_side_neg {ρ : M → S.Surface × ℝ} (hρ : ∀ p, ρ (S.tube p) = p) {c : ℝ → M} {τ : ℝ}
    (hτ : τ ≠ 0) (hc : IsMIntegralCurveOn c D.field (uIcc 0 τ)) (hy : c τ ∈ S.carrier)
    (hin : MapsTo c (uIcc 0 τ) (range S.tube)) : τ * (ρ (c 0)).2 < 0 := by
  classical
  by_cases hyi : c τ ∈ (𝓡∂ 3).interior M
  · exact ha.mul_side_neg_of_interior hρ hτ hc hy hyi hin
  have hw := D.isGradientLike.1
  have hyb : c τ ∈ (𝓡∂ 3).boundary M := ((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint _).2 hyi
  have hy0 : D.field (c τ) ≠ 0 := D.field_ne_zero_of_mem_boundary hyb
  have hreach : CurveReaches D.field (c 0) τ (c τ) := ⟨c, hc, rfl, rfl⟩
  have hc0 : D.field (c 0) ≠ 0 := by
    simpa using field_ne_zero_of_reaches hy0 hreach.symm
  -- crossings of the interior of the surface tend to the end
  have hnb : (𝓝[S.carrier ∩ (𝓡∂ 3).interior M] c τ).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (S.carrier_subset_closure_interior hy)
  let g : Ultrafilter M := Ultrafilter.of (𝓝[S.carrier ∩ (𝓡∂ 3).interior M] c τ)
  have hg : (g : Filter M) ≤ 𝓝[S.carrier ∩ (𝓡∂ 3).interior M] c τ := Ultrafilter.of_le _
  have hid : Tendsto id (g : Filter M) (𝓝 (c τ)) := hg.trans nhdsWithin_le_nhds
  have hgS : ∀ᶠ y in (g : Filter M), y ∈ S.carrier ∩ (𝓡∂ 3).interior M :=
    hg eventually_mem_nhdsWithin
  -- a time back along them that is eventually allowed
  obtain ⟨r₀, hr₀, hne, hex⟩ : ∃ r₀ ∈ uIcc 0 τ, r₀ ≠ τ ∧
      ∀ᶠ y in (g : Filter M), ∃ z, CurveReaches D.field y (r₀ - τ) z := by
    by_cases hf : |D.height (c τ)| < 1
    · obtain ⟨s, hs, hs1⟩ := exists_between hf
      obtain ⟨v, Θ, hΘ, hvw, -⟩ := D.isGradientLike.exists_heightFlow D.tori_eq_empty
        ((abs_nonneg _).trans hs.le) hs1 fun q => D.isGradientLike.abs_lt_one_of_zero
      have hev : ∀ᶠ a in 𝓝 ((0 : ℝ), c τ), |D.height (Θ a.1 a.2)| < s :=
        (((D.isGradientLike.2.1.continuous.comp hΘ.continuous_flow).abs).tendsto' (0, c τ)
          (|D.height (c τ)|) (by simp [hΘ.map_zero])).eventually (eventually_lt_nhds hs)
      rw [nhds_prod_eq] at hev
      obtain ⟨P, hP, Q, hQ, hPQ⟩ := mem_prod_iff.1 hev
      obtain ⟨δ, hδ, hδP⟩ := Metric.mem_nhds_iff.1 hP
      obtain ⟨r₀, hr₀, hne, hd⟩ : ∃ r₀ ∈ uIcc 0 τ, r₀ ≠ τ ∧ |r₀ - τ| < δ := by
        set lam := min (1 / 2) (δ / (2 * |τ|)) with hlam
        have hτ' : 0 < |τ| := abs_pos.2 hτ
        have hl0 : 0 < lam := lt_min (by norm_num) (by positivity)
        have hl1 : lam ≤ 1 / 2 := min_le_left _ _
        refine ⟨(1 - lam) * τ, ?_, fun e => ?_, ?_⟩
        · rcases le_total 0 τ with h | h
          · exact mem_uIcc.2 (Or.inl ⟨by nlinarith, by nlinarith⟩)
          · exact mem_uIcc.2 (Or.inr ⟨by nlinarith, by nlinarith⟩)
        · exact mul_ne_zero hl0.ne' hτ (by linarith)
        · rw [show (1 - lam) * τ - τ = -(lam * τ) by ring, abs_neg, abs_mul, abs_of_pos hl0]
          calc lam * |τ| ≤ δ / (2 * |τ|) * |τ| :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) hτ'.le
            _ = δ / 2 := by field_simp
            _ < δ := half_lt_self hδ
      refine ⟨r₀, hr₀, hne, ?_⟩
      filter_upwards [(hid.eventually hQ : ∀ᶠ y in (g : Filter M), y ∈ Q)] with y hy
      refine ⟨Θ (r₀ - τ) y, fun u => Θ u y, fun u hu => ?_, hΘ.map_zero y, rfl⟩
      have hu' : |u| ≤ |r₀ - τ| := by
        rcases mem_uIcc.1 hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg h1]; exact h2.trans (le_abs_self _)
        · rw [abs_of_nonpos h2]; exact (neg_le_neg h1).trans (neg_le_abs _)
      have hb : |D.height (Θ u y)| < s := hPQ (show (u, y) ∈ P ×ˢ Q from
        ⟨hδP (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; linarith), hy⟩)
      rw [← hvw _ hb.le]
      exact (hΘ.isMIntegralCurve y u).hasMFDerivWithinAt
    · -- at an extreme height they come from the level zero
      obtain ⟨B, hB⟩ := ha.exists_crossing_of_mem_closure
      choose! qs hqs ts hts using fun y (hy : y ∈ S.carrier) => ha.exists_start_mem_closure hy
      have hev : ∀ᶠ y in (g : Filter M), ts y ∈ Icc (-B) B ∧
          qs y ∈ closure (D.inclusion '' C.region) ∧ CurveReaches D.field (qs y) (ts y) y := by
        filter_upwards [hgS] with y hy
        obtain ⟨t', ht', y', hy', h'⟩ := hB _ (hqs y hy.1)
        obtain ⟨rfl, -⟩ := ha.crossing_unique hy.1 hy' (hts y hy.1) h'
        exact ⟨ht', hqs y hy.1, hts y hy.1⟩
      obtain ⟨T, -, hT⟩ := isCompact_Icc.ultrafilter_le_nhds (g.map ts)
        (le_principal_iff.2 (hev.mono fun y hy => hy.1))
      obtain ⟨q, hq, hql⟩ := isClosed_closure.isCompact.ultrafilter_le_nhds (g.map qs)
        (le_principal_iff.2 (hev.mono fun y hy => hy.2.1))
      obtain ⟨y', hy', hlim⟩ := exists_curveReaches_of_tendsto hw
        (hev.mono fun y hy => hy.2.2) hql hT
      obtain rfl : c τ = y' := tendsto_nhds_unique hid hlim
      have hq0 : D.height q = 0 := height_eq_zero_of_mem_closure hq
      have hb := D.isGradientLike.2.2.2.2.2.2.1.1 (c τ)
      have hb0 := D.isGradientLike.2.2.2.2.2.2.1.1 (c 0)
      have hsign : 0 < τ * T := by
        rcases lt_or_gt_of_ne hτ with h | h
        · have h1 := height_lt_of_reaches (neg_pos.2 h) hy0 hreach.symm
          have hT0 : T < 0 := by
            rcases lt_trichotomy T 0 with h' | h' | h'
            · exact h'
            · subst h'
              obtain ⟨e, -, he0, he1⟩ := hy'
              rw [← he1, he0, hq0] at hf
              simp at hf
            · have h2 := height_lt_of_reaches h' (field_ne_zero_of_height_eq_zero hq0) hy'
              exact absurd (abs_lt.2 ⟨by linarith, by linarith [hb0.2]⟩) hf
          exact mul_pos_of_neg_of_neg h hT0
        · have h1 := height_lt_of_reaches h hc0 hreach
          have hT0 : 0 < T := by
            rcases lt_trichotomy T 0 with h' | h' | h'
            · have h2 := height_lt_of_reaches (neg_pos.2 h') hy0 hy'.symm
              exact absurd (abs_lt.2 ⟨by linarith [hb0.1], by linarith⟩) hf
            · subst h'
              obtain ⟨e, -, he0, he1⟩ := hy'
              rw [← he1, he0, hq0] at hf
              simp at hf
            · exact h'
          exact mul_pos h hT0
      have hTne : T ≠ 0 := fun e => by simp [e] at hsign
      set lam := min (1 / 2) (|T| / (2 * |τ|)) with hlam
      have hτ' : 0 < |τ| := abs_pos.2 hτ
      have hl0 : 0 < lam := lt_min (by norm_num) (by positivity)
      have hl1 : lam ≤ 1 / 2 := min_le_left _ _
      refine ⟨(1 - lam) * τ, ?_, fun e => mul_ne_zero hl0.ne' hτ (by linarith), ?_⟩
      · rcases le_total 0 τ with h | h
        · exact mem_uIcc.2 (Or.inl ⟨by nlinarith, by nlinarith⟩)
        · exact mem_uIcc.2 (Or.inr ⟨by nlinarith, by nlinarith⟩)
      have hlamT : |lam * τ| < |T| := by
        rw [abs_mul, abs_of_pos hl0]
        calc lam * |τ| ≤ |T| / (2 * |τ|) * |τ| :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) hτ'.le
          _ = |T| / 2 := by field_simp
          _ < |T| := half_lt_self (abs_pos.2 hTne)
      filter_upwards [hev, hT ((isOpen_lt continuous_const continuous_abs).mem_nhds hlamT),
        hT ((isOpen_lt continuous_const (continuous_const.mul continuous_id)).mem_nhds
          hsign)] with y hy h1 h2
      refine exists_reaches_of_mem_uIcc hy.2.2.symm ?_
      simp only [mem_preimage, mem_ofPred_eq] at h1 h2
      rw [show (1 - lam) * τ - τ = -(lam * τ) by ring]
      rcases lt_or_gt_of_ne hτ with h | h
      · have : ts y < 0 := neg_of_mul_pos_right h2 h.le
        rw [abs_of_neg (mul_neg_of_pos_of_neg hl0 h), abs_of_neg this] at h1
        exact mem_uIcc.2 (Or.inl ⟨by nlinarith, by linarith⟩)
      · have : 0 < ts y := pos_of_mul_pos_right h2 h.le
        rw [abs_of_pos (mul_pos hl0 h), abs_of_pos this] at h1
        exact mem_uIcc.2 (Or.inr ⟨by linarith, by nlinarith⟩)
  -- their points back tend to the point of the curve, on one side
  have hback : CurveReaches D.field (c τ) (r₀ - τ) (c r₀) :=
    CurveReaches.of_curve hc ordConnected_uIcc right_mem_uIcc hr₀
  let zs : M → M := fun y =>
    if h : ∃ z, CurveReaches D.field y (r₀ - τ) z then h.choose else y
  have hzs : ∀ᶠ y in (g : Filter M), CurveReaches D.field y (r₀ - τ) (zs y) :=
    hex.mono fun y hy => by simp only [zs, dif_pos hy]; exact hy.choose_spec
  obtain ⟨z, hz, hzl⟩ := exists_curveReaches_of_tendsto hw hzs hid tendsto_const_nhds
  obtain rfl : c r₀ = z := hback.eq hw hz
  -- the short curves lie in the product neighbourhood
  let cs : M → ℝ → M := fun y =>
    if h : ∃ z, CurveReaches D.field y (r₀ - τ) z then h.choose_spec.choose else fun _ => y
  have hcs : ∀ᶠ y in (g : Filter M), IsMIntegralCurveOn (cs y) D.field (uIcc 0 (r₀ - τ)) ∧
      cs y 0 = y ∧ cs y (r₀ - τ) = zs y := hex.mono fun y hy => by
    simp only [cs, zs, dif_pos hy]
    exact hy.choose_spec.choose_spec
  have hsub : ∀ᶠ y in (g : Filter M),
      ∀ r ∈ uIcc 0 (r₀ - τ), cs y r ∈ range S.tube := by
    by_contra hnot
    rw [Ultrafilter.frequently_iff_eventually.symm.not, not_frequently] at hnot
    have hbad : ∀ᶠ y in (g : Filter M), ∃ r ∈ uIcc 0 (r₀ - τ), cs y r ∉ range S.tube := by
      filter_upwards [hnot] with y hy
      push Not at hy
      exact hy
    let rs : M → ℝ := fun y =>
      if h : ∃ r ∈ uIcc 0 (r₀ - τ), cs y r ∉ range S.tube then h.choose else 0
    have hrs : ∀ᶠ y in (g : Filter M), rs y ∈ uIcc 0 (r₀ - τ) ∧ cs y (rs y) ∉ range S.tube :=
      hbad.mono fun y hy => by simp only [rs, dif_pos hy]; exact hy.choose_spec
    obtain ⟨r, hr, hrl⟩ := isCompact_uIcc.ultrafilter_le_nhds (g.map rs)
      (le_principal_iff.2 (hrs.mono fun y hy => hy.1))
    obtain ⟨c', hc', hc'0, hlim⟩ := exists_tendsto_isMIntegralCurveOn hw
      (hcs.mono fun y hy => hy.1) (hid.congr' (hcs.mono fun y hy => hy.2.1.symm))
      (tendsto_const_nhds (x := r₀ - τ))
    obtain ⟨d, hd, hd0, -⟩ := id hback
    have hcd : c' r = c (r + τ) := by
      refine Manifold.eqOn_uIcc_of_isMIntegralCurveOn hw hc'
        ((hc.comp_add τ).mono fun v hv => ?_) (by simp [hc'0]) hr
      show v + τ ∈ uIcc 0 τ
      refine uIcc_subset_uIcc_right hr₀ ?_
      rcases mem_uIcc.1 hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩)
      · exact mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩)
    have hrin : c' r ∈ range S.tube := by
      rw [hcd]
      refine hin (uIcc_subset_uIcc_right hr₀ ?_)
      rcases mem_uIcc.1 hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩)
      · exact mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩)
    obtain ⟨y, hy, hy'⟩ := (((hlim rs r (hrs.mono fun y hy => hy.1) hrl).eventually
      (S.isDecomposingTube.2.1.isOpen_range.mem_nhds hrin)).and hrs).exists
    exact hy'.2 hy
  have hside : ∀ᶠ y in (g : Filter M), τ * (ρ (zs y)).2 ≤ 0 := by
    filter_upwards [hcs, hsub, hgS] with y ⟨hy, hy0', hyz⟩ hys hyS
    have hneg : -(r₀ - τ) ≠ 0 := neg_ne_zero.2 (sub_ne_zero.2 hne)
    obtain ⟨d, hd, hd0, hd1⟩ := (CurveReaches.of_curve hy ordConnected_uIcc left_mem_uIcc
      right_mem_uIcc).symm
    simp only [sub_zero] at hd hd1
    rw [hy0'] at hd1
    rw [hyz] at hd0
    have hmap : MapsTo d (uIcc 0 (-(r₀ - τ))) (range S.tube) := fun r hr => by
      have hr' : r + (r₀ - τ) ∈ uIcc 0 (r₀ - τ) := by
        rcases mem_uIcc.1 hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩)
        · exact mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩)
      have he : d r = cs y (r + (r₀ - τ)) := by
        refine Manifold.eqOn_uIcc_of_isMIntegralCurveOn hw hd
          ((hy.comp_add (r₀ - τ)).mono fun v hv => ?_) (by simp [hd0, hyz]) hr
        show v + (r₀ - τ) ∈ uIcc 0 (r₀ - τ)
        rcases mem_uIcc.1 hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩)
        · exact mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩)
      exact he ▸ hys _ hr'
    have h := ha.mul_side_neg_of_interior hρ hneg hd (by rw [hd1]; exact hyS.1)
      (by rw [hd1]; exact hyS.2) hmap
    rw [hd0] at h
    -- `τ` and `τ - r₀` have one sign
    rcases lt_or_gt_of_ne hτ with ht | ht
    · rw [uIcc_of_ge ht.le] at hr₀
      have : τ < r₀ := lt_of_le_of_ne hr₀.1 (Ne.symm hne)
      nlinarith [h]
    · rw [uIcc_of_le ht.le] at hr₀
      have : r₀ < τ := lt_of_le_of_ne hr₀.2 hne
      nlinarith [h]
  obtain ⟨p, hp⟩ := hin hr₀
  have hcont : Tendsto (fun y => τ * (ρ (zs y)).2) (g : Filter M) (𝓝 (τ * (ρ (c r₀)).2)) := by
    have : ContinuousAt ρ (c r₀) := by
      rw [← hp, ← S.isDecomposingTube.2.1.continuousAt_iff,
        show ρ ∘ S.tube = id from funext hρ]
      exact continuousAt_id
    exact (((continuous_const.mul continuous_snd).tendsto _).comp (this.tendsto.comp hzl))
  refine ha.mul_side_neg_of_point hρ hc hy hin hr₀ hne
    ((le_of_tendsto hcont hside).lt_of_ne fun h0 => hne ?_)
  have h2 : p.2 = 0 := by
    rw [← hp, hρ] at h0
    exact (mul_eq_zero.1 h0).resolve_left hτ
  have := (ha.crossing_unique hy (show c r₀ ∈ S.carrier from ⟨p, h2, hp⟩)
    hreach (CurveReaches.of_curve hc ordConnected_uIcc left_mem_uIcc hr₀)).1
  simpa using this.symm

end IsAdaptedTo

end Sutured.BalancedDiagram
