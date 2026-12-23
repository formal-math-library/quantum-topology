/-
The arcs of a regular level of the strip as components of the level.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.Outermost

/-!
# The arcs of a regular level as components

An arc of a regular level of a height on the strip is open in the part of the level in the strip,
as coordinates along it show.  So it contains every connected part of the level which it meets,
and two points of the edges in one such part are the ends of one arc.

## Main results

* `Manifold3.SeifertIsotopy.Thin.IsBandArc.subset_image`
* `Manifold3.SeifertIsotopy.Thin.IsBandArc.eq_or_eq_of_edge`
* `Manifold3.SeifertIsotopy.Thin.exists_isBandArc_of_isPreconnected`
-/

open Set Function Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

variable {g : ℝ × ℝ → ℝ} {t : ℝ} {w : ℝ → ℝ × ℝ}

/-- An arc stays in the strip. -/
theorem IsBandArc.abs_fst_le (hw : IsBandArc g t w) {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) :
    |(w y).1| ≤ 1 := by
  rcases hy.1.eq_or_lt with rfl | h1
  · exact hw.start.le
  rcases hy.2.eq_or_lt with rfl | h2
  · exact hw.finish.le
  · exact (hw.inside y ⟨h1, h2⟩).le

/-- An arc moved along the strip by an integer. -/
theorem IsBandArc.add_int (hw : IsBandArc g t w) (hper : ∀ z, g (z + (0, 1)) = g z) (k : ℤ) :
    IsBandArc g t fun y => w y + (0, (k : ℝ)) where
  smooth := hw.smooth.add contDiff_const
  level y hy := by
    have : Periodic g ((0, 1) : ℝ × ℝ) := hper
    simpa using ((this.zsmul k (w y)).trans (hw.level y hy))
  velocity y hy := by
    rw [deriv_add_const]
    exact hw.velocity y hy
  start := by simpa using hw.start
  finish := by simpa using hw.finish
  inside y hy := by simpa using hw.inside y hy
  injOn y hy r hr j he := hw.injOn y hy r hr j (add_right_cancel (he.trans (add_right_comm _ _ _)))

/-- An arc of one height is an arc of any height which agrees with it along it. -/
theorem IsBandArc.congr (hw : IsBandArc g t w) {g' : ℝ × ℝ → ℝ} {t' : ℝ}
    (h : ∀ y ∈ Icc (-1 : ℝ) 1, g' (w y) = t') : IsBandArc g' t' w :=
  { hw with level := h }

/-- Near its end the strip meets the level only in the arc. -/
theorem IsBandArc.eventually_level_subset_of_finish (hg : IsRegularLevel g t)
    (hw : IsBandArc g t w) :
    ∀ᶠ z in 𝓝 (w 1), |z.1| ≤ 1 → g z = t → z ∈ w '' Icc (-1) 1 := by
  obtain ⟨C, δ, hC, hC0⟩ := exists_isArcChart hg hw
  set e := (w 1).1
  have he : e * e = 1 := by
    rcases (abs_eq zero_le_one).1 hw.finish with h | h <;> simp [e, h]
  have hCd : ∀ q, HasFDerivAt C (fderiv ℝ C q) q := fun q =>
    (hC.smooth.differentiable (by simp) q).hasFDerivAt
  set D : ℝ × ℝ → ℝ := fun q => e * (fderiv ℝ C q (1, 0)).1
  have hDd : ∀ y τ, HasDerivAt (fun r => e * (C (r, τ)).1) (D (y, τ)) y := by
    intro y τ
    have h := (hCd (y, τ)).comp_hasDerivAt y
      ((hasDerivAt_id y).prodMk (hasDerivAt_const y τ))
    exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt y h).const_mul e
  have hDc : Continuous D := continuous_const.mul
    ((hC.smooth.continuous_fderiv (by simp)).clm_apply continuous_const).fst
  -- the arc leaves the strip at its end
  have hD1 : 0 < D (1, 0) := by
    have hd : HasDerivAt (fun r => e * (w r).1) (D (1, 0)) 1 := by
      simpa only [hC0] using hDd 1 0
    have hle : 0 ≤ D (1, 0) := by
      refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 hd).mono_left
        (nhdsWithin_mono 1 (fun x (hx : x ∈ Iio (1 : ℝ)) => ne_of_lt hx))) ?_
      filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 1 by norm_num)] with r hr
      rw [slope_def_field]
      refine div_nonneg_of_nonpos ?_ (by linarith [hr.2])
      have : e * (w r).1 ≤ 1 := by
        calc e * (w r).1 ≤ |e * (w r).1| := le_abs_self _
          _ ≤ 1 := by
            rw [abs_mul, show |e| = 1 from hw.finish, one_mul]
            exact (hw.inside r hr).le
      linarith
    refine hle.lt_of_ne fun h0 => ?_
    have hx : (deriv w 1).1 = 0 := by
      have h2 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 1
        (hw.smooth.differentiable (by simp) 1).hasDerivAt).const_mul e
      have h3 : e * (deriv w 1).1 = 0 := (h2.unique hd).trans h0.symm
      rcases mul_eq_zero.1 h3 with h4 | h4
      · rw [h4] at he; simp at he
      · exact h4
    have hcomp := (hg.smooth.differentiable (by simp) (w 1)).hasFDerivAt.comp_hasDerivAt (1 : ℝ)
      (hw.smooth.differentiable (by simp) 1).hasDerivAt
    have hz := ((hasDerivAt_const (1 : ℝ) t).hasDerivWithinAt (s := Icc (-1 : ℝ) 1)).congr
      (fun r hr => hw.level r hr) (hw.level 1 (by simp))
    have h4 := ((uniqueDiffOn_Icc (by norm_num)) 1 (by simp)).eq_deriv _
      hcomp.hasDerivWithinAt hz
    rw [fderiv_apply_prod, hx, zero_mul, zero_add] at h4
    have hy : (deriv w 1).2 ≠ 0 := fun h => hw.velocity 1 (by simp) (Prod.ext hx h)
    exact hg.edge _ hw.finish (hw.level 1 (by simp)) ((mul_eq_zero.1 h4).resolve_left hy)
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1
    (hDc.continuousAt.eventually (lt_mem_nhds hD1))
  set d := min (min η δ) 1 / 2
  have hd : 0 < d := half_pos (lt_min (lt_min hη hC.pos) one_pos)
  have hdη : d < η := by
    linarith [min_le_left (min η δ) 1, min_le_left η δ, show d = min (min η δ) 1 / 2 from rfl]
  have hdδ : d ≤ δ := by
    linarith [min_le_left (min η δ) 1, min_le_right η δ, show d = min (min η δ) 1 / 2 from rfl]
  have hd1 : d ≤ 1 := by linarith [min_le_right (min η δ) 1, show d = min (min η δ) 1 / 2 from rfl]
  have hmap : map C (𝓝 ((1 : ℝ), (0 : ℝ))) = 𝓝 (w 1) := by
    rw [← hC0]
    have hinj := hC.immersed 1 (by simp) 0 (by simpa using hC.pos.le)
    exact ((hC.smooth.contDiffAt.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj
      (LinearMap.range_eq_top.2 (LinearMap.surjective_of_injective
        (f := (fderiv ℝ C (1, 0)).toLinearMap) hinj)))
  rw [← hmap, eventually_map]
  filter_upwards [closedBall_mem_nhds ((1 : ℝ), (0 : ℝ)) hd] with q hq hstrip hlev
  rw [mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, sub_zero] at hq
  have hy : q.1 ≤ 1 := by
    by_contra hlt
    rw [not_le] at hlt
    have hmono : StrictMonoOn (fun r => e * (C (r, q.2)).1) (Icc 1 q.1) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (continuous_const.mul (hC.smooth.continuous.comp
          (continuous_id.prodMk continuous_const)).fst).continuousOn fun r hr => by
        rw [interior_Icc] at hr
        rw [(hDd r q.2).deriv]
        refine hball ?_
        rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, abs_of_pos
          (by linarith [hr.1] : (0 : ℝ) < r - 1)]
        exact ⟨by linarith [hr.2, (abs_le.1 hq.1).2], hq.2.trans_lt hdη⟩
    have h1 := hmono (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le) hlt
    simp only [hC.fst_end 1 q.2 (Or.inr rfl), hC0] at h1
    rw [show e * (w 1).1 = 1 from he] at h1
    have h2 : e * (C q).1 ≤ 1 := by
      refine (le_abs_self _).trans ?_
      rwa [abs_mul, show |e| = 1 from hw.finish, one_mul]
    linarith
  have hy' : q.1 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [(abs_le.1 hq.1).1], hy⟩
  have hh := hC.height q.1 hy' q.2 (hq.2.trans hdδ)
  rw [show C (q.1, q.2) = C q from rfl, hlev] at hh
  refine ⟨q.1, hy', ?_⟩
  rw [← hC0, show (q.1, (0 : ℝ)) = q from Prod.ext rfl (by linarith)]

/-- Near each of its points the strip meets the level only in the arc. -/
theorem IsBandArc.eventually_level_subset (hg : IsRegularLevel g t) (hw : IsBandArc g t w) {y : ℝ}
    (hy : y ∈ Icc (-1 : ℝ) 1) :
    ∀ᶠ z in 𝓝 (w y), |z.1| ≤ 1 → g z = t → z ∈ w '' Icc (-1) 1 := by
  rcases hy.2.eq_or_lt with rfl | h2
  · exact hw.eventually_level_subset_of_finish hg
  rcases hy.1.eq_or_lt with rfl | h1
  · have h := hw.reverse.eventually_level_subset_of_finish hg
    filter_upwards [h] with z hz h' h''
    obtain ⟨r, hr, rfl⟩ := hz h' h''
    exact ⟨-r, ⟨by linarith [hr.2], by linarith [hr.1]⟩, rfl⟩
  obtain ⟨C, δ, hC, hC0⟩ := exists_isArcChart hg hw
  have hmap : map C (𝓝 (y, (0 : ℝ))) = 𝓝 (w y) := by
    rw [← hC0]
    have hinj := hC.immersed y hy 0 (by simpa using hC.pos.le)
    exact ((hC.smooth.contDiffAt.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj
      (LinearMap.range_eq_top.2 (LinearMap.surjective_of_injective
        (f := (fderiv ℝ C (y, 0)).toLinearMap) hinj)))
  rw [← hmap, eventually_map]
  filter_upwards [prod_mem_nhds (Ioo_mem_nhds h1 h2) (closedBall_mem_nhds (0 : ℝ) hC.pos)]
    with q hqq _ hlev
  obtain ⟨hq, hq'⟩ := hqq
  rw [mem_closedBall, Real.dist_eq, sub_zero] at hq'
  have hh := hC.height q.1 (Ioo_subset_Icc_self hq) q.2 hq'
  rw [show C (q.1, q.2) = C q from rfl, hlev] at hh
  refine ⟨q.1, Ioo_subset_Icc_self hq, ?_⟩
  rw [← hC0, show (q.1, (0 : ℝ)) = q from Prod.ext rfl (by linarith)]

/-- **An arc contains every connected part of the level in the strip which it meets.** -/
theorem IsBandArc.subset_image (hg : IsRegularLevel g t) (hw : IsBandArc g t w) {S : Set (ℝ × ℝ)}
    (hS : IsPreconnected S) (hsub : ∀ z ∈ S, |z.1| ≤ 1 ∧ g z = t)
    (hne : (S ∩ w '' Icc (-1) 1).Nonempty) : S ⊆ w '' Icc (-1) 1 := by
  set I := w '' Icc (-1) 1
  have hI : IsClosed I := (isCompact_Icc.image hw.smooth.continuous).isClosed
  set U := interior {z : ℝ × ℝ | |z.1| ≤ 1 → g z = t → z ∈ I}
  have hIU : I ⊆ U := by
    rintro _ ⟨y, hy, rfl⟩
    exact mem_interior_iff_mem_nhds.2 (hw.eventually_level_subset hg hy)
  intro z hz
  by_contra hzI
  obtain ⟨x, hxS, hxU, hxI⟩ := hS U Iᶜ isOpen_interior hI.isOpen_compl
    (fun x _ => (em (x ∈ I)).imp (fun h => hIU h) id) (hne.mono fun x hx => ⟨hx.1, hIU hx.2⟩)
    ⟨z, hz, hzI⟩
  exact hxI (interior_subset hxU (hsub x hxS).1 (hsub x hxS).2)

/-- The points of an arc on the edges are its ends. -/
theorem IsBandArc.eq_or_eq_of_edge (hw : IsBandArc g t w) {z : ℝ × ℝ}
    (hz : z ∈ w '' Icc (-1) 1) (hz' : |z.1| = 1) : z = w (-1) ∨ z = w 1 := by
  obtain ⟨y, hy, rfl⟩ := hz
  rcases hy.1.eq_or_lt with rfl | h1
  · exact Or.inl rfl
  rcases hy.2.eq_or_lt with rfl | h2
  · exact Or.inr rfl
  · exact absurd hz' (hw.inside y ⟨h1, h2⟩).ne

/-- Two points of the edges in one connected part of the level are the ends of an arc. -/
theorem exists_isBandArc_of_isPreconnected (hg : IsRegularLevel g t) {S : Set (ℝ × ℝ)}
    (hS : IsPreconnected S) (hsub : ∀ z ∈ S, |z.1| ≤ 1 ∧ g z = t) {p q : ℝ × ℝ} (hp : p ∈ S)
    (hq : q ∈ S) (hp' : |p.1| = 1) (hq' : |q.1| = 1) (hne : p ≠ q) :
    ∃ w, IsBandArc g t w ∧ w (-1) = p ∧ w 1 = q := by
  obtain ⟨w, hw, rfl⟩ := exists_isBandArc hg hp' (hsub p hp).2
  refine ⟨w, hw, rfl, ?_⟩
  have hmem := hw.subset_image hg hS hsub ⟨w (-1), hp, mem_image_of_mem w (by simp)⟩ hq
  exact ((hw.eq_or_eq_of_edge hmem hq').resolve_left fun h => hne h.symm).symm

end Manifold3.SeifertIsotopy.Thin
