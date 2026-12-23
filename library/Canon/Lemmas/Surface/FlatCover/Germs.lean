/-
Germs of segments at special points of a flat structure.
-/
import Canon.Lemmas.Surface.FlatCover.HalfDisc
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Germs at special points

Two natural maps with a common value differ near it by a sign and a translation.  A special point
is determined by its point, only finitely many lie in a compact set, a horizontal segment runs
into one only along an even prong, and equal germs of prongs have congruent indices.

* `Surface.FlatCover.exists_affine_eq`, `eq_of_point_eq`, `finite_special`.
* `Surface.FlatCover.even_of_germ`, `eq_of_prong_eq`, `tendsto_halfMap`.
-/

open Complex Filter Topology Set

namespace Surface

variable {X : Type*} [TopologicalSpace X]

/-- A positive real smaller than the radius is in the quarter disc. -/
theorem ofReal_mem_quarterDisc {r t : ℝ} (ht : t ∈ Ioo 0 r) : (t : ℂ) ∈ quarterDisc r :=
  ⟨by simpa using ht.1.le, by simp, by simpa using ht.1.ne',
    by simpa [abs_of_pos ht.1] using ht.2⟩

/-- A positive imaginary number smaller than the radius is in the quarter disc. -/
theorem ofReal_mul_I_mem_quarterDisc {r t : ℝ} (ht : 0 < t) (htr : t < r) :
    (t : ℂ) * I ∈ quarterDisc r :=
  ⟨by simp, by simp [ht.le], by simp [ht.ne'], by simpa [abs_of_pos ht] using htr⟩

/-- The quarter disc without centre is convex. -/
theorem convex_quarterDisc (r : ℝ) : Convex ℝ (quarterDisc r) := by
  intro z hz w hw a b ha hb hab
  obtain ⟨z1, z2, z0, zr⟩ := hz
  obtain ⟨w1, w2, w0, wr⟩ := hw
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    positivity
  · simp only [add_im, real_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
    positivity
  · intro h
    have hre := congrArg re h
    have him := congrArg im h
    simp only [add_re, add_im, real_smul, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul,
      sub_zero, add_zero, zero_re, zero_im] at hre him
    rw [add_eq_zero_iff_of_nonneg (mul_nonneg ha z1) (mul_nonneg hb w1)] at hre
    rw [add_eq_zero_iff_of_nonneg (mul_nonneg ha z2) (mul_nonneg hb w2)] at him
    rcases eq_or_ne a 0 with rfl | ha'
    · have hb' : b ≠ 0 := fun hb' => by simp [hb'] at hab
      exact w0 (Complex.ext (by simpa [hb'] using hre.2) (by simpa [hb'] using him.2))
    · exact z0 (Complex.ext (by simpa [ha'] using hre.1) (by simpa [ha'] using him.1))
  · exact mem_ball_zero_iff.1 (convex_ball (0 : ℂ) r (mem_ball_zero_iff.2 zr)
      (mem_ball_zero_iff.2 wr) ha hb hab)

namespace FlatCover

variable {G : Type*} [Group G] [MulAction G X] {D : FlatCover G X} {f g : ℂ → X} {U V : Set ℂ}

/-- Two natural maps with a common value differ near it by a sign and a translation. -/
theorem exists_affine_eq (hf : IsNatural D.charts f U) (hg : IsNatural D.charts g V) {z z' : ℂ}
    (hV : V ∈ 𝓝 z') (hz : z ∈ U) (h : f z = g z') :
    ∃ σ : ℤˣ, f =ᶠ[𝓝[U] z] fun w => g (((σ : ℤ) : ℂ) * (w - z) + z') := by
  obtain ⟨e, he, σ, c, hs, hev⟩ := hf z hz
  obtain ⟨τ, d, hev'⟩ := D.exists_reading hg (mem_of_mem_nhds hV) he (h ▸ hs)
  rw [nhdsWithin_eq_nhds.2 hV] at hev'
  have h0 : ((σ : ℤ) : ℂ) * z + c = ((τ : ℤ) : ℂ) * z' + d := by
    rw [← (hev.self_of_nhdsWithin hz).2, ← hev'.self_of_nhds.2, h]
  refine ⟨τ * σ, ?_⟩
  have hlim : Tendsto (fun w => (((τ * σ : ℤˣ) : ℤ) : ℂ) * (w - z) + z') (𝓝[U] z) (𝓝 z') :=
    (Continuous.tendsto' (by fun_prop) z z' (by simp)).mono_left nhdsWithin_le_nhds
  filter_upwards [hev, hlim.eventually hev'] with w ⟨hw, hw'⟩ ⟨hv, hv'⟩
  refine e.injOn hw hv ?_
  rw [hw', hv']
  push_cast
  linear_combination h0 - ((σ : ℤ) : ℂ) * (w - z) * sign_mul_self τ

variable (D)

/-- A point of a quarter has a natural chart. -/
theorem quarter_mem_source (q : D.Special) (k : ℤ) {z : ℂ} (hz : z ∈ quarterDisc D.radius) :
    ∃ e ∈ D.charts, D.quarter q k z ∈ e.source := by
  obtain ⟨e, he, -, -, hs, -⟩ := D.quarter_natural q k _ (mem_image_of_mem _ hz)
  exact ⟨e, he, by simpa [mul_div_cancel_left₀ _ (zpow_ne_zero k I_ne_zero)] using hs⟩

/-- A point of a quarter is no special point. -/
theorem quarter_ne_point (q : D.Special) (k : ℤ) {z : ℂ} (hz : z ∈ quarterDisc D.radius)
    {q' : D.Special} {x : X} (hx : D.point q' = some x) : D.quarter q k z ≠ x := by
  obtain ⟨e, he, hs⟩ := D.quarter_mem_source q k hz
  exact fun h => D.notMem_source q' x hx e he (h ▸ hs)

/-- In a star there is one special point only. -/
theorem eq_of_point_mem_star {q : D.Special} {x x' : X} {s : ℝ} (hs : s ≤ D.radius)
    {q' : D.Special} (hx' : D.point q' = some x')
    (h : x' ∈ insert x (⋃ k, D.quarter q k '' quarterDisc s)) : x' = x := by
  refine h.resolve_right fun h => ?_
  obtain ⟨k, z, hz, hzx⟩ := mem_iUnion.1 h
  exact D.quarter_ne_point q k ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.trans_le hs⟩ hx' hzx

/-- Different special points have different points. -/
theorem eq_of_point_eq {q q' : D.Special} {x : X} (hx : D.point q = some x)
    (hx' : D.point q' = some x) : q = q' := by
  set r := D.radius
  have hr : 0 < r := D.radius_pos
  have h1 : Tendsto (fun t : ℝ => D.quarter q 0 ((t : ℂ) + t * I)) (𝓝[>] 0) (𝓝 x) := by
    refine (D.tendsto_point q x hx 0).comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      _ ((Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds) ?_)
    filter_upwards [Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < r / 2)] with t ht
    refine ⟨by simp [ht.1.le], by simp [ht.1.le], fun h => ?_,
      lt_of_le_of_lt (norm_le_abs_re_add_abs_im _) ?_⟩
    · simpa [ht.1.ne'] using congrArg re h
    · simp [abs_of_pos ht.1]
      linarith [ht.2]
  obtain ⟨t, ht, hmem⟩ := (Eventually.and (Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < r / 2))
    (h1.eventually (D.mem_nhds_point q' x hx' (r / 2) ⟨by linarith, by linarith⟩))).exists
  have hz : (t : ℂ) + t * I ∈ quarterDisc r := by
    refine ⟨by simp [ht.1.le], by simp [ht.1.le], fun h => ?_,
      lt_of_le_of_lt (norm_le_abs_re_add_abs_im _) ?_⟩
    · simpa [ht.1.ne'] using congrArg re h
    · simp [abs_of_pos ht.1]
      linarith [ht.2]
  rcases hmem with h | h
  · exact absurd h (D.quarter_ne_point q 0 hz hx)
  obtain ⟨k, z, hzd, hzx⟩ := mem_iUnion.1 h
  have hzd' : z ∈ quarterDisc r := ⟨hzd.1, hzd.2.1, hzd.2.2.1, hzd.2.2.2.trans (by linarith)⟩
  have hre : (0 : ℝ) < ((t : ℂ) + t * I).re := by simp [ht.1]
  rcases lt_or_eq_of_le hzd'.1 with hpos | h0
  · exact (D.quarter_injective q q' 0 k _ z hz hzd' hre hpos hzx.symm).1
  · have hz0 : z = (z.im : ℂ) * I := Complex.ext (by simp [← h0]) (by simp)
    have him : 0 < z.im := lt_of_le_of_ne hzd'.2.1 fun h => hzd'.2.2.1 (by rw [hz0, ← h]; simp)
    have hlt : z.im < r := lt_of_le_of_lt (le_trans (le_abs_self _) (abs_im_le_norm z)) hzd'.2.2.2
    rw [hz0, D.quarter_glue q' k z.im him hlt] at hzx
    exact (D.quarter_injective q q' 0 (k + 1) _ _ hz (ofReal_mem_quarterDisc ⟨him, hlt⟩) hre
      (by simpa using him) hzx.symm).1

/-- **Only finitely many special points lie in a compact set.** -/
theorem finite_special {K : Set X} (hK : IsCompact K) :
    {q : D.Special | ∃ x ∈ K, D.point q = some x}.Finite := by
  have h : ∀ x : X, ∃ U ∈ 𝓝 x, ∀ q y, D.point q = some y → y ∈ U → y = x := by
    intro x
    by_cases hx : ∃ q, D.point q = some x
    · obtain ⟨q, hq⟩ := hx
      have hr := D.radius_pos
      exact ⟨_, D.mem_nhds_point q x hq (D.radius / 2) ⟨by linarith, by linarith⟩,
        fun q' y hy hyU => D.eq_of_point_mem_star (by linarith) hy hyU⟩
    · obtain ⟨e, he, hxe⟩ := D.exists_chart x (not_exists.1 hx)
      exact ⟨e.source, e.open_source.mem_nhds hxe,
        fun q y hy hys => absurd hys (D.notMem_source q y hy e he)⟩
  choose U hU hUx using h
  obtain ⟨T, -, hT⟩ := hK.elim_nhds_subcover U fun x _ => hU x
  refine (T.finite_toSet.biUnion (t := fun x => {q | D.point q = some x}) fun x _ =>
    Set.Subsingleton.finite fun q hq q' hq' => D.eq_of_point_eq hq hq').subset ?_
  rintro q ⟨y, hy, hq⟩
  obtain ⟨x, hxT, hyU⟩ := mem_iUnion₂.1 (hT hy)
  exact mem_biUnion hxT (show D.point q = some x by rw [hq, hUx x q y hq hyU])

/-- Equal germs of prongs belong to one special point and to congruent indices. -/
theorem eq_of_prong_eq {q q' : D.Special} {k k' : ℤ}
    (h : ∀ᶠ t : ℝ in 𝓝[>] 0, D.quarter q k t = D.quarter q' k' t) :
    q = q' ∧ (D.period q : ℤ) ∣ k' - k := by
  obtain ⟨t, ht, ht'⟩ := (Eventually.and (Ioo_mem_nhdsGT D.radius_pos) h).exists
  obtain ⟨h1, -, h3⟩ := D.quarter_injective q q' k k' t t (ofReal_mem_quarterDisc ⟨ht.1, ht.2⟩)
    (ofReal_mem_quarterDisc ⟨ht.1, ht.2⟩) (by simpa using ht.1) (by simpa using ht.1) ht'
  exact ⟨h1, h3⟩

/-- A horizontal segment can run into a special point only along an even prong. -/
theorem even_of_germ {h : ℝ → X} {s : Set ℝ} (hh : D.IsHSeg h s) {q : D.Special} {k : ℤ}
    {t : ℝ} (hs : s ∈ 𝓝[<] t) (hgerm : ∀ᶠ u in 𝓝[>] (0 : ℝ), h (t - u) = D.quarter q k u) :
    Even k := by
  by_contra hk
  rw [Int.not_even_iff_odd] at hk
  obtain ⟨l, hlt, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hs
  obtain ⟨r, hr, hgr⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hgerm
  set ρ := min (min r (t - l)) D.radius with hρdef
  have hρ : 0 < ρ := lt_min (lt_min hr (sub_pos.2 hlt)) D.radius_pos
  have hρr : ρ ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have hρl : ρ ≤ t - l := (min_le_left _ _).trans (min_le_right _ _)
  have hρR : ρ ≤ D.radius := min_le_right _ _
  set u := ρ / 2 with hu
  have hu' : (t - u : ℝ) ∈ Ioo l t := ⟨by linarith, by linarith⟩
  obtain ⟨e, he, σ, c, hse, hev⟩ := isHSeg_iff.1 hh (t - u) (hsub hu')
  rw [nhdsWithin_eq_nhds.2 (mem_of_superset (Ioo_mem_nhds hu'.1 hu'.2) hsub)] at hev
  obtain ⟨j, rfl⟩ := hk
  have hmem : ∀ v ∈ Ioo (0 : ℝ) D.radius, (v : ℂ) * I ∈ halfDisc D.radius ∩ {z | z.re ≤ 0} :=
    fun v hv => ⟨⟨by simpa using hv.1.le, by simp [hv.1.ne'],
      by simpa [abs_of_pos hv.1] using hv.2⟩, by simp⟩
  have hnat : IsNatural D.charts (fun z => D.quarter q (2 * j + 1) (z / I))
      (halfDisc D.radius ∩ {z | z.re ≤ 0}) :=
    ((D.isNatural_halfMap q j).mono inter_subset_left).congr
      fun z hz => D.halfMap_of_re_nonpos hz.1 hz.2
  have hq : h (t - u) = D.quarter q (2 * j + 1) ((u : ℂ) * I / I) := by
    rw [mul_div_cancel_right₀ _ I_ne_zero]
    exact hgr ⟨by linarith, by linarith⟩
  obtain ⟨τ, d, hev'⟩ := D.exists_reading hnat
    (hmem u ⟨by linarith, by linarith⟩) he (hq ▸ hse)
  have hlim : Tendsto (fun v : ℝ => (v : ℂ) * I) (𝓝 u)
      (𝓝[halfDisc D.radius ∩ {z | z.re ≤ 0}] ((u : ℂ) * I)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (Continuous.tendsto' (by fun_prop) _ _ rfl) (Filter.mem_of_superset
        (Ioo_mem_nhds (by linarith : (0 : ℝ) < u) (by linarith : u < D.radius)) hmem)
  have hlim' : Tendsto (fun v : ℝ => t - v) (𝓝 u) (𝓝 (t - u)) :=
    Continuous.tendsto' (by fun_prop) _ _ rfl
  have key : ∀ᶠ v : ℝ in 𝓝 u, ((σ : ℤ) : ℂ) * (t - v : ℝ) + c = ((τ : ℤ) : ℂ) * (v * I) + d := by
    filter_upwards [hlim'.eventually hev, hlim.eventually hev',
      Ioo_mem_nhds (by linarith : (0 : ℝ) < u) (by linarith : u < r)] with v h1 h2 hv
    rw [← h1.2, ← h2.2, mul_div_cancel_right₀ _ I_ne_zero]
    exact congrArg e (hgr hv)
  have h0 := key.self_of_nhds
  obtain ⟨v, hv, hvu⟩ := ((key.filter_mono (nhdsWithin_le_nhds (s := {u}ᶜ))).and
    eventually_mem_nhdsWithin).exists
  have e1 : (v - u : ℂ) * (((σ : ℤ) : ℂ) + ((τ : ℤ) : ℂ) * I) = 0 := by
    push_cast at hv h0 ⊢
    linear_combination h0 - hv
  rcases mul_eq_zero.1 e1 with e1 | e1
  · exact hvu (by exact_mod_cast sub_eq_zero.1 e1)
  · rcases Int.units_eq_one_or σ with rfl | rfl <;> simpa using congrArg re e1

variable {D} {q : D.Special}

/-- The half disc map tends to the singular point at the centre. -/
theorem tendsto_halfMap {j : ℤ} {x : X} (hx : D.point q = some x) :
    Tendsto (D.halfMap q j) (𝓝[halfDisc D.radius] 0) (𝓝 x) := by
  set r := D.radius
  intro s hs
  obtain ⟨ε, hε, h1⟩ := Metric.mem_nhdsWithin_iff.1 (D.tendsto_point q x hx (2 * j) hs)
  obtain ⟨ε', hε', h2⟩ := Metric.mem_nhdsWithin_iff.1 (D.tendsto_point q x hx (2 * j + 1) hs)
  refine mem_map.2 (Metric.mem_nhdsWithin_iff.2 ⟨min ε ε', lt_min hε hε', fun z hz => ?_⟩)
  obtain ⟨hzε, hz⟩ := hz
  rw [mem_ball_zero_iff] at hzε
  show D.halfMap q j z ∈ s
  rw [halfMap]
  split_ifs with h
  · exact h1 ⟨mem_ball_zero_iff.2 (hzε.trans_le (min_le_left _ _)), h, hz.1, hz.2⟩
  · refine h2 ⟨mem_ball_zero_iff.2 (by simpa using hzε.trans_le (min_le_right _ _)), ?_, ?_,
      div_ne_zero hz.2.1 I_ne_zero, by simpa using hz.2.2⟩
    · simpa [div_I] using hz.1
    · simpa [div_I] using (not_le.1 h).le

end FlatCover

end Surface
