/-
Curves through a point parametrised by a function which increases along the curves centred near it.
-/
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.IntermediateValue

/-!
# Curves parametrised by a reading

Let a space have at each point a curve which is injective, fills neighbourhoods and starts at the
point, and let a function near a point have positive derivative at the start of the curves centred
there.  As it takes larger and smaller values near every point of the curve through the given one,
it is injective along it, and the curve parametrised by it has at each of its times the tangent of
the curve centred there, up to a positive factor.  So what is known at the starts of the curves is
known along one.

* `FarTopology.InstantonClosed.exists_reparametrisedCurve`: the curve.
-/

open Set Filter Topology

noncomputable section

namespace FarTopology.InstantonClosed

variable {X : Type*} [TopologicalSpace X] [T2Space X]

omit [T2Space X] in
/-- The inverse of an injective continuous map on a compact set is continuous on the image. -/
theorem continuousOn_invFunOn_of_injOn {Y : Type*} [TopologicalSpace Y] [T2Space Y] [Nonempty X]
    {g : X → Y} {S : Set X} (hS : IsCompact S) (hg : ContinuousOn g S) (hi : InjOn g S) :
    ContinuousOn (Function.invFunOn g S) (g '' S) := by
  refine continuousOn_iff_isClosed.2 fun t ht => ⟨g '' (S ∩ t),
    ((hS.inter_right ht).image_of_continuousOn (hg.mono inter_subset_left)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, x, hx, rfl⟩
    rw [mem_preimage, hi.leftInvOn_invFunOn hx] at hy
    exact ⟨mem_image_of_mem g ⟨hx, hy⟩, mem_image_of_mem g hx⟩
  · rintro ⟨⟨x, ⟨hx, hxt⟩, rfl⟩, -⟩
    exact ⟨by rwa [mem_preimage, hi.leftInvOn_invFunOn hx], mem_image_of_mem g hx⟩

/-- A curve which fills an open set carries neighbourhoods of its times to neighbourhoods there. -/
theorem image_mem_nhds_of_subset_image {c : ℝ → X} (hc : ContinuousOn c (Icc (-1) 1))
    (hi : InjOn c (Icc (-1) 1)) {U : Set X} (hU : IsOpen U) (hUc : U ⊆ c '' Ioo (-1) 1)
    {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) (hsU : c s ∈ U) {V : Set ℝ} (hV : V ∈ 𝓝 s) :
    c '' V ∈ 𝓝 (c s) := by
  obtain ⟨V', hVV, hV', hsV⟩ := mem_nhds_iff.1 hV
  have hK : IsClosed (c '' (Icc (-1) 1 \ V')) :=
    ((isCompact_Icc.diff hV').image_of_continuousOn (hc.mono sdiff_subset)).isClosed
  refine mem_of_superset ((hU.sdiff hK).mem_nhds ⟨hsU, ?_⟩) ?_
  · rintro ⟨r, hr, hrs⟩
    exact hr.2 (hi hr.1 hs hrs ▸ hsV)
  · rintro y ⟨hyU, hy⟩
    obtain ⟨r, hr, rfl⟩ := hUc hyU
    exact mem_image_of_mem c (hVV (not_not.1 fun h => hy ⟨r, ⟨Ioo_subset_Icc_self hr, h⟩, rfl⟩))

omit [T2Space X] in
/-- A continuous function on an interval which takes larger and smaller values near each of its
points is injective. -/
theorem injOn_of_frequently_lt {g : ℝ → ℝ} {a b : ℝ} (hg : ContinuousOn g (Icc a b))
    (hcross : ∀ s ∈ Icc a b, (∃ᶠ r in 𝓝 s, g s < g r) ∧ ∃ᶠ r in 𝓝 s, g r < g s) :
    InjOn g (Icc a b) := by
  suffices key : ∀ r ∈ Icc a b, ∀ r' ∈ Icc a b, r < r' → g r ≠ g r' by
    intro r hr r' hr' h
    rcases lt_trichotomy r r' with hlt | heq | hlt
    exacts [absurd h (key r hr r' hr' hlt), heq, absurd h.symm (key r' hr' r hr hlt)]
  intro r hr r' hr' hlt heq
  have hsub : Icc r r' ⊆ Icc a b := Icc_subset_Icc hr.1 hr'.2
  obtain ⟨p, hp, hpmax⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hlt.le) (hg.mono hsub)
  obtain ⟨q, hq, hqmin⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hlt.le) (hg.mono hsub)
  have hno : ∀ s ∈ Ioo r r', (∀ z ∈ Icc r r', g z ≤ g s) → False := fun s hs hmax => by
    obtain ⟨z, hz, hgz⟩ := ((hcross s (hsub (Ioo_subset_Icc_self hs))).1.and_eventually
      (Icc_mem_nhds hs.1 hs.2)).exists
    exact (hmax z hgz).not_gt hz
  have hno' : ∀ s ∈ Ioo r r', (∀ z ∈ Icc r r', g s ≤ g z) → False := fun s hs hmin => by
    obtain ⟨z, hz, hgz⟩ := ((hcross s (hsub (Ioo_subset_Icc_self hs))).2.and_eventually
      (Icc_mem_nhds hs.1 hs.2)).exists
    exact (hmin z hgz).not_gt hz
  have hend : ∀ s ∈ Icc r r', s ∉ Ioo r r' → g s = g r := fun s hs hs' => by
    rcases eq_or_lt_of_le hs.1 with h | h
    · rw [h]
    · rw [le_antisymm hs.2 (not_lt.1 fun h' => hs' ⟨h, h'⟩), heq]
  by_cases hpi : p ∈ Ioo r r'
  · exact hno p hpi fun z hz => isMaxOn_iff.1 hpmax z hz
  by_cases hqi : q ∈ Ioo r r'
  · exact hno' q hqi fun z hz => isMinOn_iff.1 hqmin z hz
  have hmid : (r + r') / 2 ∈ Ioo r r' := ⟨by linarith, by linarith⟩
  refine hno _ hmid fun z hz => (isMaxOn_iff.1 hpmax z hz).trans ?_
  rw [hend p hp hpi, ← hend q hq hqi]
  exact isMinOn_iff.1 hqmin _ (Ioo_subset_Icc_self hmid)

/-- A positive derivative gives larger and smaller values near the point. -/
theorem frequently_lt_of_hasDerivAt {ψ : ℝ → ℝ} {D : ℝ} (h : HasDerivAt ψ D 0) (hD : 0 < D) :
    (∃ᶠ r in 𝓝 (0 : ℝ), ψ 0 < ψ r) ∧ ∃ᶠ r in 𝓝 (0 : ℝ), ψ r < ψ 0 := by
  have hs : ∀ {S : Set ℝ}, S ⊆ {(0 : ℝ)}ᶜ → ∀ᶠ r in 𝓝[S] (0 : ℝ), 0 < slope ψ 0 r := fun hS =>
    nhdsWithin_mono _ hS ((hasDerivAt_iff_tendsto_slope.1 h).eventually (eventually_gt_nhds hD))
  refine ⟨Frequently.filter_mono (Eventually.frequently ?_) (nhdsWithin_le_nhds (s := Ioi 0)),
    Frequently.filter_mono (Eventually.frequently ?_) (nhdsWithin_le_nhds (s := Iio 0))⟩
  · filter_upwards [hs fun r (hr : 0 < r) => hr.ne', self_mem_nhdsWithin] with r hr (hr0 : 0 < r)
    rw [slope_def_field, sub_zero] at hr
    exact sub_pos.1 ((div_pos_iff_of_pos_right hr0).1 hr)
  · filter_upwards [hs fun r (hr : r < 0) => hr.ne, self_mem_nhdsWithin] with r hr (hr0 : r < 0)
    rw [slope_def_field, sub_zero, div_pos_iff] at hr
    rcases hr with h' | h'
    exacts [absurd h'.2 hr0.not_gt, sub_neg.1 h'.1]

/-- **The curve parametrised by a function which increases along the centred curves.**  At each of
its times it has, up to a positive factor, every derivative which the curve centred there has at
its start. -/
theorem exists_reparametrisedCurve {Γ : X → ℝ → X}
    (hc : ∀ y, ContinuousOn (Γ y) (Icc (-1) 1)) (hi : ∀ y, InjOn (Γ y) (Icc (-1) 1))
    (h0 : ∀ y, Γ y 0 = y) (hn : ∀ y ε, 0 < ε → ε ≤ 1 → Γ y '' Ioo (-ε) ε ∈ 𝓝 y) (x : X)
    {k : X → ℝ} (hk : Continuous k)
    (hd : ∀ᶠ y in 𝓝 x, ∃ D > 0, HasDerivAt (fun s => k (Γ y s)) D 0) :
    ∃ G : ℝ → X, ContinuousOn G (Icc (-1) 1) ∧ InjOn G (Icc (-1) 1) ∧ G 0 = x ∧
      (∀ ε, 0 < ε → ε ≤ 1 → G '' Ioo (-ε) ε ∈ 𝓝 x) ∧
      ∀ u, |u| < 1 → ∃ q > 0, ∀ (f : X → ℝ) (d : ℝ),
        HasDerivAt (fun s => f (Γ (G u) s)) d 0 → HasDerivAt (fun s => f (G s)) (q * d) u := by
  have hunit : Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) one_pos
  have hΓ0 : ∀ y, Tendsto (Γ y) (𝓝 0) (𝓝 y) := fun y => by
    have h := (hc y).continuousAt hunit
    rwa [ContinuousAt, h0] at h
  obtain ⟨U, hUsub, hU, hxU⟩ := mem_nhds_iff.1 (inter_mem hd (hn x 1 one_pos le_rfl))
  have hopen : ∀ {s}, s ∈ Icc (-1 : ℝ) 1 → Γ x s ∈ U → ∀ {V : Set ℝ}, V ∈ 𝓝 s →
      Γ x '' V ∈ 𝓝 (Γ x s) := fun {s} hs hsU {V} hV =>
    image_mem_nhds_of_subset_image (hc x) (hi x) hU (fun y hy => (hUsub hy).2) hs hsU hV
  obtain ⟨η, hη, hηU⟩ : ∃ η > 0, ∀ s ∈ Icc (-η) η, s ∈ Icc (-1 : ℝ) 1 ∧ Γ x s ∈ U := by
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1
      ((eventually_mem_set.2 hunit).and ((hΓ0 x).eventually (hU.mem_nhds hxU)))
    refine ⟨ε / 2, half_pos hε, fun s hs => hb ?_⟩
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  set g : ℝ → ℝ := fun s => k (Γ x s) with hg
  have hgc : ContinuousOn g (Icc (-η) η) :=
    hk.comp_continuousOn ((hc x).mono fun s hs => (hηU s hs).1)
  have hcross : ∀ s ∈ Icc (-η) η, (∃ᶠ r in 𝓝 s, g s < g r) ∧ ∃ᶠ r in 𝓝 s, g r < g s :=
    fun s hs => by
    obtain ⟨D, hD, hD'⟩ := (hUsub (hηU s hs).2).1
    obtain ⟨h1, h2⟩ := frequently_lt_of_hasDerivAt hD' hD
    rw [h0] at h1 h2
    constructor <;> refine frequently_iff.2 fun {V} hV => ?_
    · obtain ⟨r, hr, r', hr', he⟩ := (h1.and_eventually ((hΓ0 (Γ x s)).eventually
        (hopen (hηU s hs).1 (hηU s hs).2 hV))).exists
      exact ⟨r', hr', by simpa [hg, he] using hr⟩
    · obtain ⟨r, hr, r', hr', he⟩ := (h2.and_eventually ((hΓ0 (Γ x s)).eventually
        (hopen (hηU s hs).1 (hηU s hs).2 hV))).exists
      exact ⟨r', hr', by simpa [hg, he] using hr⟩
  have hgi : InjOn g (Icc (-η) η) := injOn_of_frequently_lt hgc hcross
  obtain ⟨m, hm, hcover⟩ : ∃ m > 0, ∀ z, |z - g 0| ≤ m → z ∈ g '' Ioo (-η) η := by
    rcases hgc.strictMonoOn_of_injOn_Icc' (by linarith) hgi with hmono | hanti
    · have hl := hmono (left_mem_Icc.2 (by linarith)) ⟨by linarith, hη.le⟩ (neg_lt_zero.2 hη)
      have hr := hmono ⟨by linarith, hη.le⟩ (right_mem_Icc.2 (by linarith)) hη
      refine ⟨min (g 0 - g (-η)) (g η - g 0) / 2, half_pos (lt_min (by linarith) (by linarith)),
        fun z hz => intermediate_value_Ioo (by linarith) hgc ?_⟩
      obtain ⟨hz1, hz2⟩ := abs_le.1 hz
      constructor <;> linarith [min_le_left (g 0 - g (-η)) (g η - g 0),
        min_le_right (g 0 - g (-η)) (g η - g 0)]
    · have hl := hanti (left_mem_Icc.2 (by linarith)) ⟨by linarith, hη.le⟩ (neg_lt_zero.2 hη)
      have hr := hanti ⟨by linarith, hη.le⟩ (right_mem_Icc.2 (by linarith)) hη
      refine ⟨min (g (-η) - g 0) (g 0 - g η) / 2, half_pos (lt_min (by linarith) (by linarith)),
        fun z hz => intermediate_value_Ioo' (by linarith) hgc ?_⟩
      obtain ⟨hz1, hz2⟩ := abs_le.1 hz
      constructor <;> linarith [min_le_left (g (-η) - g 0) (g 0 - g η),
        min_le_right (g (-η) - g 0) (g 0 - g η)]
  set ι : ℝ → ℝ := fun u => Function.invFunOn g (Icc (-η) η) (g 0 + m * u) with hι
  have hz : ∀ {u}, u ∈ Icc (-1 : ℝ) 1 → g 0 + m * u ∈ g '' Ioo (-η) η := fun {u} hu =>
      hcover _ (by
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hm]
    exact mul_le_of_le_one_right hm.le (abs_le.2 hu))
  have hιs : ∀ {u}, u ∈ Icc (-1 : ℝ) 1 → ι u ∈ Ioo (-η) η ∧ g (ι u) = g 0 + m * u :=
      fun {u} hu => by
    obtain ⟨s, hs, he⟩ := hz hu
    rw [hι]
    simp only [← he, hgi.leftInvOn_invFunOn (Ioo_subset_Icc_self hs)]
    exact ⟨hs, trivial⟩
  have hιc : ContinuousOn ι (Icc (-1) 1) :=
    (continuousOn_invFunOn_of_injOn isCompact_Icc hgc hgi).comp (by fun_prop) fun u hu =>
      image_mono Ioo_subset_Icc_self (hz hu)
  set G : ℝ → X := fun u => Γ x (ι u) with hG
  have hkG : ∀ {u}, u ∈ Icc (-1 : ℝ) 1 → k (G u) = g 0 + m * u := fun hu => (hιs hu).2
  have hGc : ContinuousOn G (Icc (-1) 1) :=
    (hc x).comp hιc fun u hu => (hηU _ (Ioo_subset_Icc_self (hιs hu).1)).1
  have hGi : InjOn G (Icc (-1) 1) := fun u hu v hv h => by
    have hh := (hkG hu).symm.trans ((congrArg k h).trans (hkG hv))
    exact mul_left_cancel₀ hm.ne' (add_left_cancel hh)
  have hG0 : G 0 = x := by
    have h : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
    have h2 : g (ι 0) = g 0 := by rw [(hιs h).2, mul_zero, add_zero]
    rw [hG]
    exact (congrArg (Γ x) (hgi (Ioo_subset_Icc_self (hιs h).1) ⟨by linarith, hη.le⟩ h2)).trans
      (h0 x)
  have hGn : ∀ {u}, |u| < 1 → ∀ {V : Set ℝ}, V ∈ 𝓝 u → G '' V ∈ 𝓝 (G u) :=
      fun {u} hu {V} hV => by
    have hui := abs_le.1 hu.le
    obtain ⟨hs, hgs⟩ := hιs hui
    obtain ⟨hs1, hsU⟩ := hηU _ (Ioo_subset_Icc_self hs)
    have ht : Tendsto (fun s => (g s - g 0) / m) (𝓝 (ι u)) (𝓝 u) := by
      have h := (((hgc.continuousAt (Icc_mem_nhds hs.1 hs.2)).tendsto).sub_const (g 0)).div_const m
      rwa [hgs, add_sub_cancel_left, mul_div_cancel_left₀ _ hm.ne'] at h
    refine mem_of_superset (hopen hs1 hsU (inter_mem (inter_mem (Ioo_mem_nhds hs.1 hs.2)
      (ht (Icc_mem_nhds (abs_lt.1 hu).1 (abs_lt.1 hu).2))) (ht hV))) ?_
    rintro _ ⟨s, ⟨⟨hsη, hsI⟩, hsV⟩, rfl⟩
    refine ⟨_, hsV, congrArg (Γ x) (hgi (Ioo_subset_Icc_self (hιs hsI).1)
      (Ioo_subset_Icc_self hsη) ((hιs hsI).2.trans ?_))⟩
    rw [mul_div_cancel₀ _ hm.ne', add_sub_cancel]
  refine ⟨G, hGc, hGi, hG0, fun ε hε _ => ?_, fun u hu => ?_⟩
  · rw [← hG0]
    exact hGn (by simp) (Ioo_mem_nhds (neg_lt_zero.2 hε) hε)
  have hui := abs_lt.1 hu
  set y := G u with hy
  obtain ⟨D, hD, hDd⟩ :=
    (hUsub (hηU _ (Ioo_subset_Icc_self (hιs (abs_le.1 hu.le)).1)).2).1
  change HasDerivAt (fun s => k (Γ y s)) D 0 at hDd
  set χ : ℝ → ℝ := fun s => (k (Γ y s) - g 0) / m
  set L : ℝ → ℝ := fun r => Function.invFunOn (Γ y) (Icc (-1) 1) (G r)
  have hU1 : Γ y '' Ioo (-1) 1 ∈ 𝓝 y := hn y 1 one_pos le_rfl
  have hsub : Γ y '' Ioo (-1) 1 ⊆ Γ y '' Icc (-1) 1 := image_mono Ioo_subset_Icc_self
  have hGu : ContinuousAt G u := hGc.continuousAt (Icc_mem_nhds hui.1 hui.2)
  have hLu : L u = 0 := by
    have h := (hi y).leftInvOn_invFunOn (mem_of_mem_nhds hunit)
    rwa [h0] at h
  have hLc : ContinuousAt L u := ContinuousAt.comp (f := G)
    ((continuousOn_invFunOn_of_injOn isCompact_Icc (hc y) (hi y)).continuousAt
      (mem_of_superset hU1 hsub)) hGu
  have hinv : ∀ᶠ r in 𝓝 u, χ (L r) = r ∧ Γ y (L r) = G r := by
    filter_upwards [hGu.tendsto.eventually hU1, Icc_mem_nhds hui.1 hui.2] with r hr hrI
    have he : Γ y (L r) = G r := Function.invFunOn_eq (hsub hr)
    refine ⟨?_, he⟩
    simp only [χ, he, hkG hrI, add_sub_cancel_left, mul_div_cancel_left₀ _ hm.ne']
  have hL' : HasDerivAt L (D / m)⁻¹ u := HasDerivAt.of_local_left_inverse hLc
    (by rw [hLu]; exact HasDerivAt.div_const (hDd.sub_const (g 0)) m) (by positivity)
    (hinv.mono fun r hr => hr.1)
  refine ⟨(D / m)⁻¹, by positivity, fun f d hf => ?_⟩
  have hfL := HasDerivAt.comp u (h₂ := fun s => f (Γ y s)) (hLu.symm ▸ hf) hL'
  rw [mul_comm]
  exact hfL.congr_of_eventuallyEq (hinv.mono fun r hr => congrArg f hr.2.symm)

end FarTopology.InstantonClosed

end
