/-
Lemmas only: arcs given over a bounded interval.
-/
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.Order.Rolle
import Mathlib.Topology.Perfect
import Mathlib.Topology.UnitInterval

/-!
# Arcs over an interval

Let an arc be given in a space with a real function `f`, over an interval, such that `f` is strictly
monotone on each side of a point.  Near this point the arc is an open line on which `f` is proper
over its image.

## Main results

* `SkeinsOnBranes.strictMonoOn_Icc_of_not_isLocalExtr`: functions without extrema are monotone.
* `SkeinsOnBranes.exists_orderIso_isOpenEmbedding`: for one interval.
* `SkeinsOnBranes.exists_strictMono_isOpenEmbedding`: in every neighbourhood of the point.
-/

open Set Filter Topology

namespace SkeinsOnBranes

/-- A continuous function on `[x₀, b]` without local extrema at other values than that at `x₀`, and
not constant on any interval, is strictly monotone. -/
theorem strictMonoOn_Icc_of_not_isLocalExtr {g : ℝ → ℝ} {x₀ b : ℝ} (hb : x₀ < b)
    (hg : ContinuousOn g (Icc x₀ b)) (hext : ∀ x ∈ Ioo x₀ b, g x ≠ g x₀ → ¬ IsLocalExtr g x)
    (hconst : ∀ y ∈ Ioc x₀ b, ∃ x ∈ Ioo x₀ y, g x ≠ g x₀) :
    StrictMonoOn g (Icc x₀ b) ∨ StrictAntiOn g (Icc x₀ b) := by
  -- the value at the end is not taken again
  have hne : ∀ y ∈ Ioc x₀ b, g y ≠ g x₀ := by
    intro y hy hgy
    obtain ⟨x, hx, hgx⟩ := hconst y hy
    have hc := hg.mono (Icc_subset_Icc_right hy.2)
    rcases lt_or_gt_of_ne hgx with h | h
    · obtain ⟨c, hc, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨x, Ioo_subset_Icc_self hx⟩ hc
      have hlt : g c < g x₀ := (hmin (Ioo_subset_Icc_self hx)).trans_lt h
      have hc' : c ∈ Ioo x₀ y := ⟨lt_of_le_of_ne hc.1 fun h => hlt.ne (h ▸ rfl),
        lt_of_le_of_ne hc.2 fun h => hlt.ne (h ▸ hgy)⟩
      exact hext c ⟨hc'.1, hc'.2.trans_le hy.2⟩ hlt.ne
        (.inl (hmin.isLocalMin (Icc_mem_nhds hc'.1 hc'.2)))
    · obtain ⟨c, hc, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨x, Ioo_subset_Icc_self hx⟩ hc
      have hlt : g x₀ < g c := h.trans_le (hmax (Ioo_subset_Icc_self hx))
      have hc' : c ∈ Ioo x₀ y := ⟨lt_of_le_of_ne hc.1 fun h => hlt.ne (h ▸ rfl),
        lt_of_le_of_ne hc.2 fun h => hlt.ne (h ▸ hgy.symm)⟩
      exact hext c ⟨hc'.1, hc'.2.trans_le hy.2⟩ hlt.ne'
        (.inr (hmax.isLocalMax (Icc_mem_nhds hc'.1 hc'.2)))
  refine hg.strictMonoOn_of_injOn_Icc' hb.le ?_
  -- and no value is taken twice
  have hinj : ∀ y ∈ Icc x₀ b, ∀ z ∈ Icc x₀ b, y < z → g y ≠ g z := fun y hy z hz hyz h => by
    obtain ⟨c, hc, hext'⟩ := exists_isLocalExtr_Ioo hyz (hg.mono (Icc_subset_Icc hy.1 hz.2)) h
    have hc' : c ∈ Ioo x₀ b := ⟨hy.1.trans_lt hc.1, hc.2.trans_le hz.2⟩
    exact hext c hc' (hne c (Ioo_subset_Ioc_self hc')) hext'
  intro y hy z hz h
  rcases lt_trichotomy y z with hyz | hyz | hyz
  · exact (hinj y hy z hz hyz h).elim
  · exact hyz
  · exact (hinj z hz y hy hyz h.symm).elim

/-- The same for an interval that ends at `x₀`. -/
theorem strictMonoOn_Icc_of_not_isLocalExtr' {g : ℝ → ℝ} {a x₀ : ℝ} (ha : a < x₀)
    (hg : ContinuousOn g (Icc a x₀)) (hext : ∀ x ∈ Ioo a x₀, g x ≠ g x₀ → ¬ IsLocalExtr g x)
    (hconst : ∀ y ∈ Ico a x₀, ∃ x ∈ Ioo y x₀, g x ≠ g x₀) :
    StrictMonoOn g (Icc a x₀) ∨ StrictAntiOn g (Icc a x₀) := by
  have h := strictMonoOn_Icc_of_not_isLocalExtr (g := fun x => g (-x)) (neg_lt_neg ha)
    (hg.comp continuous_neg.continuousOn fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩)
    (fun x hx hgx h => hext (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by simpa using hgx) (by
      have h' : IsLocalExtr (fun x => g (-x)) (-(-x)) := by rwa [neg_neg]
      simpa [Function.comp_def] using h'.comp_continuous continuous_neg.continuousAt))
    fun y hy => by
      obtain ⟨x, hx, hgx⟩ := hconst (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
      exact ⟨-x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, by simpa using hgx⟩
  have hmem : ∀ x ∈ Icc a x₀, -x ∈ Icc (-x₀) (-a) := fun x hx =>
    ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩
  refine h.symm.imp (fun h x hx y hy hxy => ?_) fun h x hx y hy hxy => ?_
  · simpa using h (hmem y hy) (hmem x hx) (neg_lt_neg hxy)
  · simpa using h (hmem y hy) (hmem x hx) (neg_lt_neg hxy)

/-- A function has no local extremum where it is strictly monotone. -/
theorem not_isLocalExtr_of_strictMonoOn {g : ℝ → ℝ} {x : ℝ} {V : Set ℝ} (hV : V ∈ 𝓝 x)
    (h : StrictMonoOn g V ∨ StrictAntiOn g V) : ¬ IsLocalExtr g x := by
  have hx := mem_of_mem_nhds hV
  rintro (hext | hext)
  · obtain ⟨y, hyx, hy, hgy⟩ := (Filter.Eventually.and hV hext).exists_lt
    obtain ⟨z, hxz, hz, hgz⟩ := (Filter.Eventually.and hV hext).exists_gt
    exact h.elim (fun h => (h hy hx hyx).not_ge hgy) fun h => (h hx hz hxz).not_ge hgz
  · obtain ⟨y, hyx, hy, hgy⟩ := (Filter.Eventually.and hV hext).exists_lt
    obtain ⟨z, hxz, hz, hgz⟩ := (Filter.Eventually.and hV hext).exists_gt
    exact h.elim (fun h => (h hx hz hxz).not_ge hgz) fun h => (h hy hx hyx).not_ge hgy

/-- A strictly monotone continuous function from an interval to the unit interval that takes the
value 0 or 1 where the interval ends is open. -/
theorem nhds_le_map_of_strictMonoOn {J V : Set ℝ} (hJ : J.OrdConnected) (hJ' : J.Nontrivial)
    {f : ℝ → unitInterval} (hf : ContinuousOn f J) {x : ℝ} (hx : x ∈ J) (hV : V ∈ 𝓝[J] x)
    (hm : StrictMonoOn f V ∨ StrictAntiOn f V)
    (hend : IsLeast J x ∨ IsGreatest J x → f x = 0 ∨ f x = 1) :
    𝓝 (f x) ≤ map f (𝓝[J] x) := by
  intro s hs
  obtain ⟨e, he, hes⟩ := Metric.mem_nhdsWithin_iff.1 (inter_mem hV hs)
  rw [Real.ball_eq_Ioo] at hes
  have hI : (Ioo (x - e) (x + e) ∩ J).OrdConnected := ordConnected_Ioo.inter hJ
  have hfI : (f '' (Ioo (x - e) (x + e) ∩ J)).OrdConnected :=
    (hI.isPreconnected.image f (hf.mono inter_subset_right)).ordConnected
  refine mem_of_superset ?_ (image_subset_iff.2 fun y hy => (hes hy).2)
  have hxI : x ∈ Ioo (x - e) (x + e) ∩ J := ⟨by constructor <;> linarith, hx⟩
  -- values on both sides, unless the interval ends
  have hl : ¬ IsLeast J x → ∃ y ∈ Ioo (x - e) (x + e) ∩ J, y < x := fun h => by
    obtain ⟨z, hz, hzx⟩ : ∃ z ∈ J, z < x := by
      by_contra hcon
      push Not at hcon
      exact h ⟨hx, hcon⟩
    exact ⟨max z (x - e / 2),
      ⟨⟨lt_max_of_lt_right (by linarith), max_lt (by linarith) (by linarith)⟩,
      hJ.out hz hx ⟨le_max_left _ _, max_le hzx.le (by linarith)⟩⟩, max_lt hzx (by linarith)⟩
  have hr : ¬ IsGreatest J x → ∃ y ∈ Ioo (x - e) (x + e) ∩ J, x < y := fun h => by
    obtain ⟨z, hz, hzx⟩ : ∃ z ∈ J, x < z := by
      by_contra hcon
      push Not at hcon
      exact h ⟨hx, hcon⟩
    exact ⟨min z (x + e / 2),
      ⟨⟨lt_min (by linarith) (by linarith), min_lt_of_right_lt (by linarith)⟩,
      hJ.out hx hz ⟨le_min hzx.le (by linarith), min_le_left _ _⟩⟩, lt_min hzx (by linarith)⟩
  have hmem := mem_image_of_mem f hxI
  by_cases hxe : IsLeast J x ∨ IsGreatest J x
  · obtain ⟨y, hy, hyx⟩ : ∃ y ∈ Ioo (x - e) (x + e) ∩ J, y ≠ x := by
      obtain ⟨z, hz, hzx⟩ := hJ'.exists_ne x
      rcases lt_or_gt_of_ne hzx with h | h
      · obtain ⟨y, hy, hyx⟩ := hl fun h' => (h'.2 hz).not_gt h
        exact ⟨y, hy, hyx.ne⟩
      · obtain ⟨y, hy, hyx⟩ := hr fun h' => (h'.2 hz).not_gt h
        exact ⟨y, hy, hyx.ne'⟩
    have hne : f y ≠ f x := fun h =>
      hyx (hm.elim (fun hm => hm.injOn) (fun hm => hm.injOn) (hes hy).1 (hes hxI).1 h)
    have hmy := mem_image_of_mem f hy
    rcases hend hxe with h | h
    · refine mem_of_superset (Iio_mem_nhds (lt_of_le_of_ne (h ▸ unitInterval.nonneg') hne.symm))
        fun t ht => hfI.out hmem hmy ⟨h ▸ unitInterval.nonneg', ht.le⟩
    · refine mem_of_superset (Ioi_mem_nhds (lt_of_le_of_ne (h ▸ unitInterval.le_one') hne))
        fun t ht => hfI.out hmy hmem ⟨ht.le, h ▸ unitInterval.le_one'⟩
  · rw [not_or] at hxe
    obtain ⟨y, hy, hyx⟩ := hl hxe.1
    obtain ⟨z, hz, hxz⟩ := hr hxe.2
    have hmy := mem_image_of_mem f hy
    have hmz := mem_image_of_mem f hz
    rcases hm with hm | hm
    · exact mem_of_superset (Icc_mem_nhds (hm (hes hy).1 (hes hxI).1 hyx)
        (hm (hes hxI).1 (hes hz).1 hxz)) (hfI.out hmy hmz)
    · exact mem_of_superset (Icc_mem_nhds (hm (hes hxI).1 (hes hz).1 hxz)
        (hm (hes hy).1 (hes hxI).1 hyx)) (hfI.out hmz hmy)

/-- The direction in which a function is strictly monotone near a point of an interval is well
defined. -/
theorem sign_eq_of_strictMonoOn {J V V' : Set ℝ} (hJ : J.OrdConnected) (hJ' : J.Nontrivial)
    {T : Type*} [Preorder T] {f : ℝ → T} {x : ℝ} (hx : x ∈ J) (hV : V ∈ 𝓝[J] x) (hV' : V' ∈ 𝓝[J] x)
    {ε ε' : ℤ} (h : ε = 1 ∧ StrictMonoOn f V ∨ ε = -1 ∧ StrictAntiOn f V)
    (h' : ε' = 1 ∧ StrictMonoOn f V' ∨ ε' = -1 ∧ StrictAntiOn f V') : ε = ε' := by
  obtain ⟨u, hu, huV⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (inter_mem hV hV')
  obtain ⟨y, hy, hyx⟩ := accPt_iff_nhds.1
    (hJ.isPreconnected.preperfect_of_nontrivial hJ' x hx) u hu
  have hx' := huV ⟨mem_of_mem_nhds hu, hx⟩
  have hy' := huV hy
  have : ∀ ⦃y z⦄, y ∈ V ∩ V' → z ∈ V ∩ V' → y < z → ε = ε' := fun y z hy hz hyz => by
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rcases h' with ⟨rfl, h'⟩ | ⟨rfl, h'⟩
    · rfl
    · exact ((h hy.1 hz.1 hyz).asymm (h' hy.2 hz.2 hyz)).elim
    · exact ((h hy.1 hz.1 hyz).asymm (h' hy.2 hz.2 hyz)).elim
    · rfl
  exact (lt_or_gt_of_ne hyx).elim (this hy' hx') (this hx' hy')

variable {Y : Type*} [TopologicalSpace Y] {f : Y → ℝ}

/-- An open interval is the real line, with any of its points at zero. -/
theorem exists_orderIso_Ioo {c x d : ℝ} (hx : x ∈ Ioo c d) :
    ∃ θ : ℝ ≃o Ioo c d, (θ 0 : ℝ) = x := by
  have hcd : 0 < d - c := sub_pos.2 (hx.1.trans hx.2)
  let e : Ioo (-1 : ℝ) 1 → Ioo c d := fun y => ⟨c + (y + 1) / 2 * (d - c), by
    constructor <;> nlinarith [y.2.1, y.2.2]⟩
  have he : StrictMono e := fun y z hyz => by
    refine Subtype.mk_lt_mk.2 ?_
    have : (y : ℝ) < z := hyz
    gcongr
  have hs : Function.Surjective e := fun z => by
    refine ⟨⟨2 * (z - c) / (d - c) - 1, ?_, ?_⟩, Subtype.ext ?_⟩
    · have : 0 < 2 * (z - c) / (d - c) := div_pos (by linarith [z.2.1]) hcd
      linarith
    · have : 2 * (z - c) / (d - c) < 2 := (div_lt_iff₀ hcd).2 (by linarith [z.2.2])
      linarith
    · simp only [e]
      field_simp
      ring
  let o := (orderIsoIooNegOneOne ℝ).trans (he.orderIsoOfSurjective e hs)
  exact ⟨(OrderIso.addRight (o.symm ⟨x, hx⟩)).trans o, by simp⟩

/-- An arc over `[c, d]`, open without its ends, on which `f` differs from its value at `x₀` by `r`
at both ends and by less between them, is an open line on which `f` is proper over its image, with
`x₀` at zero. -/
theorem exists_orderIso_isOpenEmbedding [T2Space Y] (hf : Continuous f) {D : ℝ → Y}
    {c x₀ d r : ℝ} (hx₀ : x₀ ∈ Ioo c d) (hD : ContinuousOn D (Icc c d))
    (hinj : InjOn D (Ioo c d)) (hopen : IsOpen (D '' Ioo c d))
    (hr : ∀ x, x = c ∨ x = d → |f (D x) - f (D x₀)| = r)
    (hlt : ∀ x ∈ Ioo c d, |f (D x) - f (D x₀)| < r) :
    ∃ θ : ℝ ≃o Ioo c d, (θ 0 : ℝ) = x₀ ∧ IsOpenEmbedding (fun x => D (θ x)) ∧
      IsProperMap (rangeFactorization fun x => f (D (θ x))) := by
  obtain ⟨θ, hθ⟩ := exists_orderIso_Ioo hx₀
  have hcθ : Continuous fun x => D (θ x) :=
    hD.comp_continuous (continuous_subtype_val.comp θ.continuous)
      fun x => Ioo_subset_Icc_self (θ x).2
  have hrange : range (fun x => D (θ x)) = D '' Ioo c d := by
    rw [show (fun x => D (θ x)) = (fun y : Ioo c d => D y) ∘ θ from rfl,
      θ.surjective.range_comp, image_eq_range]
  have : LocallyCompactSpace (Iio r) := isOpen_Iio.locallyCompactSpace
  -- the distance from the middle value
  let G : ℝ → Iio r := fun x => ⟨|f (D (θ x)) - f (D x₀)|, hlt _ (θ x).2⟩
  have hG : IsProperMap G := by
    refine isProperMap_iff_isCompact_preimage.2 ⟨Continuous.subtype_mk
      (((hf.comp hcθ).sub continuous_const).abs) _, fun K hK => ?_⟩
    have hA : IsCompact (Icc c d ∩ (fun x => |f (D x) - f (D x₀)|) ⁻¹' (Subtype.val '' K)) :=
      isCompact_Icc.of_isClosed_subset
        (((hf.comp_continuousOn hD).sub continuousOn_const).abs.preimage_isClosed_of_isClosed
          isClosed_Icc (hK.image continuous_subtype_val).isClosed) inter_subset_left
    have hi : IsInducing fun x => (θ x : ℝ) := IsInducing.subtypeVal.comp θ.toHomeomorph.isInducing
    convert (hi.isCompact_preimage_iff (K := _ ∩ _) ?_).2 hA using 1
    · ext x
      simp only [G, mem_preimage, mem_inter_iff, mem_image, Subtype.exists, exists_and_right,
        exists_eq_right]
      exact ⟨fun h => ⟨Ioo_subset_Icc_self (θ x).2, hlt _ (θ x).2, h⟩, fun h => h.2.2⟩
    · rintro x ⟨hx, ⟨y, hy⟩, -, hyx⟩
      have hx1 : ∀ z, z = c ∨ z = d → x ≠ z := fun z hz hxz => by
        subst hxz
        exact (hyx.trans (hr x hz) ▸ hy : r < r).false
      exact ⟨θ.symm ⟨x, lt_of_le_of_ne hx.1 (hx1 _ (.inl rfl)).symm,
        lt_of_le_of_ne hx.2 (hx1 _ (.inr rfl))⟩, by simp⟩
  have hD' : ∀ y : range fun x => D (θ x), |f y.1 - f (D x₀)| < r := by
    rintro ⟨_, x, rfl⟩
    exact hlt _ (θ x).2
  have hf' : ∀ t : range fun x => f (D (θ x)), |t.1 - f (D x₀)| < r := by
    rintro ⟨_, x, rfl⟩
    exact hlt _ (θ x).2
  refine ⟨θ, hθ, ?_, isProperMap_of_comp_of_t2 (g := fun t => (⟨_, hf' t⟩ : Iio r))
    ((hf.comp hcθ).subtype_mk _) (Continuous.subtype_mk (by fun_prop) _) hG⟩
  have hp : IsProperMap (rangeFactorization fun x => D (θ x)) :=
    isProperMap_of_comp_of_t2 (g := fun y => (⟨_, hD' y⟩ : Iio r)) (hcθ.subtype_mk _)
      (Continuous.subtype_mk (by fun_prop) _) hG
  have he : IsClosedEmbedding (rangeFactorization fun x => D (θ x)) :=
    .of_continuous_injective_isClosedMap hp.continuous
      (rangeFactorization_injective.2 fun x y h =>
        θ.injective (Subtype.ext (hinj (θ x).2 (θ y).2 h))) hp.isClosedMap
  exact ⟨IsEmbedding.subtypeVal.comp he.isEmbedding, hrange ▸ hopen⟩

/-- An open arc over an interval `J`, on which `f` is strictly monotone on each side of the inner
point `x₀`, has reparametrisations by the real line in every neighbourhood of `x₀`, for which `f` is
proper over its image. -/
theorem exists_strictMono_isOpenEmbedding [T2Space Y] (hf : Continuous f) {J : Set ℝ}
    (hJ : J.OrdConnected) {δ : J → Y} (hδ : IsOpenEmbedding δ) {a x₀ b : J} (ha : a < x₀)
    (hb : x₀ < b)
    (hl : StrictMonoOn (fun x => f (δ x)) (Iic x₀) ∨ StrictAntiOn (fun x => f (δ x)) (Iic x₀))
    (hr : StrictMonoOn (fun x => f (δ x)) (Ici x₀) ∨ StrictAntiOn (fun x => f (δ x)) (Ici x₀))
    {N : Set Y} (hN : N ∈ 𝓝 (δ x₀)) :
    ∃ η : ℝ → J, StrictMono η ∧ η 0 = x₀ ∧ (∀ x, δ (η x) ∈ N) ∧ IsOpenEmbedding (fun x => δ (η x)) ∧
      IsProperMap (rangeFactorization fun x => f (δ (η x))) := by
  -- the distance from the middle value grows on each side
  have hgl : ∀ x y : J, x < y → y ≤ x₀ → |f (δ y) - f (δ x₀)| < |f (δ x) - f (δ x₀)| := by
    intro x y hxy hy
    rcases hl with h | h
    · have h1 := h (hxy.le.trans hy) hy hxy
      have h2 := h.monotoneOn hy self_mem_Iic hy
      simp only at h1 h2
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · have h1 := h (hxy.le.trans hy) hy hxy
      have h2 := h.antitoneOn hy self_mem_Iic hy
      simp only at h1 h2
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
  have hgr : ∀ x y : J, x < y → x₀ ≤ x → |f (δ x) - f (δ x₀)| < |f (δ y) - f (δ x₀)| := by
    intro x y hxy hx
    rcases hr with h | h
    · have h1 := h hx (hx.trans hxy.le) hxy
      have h2 := h.monotoneOn self_mem_Ici hx hx
      simp only at h1 h2
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · have h1 := h hx (hx.trans hxy.le) hxy
      have h2 := h.antitoneOn self_mem_Ici hx hx
      simp only at h1 h2
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
  -- a short interval which goes into `N`
  obtain ⟨u, hu, huN⟩ :=
    (mem_nhds_subtype J x₀ _).1 (hδ.continuous.continuousAt.preimage_mem_nhds hN)
  obtain ⟨e, he, heu⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hu
  have hmem : ∀ x : ℝ, (a : ℝ) ≤ x → x ≤ b → x ∈ J := fun x h1 h2 => hJ.out a.2 b.2 ⟨h1, h2⟩
  have ha' : (a : ℝ) < x₀ := ha
  have hb' : (x₀ : ℝ) < b := hb
  let a' : J := ⟨max a (x₀ - e), hmem _ (le_max_left _ _) (max_le (ha'.trans hb').le (by linarith))⟩
  let b' : J := ⟨min b (x₀ + e), hmem _ (le_min (ha'.trans hb').le (by linarith)) (min_le_left _ _)⟩
  have haa : a' < x₀ := Subtype.mk_lt_mk.2 (max_lt ha' (by linarith))
  have hbb : x₀ < b' := Subtype.mk_lt_mk.2 (lt_min hb' (by linarith))
  have hmem' : ∀ x : ℝ, x ∈ Icc (a' : ℝ) b' → x ∈ J := fun x hx => hJ.out a'.2 b'.2 hx
  let E : ℝ → Y := fun x =>
    δ ⟨projIcc (a' : ℝ) b' (haa.trans hbb).le x, hmem' _ (projIcc _ _ _ x).2⟩
  have hE : Continuous E := hδ.continuous.comp
    (Continuous.subtype_mk (continuous_subtype_val.comp continuous_projIcc) _)
  have hEδ : ∀ x : J, a' ≤ x → x ≤ b' → E x = δ x := fun x h1 h2 => by
    have h : (projIcc (a' : ℝ) b' (haa.trans hbb).le x : ℝ) = x := by
      rw [projIcc_of_mem _ (show (x : ℝ) ∈ Icc (a' : ℝ) b' from ⟨h1, h2⟩)]
    exact congrArg δ (Subtype.ext h)
  have hE₀ : E x₀ = δ x₀ := hEδ x₀ haa.le hbb.le
  let g : ℝ → ℝ := fun x => |f (E x) - f (E x₀)|
  have hg : Continuous g := ((hf.comp hE).sub continuous_const).abs
  have hg₀ : g x₀ = 0 := by simp [g]
  have hgl' : ∀ x y : J, a' ≤ x → x < y → y ≤ x₀ → g y < g x := fun x y h1 h2 h3 => by
    simp only [g, hE₀, hEδ x h1 ((h2.le.trans h3).trans hbb.le),
      hEδ y (h1.trans h2.le) (h3.trans hbb.le)]
    exact hgl x y h2 h3
  have hgr' : ∀ x y : J, x₀ ≤ x → x < y → y ≤ b' → g x < g y := fun x y h1 h2 h3 => by
    simp only [g, hE₀, hEδ x (haa.le.trans h1) (h2.le.trans h3),
      hEδ y (haa.le.trans (h1.trans h2.le)) h3]
    exact hgr x y h2 h1
  -- the ends, where the distance takes one value
  have hra := hgl' a' x₀ le_rfl haa le_rfl
  have hrb := hgr' x₀ b' le_rfl hbb le_rfl
  rw [hg₀] at hra hrb
  have hr : 0 < min (g a') (g b') := lt_min hra hrb
  obtain ⟨c, hc, hgc⟩ := intermediate_value_Icc' haa.le hg.continuousOn
    (show min (g a') (g b') ∈ Icc (g x₀) (g a') from ⟨hg₀ ▸ hr.le, min_le_left _ _⟩)
  obtain ⟨d, hd, hgd⟩ := intermediate_value_Icc hbb.le hg.continuousOn
    (show min (g a') (g b') ∈ Icc (g x₀) (g b') from ⟨hg₀ ▸ hr.le, min_le_right _ _⟩)
  have hc' : c < x₀ := lt_of_le_of_ne hc.2 fun h => hr.ne (by rw [← hgc, h, hg₀])
  have hd' : x₀ < d := lt_of_le_of_ne hd.1 fun h => hr.ne (by rw [← hgd, ← h, hg₀])
  have hJ' : ∀ x ∈ Ioo c d, x ∈ Icc (a' : ℝ) b' := fun x hx =>
    ⟨hc.1.trans hx.1.le, hx.2.le.trans hd.2⟩
  obtain ⟨θ, hθ₀, hθ, hθ'⟩ := exists_orderIso_isOpenEmbedding (r := min (g a') (g b')) hf
    (D := E) ⟨hc', hd'⟩ hE.continuousOn
    (fun x hx y hy h => by
      have h1 := hEδ ⟨x, hmem' x (hJ' x hx)⟩ (hJ' x hx).1 (hJ' x hx).2
      have h2 := hEδ ⟨y, hmem' y (hJ' y hy)⟩ (hJ' y hy).1 (hJ' y hy).2
      exact congrArg Subtype.val (hδ.injective (h1.symm.trans (h.trans h2))))
    (by
      convert hδ.isOpenMap _ ((isOpen_Ioo (a := c) (b := d)).preimage continuous_subtype_val)
        using 1
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, hmem' x (hJ' x hx)⟩, hx, (hEδ _ (hJ' x hx).1 (hJ' x hx).2).symm⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, hEδ _ (hJ' x hx).1 (hJ' x hx).2⟩)
    (by rintro x (rfl | rfl) <;> assumption)
    (fun x hx => by
      rcases le_total x x₀ with h | h
      · rw [← hgc]
        exact hgl' ⟨c, hmem' c ⟨hc.1, hc.2.trans hbb.le⟩⟩ ⟨x, hmem' x (hJ' x hx)⟩ hc.1 hx.1 h
      · rw [← hgd]
        exact hgr' ⟨x, hmem' x (hJ' x hx)⟩ ⟨d, hmem' d ⟨le_trans haa.le hd.1, hd.2⟩⟩ h hx.2 hd.2)
  have hη : ∀ x, δ ⟨θ x, hmem' _ (hJ' _ (θ x).2)⟩ = E (θ x) := fun x =>
    (hEδ ⟨θ x, _⟩ (hJ' _ (θ x).2).1 (hJ' _ (θ x).2).2).symm
  refine ⟨fun x => ⟨θ x, hmem' _ (hJ' _ (θ x).2)⟩, fun x y h => θ.strictMono h, Subtype.ext hθ₀,
    fun x => huN (heu ?_), ?_⟩
  · have h := hJ' _ (θ x).2
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    exact ⟨by linarith [(le_max_right _ _).trans h.1], by linarith [h.2.trans (min_le_right _ _)]⟩
  · have hfη := funext fun x => congrArg f (hη x)
    exact ⟨by rwa [funext hη], by rwa [hfη]⟩

end SkeinsOnBranes
