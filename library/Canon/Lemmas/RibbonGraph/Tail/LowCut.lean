/-
The low points of the ribbons of a ribbon diagram cut along a system of tails.
-/
import Canon.Lemmas.RibbonGraph.Tail.CutPath
import Canon.Lemmas.RibbonGraph.Tail.Near

/-!
# The low points of the cut ribbons

Let `m₁` be a height below the squares of the coupons of a ribbon diagram, such that the points
of the bands of a system of tails that lie below the height `m₁` in the cube lie below `m₁` in
the charts. For small splicing widths, a point of a cut ribbon below the height `m₁` is a point
of the ribbon of the diagram, or a point of the straight lower end of the continuation of a
leg: the image under the chart of a point of the column of the leg
(`RibbonGraphB.Diagram.TailSystem.exists_forall_low`). Conversely the cut ribbon of a leg runs
through the whole lower end of the column of the leg
(`RibbonGraphB.Diagram.TailSystem.exists_forall_column`).
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {D : Diagram A B}

namespace TailSystem

variable (τ : D.TailSystem) {m₁ δ : ℝ}

/-- The continuation of a leg crosses the bottom base of its coupon after a positive time. -/
theorem legTime_sub_depth_pos (ℓ : D.graph.Leg) : 0 < τ.legTime ℓ - (τ ℓ.coupon).depth := by
  obtain ⟨c, top, i⟩ := ℓ
  cases top
  · have := τ.le_turnHeight i
    have hd := (τ c).turnSize_pos
    simp only [legTime, Bool.false_eq_true, if_false]
    linarith
  · simp only [legTime, if_true]
    linarith

/-- For a short time the spliced curve of a leg, for every splicing width, stays above a height
below the squares of the coupons. -/
theorem exists_lt_splice (hpl : ∀ c, ∀ q ∈ unitSquare, m₁ < (D.plaque c q).2.2)
    (ℓ : D.graph.Leg) : ∃ ε > 0, ∀ δ t : ℝ, |t| < ε → m₁ < (τ.splice δ ℓ t).2.2 := by
  have h0 : m₁ < (D.legPath ℓ 0).2.2 := by
    rw [D.legPath_zero, D.strand_legEnd]
    exact hpl _ _ (D.legBase_mem_unitSquare ℓ)
  have h0' : m₁ < (τ.cont ℓ 0).2.2 := by
    rw [τ.cont_zero, D.strand_legEnd]
    exact hpl _ _ (D.legBase_mem_unitSquare ℓ)
  have hc1 : ContinuousAt (fun t => (D.legPath ℓ t).2.2) 0 :=
    (continuous_snd.comp (continuous_snd.comp (D.contDiff_legPath ℓ).continuous)).continuousAt
  have hc2 : ContinuousAt (fun t => (τ.cont ℓ t).2.2) 0 :=
    (continuous_snd.comp (continuous_snd.comp (τ.contDiff_cont ℓ).continuous)).continuousAt
  obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff.1
    ((hc1.eventually (lt_mem_nhds h0)).and (hc2.eventually (lt_mem_nhds h0')))
  refine ⟨ε, hε, fun δ t ht => ?_⟩
  obtain ⟨h1, h2⟩ := H (show dist t 0 < ε by rwa [Real.dist_eq, sub_zero])
  have hw0 := smoothStep_nonneg δ (2 * δ) t
  have hw1 := smoothStep_le_one δ (2 * δ) t
  simp only [splice, Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_sub]
  rcases le_or_gt (smoothStep δ (2 * δ) t) (1 / 2) with hw | hw
  · nlinarith [mul_nonneg hw0 (sub_pos.2 h2).le,
      mul_pos (show (0 : ℝ) < 1 - smoothStep δ (2 * δ) t by linarith) (sub_pos.2 h1)]
  · nlinarith [mul_nonneg (sub_nonneg.2 hw1) (sub_pos.2 h1).le,
      mul_pos (show (0 : ℝ) < smoothStep δ (2 * δ) t by linarith) (sub_pos.2 h2)]

/-- The time from the base of a leg to the bottom base of its coupon, along the continuation in
the chart, does not depend on the system of tails. -/
theorem legTime_sub_depth_congr (τ' : D.TailSystem) (ℓ : D.graph.Leg) :
    τ.legTime ℓ - (τ ℓ.coupon).depth = τ'.legTime ℓ - (τ' ℓ.coupon).depth := by
  unfold legTime
  split_ifs
  · ring
  · have h : τ.turnHeight ℓ = τ'.turnHeight ℓ := rfl
    rw [h]
    ring

/-- For a short time the spliced curve of a leg, for every system of tails and every splicing
width, stays above a height below the squares of the coupons. -/
theorem _root_.RibbonGraphB.Diagram.exists_forall_lt_splice (D : Diagram A B)
    (hpl : ∀ c, ∀ q ∈ unitSquare, m₁ < (D.plaque c q).2.2) (ℓ : D.graph.Leg) :
    ∃ ε > 0, ∀ (τ : D.TailSystem) (δ t : ℝ), 0 ≤ t → t < ε → m₁ < (τ.splice δ ℓ t).2.2 := by
  have h0 : m₁ < (D.legPath ℓ 0).2.2 := by
    rw [D.legPath_zero, D.strand_legEnd]
    exact hpl _ _ (D.legBase_mem_unitSquare ℓ)
  have hc1 : ContinuousAt (fun t => (D.legPath ℓ t).2.2) 0 :=
    (continuous_snd.comp (continuous_snd.comp (D.contDiff_legPath ℓ).continuous)).continuousAt
  obtain ⟨ε₁, hε₁, H⟩ := Metric.eventually_nhds_iff.1 (hc1.eventually (lt_mem_nhds h0))
  by_cases hne : Nonempty D.TailSystem
  swap
  · exact ⟨1, one_pos, fun τ => (hne ⟨τ⟩).elim⟩
  obtain ⟨τ₀⟩ := hne
  have hT := τ₀.legTime_sub_depth_pos ℓ
  have hs := τ₀.legSpeed_pos ℓ
  refine ⟨min ε₁ ((τ₀.legTime ℓ - (τ₀ ℓ.coupon).depth) / τ₀.legSpeed ℓ),
    lt_min hε₁ (div_pos hT hs), fun τ δ t ht0 ht => ?_⟩
  have h1 : m₁ < (D.legPath ℓ t).2.2 :=
    H (show dist t 0 < ε₁ by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht0]
      exact lt_of_lt_of_le ht (min_le_left _ _))
  have h2 : m₁ < (τ.cont ℓ t).2.2 := by
    have hle : τ.legSpeed ℓ * t ≤ τ.legTime ℓ - (τ ℓ.coupon).depth := by
      rw [τ.legSpeed_congr τ₀ ℓ, τ.legTime_sub_depth_congr τ₀ ℓ]
      have := (lt_div_iff₀ hs).1 (lt_of_lt_of_le ht (min_le_right _ _))
      linarith
    have hq := τ.legCurve_mem_unitSquare ℓ (mul_nonneg (τ.legSpeed_pos ℓ).le ht0) hle
    rw [cont, (τ ℓ.coupon).chart_eq_plaque hq]
    exact hpl _ _ hq
  have hw0 := smoothStep_nonneg δ (2 * δ) t
  have hw1 := smoothStep_le_one δ (2 * δ) t
  simp only [splice, Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_sub]
  rcases le_or_gt (smoothStep δ (2 * δ) t) (1 / 2) with hw | hw
  · nlinarith [mul_nonneg hw0 (sub_pos.2 h2).le,
      mul_pos (show (0 : ℝ) < 1 - smoothStep δ (2 * δ) t by linarith) (sub_pos.2 h1)]
  · nlinarith [mul_nonneg (sub_nonneg.2 hw1) (sub_pos.2 h1).le,
      mul_pos (show (0 : ℝ) < smoothStep δ (2 * δ) t by linarith) (sub_pos.2 h2)]

/-- **The low points of the cut ribbons, for all systems of tails at once.** Let `m₁` be a
height below the squares of the coupons. There is a bound for the splicing widths that serves
every system of tails whose bands, where they lie below the height `m₁` in the cube, lie below
`m₁` in the charts: for every smaller splicing width, near a parameter at which a cut ribbon
lies below the height `m₁` the cut ribbon is the ribbon of the diagram, with its framing, or it
runs at a constant nonzero speed along the image of the column of a leg of the ribbon, below
the height `m₁` of the chart, with the normal vector of the chart as its framing. -/
theorem _root_.RibbonGraphB.Diagram.exists_forall_tailSystem_low (D : Diagram A B)
    (hpl : ∀ c, ∀ q ∈ unitSquare, m₁ < (D.plaque c q).2.2) :
    ∃ δ₂ > 0, ∀ τ : D.TailSystem,
      (∀ c, ∀ q ∈ (τ c).band, m₁ ≤ q.2 + (τ c).depth → m₁ ≤ ((τ c).chart q).2.2) →
      ∀ δ ∈ Ioo (0 : ℝ) δ₂, ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (τ.cutStrand δ r s).2.2 < m₁ →
        (τ.cutParam r s ∈ Icc (0 : ℝ) 1 ∧
          τ.cutStrand δ r =ᶠ[𝓝 s] (fun s' => D.strand r (τ.cutParam r s')) ∧
          τ.cutFraming δ r s = D.framing r (τ.cutParam r s)) ∨
        ∃ ℓ : D.graph.Leg, (D.graph.legEnd ℓ).1 = r ∧ ∃ z k : ℝ, 0 ≤ z ∧ z < m₁ ∧ k ≠ 0 ∧
          τ.cutStrand δ r =ᶠ[𝓝 s] (fun s' => (τ ℓ.coupon).chart
            (τ.legColumn ℓ, z + k * (s' - s) - (τ ℓ.coupon).depth)) ∧
          τ.cutFraming δ r s =
            chartNormal (τ ℓ.coupon).chart (τ.legColumn ℓ, z - (τ ℓ.coupon).depth) := by
  choose ε hε Hε using fun ℓ => D.exists_forall_lt_splice hpl ℓ
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ ℓ, 2 * δ < ε ℓ := by
    refine eventually_all.2 fun ℓ => ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos (hε ℓ))] with δ hδ
    linarith [hδ.2]
  obtain ⟨δ₂, hδ₂, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  refine ⟨δ₂, hδ₂, fun τ hband δ hδ r s hs hlow => ?_⟩
  have hδε : ∀ ℓ, 2 * δ < ε ℓ := hsub hδ
  have hδ0 : 0 < δ := hδ.1
  rcases τ.cutPath_cases r (τ.cutParam_mem r hs) with hu | ⟨ℓ, rfl, t, ht, hut⟩
  · -- on the ribbon of the diagram
    refine Or.inl ⟨hu, ?_, τ.cutFramePath_eq_framing hδ0 r (by linarith [hu.1])
      (by linarith [hu.2])⟩
    have hcont : ContinuousAt (τ.cutParam r) s := (τ.contDiff_cutParam r).continuous.continuousAt
    filter_upwards [hcont.eventually (Ioo_mem_nhds (show -δ < τ.cutParam r s by linarith [hu.1])
      (show τ.cutParam r s < 1 + δ by linarith [hu.2]))] with s' hs'
    exact τ.cutPath_eq_strand hδ0 _ hs'.1.le hs'.2.le
  · -- on the spliced curve of a leg
    right
    have hsp : (τ.splice δ ℓ t).2.2 < m₁ := by
      rw [← τ.cutPath_eq_splice hδ0 ℓ (by linarith [ht.1]), ← hut]
      exact hlow
    have htε : ε ℓ ≤ t := by
      by_contra hlt
      exact absurd hsp (not_lt.2 (Hε ℓ τ δ t ht.1.le (not_le.1 hlt)).le)
    have ht2 : 2 * δ < t := lt_of_lt_of_le (hδε ℓ) htε
    rw [τ.splice_of_ge hδ0 ℓ ht2.le] at hsp
    have htm : t ∈ Icc 0 (τ.lead ℓ) := ⟨ht.1.le, ht.2⟩
    have hm := τ.legSpeed_mul_mem ℓ htm
    -- the point lies under the bottom base, on the column of the leg
    have hgt : τ.legTime ℓ - (τ ℓ.coupon).depth < τ.legSpeed ℓ * t := by
      by_contra hle
      have hq := τ.legCurve_mem_unitSquare ℓ hm.1 (not_lt.1 hle)
      rw [cont, (τ ℓ.coupon).chart_eq_plaque hq] at hsp
      exact absurd hsp (not_lt.2 (hpl _ _ hq).le)
    have hz : τ.legTime ℓ - τ.legSpeed ℓ * t < m₁ := by
      by_contra hle
      have hq := τ.legCurve_mem_band ℓ hgt.le hm.2
      have := hband _ _ hq (by
        rw [τ.legCurve_of_ge ℓ hgt.le]
        simp only
        linarith [not_lt.1 hle])
      exact absurd hsp (not_lt.2 this)
    obtain ⟨e, he⟩ : ∃ e, (D.graph.legEnd ℓ).2 = e := ⟨_, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r, (D.graph.legEnd ℓ).1 = r := ⟨_, rfl⟩
    rw [he] at hut
    rw [hr] at hut hlow ⊢
    have ho := outward_mul_self e
    have hk : τ.legSpeed ℓ * (outward e * τ.cutScale r) ≠ 0 :=
      mul_ne_zero (τ.legSpeed_pos ℓ).ne' (mul_ne_zero (outward_ne_zero e) (τ.cutScale_pos r).ne')
    -- the time after the base, as a function of the parameter of the cut ribbon
    have htime : ∀ s' : ℝ, outward e * (τ.cutParam r s' - level e) =
        t + outward e * τ.cutScale r * (s' - s) := by
      intro s'
      have e1 : τ.cutParam r s' = τ.cutParam r s + τ.cutScale r * (s' - s) := by
        rw [τ.cutParam_eq r false s', τ.cutParam_eq r false s]
        ring
      rw [e1, hut]
      linear_combination t * ho
    have hpar : ∀ s' : ℝ, τ.cutParam r s' =
        level e + outward e * (outward e * (τ.cutParam r s' - level e)) := by
      intro s'
      linear_combination (level e - τ.cutParam r s') * ho
    have hcont : ContinuousAt (fun s' : ℝ => t + outward e * τ.cutScale r * (s' - s)) s := by
      fun_prop
    have hat : t + outward e * τ.cutScale r * (s - s) = t := by ring
    have hopen : IsOpen {x : ℝ | 2 * δ < x ∧ τ.legTime ℓ - (τ ℓ.coupon).depth < τ.legSpeed ℓ * x} :=
      (isOpen_lt continuous_const continuous_id).inter
        (isOpen_lt continuous_const (continuous_const.mul continuous_id))
    have hmem : t + outward e * τ.cutScale r * (s - s) ∈
        {x : ℝ | 2 * δ < x ∧ τ.legTime ℓ - (τ ℓ.coupon).depth < τ.legSpeed ℓ * x} := by
      rw [hat]
      exact ⟨ht2, hgt⟩
    refine ⟨ℓ, hr, τ.legTime ℓ - τ.legSpeed ℓ * t, -(τ.legSpeed ℓ * (outward e * τ.cutScale r)),
      by linarith [hm.2], hz, neg_ne_zero.2 hk, ?_, ?_⟩
    · filter_upwards [hcont.eventually (hopen.mem_nhds hmem)] with s' hs'
      have h1 : τ.cutStrand δ r s' = τ.splice δ ℓ (t + outward e * τ.cutScale r * (s' - s)) := by
        rw [cutStrand, hpar s', htime s', ← τ.cutPath_eq_splice hδ0 ℓ (by linarith [hs'.1]), hr,
          he]
      rw [h1, τ.splice_of_ge hδ0 ℓ hs'.1.le, cont, τ.legCurve_of_ge ℓ hs'.2.le]
      congr 2
      ring
    · have h1 : τ.cutFraming δ r s = τ.spliceFrame δ ℓ t := by
        rw [cutFraming, hut, ← τ.cutFramePath_eq_spliceFrame hδ0 ℓ (by linarith [ht.1]), hr, he]
      rw [h1, τ.spliceFrame_of_ge hδ0 ℓ ht2.le, contFrame, τ.legCurve_of_ge ℓ hgt.le]
      congr 2
      ring

/-- **The low points of the cut ribbons.** Let `m₁` be a height below the squares of the
coupons such that the points of the bands below the height `m₁` in the cube lie below `m₁` in
the charts. For every small splicing width, near a parameter at which a cut ribbon lies below
the height `m₁` the cut ribbon is the ribbon of the diagram, with its framing, or it runs at a
constant nonzero speed along the image of the column of a leg of the ribbon, below the height
`m₁` of the chart, with the normal vector of the chart as its framing. -/
theorem exists_forall_low (hpl : ∀ c, ∀ q ∈ unitSquare, m₁ < (D.plaque c q).2.2)
    (hband : ∀ c, ∀ q ∈ (τ c).band, m₁ ≤ q.2 + (τ c).depth → m₁ ≤ ((τ c).chart q).2.2) :
    ∃ δ₂ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₂, ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (τ.cutStrand δ r s).2.2 < m₁ →
      (τ.cutParam r s ∈ Icc (0 : ℝ) 1 ∧
        τ.cutStrand δ r =ᶠ[𝓝 s] (fun s' => D.strand r (τ.cutParam r s')) ∧
        τ.cutFraming δ r s = D.framing r (τ.cutParam r s)) ∨
      ∃ ℓ : D.graph.Leg, (D.graph.legEnd ℓ).1 = r ∧ ∃ z k : ℝ, 0 ≤ z ∧ z < m₁ ∧ k ≠ 0 ∧
        τ.cutStrand δ r =ᶠ[𝓝 s] (fun s' => (τ ℓ.coupon).chart
          (τ.legColumn ℓ, z + k * (s' - s) - (τ ℓ.coupon).depth)) ∧
        τ.cutFraming δ r s =
          chartNormal (τ ℓ.coupon).chart (τ.legColumn ℓ, z - (τ ℓ.coupon).depth) := by
  obtain ⟨δ₂, hδ₂, H⟩ := D.exists_forall_tailSystem_low hpl
  exact ⟨δ₂, hδ₂, H τ hband⟩

/-- **The cut ribbons run down the columns of the legs.** For every small splicing width, every
point of the column of a leg below a height `m₁` of the chart that is below the depth of the
band is carried by the chart to a point of the cut ribbon of the leg. -/
theorem exists_forall_column (hdepth : ∀ c, m₁ ≤ (τ c).depth) :
    ∃ δ₂ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₂, ∀ ℓ : D.graph.Leg, ∀ z ∈ Icc (0 : ℝ) m₁,
      ∃ s ∈ Icc (0 : ℝ) 1, τ.cutStrand δ (D.graph.legEnd ℓ).1 s =
        (τ ℓ.coupon).chart (τ.legColumn ℓ, z - (τ ℓ.coupon).depth) := by
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ ℓ : D.graph.Leg,
      τ.legSpeed ℓ * (2 * δ) < τ.legTime ℓ - (τ ℓ.coupon).depth := by
    refine eventually_all.2 fun ℓ => ?_
    have hpos : 0 < (τ.legTime ℓ - (τ ℓ.coupon).depth) / (2 * τ.legSpeed ℓ) :=
      div_pos (τ.legTime_sub_depth_pos ℓ) (mul_pos two_pos (τ.legSpeed_pos ℓ))
    filter_upwards [Ioo_mem_nhdsGT hpos] with δ hδ
    have := (lt_div_iff₀ (mul_pos two_pos (τ.legSpeed_pos ℓ))).1 hδ.2
    linarith
  obtain ⟨δ₂, hδ₂, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  refine ⟨δ₂, hδ₂, fun δ hδ ℓ z hz => ?_⟩
  have hδ0 : 0 < δ := hδ.1
  have hsp := τ.legSpeed_pos ℓ
  have hδℓ : τ.legSpeed ℓ * (2 * δ) < τ.legTime ℓ - (τ ℓ.coupon).depth := hsub hδ ℓ
  obtain ⟨t, ht⟩ : ∃ t, t = (τ.legTime ℓ - z) / τ.legSpeed ℓ := ⟨_, rfl⟩
  have hst : τ.legSpeed ℓ * t = τ.legTime ℓ - z := by
    rw [ht]
    field_simp
  have ht2 : 2 * δ ≤ t := by
    have : τ.legSpeed ℓ * (2 * δ) ≤ τ.legSpeed ℓ * t := by
      rw [hst]
      linarith [hz.2, hdepth ℓ.coupon]
    exact le_of_mul_le_mul_left this hsp
  have htl : t ≤ τ.lead ℓ := by
    have : τ.legSpeed ℓ * t ≤ τ.legSpeed ℓ * τ.lead ℓ := by
      rw [hst, τ.legSpeed_mul_lead]
      linarith [hz.1]
    exact le_of_mul_le_mul_left this hsp
  obtain ⟨e, he⟩ : ∃ e, (D.graph.legEnd ℓ).2 = e := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, (D.graph.legEnd ℓ).1 = r := ⟨_, rfl⟩
  have hend : τ.endLead (r, e) = τ.lead ℓ := by
    rw [← τ.endLead_legEnd ℓ, ← hr, ← he]
  have hK := τ.cutScale_pos r
  have ho := outward_mul_self e
  -- the parameter of the cut ribbon at the time `t` after the base
  refine ⟨level e + outward e * (t - τ.lead ℓ) / τ.cutScale r, ?_, ?_⟩
  · have h0 : 0 ≤ (τ.lead ℓ - t) / τ.cutScale r := div_nonneg (by linarith) hK.le
    have h1 : (τ.lead ℓ - t) / τ.cutScale r ≤ 1 := by
      rw [div_le_one hK]
      have h0 := τ.endLead_nonneg (r, false)
      have h1 := τ.endLead_nonneg (r, true)
      have : τ.lead ℓ ≤ τ.cutScale r := by
        unfold cutScale
        cases e
        · rw [← hend]
          linarith
        · rw [← hend]
          linarith
      linarith [hδ0]
    cases e
    · simp only [level, outward, Bool.false_eq_true, if_false]
      constructor
      · have : (-1 : ℝ) * (t - τ.lead ℓ) / τ.cutScale r = (τ.lead ℓ - t) / τ.cutScale r := by ring
        linarith
      · have : (-1 : ℝ) * (t - τ.lead ℓ) / τ.cutScale r = (τ.lead ℓ - t) / τ.cutScale r := by ring
        linarith
    · simp only [level, outward, if_true]
      constructor
      · have : (1 : ℝ) * (t - τ.lead ℓ) / τ.cutScale r = -((τ.lead ℓ - t) / τ.cutScale r) := by
          ring
        linarith
      · have : (1 : ℝ) * (t - τ.lead ℓ) / τ.cutScale r = -((τ.lead ℓ - t) / τ.cutScale r) := by
          ring
        linarith
  · have hpar : τ.cutParam r (level e + outward e * (t - τ.lead ℓ) / τ.cutScale r) =
        level e + outward e * t := by
      rw [τ.cutParam_eq r e, hend]
      field_simp
      ring
    have hge : τ.legTime ℓ - (τ ℓ.coupon).depth ≤ τ.legSpeed ℓ * t := by
      rw [hst]
      linarith [hz.2, hdepth ℓ.coupon]
    rw [cutStrand, hr, hpar, ← he, ← hr, τ.cutPath_eq_splice hδ0 ℓ (by linarith),
      τ.splice_of_ge hδ0 ℓ ht2, cont, τ.legCurve_of_ge ℓ hge, hst]
    congr 2
    ring

end TailSystem

end Diagram

end RibbonGraphB

end
