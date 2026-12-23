/-
A lane that ends in a box climbs somewhere through a height of it.
-/
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.LaneBox
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Climbs of lanes in boxes

A lane that ends inside a box below height zero, without running sideways out of a small square
there, has a first moment at which it reaches a tilted level of the height; there it climbs, and so
it does on a short interval after that moment, with one orientation of the frame across it.

## Main definitions

* `Sutured.GoodSurface.IsClimb`: such an interval.

## Main results

* `Sutured.GoodSurface.exists_climb`: a lane ending in a box has one.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Sutured.GoodSurface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] {L B : EuclideanHalfSpace 3 → M}

theorem continuous_point : Continuous fun q : ℝ × ℝ × ℝ => point q.1 q.2.1 q.2.2 := by
  refine (𝓡∂ 3).continuous_symm.comp ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => ?_))
  fin_cases i <;> simp <;> fun_prop

theorem eq_point_of_depth {z : EuclideanHalfSpace 3} (h : z.1 0 = 0) :
    z = point 0 (z.1 1) (z.1 2) := by
  conv_lhs => rw [← point_coords z, h]

theorem extended_axis (f : EuclideanHalfSpace 3 → EuclideanSpace ℝ (Fin 3)) (v : ℝ) :
    extended f (axis v) = f (point 0 0 v) := by
  rw [← val_point_axis, extended_val]

/-- There is a first time at which the lane climbs through a height of the square. -/
theorem exists_first_climb {A a₀ a η b₀ b₁ : ℝ} (hL : IsLaneOn L A a) (hB : IsBox B)
    (hA : A ≤ a₀) (ha : a₀ < a) (hη : 0 < η) (hb : b₀ < b₁) (hb₁ : b₁ < 0)
    (hend : L (point 0 0 a) = B (point 0 0 b₁))
    (hbefore : ∀ v ∈ Icc A a₀, ∀ u h, |u| ≤ η → h ∈ Icc b₀ η →
      L (point 0 0 v) ≠ B (point 0 u h))
    (hside : ∀ v ∈ Icc A a, ∀ u h, |u| ≤ η → h ∈ Icc b₀ η →
      L (point 0 0 v) = B (point 0 u h) → |u| < η / 2 ∧ h < 0) :
    ∃ τ u₀ h₀, a₀ < τ ∧ τ < a ∧ |u₀| < η / 2 ∧ b₀ < h₀ ∧ h₀ < 0 ∧
      L (point 0 0 τ) = B (point 0 u₀ h₀) ∧
      (∀ D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (extended (reading B L)) D halfSet (axis τ) →
        0 < D (EuclideanSpace.single 2 1) 2) ∧
      ∀ w ∈ Ico A τ, ∀ u h, |u| ≤ η → h ∈ Icc h₀ η → L (point 0 0 w) ≠ B (point 0 u h) := by
  have hcL : ∀ v ∈ Icc A a, ContinuousAt (fun w => L (point 0 0 w)) v := fun v hv =>
    (hL.smooth v hv).self_of_nhds.continuousAt.comp
      (continuous_point.comp (continuous_const.prodMk (continuous_const.prodMk
        continuous_id))).continuousAt
  -- the tilted level
  obtain ⟨ε, hε, hεb⟩ : ∃ ε > 0, ε * (|A| + |a| + 1) < (b₁ - b₀) / 2 := by
    refine ⟨(b₁ - b₀) / (4 * (|A| + |a| + 1)), div_pos (by linarith) (by positivity), ?_⟩
    rw [show (b₁ - b₀) / (4 * (|A| + |a| + 1)) * (|A| + |a| + 1) = (b₁ - b₀) / 4 by field_simp]
    linarith
  set m : ℝ := (b₀ + b₁) / 2 with hm
  have htilt : ∀ v ∈ Icc A a, b₀ < m + ε * v ∧ m + ε * v < b₁ := fun v hv => by
    have h1 : |v| ≤ |A| + |a| + 1 := by
      rw [abs_le]
      constructor <;> linarith [hv.1, hv.2, le_abs_self a, neg_abs_le A, abs_nonneg A,
        abs_nonneg a]
    have h2 : |ε * v| ≤ ε * (|A| + |a| + 1) := by
      rw [abs_mul, abs_of_pos hε]
      exact mul_le_mul_of_nonneg_left h1 hε.le
    rw [abs_le] at h2
    constructor <;> linarith
  set E : Set ℝ := {v ∈ Icc a₀ a | ∃ u h, |u| ≤ η ∧ h ∈ Icc b₀ η ∧
    L (point 0 0 v) = B (point 0 u h) ∧ m + ε * v ≤ h} with hE
  have hEc : IsCompact E := by
    set Tc := Icc a₀ a ×ˢ (Icc (-η) η ×ˢ Icc b₀ η)
    have hT : IsCompact Tc := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    have hf : ContinuousOn (fun q : ℝ × ℝ × ℝ =>
        ((L (point 0 0 q.1), B (point 0 q.2.1 q.2.2)), q.2.2 - (m + ε * q.1))) Tc := by
      refine ContinuousOn.prodMk (ContinuousOn.prodMk ?_ ?_) (by fun_prop)
      · intro q hq
        exact ContinuousAt.continuousWithinAt
          ((hcL q.1 ⟨hA.trans hq.1.1, hq.1.2⟩).comp continuous_fst.continuousAt)
      · exact (hB.contMDiff.continuous.comp (continuous_point.comp
          (continuous_const.prodMk continuous_snd))).continuousOn
    have hcl : IsClosed (Tc ∩ (fun q : ℝ × ℝ × ℝ =>
        ((L (point 0 0 q.1), B (point 0 q.2.1 q.2.2)), q.2.2 - (m + ε * q.1))) ⁻¹'
          (diagonal M ×ˢ Ici (0 : ℝ))) :=
      hf.preimage_isClosed_of_isClosed hT.isClosed (isClosed_diagonal.prod isClosed_Ici)
    convert (hT.of_isClosed_subset hcl inter_subset_left).image continuous_fst using 1
    ext v
    constructor
    · rintro ⟨hv, u, h, hu, hh, he, hle⟩
      exact ⟨(v, u, h), ⟨⟨hv, abs_le.1 hu, hh⟩, he, by simpa using hle⟩, rfl⟩
    · rintro ⟨⟨w, u, h⟩, ⟨⟨hw, hu, hh⟩, he, hle⟩, rfl⟩
      exact ⟨hw, u, h, abs_le.2 hu, hh, he, by simpa using hle⟩
  have haE : a ∈ E := ⟨⟨ha.le, le_rfl⟩, 0, b₁, by simpa using hη.le, ⟨hb.le, by linarith⟩, hend,
    (htilt a ⟨by linarith, le_rfl⟩).2.le⟩
  obtain ⟨τ, ⟨hτ, u₀, h₀, hu₀, hh₀, he, hle⟩, hmin⟩ := hEc.exists_isLeast ⟨a, haE⟩
  have hτA : τ ∈ Icc A a := ⟨hA.trans hτ.1, hτ.2⟩
  have hτ0 : a₀ < τ := lt_of_le_of_ne hτ.1 fun h => by
    subst h
    exact hbefore _ ⟨hA, le_rfl⟩ u₀ h₀ hu₀ hh₀ he
  obtain ⟨hu₀', hh₀'⟩ := hside τ hτA u₀ h₀ hu₀ hh₀ he
  have hb₀' : b₀ < h₀ := (htilt τ hτA).1.trans_le hle
  set x := point 0 0 τ
  have hxr : L x ∈ range B := ⟨_, he.symm⟩
  have hread : extended (reading B L) (axis τ) = !₂[0, u₀, h₀] := by
    rw [← val_point_axis, extended_val, reading_box hB he, val_point, max_self]
  set c : ℝ → EuclideanSpace ℝ (Fin 3) := fun v => extended (reading B L) (axis v)
  -- near the first time the line stays in the square
  have hnear : ∀ᶠ v in 𝓝 τ, L (point 0 0 v) = B (point 0 (c v 1) (c v 2)) ∧
      |c v 1| < η / 2 ∧ b₀ < c v 2 ∧ c v 2 < η := by
    have hp : Tendsto (fun v : ℝ => point 0 0 v) (𝓝 τ) (𝓝 x) :=
      (continuous_point.comp (continuous_const.prodMk (continuous_const.prodMk
        continuous_id))).tendsto τ
    have hev := hp.eventually ((eventually_contMDiffAt_reading hB (hL.smooth τ hτA) hxr).and
      (hL.boundary τ hτA))
    have hcc : ContinuousAt c τ := by
      have := (eventually_contMDiffAt_reading hB (hL.smooth τ hτA) hxr).self_of_nhds.2
      refine (this.continuousAt.comp (f := fun v : ℝ => point 0 0 v) hp).congr ?_
      exact Eventually.of_forall fun v => by simp [c, extended_axis]
    have hci : ∀ i, ContinuousAt (fun v => c v i) τ := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.comp hcc
    have h1 : |c τ 1| < η / 2 := by simpa [c, hread] using hu₀'
    have h2 : b₀ < c τ 2 := by simpa [c, hread] using hb₀'
    have h3 : c τ 2 < η := by simp [c, hread]; linarith
    filter_upwards [hev, (hci 1).abs.eventually (gt_mem_nhds h1),
      (hci 2).eventually (lt_mem_nhds h2),
      (hci 2).eventually (gt_mem_nhds h3)] with v ⟨⟨hr, _⟩, hvb⟩ h1 h2 h3
    refine ⟨?_, h1, h2, h3⟩
    have hz : B ((𝓡∂ 3).symm (reading B L (point 0 0 v))) = L (point 0 0 v) := box_reading _ hr
    have hd := reading_depth hB hr (hvb (by simp))
    rw [← hz, eq_point_of_depth (z := (𝓡∂ 3).symm (reading B L (point 0 0 v)))
      (by rw [Manifold.HalfSpace.val_symm (reading_nonneg B L _)]; exact hd),
      Manifold.HalfSpace.val_symm (reading_nonneg B L _)]
    simp [c, extended_axis]
  have hbelow : ∀ᶠ v in 𝓝[<] τ, c v 2 < m + ε * v := by
    filter_upwards [nhdsWithin_le_nhds hnear, nhdsWithin_le_nhds (Ioi_mem_nhds hτ0),
      self_mem_nhdsWithin] with v ⟨he', h1, h2, h3⟩ (hv : a₀ < v) (hvτ : v < τ)
    by_contra hc
    exact absurd (hmin ⟨⟨hv.le, hvτ.le.trans hτ.2⟩, c v 1, c v 2, by linarith, ⟨h2.le, h3.le⟩, he',
      not_lt.1 hc⟩) (not_le.2 hvτ)
  obtain ⟨D₁, hD₁, -, -, -, -⟩ := reading_spec hB hL hτA hxr
  have hd₁ : HasDerivAt c (D₁ (EuclideanSpace.single 2 1)) τ :=
    (hD₁.comp_hasDerivWithinAt_of_eq τ ((hasDerivAt_axis τ).hasDerivWithinAt (s := univ))
      (fun v _ => axis_mem v) rfl).hasDerivAt univ_mem
  have hd₂ : HasDerivAt (fun v => c v 2) (D₁ (EuclideanSpace.single 2 1) 2) τ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt τ hd₁
  -- the level is met exactly
  have heq : h₀ = m + ε * τ := by
    refine le_antisymm ?_ hle
    have h := hd₂.continuousAt.tendsto
    rw [show c τ 2 = h₀ by simp [c, hread]] at h
    exact le_of_tendsto_of_tendsto (h.mono_left nhdsWithin_le_nhds)
      (((continuous_const.add (continuous_const.mul continuous_id)).tendsto τ).mono_left
        nhdsWithin_le_nhds) (hbelow.mono fun v hv => hv.le)
  have hτa : τ < a := lt_of_le_of_ne hτ.2 fun h => by
    have hz : point 0 u₀ h₀ = point 0 0 b₁ :=
      hB.isOpenEmbedding.injective (he.symm.trans
        ((congrArg (fun v => L (point 0 0 v)) h).trans hend))
    have := congrArg (fun z : EuclideanHalfSpace 3 => z.1 2) hz
    simp at this
    linarith [(htilt τ hτA).2]
  refine ⟨τ, u₀, h₀, hτ0, hτa, hu₀', hb₀', hh₀', he, fun D hD => ?_, ?_⟩
  · have hDc : HasDerivAt (fun v => c v 2) (D (EuclideanSpace.single 2 1) 2) τ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt τ
        ((hD.comp_hasDerivWithinAt_of_eq τ ((hasDerivAt_axis τ).hasDerivWithinAt (s := univ))
          (fun v _ => axis_mem v) rfl).hasDerivAt univ_mem)
    have hg := hDc.sub (((hasDerivAt_id τ).const_mul ε).const_add m)
    have h0 : c τ 2 - (m + ε * τ) = 0 := by simp [c, hread, heq]
    have hs := (hasDerivAt_iff_tendsto_slope.1 hg).mono_left
      (show 𝓝[<] τ ≤ 𝓝[≠] τ from nhdsWithin_mono _ fun v (hv : v < τ) => hv.ne)
    have h1 : 0 ≤ D (EuclideanSpace.single 2 1) 2 - ε * 1 := by
      refine ge_of_tendsto hs ?_
      filter_upwards [hbelow, self_mem_nhdsWithin] with v hv (hvτ : v < τ)
      rw [slope_def_field]
      simp only [Pi.sub_apply, id_eq, h0, sub_zero]
      exact div_nonneg_of_nonpos (by linarith) (by linarith)
    linarith
  · intro w hw u h hu hh hwe
    rcases le_or_gt w a₀ with hwa | hwa
    · exact hbefore w ⟨hw.1, hwa⟩ u h hu ⟨hb₀'.le.trans hh.1, hh.2⟩ hwe
    · have : m + ε * w ≤ h := by
        have := mul_lt_mul_of_pos_left hw.2 hε
        linarith [hh.1]
      exact absurd (hmin ⟨⟨hwa.le, hw.2.le.trans hτ.2⟩, u, h, hu, ⟨hb₀'.le.trans hh.1, hh.2⟩,
        hwe, this⟩) (not_le.2 hw.2)

/-- A smooth step that is flat where it is zero or one. -/
def step (t δ v : ℝ) : ℝ :=
  Real.smoothTransition ((v - t) / δ)

theorem step_spec {t δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ ∞ (step t δ) ∧ (∀ v, 0 ≤ step t δ v ∧ step t δ v ≤ 1 ∧ 0 ≤ deriv (step t δ) v) ∧
      (∀ v ≤ t, step t δ v = 0 ∧ deriv (step t δ) v = 0) ∧
      ∀ v, t + δ ≤ v → step t δ v = 1 ∧ deriv (step t δ) v = 0 := by
  have hmono : Monotone (step t δ) := fun v w h => by
    refine Real.smoothTransition.monotone ?_
    gcongr
  have h0 : ∀ v ≤ t, step t δ v = 0 := fun v hv =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
  have h1 : ∀ v, t + δ ≤ v → step t δ v = 1 := fun v hv =>
    Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hδ]; linarith)
  refine ⟨Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const δ),
    fun v => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _, hmono.deriv_nonneg⟩,
    fun v hv => ⟨h0 v hv, IsLocalMin.deriv_eq_zero (Eventually.of_forall fun w => ?_)⟩,
    fun v hv => ⟨h1 v hv, IsLocalMax.deriv_eq_zero (Eventually.of_forall fun w => ?_)⟩⟩
  · rw [h0 v hv]; exact Real.smoothTransition.nonneg _
  · rw [h1 v hv]; exact Real.smoothTransition.le_one _

omit [T2Space M] in
/-- The differential of the reading is continuous along the central line. -/
theorem continuousAt_fderivWithin_reading (hB : IsBox B) {A a v : ℝ} (hL : IsLaneOn L A a)
    (hv : v ∈ Icc A a) (hx : L (point 0 0 v) ∈ range B) :
    ContinuousAt (fun w => fderivWithin ℝ (extended (reading B L)) halfSet (axis w)) v := by
  obtain ⟨U, hU, hUo, hxU⟩ :=
    eventually_nhds_iff.1 (eventually_contMDiffAt_reading hB (hL.smooth v hv) hx)
  set V : Set (EuclideanSpace ℝ (Fin 3)) := (𝓡∂ 3).symm ⁻¹' U
  have hVo : IsOpen V := hUo.preimage (𝓡∂ 3).continuous_symm
  have hsym : ∀ w, (𝓡∂ 3).symm (axis w) = point 0 0 w := fun w => by
    rw [← val_point_axis]
    exact (𝓡∂ 3).left_inv (point 0 0 w)
  have hcd : ContDiffOn ℝ ∞ (extended (reading B L)) (halfSet ∩ V) := fun y hy => by
    have h := contDiffWithinAt_extended (hU _ hy.2).2
    rw [Manifold.HalfSpace.val_symm (mem_halfSet.1 hy.1)] at h
    exact h.mono inter_subset_left
  have hc := hcd.continuousOn_fderivWithin (uniqueDiffOn_halfSet.inter hVo) (by simp)
  have hpre : IsOpen (axis ⁻¹' V) :=
    hVo.preimage (continuous_iff_continuousAt.2 fun w => (hasDerivAt_axis w).continuousAt)
  have hvV : v ∈ axis ⁻¹' V := by simpa [V, hsym] using hxU
  have hcomp := (hc.comp (s := axis ⁻¹' V)
    (fun w _ => (hasDerivAt_axis w).continuousAt.continuousWithinAt)
    fun w hw => ⟨axis_mem w, hw⟩).continuousAt (hpre.mem_nhds hvV)
  refine hcomp.congr (eventually_of_mem (hpre.mem_nhds hvV) fun w hw => ?_)
  exact fderivWithin_inter (hVo.mem_nhds hw)

/-- A linear map of the space that keeps the depth on the plane and has positive determinant
there is injective. -/
theorem injective_of_plane {D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (h1 : D (EuclideanSpace.single 1 1) 0 = 0) (h2 : D (EuclideanSpace.single 2 1) 0 = 0)
    (h0 : D (EuclideanSpace.single 0 1) 0 ≠ 0)
    (hdet : D (EuclideanSpace.single 1 1) 1 * D (EuclideanSpace.single 2 1) 2 -
      D (EuclideanSpace.single 1 1) 2 * D (EuclideanSpace.single 2 1) 1 ≠ 0) :
    Injective D := by
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  have hsplit : w = w 0 • EuclideanSpace.single 0 1 + w 1 • EuclideanSpace.single 1 1 +
      w 2 • EuclideanSpace.single 2 1 := by
    ext i
    fin_cases i <;> simp
  have hi : ∀ i, w 0 * D (EuclideanSpace.single 0 1) i + w 1 * D (EuclideanSpace.single 1 1) i +
      w 2 * D (EuclideanSpace.single 2 1) i = 0 := fun i => by
    have h : D w i = 0 := by simp [hw]
    rw [hsplit] at h
    simpa using h
  have w0 : w 0 = 0 := by
    have := hi 0
    rw [h1, h2, mul_zero, mul_zero, add_zero, add_zero] at this
    exact (mul_eq_zero.1 this).resolve_right h0
  have e1 := hi 1
  have e2 := hi 2
  rw [w0, zero_mul, zero_add] at e1 e2
  set p := D (EuclideanSpace.single 1 1) 1
  set q := D (EuclideanSpace.single 2 1) 1
  set r := D (EuclideanSpace.single 1 1) 2
  set t := D (EuclideanSpace.single 2 1) 2
  have w1 : w 1 = 0 := (mul_eq_zero.1
    (by linear_combination t * e1 - q * e2 : w 1 * (p * t - r * q) = 0)).resolve_right hdet
  have w2 : w 2 = 0 := (mul_eq_zero.1
    (by linear_combination p * e2 - r * e1 : w 2 * (p * t - r * q) = 0)).resolve_right hdet
  ext i
  fin_cases i <;> simp [w0, w1, w2]

/-- Between `τ` and `τ + 4 δ` the lane climbs inside the square of the box, and the frame across
it keeps the orientation `s`. -/
structure IsClimb (B L : EuclideanHalfSpace 3 → M) (A a η b₀ τ δ s : ℝ) : Prop where
  delta_pos : 0 < δ
  sign : s = 1 ∨ s = -1
  mem : ∀ v ∈ Icc τ (τ + 4 * δ), v ∈ Icc A a
  smooth : ∀ v ∈ Icc τ (τ + 4 * δ), ∀ᶠ x in 𝓝 (point 0 0 v), L x ∈ range B ∧
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (reading B L) x ∧
    (x.1 0 = 0 → L x ∈ (𝓡∂ 3).boundary M)
  central : ∀ v ∈ Icc τ (τ + 4 * δ), reading B L (point 0 0 v) 0 = 0 ∧
    L (point 0 0 v) =
      B (point 0 (reading B L (point 0 0 v) 1) (reading B L (point 0 0 v) 2)) ∧
    |reading B L (point 0 0 v) 1| < η / 2 ∧ b₀ < reading B L (point 0 0 v) 2
  differential : ∀ v ∈ Icc τ (τ + 4 * δ),
    ∃ D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
      HasFDerivWithinAt (extended (reading B L)) D halfSet (axis v) ∧
      D (EuclideanSpace.single 1 1) 0 = 0 ∧ D (EuclideanSpace.single 2 1) 0 = 0 ∧
      0 < D (EuclideanSpace.single 0 1) 0 ∧ 0 < D (EuclideanSpace.single 2 1) 2 ∧
      0 < s * (D (EuclideanSpace.single 1 1) 1 * D (EuclideanSpace.single 2 1) 2 -
        D (EuclideanSpace.single 1 1) 2 * D (EuclideanSpace.single 2 1) 1) ∧
      ∀ i, HasDerivAt (fun w => reading B L (point 0 0 w) i) (D (EuclideanSpace.single 2 1) i) v
  low : reading B L (point 0 0 (τ + 3 * δ)) 2 + δ < 0
  earlier : ∀ w ∈ Ico A τ, ∀ u h, |u| ≤ η → h ∈ Icc (reading B L (point 0 0 τ) 2) η →
    L (point 0 0 w) ≠ B (point 0 u h)

/-- The lane climbs somewhere. -/
theorem exists_climb {A a₀ a η b₀ b₁ : ℝ} (hL : IsLaneOn L A a) (hB : IsBox B)
    (hA : A ≤ a₀) (ha : a₀ < a) (hη : 0 < η) (hb : b₀ < b₁) (hb₁ : b₁ < 0)
    (hend : L (point 0 0 a) = B (point 0 0 b₁))
    (hbefore : ∀ v ∈ Icc A a₀, ∀ u h, |u| ≤ η → h ∈ Icc b₀ η →
      L (point 0 0 v) ≠ B (point 0 u h))
    (hside : ∀ v ∈ Icc A a, ∀ u h, |u| ≤ η → h ∈ Icc b₀ η →
      L (point 0 0 v) = B (point 0 u h) → |u| < η / 2 ∧ h < 0) :
    ∃ τ δ s, a₀ < τ ∧ IsClimb B L A a η b₀ τ δ s := by
  obtain ⟨τ, u₀, h₀, hτ₀, hτa, hu₀, hb₀, hh₀, he, hclimb, hearlier⟩ :=
    exists_first_climb hL hB hA ha hη hb hb₁ hend hbefore hside
  set F := extended (reading B L) with hF
  set D : ℝ → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    fun v => fderivWithin ℝ F halfSet (axis v) with hDdef
  set e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  set e1 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  set e2 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  set u : ℝ → ℝ := fun v => F (axis v) 1
  set h : ℝ → ℝ := fun v => F (axis v) 2
  set det : ℝ → ℝ := fun v => D v e1 1 * D v e2 2 - D v e1 2 * D v e2 1
  have hτA : τ ∈ Icc A a := ⟨by linarith, hτa.le⟩
  have hFτ : F (axis τ) = !₂[0, u₀, h₀] := by
    rw [hF, extended_axis, reading_box hB he, val_point, max_self]
  have hspec : ∀ v ∈ Icc A a, L (point 0 0 v) ∈ range B →
      HasFDerivWithinAt F (D v) halfSet (axis v) ∧ D v e1 0 = 0 ∧ D v e2 0 = 0 ∧ 0 < D v e0 0 ∧
        Injective (D v) := fun v hv hx => by
    obtain ⟨D', hD', hinj, h1, h2, h0⟩ := reading_spec hB hL hv hx
    have e : D v = D' := hD'.fderivWithin (uniqueDiffOn_halfSet _ (axis_mem v))
    rw [e]
    exact ⟨hD', h1, h2, h0, hinj⟩
  have hxτ : L (point 0 0 τ) ∈ range B := ⟨_, he.symm⟩
  obtain ⟨hDτ, hτ1, hτ2, -, hτinj⟩ := hspec τ hτA hxτ
  have h2τ : 0 < D τ e2 2 := hclimb _ hDτ
  have hdetτ : det τ ≠ 0 := fun h0 => by
    obtain hz := hτinj (a₁ := e1 - (D τ e1 2 / D τ e2 2) • e2) (a₂ := 0) (by
      rw [map_sub, map_smul, map_zero]
      ext i
      fin_cases i
      · simp [hτ1, hτ2]
      · simp only [det] at h0
        simp
        field_simp
        linarith
      · simp
        field_simp
        ring)
    have := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) hz
    simp [e1, e2] at this
  -- an interval in which all is as at the first time
  have hline : Continuous fun v : ℝ => point 0 0 v :=
    continuous_point.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hread := eventually_contMDiffAt_reading hB (hL.smooth τ hτA) hxτ
  have hFc : ContinuousAt (fun v => F (axis v)) τ := by
    refine (hread.self_of_nhds.2.continuousAt.comp (f := fun v : ℝ => point 0 0 v)
      (hline.tendsto τ)).congr (Eventually.of_forall fun v => ?_)
    simp [hF, extended_axis]
  have hFi : ∀ i, ContinuousAt (fun v => F (axis v) i) τ := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.comp hFc
  have hDc : ∀ e i, ContinuousAt (fun v => D v e i) τ := fun e i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.comp
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) e).continuous.continuousAt.comp
        (continuousAt_fderivWithin_reading hB hL hτA hxτ))
  obtain ⟨s, hs, hsdet⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 < s * det τ := by
    rcases lt_or_gt_of_ne hdetτ with hd | hd
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  have hdetc : ContinuousAt (fun v => s * det v) τ :=
    continuousAt_const.mul (((hDc e1 1).mul (hDc e2 2)).sub ((hDc e1 2).mul (hDc e2 1)))
  have hev : ∀ᶠ v in 𝓝 τ, v ∈ Ioo a₀ a ∧
      (∀ᶠ x in 𝓝 (point 0 0 v), L x ∈ range B ∧
        ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (reading B L) x ∧
        (x.1 0 = 0 → L x ∈ (𝓡∂ 3).boundary M)) ∧
      0 < s * det v ∧ 0 < D v e2 2 ∧ |u v| < η / 2 ∧ b₀ < h v ∧ h v < h₀ / 2 := by
    refine Eventually.and (Ioo_mem_nhds hτ₀ hτa) ?_
    refine Eventually.and ((hline.tendsto τ).eventually (eventually_eventually_nhds.2
      ((hread.and (hL.boundary τ hτA)).mono fun x hx => ⟨hx.1.1, hx.1.2, hx.2⟩))) ?_
    refine Eventually.and (hdetc.eventually (lt_mem_nhds hsdet)) ?_
    refine Eventually.and ((hDc e2 2).eventually (lt_mem_nhds h2τ)) ?_
    refine Eventually.and ((hFi 1).abs.eventually (gt_mem_nhds ?_)) ?_
    · simpa [hFτ] using hu₀
    exact Eventually.and ((hFi 2).eventually (lt_mem_nhds (by simpa [hFτ] using hb₀)))
      ((hFi 2).eventually (gt_mem_nhds (by simp [hFτ]; linarith)))
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set δ : ℝ := min (ρ / 5) (-h₀ / 4)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hδρ : δ ≤ ρ / 5 := min_le_left _ _
  have hJ : ∀ v ∈ Icc τ (τ + 4 * δ), v ∈ Ioo a₀ a ∧
      (∀ᶠ x in 𝓝 (point 0 0 v), L x ∈ range B ∧
        ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (reading B L) x ∧
        (x.1 0 = 0 → L x ∈ (𝓡∂ 3).boundary M)) ∧
      0 < s * det v ∧ 0 < D v e2 2 ∧ |u v| < η / 2 ∧ b₀ < h v ∧ h v < h₀ / 2 := fun v hv =>
    hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hv.1, hv.2])
  have hJA : ∀ v ∈ Icc τ (τ + 4 * δ), v ∈ Icc A a := fun v hv =>
    ⟨by linarith [(hJ v hv).1.1], (hJ v hv).1.2.le⟩
  have hJd : ∀ v ∈ Icc τ (τ + 4 * δ), HasFDerivWithinAt F (D v) halfSet (axis v) ∧
      D v e1 0 = 0 ∧ D v e2 0 = 0 ∧ 0 < D v e0 0 ∧ Injective (D v) := fun v hv =>
    hspec v (hJA v hv) (hJ v hv).2.1.self_of_nhds.1
  have hJF : ∀ v ∈ Icc τ (τ + 4 * δ), F (axis v) 0 = 0 ∧
      L (point 0 0 v) = B (point 0 (u v) (h v)) := by
    intro v hv
    obtain ⟨hr, -, hbd⟩ := (hJ v hv).2.1.self_of_nhds
    have hd := reading_depth hB hr (hbd (by simp))
    have hval := Manifold.HalfSpace.val_symm (reading_nonneg B L (point 0 0 v))
    refine ⟨by rw [hF, extended_axis]; exact hd, ?_⟩
    rw [← box_reading _ hr, eq_point_of_depth (z := (𝓡∂ 3).symm (reading B L (point 0 0 v)))
      (by rw [hval]; exact hd), hval]
    simp [u, h, hF, extended_axis]
  have hJder : ∀ v ∈ Icc τ (τ + 4 * δ), ∀ i,
      HasDerivAt (fun w => F (axis w) i) (D v e2 i) v := fun v hv i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt v
      (((hJd v hv).1.comp_hasDerivWithinAt_of_eq v
        ((hasDerivAt_axis v).hasDerivWithinAt (s := univ))
        (fun w _ => axis_mem w) rfl).hasDerivAt univ_mem)
  have hread' : ∀ v, F (axis v) = reading B L (point 0 0 v) := fun v => extended_axis _ v
  refine ⟨τ, δ, s, hτ₀, hδ, hs, hJA, fun v hv => (hJ v hv).2.1, fun v hv => ?_, fun v hv => ?_,
    ?_, ?_⟩
  · obtain ⟨-, -, -, -, h5, h6, -⟩ := hJ v hv
    simp only [u, h, hread'] at h5 h6
    obtain ⟨h7, h8⟩ := hJF v hv
    simp only [u, h, hread'] at h7 h8
    exact ⟨h7, h8, h5, h6⟩
  · obtain ⟨hd, h1, h2, h0, -⟩ := hJd v hv
    refine ⟨D v, hd, h1, h2, h0, (hJ v hv).2.2.2.1, (hJ v hv).2.2.1, fun i => ?_⟩
    exact (hJder v hv i).congr_of_eventuallyEq
      (Eventually.of_forall fun w => by simp [hread'])
  · have h1 := (hJ (τ + 3 * δ) ⟨by linarith, by linarith⟩).2.2.2.2.2.2
    have h2 := min_le_right (ρ / 5) (-h₀ / 4)
    simp only [h, hread'] at h1
    linarith
  · rw [← hread', hFτ]
    simpa using hearlier

end Sutured.GoodSurface
