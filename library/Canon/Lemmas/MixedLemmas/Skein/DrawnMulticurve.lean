/-
Multicurves with ends after the marked points of a surface draw links.
-/
import Canon.Lemmas.MixedLemmas.Skein.DrawnBands
import Canon.Lemmas.MixedLemmas.Skein.LevelFraming
import Canon.Lemmas.MixedLemmas.Skein.LevelPush

/-!
# Links drawn by multicurves

A smooth relative multicurve with its ends after the marked points of a surface is the push of a
link of the marked surface.  The link is the flat framing of the multicurve, taken back along the
boundary for times which near the ends depend on the depth in the surface only.  So its framing
stays parallel to the surface, and its arcs are untwisted.

## Main results

* `MixedLemmas.Skein.IsEndCharts.exists_heights`: the times.
* `MixedLemmas.Skein.IsEndCharts.exists_isFlatlyDrawnBy`: the link.
-/

open scoped Manifold ContDiff Topology
open Filter Function Metric Set _root_.Skein Skein.RelFibred

noncomputable section

namespace MixedLemmas.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {B : Set F} {r k : ℕ} {o : Manifold.Orientation (𝓡∂ 2) F}
  {κ : Fin r → OpenPartialHomeomorph F (EuclideanHalfSpace 2)} {φ : ℝ → F → F} {η : F → ℝ}

/-- The points of the surface, each taken back along the flow for a time that the point reached
determines, are immersed. -/
theorem IsForwardFlow.injective_mfderiv_pull (hφ : IsForwardFlow o B φ)
    (hη : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ η) {x : F} {τ : F → ℝ}
    (hτ : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ τ (φ (-Real.exp (η x)) x))
    (h : ∀ᶠ y in 𝓝 x, τ (φ (-Real.exp (η y)) y) = η y) :
    Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) (fun y => φ (-Real.exp (η y)) y) x) := by
  let G : F → F := fun y => φ (-Real.exp (η y)) y
  have h1 : ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ G x :=
    (hφ.1.comp ((Real.contDiff_exp.neg.contMDiff.comp hη).prodMk contMDiff_id)).contMDiffAt
  have h2 : ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (fun y => φ (Real.exp (τ y)) y) (G x) :=
    hφ.1.contMDiffAt.comp (G x) ((Real.contDiff_exp.contMDiff.contMDiffAt.comp _ hτ).prodMk
      contMDiffAt_id)
  have h3 : (fun y => φ (Real.exp (τ y)) y) ∘ G =ᶠ[𝓝 x] id := by
    filter_upwards [h] with y hy
    have h4 := hφ.apply_neg_apply (-Real.exp (η y)) y
    rw [neg_neg] at h4
    rw [comp_apply, hy, h4, id]
  have h4 := h3.mfderiv_eq (I := 𝓡∂ 2) (I' := 𝓡∂ 2)
  rw [mfderiv_comp x (h2.mdifferentiableAt (by simp)) (h1.mdifferentiableAt (by simp)),
    mfderiv_id] at h4
  intro v w hvw
  exact (DFunLike.congr_fun h4 v).symm.trans ((congrArg _ hvw).trans (DFunLike.congr_fun h4 w))

/-- **Heights that depend on the depth near the ends.**  Let `P` be a closed set which near the
segments of length `2` after the marked points meets the boundary in these segments only.  There is
a smooth function whose value on the segment about the point `exp (i + 1)` is `i + 1`, and for which
the points of `P`, taken back along the flow for the exponentials of its values, are immersed. -/
theorem IsEndCharts.exists_heights [T2Space F] (hκ : IsEndCharts o B κ) (hφ : IsForwardFlow o B φ)
    (htr : ∀ i t x y, t ∈ Icc 0 (Real.exp k) → x ∈ Icc (0 : ℝ) 2 → |y| ≤ 2 →
      φ t ((κ i).symm (halfPoint x y)) = (κ i).symm (halfPoint x (y + t))) {P : Set F}
    (hP : IsClosed P) (hPb : ∀ j, ∀ i : Fin k, ∀ y, 1 < |y - Real.exp (i + 1)| →
      |y - Real.exp (i + 1)| ≤ 2 → (κ j).symm (halfPoint 0 y) ∉ P) :
    ∃ η : F → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ η ∧
      (∀ j, ∀ i : Fin k, ∀ t ∈ Icc (-1 : ℝ) 1,
        η ((κ j).symm (halfPoint 0 (t + Real.exp (i + 1)))) = i + 1) ∧
      ∀ x ∈ P, Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) (fun y => φ (-Real.exp (η y)) y) x) := by
  -- the depth up to which `P` is as at the boundary
  have key : ∀ᶠ d in 𝓝 (0 : ℝ), ∀ j, ∀ i : Fin k, ∀ y ∈ {y : ℝ | 3 / 2 ≤ |y - Real.exp (i + 1)|} ∩
      closedBall (Real.exp (i + 1)) 2, (κ j).symm (halfPoint d y) ∉ P := by
    refine eventually_all.2 fun j => eventually_all.2 fun i =>
      IsCompact.eventually_forall_of_forall_eventually
        ((isCompact_closedBall _ _).inter_left (isClosed_le continuous_const (by fun_prop)))
        fun y hy => ?_
    have hc : Continuous fun z : ℝ × ℝ => (κ j).symm (halfPoint z.1 z.2) :=
      (hκ.contMDiff_symm j).continuous.comp continuous_halfPoint
    have h0 : (κ j).symm (halfPoint 0 y) ∈ Pᶜ := hPb j i y
      (by linarith [show (3 : ℝ) / 2 ≤ |y - Real.exp (i + 1)| from hy.1]) (Real.dist_eq y _ ▸ hy.2)
    exact (hc.tendsto ((0 : ℝ), y)).eventually (hP.isOpen_compl.mem_nhds h0)
  obtain ⟨ε, hε, hkey⟩ := Metric.eventually_nhds_iff.1 key
  obtain ⟨δ, hδ, hδε, hδ1⟩ : ∃ δ > 0, δ < ε ∧ δ ≤ 1 :=
    ⟨min (ε / 2) 1, lt_min (half_pos hε) one_pos, (min_le_left _ _).trans_lt (half_lt_self hε),
      min_le_right _ _⟩
  let ρ : ContDiffBump (0 : ℝ) := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  let χ : (i : Fin k) → ContDiffBump (Real.exp (i + 1) : ℝ) := fun i =>
    ⟨3 / 2, 2, by norm_num, by norm_num⟩
  let g : EuclideanHalfSpace 2 → ℝ := fun z =>
    ∑ i : Fin k, ((i : ℝ) + 1) * (ρ (z.1 0) * χ i (z.1 1))
  -- near an end the function depends on the depth only
  have hg : ∀ i : Fin k, ∀ x y, |y - Real.exp (i + 1)| ≤ 3 / 2 →
      g (halfPoint x y) = (i + 1) * ρ (max x 0) := fun i x y hy => by
    change ∑ l : Fin k, ((l : ℝ) + 1) * (ρ ((halfPoint x y).1 0) * χ l ((halfPoint x y).1 1)) = _
    rw [halfPoint_val_zero, halfPoint_val_one, Finset.sum_eq_single i]
    · rw [(χ i).one_of_mem_closedBall ((Real.dist_eq y _).trans_le hy), mul_one]
    · intro l _ hl
      rw [(χ l).zero_of_le_dist, mul_zero, mul_zero]
      change 2 ≤ dist y _
      rw [Real.dist_eq, le_abs]
      rw [abs_le] at hy
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hl) with h | h
      · exact Or.inl (by linarith [four_le_exp_sub_exp h])
      · exact Or.inr (by linarith [four_le_exp_sub_exp h])
    · exact fun h => absurd (Finset.mem_univ i) h
  let S : Set (EuclideanHalfSpace 2) := (fun q : ℝ × ℝ => halfPoint q.1 q.2) ''
    ⋃ i : Fin k, Icc 0 δ ×ˢ closedBall (Real.exp (i + 1)) 2
  have hS : IsCompact S := (isCompact_iUnion fun i =>
    isCompact_Icc.prod (isCompact_closedBall _ _)).image continuous_halfPoint
  have hg0 : ∀ z, g z ≠ 0 → z ∈ S := by
    intro z hz
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    have h1 := (mul_ne_zero_iff.1 (mul_ne_zero_iff.1 hi).2)
    refine ⟨(z.1 0, z.1 1), mem_iUnion.2 ⟨i, ⟨z.2, ?_⟩, ?_⟩, halfPoint_eta z⟩
    · by_contra h2
      refine h1.1 (ρ.zero_of_le_dist ?_)
      rw [Real.dist_eq, sub_zero]
      exact (not_le.1 h2).le.trans (le_abs_self _)
    · by_contra h2
      exact h1.2 ((χ i).zero_of_le_dist (not_le.1 h2).le)
  have hgsm : ContDiff ℝ ∞ fun p : ℝ × ℝ => ∑ i : Fin k, ((i : ℝ) + 1) * (ρ p.1 * χ i p.2) :=
    ContDiff.sum fun i _ => contDiff_const.mul
      ((ρ.contDiff.comp contDiff_fst).mul ((χ i).contDiff.comp contDiff_snd))
  have hc : ∀ i : Fin 2, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × EuclideanHalfSpace 2 => p.2.1 i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contMDiff.comp ((𝓡∂ 2).contMDiff.comp contMDiff_snd)
  obtain ⟨η, hη, hηs, hη0⟩ : ∃ η : F → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ η ∧
      (∀ j z, η ((κ j).symm z) = g z) ∧ ∀ y, (¬ ∃ j, y ∈ (κ j).source) → η y = 0 :=
    ⟨chartGlue κ (fun _ => g) fun _ => 0, (hκ.contMDiff_chartGlue (J := 𝓘(ℝ, ℝ)) (d := fun _ => 0)
      (g := fun _ _ => g) (fun _ => hgsm.contMDiff.comp ((hc 0).prodMk_space (hc 1)))
      contMDiff_const hS fun _ _ z hz => by_contra fun h => hz (hg0 z h)).comp
        ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id),
      fun j z => hκ.chartGlue_symm _ _ j z, fun y hy => dif_neg hy⟩
  refine ⟨η, hη, fun j i t ht => ?_, fun x hx => ?_⟩
  · rw [hηs, hg i _ _ (by rw [add_sub_cancel_right]; exact (abs_le.2 ht).trans (by norm_num)),
      max_self, ρ.one_of_mem_closedBall (mem_closedBall_self (half_pos hδ).le), mul_one]
  -- points near an end are taken back by a translation
  have hback : ∀ j, ∀ i : Fin k, ∀ x y s, x ∈ Icc (0 : ℝ) 2 → |y - Real.exp (i + 1)| ≤ 2 →
      s ∈ Icc 0 (Real.exp (i + 1)) →
      φ (-s) ((κ j).symm (halfPoint x y)) = (κ j).symm (halfPoint x (y - s)) := by
    intro j i x y s hx hy hs
    have hk : Real.exp (i + 1) ≤ Real.exp k :=
      Real.exp_le_exp.2 (by exact_mod_cast i.2 : (i : ℝ) + 1 ≤ k)
    have h1 := htr j (Real.exp (i + 1)) x _ ⟨(Real.exp_pos _).le, hk⟩ hx hy
    rw [sub_add_cancel] at h1
    rw [← h1, ← hφ.2.2.1, htr j _ x _ ⟨by linarith [hs.2], by linarith [hs.1]⟩ hx hy]
    congr 2
    ring
  by_cases hx' : x ∈ tsupport η
  · have hcl : IsClosed (⋃ j, (κ j).symm '' S) := isClosed_iUnion_of_finite fun j =>
      (hS.image (hκ.contMDiff_symm j).continuous).isClosed
    obtain ⟨j, hj⟩ := mem_iUnion.1 (closure_minimal (fun y hy => by
      by_cases h : ∃ j, y ∈ (κ j).source
      · obtain ⟨j, hj⟩ := h
        rw [mem_support, ← (κ j).left_inv hj, hηs] at hy
        exact mem_iUnion.2 ⟨j, _, hg0 _ hy, (κ j).left_inv hj⟩
      · exact absurd (hη0 y h) hy) hcl hx')
    obtain ⟨_, ⟨⟨d, y⟩, hdy, rfl⟩, rfl⟩ := hj
    obtain ⟨i, hd, hy⟩ := mem_iUnion.1 hdy
    have hy' : |y - Real.exp (i + 1)| < 3 / 2 := by
      by_contra h
      refine hkey (y := d) ?_ j i y ⟨not_lt.1 h, hy⟩ hx
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hd.1]
      exact hd.2.trans_lt hδε
    -- the coordinates near the point
    have hnear : ∀ᶠ w in 𝓝 ((κ j).symm (halfPoint d y)), w ∈ (κ j).source ∧ (κ j w).1 0 ≤ 2 ∧
        |(κ j w).1 1 - Real.exp (i + 1)| ≤ 3 / 2 := by
      have hO : IsOpen {z : EuclideanHalfSpace 2 |
          z.1 0 < 2 ∧ |z.1 1 - Real.exp (i + 1)| < 3 / 2} :=
        (isOpen_lt (by fun_prop) continuous_const).and (isOpen_lt (by fun_prop) continuous_const)
      have h1 := hκ.symm_mem j (halfPoint d y)
      filter_upwards [(κ j).open_source.mem_nhds h1, (κ j).continuousAt h1 (hO.mem_nhds (by
        rw [hκ.apply_symm]
        exact ⟨max_lt (hd.2.trans_lt (by linarith)) two_pos, hy'⟩))] with w h2 h3
      exact ⟨h2, h3.1.le, h3.2.le⟩
    have hpull : ∀ w, w ∈ (κ j).source → (κ j w).1 0 ≤ 2 →
        |(κ j w).1 1 - Real.exp (i + 1)| ≤ 3 / 2 →
        ((i : ℝ) + 1) * ρ ((κ j w).1 0) = η w ∧ φ (-Real.exp (η w)) w ∈ (κ j).source ∧
        (κ j (φ (-Real.exp (η w)) w)).1 0 = (κ j w).1 0 := by
      intro w hw h0 h1
      have h2 : (κ j).symm (halfPoint ((κ j w).1 0) ((κ j w).1 1)) = w := by
        rw [halfPoint_eta, (κ j).left_inv hw]
      have h3 : η w = (i + 1) * ρ ((κ j w).1 0) := by
        rw [← h2, hηs, hg i _ _ h1, max_eq_left (κ j w).2, h2]
      have h4 := hback j i _ _ (Real.exp (η w)) ⟨(κ j w).2, h0⟩ (h1.trans (by norm_num))
        ⟨(Real.exp_pos _).le, Real.exp_le_exp.2 (h3.trans_le
          (mul_le_of_le_one_right (by positivity) ρ.le_one))⟩
      rw [h2] at h4
      rw [h4, hκ.apply_symm, halfPoint_val_zero, max_eq_left (κ j w).2]
      exact ⟨h3.symm, hκ.symm_mem j _, rfl⟩
    obtain ⟨h1, h2, h3⟩ := hnear.self_of_nhds
    refine hφ.injective_mfderiv_pull hη (τ := fun w => ((i : ℝ) + 1) * ρ ((κ j w).1 0)) ?_ ?_
    · have h4 := ((hκ.isSmoothChart j).1.contMDiffAt
        ((κ j).open_source.mem_nhds (hpull _ h1 h2 h3).2.1))
      have h5 : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ fun z : EuclideanHalfSpace 2 =>
          ((i : ℝ) + 1) * ρ (z.1 0) :=
        (contDiff_const.mul (ρ.contDiff.comp
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)).contMDiff.comp (𝓡∂ 2).contMDiff
      exact h5.contMDiffAt.comp _ h4
    · filter_upwards [hnear] with w hw
      obtain ⟨h4, h5, h6⟩ := hpull w hw.1 hw.2.1 hw.2.2
      rw [h6, h4]
  · exact hφ.injective_mfderiv_pull hη (τ := fun _ => 0) contMDiffAt_const
      ((notMem_tsupport_iff_eventuallyEq.1 hx').mono fun y hy => hy.symm)

variable {β : Fin k → Fin r} {n m : ℕ}

/-- Relative links with their ends over the marked points and flat rectangles are links of the
marked surface. -/
theorem IsEndCharts.isMarkedLinkParam_of_isFlatBand [T2Space F] (hκ : IsEndCharts o B κ)
    {b : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}
    (h : IsRelLinkParam ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ (fibreEnds κ β) b a)
    (hf : ∀ j, IsFlatBand (𝓡∂ 2) (a j)) : IsMarkedLinkParam (𝓡∂ 2) B b a := by
  have hsys := h.isBandSystem
  have hB : ∀ i y, (κ i).symm (halfPoint 0 y) ∈ B ↔ y = 0 := fun i y => by
    rw [← hκ.range_eq]
    exact ⟨fun ⟨_, hj⟩ => (hκ.eq_of_symm_eq hj).2.symm, fun hy => ⟨i, by rw [hy]⟩⟩
  have hend : ∀ j t, t = 0 ∨ t = 1 → ∃ (i : Fin k) (ε : ℝ), ε ≠ 0 ∧
      ∀ s ∈ Icc (-1 : ℝ) 1, a j (t, s) = fibreEnds κ β i (ε * s) := by
    intro j t ht
    obtain ⟨i, i', hi⟩ := h.2.2.2.2.2.2.2.1 j
    rcases ht with rfl | rfl
    · exact ⟨i, -1, by norm_num, fun s hs => by rw [(hi s hs).1, neg_one_mul]⟩
    · exact ⟨i', 1, one_ne_zero, fun s hs => by rw [(hi s hs).2, one_mul]⟩
  refine ⟨hsys, fun j => ?_, fun j t ht => ?_, fun j => ⟨fun _ _ => a j,
    HalfPlaneBand.isSmoothBandDeformation_const (fun i => i.elim0) fun _ => hsys.2.1 j,
    fun _ _ => HalfPlaneBand.isBandSystem_single (hsys.2.1 j) (hsys.2.2.1 j)
      (fun p hp q hq hpq => (hsys.2.2.2.1 j j p hp q hq hpq).2) (hsys.2.2.2.2.1 j),
    fun _ _ _ _ _ => rfl, fun _ _ => rfl, hf j⟩⟩
  · rintro ⟨t, s⟩ hp ⟨t', s'⟩ hq (rfl : t = t') ht
    obtain ⟨i, ε, -, hi⟩ := hend j t ht
    rw [hi s hp.2, hi s' hq.2]
    rfl
  · obtain ⟨i, ε, hε, hi⟩ := hend j t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> norm_num
    have hu : ∀ s ∈ Icc (-1 : ℝ) 1, (a j (t, s)).1 ∈ B ↔ s = 0 := fun s hs => by
      rw [hi s hs]
      exact (hB _ _).trans ⟨fun h => (mul_eq_zero.1 h).resolve_left hε, fun h => by simp [h]⟩
    have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
    refine ⟨(t, 0), ⟨⟨ht', h0⟩, rfl, (hu 0 h0).2 rfl⟩, ?_⟩
    rintro ⟨t', s⟩ ⟨hp, rfl, hs⟩
    rw [(hu s hp.2).1 hs]

/-- **Multicurves draw links.**  Every smooth relative multicurve with its ends at the centres of
the framed points after the marked points is the push of a link of the marked surface. -/
theorem IsEndCharts.exists_isFlatlyDrawnBy [T2Space F] (hκ : IsEndCharts o B κ) {C : Set F}
    (hC : Surface.IsSmoothRelMulticurve (levelPoints κ β) C) :
    ∃ L : MarkedLink (𝓡∂ 2) B, IsFlatlyDrawnBy o L C := by
  obtain ⟨K, hK, hflat⟩ := exists_flat_isRelFramingOf hκ hC
  obtain ⟨-, n, m, b, a, hba, rfl, hcore⟩ := id hK
  have hsys := hba.isBandSystem
  obtain ⟨φ, hφ, htr⟩ := hκ.exists_isForwardFlow (Real.exp_pos k)
  -- the framing meets the boundary in the framed points only
  have hPb : ∀ j, ∀ i : Fin k, ∀ y, 1 < |y - Real.exp (i + 1)| → |y - Real.exp (i + 1)| ≤ 2 →
      (κ j).symm (halfPoint 0 y) ∉ Prod.fst '' (bandSet b ∪ arcSet a) := by
    rintro j i y h1 h2 ⟨q, hq, hqy⟩
    have hqb : ((𝓡∂ 2).prod (𝓡∂ 1)).IsBoundaryPoint q := by
      have h3 := isBoundaryPoint_section isIBundleWithZeroSection_fst.isSectioned
        (hκ.isBoundaryPoint j y)
      rwa [← hqy, ← (hflat hq).2] at h3
    obtain ⟨l, t, s, ht, hs, rfl⟩ : ∃ l t s, (t = 0 ∨ t = 1) ∧ s ∈ Icc (-1 : ℝ) 1 ∧
        a l (t, s) = q := by
      rcases hq with ⟨l, t, s, hs, rfl⟩ | ⟨l, t, s, ht0, ht1, hs, rfl⟩
      · exact absurd hqb (((𝓡∂ 2).prod (𝓡∂ 1)).isInteriorPoint_iff_not_isBoundaryPoint _ |>.1
          (hsys.1.2.2.2.2 l t s hs))
      · exact ⟨l, t, s, (hsys.2.2.2.2.1 l (t, s) ⟨⟨ht0, ht1⟩, abs_le.1 hs⟩).1 hqb, abs_le.1 hs, rfl⟩
    obtain ⟨i', s', hs', he⟩ : ∃ i' s', |s'| ≤ 1 ∧ a l (t, s) = levelEnds κ β i' s' := by
      obtain ⟨i₀, i₁, h3⟩ := hba.2.2.2.2.2.2.2.1 l
      rcases ht with rfl | rfl
      · exact ⟨i₀, -s, (abs_neg s).trans_le (abs_le.2 hs), (h3 s hs).1⟩
      · exact ⟨i₁, s, abs_le.2 hs, (h3 s hs).2⟩
    rw [he] at hqy
    obtain ⟨-, h3⟩ := hκ.eq_of_symm_eq hqy
    subst h3
    by_cases hi : i' = i
    · rw [hi, add_sub_cancel_right] at h1
      exact h1.not_ge hs'
    · rw [abs_le] at hs' h2
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with h | h
      · linarith [four_le_exp_sub_exp h]
      · linarith [four_le_exp_sub_exp h]
  obtain ⟨η, hη, hηv, himm⟩ := hκ.exists_heights hφ htr
    (hba.isCompact_union.image continuous_fst).isClosed hPb
  have hβ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, levelPush φ η (fibreEnds κ β i t) = levelEnds κ β i t := by
    intro i t ht
    have h : push φ (fibreEnds κ β i t) = (κ (β i)).symm (halfPoint 0 (t + Real.exp (i + 1))) :=
      htr _ _ _ _ ⟨(Real.exp_pos _).le,
        Real.exp_le_exp.2 (by exact_mod_cast i.2 : (i : ℝ) + 1 ≤ k)⟩ ⟨le_rfl, two_pos.le⟩
        ((abs_le.2 ht).trans one_le_two)
    refine Prod.ext h ?_
    change unitInterval.sigmoid ((i : ℝ) + 1 - η (push φ (fibreEnds κ β i t))) = _
    rw [h, hηv _ _ t ht, sub_self, sigmoid_zero_eq_half]
    rfl
  obtain ⟨g, hg, hgs⟩ := hφ.exists_isRelLinkParam_levelPush hη (isFramedPoints_fibreEnds hκ β)
    (fun _ _ => rfl) hβ hba
  have hgφ : ∀ q ∈ bandSet b ∪ arcSet a, push φ (g q) = q.1 ∧ (g q).2 = η q.1 := fun q hq =>
    (push_eq_of_levelPush_eq (hgs q hq)).imp_right fun h => h (hflat hq).2
  have hset : bandSystemSet (fun i p => g (b i p)) (fun j p => g (a j p)) =
      g '' (bandSet b ∪ arcSet a) := by
    rw [bandSystemSet_eq_bandSet_union_arcSet, image_union, bandSet_comp, arcSet_map]
  have hgr : ∀ x ∈ bandSystemSet (fun i p => g (b i p)) (fun j p => g (a j p)),
      x.2 = η (push φ x) := by
    rw [hset]
    rintro _ ⟨q, hq, rfl⟩
    rw [(hgφ q hq).1]
    exact (hgφ q hq).2
  have hpush := hφ.isBandSystem_push hη hg.isBandSystem hgr
  -- the rectangles are flat
  have hf : ∀ j, IsFlatBand (𝓡∂ 2) fun p => g (a j p) := fun j p hp => by
    let G : F → F := fun y => φ (-Real.exp (η y)) y
    have hG : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G :=
      hφ.1.comp ((Real.contDiff_exp.neg.contMDiff.comp hη).prodMk contMDiff_id)
    have ha : ∀ q ∈ bandRect, a j q ∈ bandSet b ∪ arcSet a := fun q hq =>
      Or.inr ⟨j, q.1, q.2, hq.1.1, hq.1.2, abs_le.2 hq.2, rfl⟩
    have h1 : ∀ q ∈ bandRect, (g (a j q)).1 = (G ∘ fun q => push φ (g (a j q))) q := fun q hq => by
      have h2 : (g (a j q)).2 = η (push φ (g (a j q))) :=
        hgr _ (hset.ge (mem_image_of_mem g (ha q hq)))
      change _ = φ (-Real.exp (η (push φ (g (a j q))))) (push φ (g (a j q)))
      rw [← h2]
      exact (hφ.apply_neg_apply _ _).symm
    have h2 := ((hG.mdifferentiable (by simp) _).hasMFDerivAt.comp_hasMFDerivWithinAt p
      ((hpush.2.1 j).mdifferentiableOn (by simp) p hp).hasMFDerivWithinAt).congr_mono h1 (h1 p hp)
      Subset.rfl
    have h3 : Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) G (push φ (g (a j p)))) :=
      himm _ ⟨_, ha p hp, (hgφ _ (ha p hp)).1.symm⟩
    intro v w hvw
    rw [h2.mfderivWithin (TangleStack.uniqueMDiffOn_bandRect p hp)] at hvw
    exact hpush.2.2.1 j p hp (h3 hvw)
  have hp := hκ.isMarkedLinkParam_of_isFlatBand hg hf
  refine ⟨⟨_, n, m, _, _, hp, rfl⟩, φ, η, n, m, _, _, hφ, hη, hp, rfl, fun j => ?_, hgr, ?_⟩
  · have hB : ∀ i, (κ i).symm (halfPoint 0 0) ∈ B := fun i => hκ.range_eq ▸ mem_range_self i
    obtain ⟨i, i', h⟩ := hg.2.2.2.2.2.2.2.1 j
    obtain ⟨h0, h1⟩ := h 0 (by simp)
    rw [neg_zero] at h0
    exact ⟨(congrArg Prod.fst h0).symm ▸ hB _, (congrArg Prod.fst h1).symm ▸ hB _⟩
  · have h1 : relCoreSet (fun i p => g (b i p)) (fun j p => g (a j p)) = g '' relCoreSet b a :=
      relCoreSet_comp g b a
    have h2 : relCoreSet b a = (fun x => (x, unitInterval.half)) '' C := hcore.symm
    rw [h1, image_image, image_congr fun q hq => (hgφ q (relCoreSet_subset b a hq)).1, h2,
      image_image, image_id']

end MixedLemmas.Skein
