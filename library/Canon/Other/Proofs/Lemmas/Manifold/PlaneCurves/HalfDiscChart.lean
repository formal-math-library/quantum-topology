import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.HalfDiscSigns
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DiscRims
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.BigonRim

/-!
# Half disc coordinates about a disc cut out by two functions

A disc of the plane is cut out there by `0 ≤ H` and `C ≤ 0`, two functions that are regular and
independent at their zeros, and it meets the zeros of `C` in a connected set and meets those of
`H`. Then the plane has coordinates near the disc in which it is the upper half disc, `H` has the
sign of the imaginary part and, above, `C` that of the distance from the origin less one.

Route: the disc is a bigon of the two zero sets that can be pushed, so it has lens coordinates.

## Main results

* `Canon.PlaneCurves.exists_halfDiscChart`
-/

noncomputable section

open Complex Set Filter Function Metric Topology
open scoped ContDiff

namespace Canon.PlaneCurves

/-- **Half disc coordinates.** -/
theorem exists_halfDiscChart {C H : ℂ → ℝ} (hC : ContDiff ℝ ∞ C) (hH : ContDiff ℝ ∞ H)
    {d : ℂ → ℂ} (hd : IsDiscMap d)
    (hside : ∀ w ∈ d '' closedBall 0 1, 0 ≤ H w ∧ C w ≤ 0)
    (hloc : ∀ w ∈ d '' closedBall 0 1, ∀ᶠ v in 𝓝 w, 0 ≤ H v → C v ≤ 0 → v ∈ d '' closedBall 0 1)
    (hCreg : ∀ w, C w = 0 → fderiv ℝ C w ≠ 0) (hHreg : ∀ w, H w = 0 → fderiv ℝ H w ≠ 0)
    (hcross : ∀ w, C w = 0 → H w = 0 → Surjective (fderiv ℝ (fun z => (C z, H z)) w))
    (hconn : IsPreconnected (d '' closedBall 0 1 ∩ {w | C w = 0}))
    (htop : (d '' closedBall 0 1 ∩ {w | C w = 0}).Nonempty)
    (hbot : (d '' closedBall 0 1 ∩ {w | H w = 0}).Nonempty) :
    ∃ (e : OpenPartialHomeomorph ℂ ℂ) (V : Set ℂ), ContDiffOn ℝ ∞ e e.source ∧
      ContDiffOn ℝ ∞ e.symm e.target ∧ IsOpen V ∧ upperHalfBall ⊆ V ∧ V ⊆ e.source ∧
      e '' upperHalfBall = d '' closedBall 0 1 ∧
      ∀ z ∈ V, ((0 < H (e z) ↔ 0 < z.im) ∧ (H (e z) = 0 ↔ z.im = 0)) ∧
        (0 ≤ z.im → (0 < C (e z) ↔ 1 < ‖z‖) ∧ (C (e z) = 0 ↔ ‖z‖ = 1)) := by
  set K := d '' closedBall 0 1
  -- the rim
  have hball : ∀ w ∈ d '' ball 0 1, 0 < H w ∧ C w < 0 := fun w hw => by
    have hopen := (hd.isOpen_image_ball hasPlaneCharts_plane).mem_nhds hw
    have hwD := hside _ (image_mono ball_subset_closedBall hw)
    refine ⟨hwD.1.lt_of_ne' fun h => hHreg w h (IsLocalMin.fderiv_eq_zero ?_),
      hwD.2.lt_of_ne fun h => hCreg w h (IsLocalMax.fderiv_eq_zero ?_)⟩
    · filter_upwards [hopen] with v hv
      exact le_of_eq_of_le h (hside _ (image_mono ball_subset_closedBall hv)).1
    · filter_upwards [hopen] with v hv
      exact le_of_le_of_eq (hside _ (image_mono ball_subset_closedBall hv)).2 h.symm
  have hrim : ∀ w ∈ K, w ∈ d '' sphere 0 1 ↔ C w = 0 ∨ H w = 0 := fun w hw => by
    refine ⟨fun ⟨z, hz, hzw⟩ => ?_, fun h => ?_⟩
    · by_contra! h
      have hwD := hside _ hw
      have hint : w ∈ interior K := mem_interior_iff_mem_nhds.2 (by
        filter_upwards [hloc w hw,
          (hH.continuous.tendsto w).eventually_const_lt (hwD.1.lt_of_ne' h.2),
          (hC.continuous.tendsto w).eventually_lt_const (hwD.2.lt_of_ne h.1)] with v hv h1 h2
        exact hv h1.le h2.le)
      obtain ⟨z', hz', hz'w⟩ := hd.interior_image_subset hasPlaneCharts_plane hint
      exact disjoint_left.1 sphere_disjoint_ball hz
        (hd.injOn (ball_subset_closedBall hz') (sphere_subset_closedBall hz) (hz'w.trans hzw.symm) ▸
          hz')
    · obtain ⟨z, hz, rfl⟩ := hw
      rw [← ball_union_sphere] at hz
      refine mem_image_of_mem d (hz.resolve_left fun hzb => ?_)
      obtain ⟨h1, h2⟩ := hball _ (mem_image_of_mem d hzb)
      exact h.elim h2.ne h1.ne'
  have hrimK : d '' sphere 0 1 ⊆ K := image_mono sphere_subset_closedBall
  have hcl : ∀ w ∈ C ⁻¹' {0} ∩ H ⁻¹' {0} ∩ d '' sphere 0 1,
      w ∈ closure (d '' sphere 0 1 \ C ⁻¹' {0}) ∧
        w ∈ closure (d '' sphere 0 1 \ H ⁻¹' {0}) := by
    rintro w ⟨⟨h1 : C w = 0, h2 : H w = 0⟩, hw⟩
    have hmap : map (fun z => (C z, H z)) (𝓝 w) = 𝓝 ((0 : ℝ), (0 : ℝ)) := by
      rw [((hC.prodMk hH).contDiffAt.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj
        (LinearMap.range_eq_top.2 (hcross w h1 h2)), h1, h2]
    have hget : ∀ {a b : ℝ}, a ≤ 0 → 0 ≤ b → a = 0 ∨ b = 0 → ∀ U ∈ 𝓝 w, ∀ᶠ r in 𝓝 (0 : ℝ),
        0 < r → ∃ v ∈ U ∩ d '' sphere 0 1, C v = r * a ∧ H v = r * b :=
      fun {a b} ha hb hab U hU => by
        have himg : (fun z => (C z, H z)) '' (U ∩ {v | 0 ≤ H v → C v ≤ 0 → v ∈ K}) ∈
            𝓝 ((0 : ℝ), (0 : ℝ)) :=
          hmap ▸ image_mem_map (inter_mem hU (hloc w (hrimK hw)))
        filter_upwards [((by fun_prop : Continuous fun r : ℝ => (r * a, r * b)).tendsto' 0 _
          (by simp)).eventually himg] with r ⟨v, ⟨hvU, hvK⟩, hv⟩ hr
        obtain ⟨e1, e2⟩ := Prod.ext_iff.1 hv
        refine ⟨v, ⟨hvU, (hrim v (hvK (le_of_le_of_eq (mul_nonneg hr.le hb) e2.symm)
          (le_of_eq_of_le e1 (mul_nonpos_of_nonneg_of_nonpos hr.le ha)))).2 ?_⟩, e1, e2⟩
        exact hab.imp (fun h => e1.trans (by simp [h])) fun h => e2.trans (by simp [h])
    constructor <;> refine mem_closure_iff_nhds.2 fun U hU => ?_
    · obtain ⟨r, hr, hr'⟩ := ((hget (a := -1) (b := 0) (by norm_num) le_rfl (.inr rfl) U
        hU).filter_mono
        (nhdsWithin_le_nhds (s := Ioi 0)) |>.and self_mem_nhdsWithin).exists
      obtain ⟨v, ⟨hvU, hvS⟩, e1, -⟩ := hr hr'
      exact ⟨v, hvU, hvS, fun h : C v = 0 => by linarith [e1.symm.trans h, hr']⟩
    · obtain ⟨r, hr, hr'⟩ := ((hget (a := 0) (b := 1) le_rfl zero_le_one (.inl rfl) U
        hU).filter_mono
        (nhdsWithin_le_nhds (s := Ioi 0)) |>.and self_mem_nhdsWithin).exists
      obtain ⟨v, ⟨hvU, hvS⟩, -, e2⟩ := hr hr'
      exact ⟨v, hvU, hvS, fun h : H v = 0 => by linarith [e2.symm.trans h, hr']⟩
  have htopeq : C ⁻¹' {0} ∩ d '' sphere 0 1 = K ∩ {w | C w = 0} :=
    Subset.antisymm (fun w hw => ⟨hrimK hw.2, hw.1⟩)
      fun w hw => ⟨hw.2, (hrim w hw.1).2 (.inl hw.2)⟩
  obtain ⟨g, hg, hgK, hgball, hgcorner⟩ := Sutured.exists_isBigon_of_rim hd
    (isClosed_singleton.preimage hC.continuous) (isClosed_singleton.preimage hH.continuous)
    (fun w hw => (hrim w (hrimK hw)).1 hw)
    (htopeq ▸ hconn) (htopeq ▸ htop) (fun hsub => by
      obtain ⟨w, hw, hx0⟩ := hbot
      have hwS := (hrim w hw).2 (.inr hx0)
      obtain ⟨v, hv⟩ := closure_nonempty_iff.1 ⟨w, (hcl w ⟨⟨hsub hwS, hx0⟩, hwS⟩).1⟩
      exact hv.2 (hsub hv.1)) hcl
  have hgcb : ∀ {z}, ‖z‖ ≤ 1 → z ∈ closedBall (0 : ℂ) 1 := fun h => mem_closedBall_zero_iff.2 h
  have hP : IsPushBigon (C ⁻¹' {0}) (H ⁻¹' {0}) g :=
    { isBigon := hg
      isClosed_left := isClosed_singleton.preimage hC.continuous
      isClosed_right := isClosed_singleton.preimage hH.continuous
      regular_left := fun x hx => ⟨C, univ, isOpen_univ, mem_univ _, hC.contDiffOn, by simp,
        hCreg x hx⟩
      regular_right := fun x hx => ⟨H, univ, isOpen_univ, mem_univ _, hH.contDiffOn, by simp,
        hHreg x hx⟩
      crosses := fun z hz => by
        have hzn : ‖z‖ = 1 ∧ z.im = 0 := by rcases hz with rfl | rfl <;> simp
        exact ⟨C, H, univ, isOpen_univ, mem_univ _, hC.contDiffOn, hH.contDiffOn, by simp,
          by simp, hcross _ (hg.upper ⟨hzn.1, hzn.2.ge⟩) (hg.lower ⟨hzn.1, hzn.2.le⟩)⟩
      lower_notMem := fun z hz hi h => by
        rcases hgcorner z hz h (hg.lower ⟨hz, hi.le⟩) with rfl | rfl <;> simp at hi
      notMem_closure := fun z _ => by
        have hE : C ⁻¹' {0} ∩ g '' ball 0 1 = ∅ := by
          refine eq_empty_of_forall_notMem fun v ⟨h0, hv⟩ => ?_
          exact (hball v (hgball ▸ hv)).2.ne h0
        simp [hE] }
  obtain ⟨e, he, he', -, hHe, heH, heseg, hesemi, -, heB, hax, heA⟩ :=
    hP.exists_lensChart isOpen_univ (subset_univ _)
  have heK : ∀ z ∈ upperHalfBall, e z ∈ K := fun z hz =>
    hgK.subset (heH.subset (mem_image_of_mem e hz))
  have hreg : ∀ {F : ℂ → ℝ}, ContDiff ℝ ∞ F → ∀ z ∈ e.source, fderiv ℝ F (e z) ≠ 0 →
      fderiv ℝ (F ∘ e) z ≠ 0 := fun {F} hF z hz hne h => hne (by
    have hzt := e.open_target.mem_nhds (e.map_source hz)
    have h2 : HasFDerivAt (F ∘ e ∘ e.symm) (0 : ℂ →L[ℝ] ℝ) (e z) := by
      have h3 : HasFDerivAt (F ∘ e) (0 : ℂ →L[ℝ] ℝ) (e.symm (e z)) := by
        rw [e.left_inv hz, ← h]
        exact ((hF.differentiable (by simp) _).comp z
          ((he.contDiffAt (e.open_source.mem_nhds hz)).differentiableAt (by simp))).hasFDerivAt
      have h4 := h3.comp (e z) ((he'.contDiffAt hzt).differentiableAt (by simp)).hasFDerivAt
      rw [ContinuousLinearMap.zero_comp] at h4
      exact h4
    exact (h2.congr_of_eventuallyEq (eventually_of_mem hzt fun p hp =>
      (congrArg F (e.right_inv hp)).symm)).fderiv)
  have hsemi : ∀ z ∈ upperSemicircle, C (e z) = 0 := fun z hz => by
    obtain ⟨y, hy, hye⟩ := hesemi.subset (mem_image_of_mem e hz)
    exact hye ▸ hg.upper hy
  obtain ⟨δ, hδ, hδS, hsigns⟩ := exists_thickening_signs e.open_source hHe
    (H := H ∘ e) (C := C ∘ e) (hH.comp_contDiffOn he) (hC.comp_contDiffOn he)
    (fun z hz => by
      have hzs : z ∈ e.source := hHe (by
        obtain ⟨hi, hr⟩ := mem_unitSegment.1 hz
        exact ⟨hgcb (by rw [← Complex.abs_re_eq_norm.2 hi]; exact abs_le.2 hr), hi.ge⟩)
      exact hreg hH z hzs (hHreg _ (hax z hzs (mem_unitSegment.1 hz).1)))
    (by
      have hI : Complex.I ∈ upperSemicircle := ⟨Complex.norm_I, by simp⟩
      exact hreg hC _ (hHe ⟨hgcb hI.1.le, hI.2⟩) (hCreg _ (hsemi _ hI)))
    (fun z hz => by
      refine ⟨(hside _ (heK z hz)).1, (hside _ (heK z hz)).2, fun (h0 : H (e z) = 0) => ?_,
        fun (h0 : C (e z) = 0) => ?_⟩
      · obtain ⟨u, hu, hue⟩ := hgK.superset (heK z hz)
        have hu1 : ‖u‖ = 1 := by
          refine (mem_closedBall_zero_iff.1 hu).antisymm (not_lt.1 fun hlt => ?_)
          exact (hball _ (hgball ▸ hue ▸ mem_image_of_mem g (mem_ball_zero_iff.2 hlt))).1.ne' h0
        have hlow : u.im ≤ 0 := by
          by_contra! hi
          rcases hgcorner u hu1 (hg.upper ⟨hu1, hi.le⟩) (show H (g u) = 0 by rw [hue, h0])
            with rfl | rfl <;> simp at hi
        obtain ⟨y, hy, hye⟩ := heseg.superset (mem_image_of_mem g ⟨hu1, hlow⟩)
        have hy' := mem_unitSegment.1 hy
        rw [← e.injOn (hHe ⟨hgcb (by rw [← Complex.abs_re_eq_norm.2 hy'.1]; exact abs_le.2 hy'.2),
          hy'.1.ge⟩) (hHe hz) (hye.trans hue)]
        exact hy'.1
      · obtain ⟨u, hu, hue⟩ := hgK.superset (heK z hz)
        have hu1 : ‖u‖ = 1 := by
          refine (mem_closedBall_zero_iff.1 hu).antisymm (not_lt.1 fun hlt => ?_)
          exact (hball _ (hgball ▸ hue ▸ mem_image_of_mem g (mem_ball_zero_iff.2 hlt))).2.ne h0
        have hupper : 0 ≤ u.im := by
          by_contra! hi
          rcases hgcorner u hu1 (show C (g u) = 0 by rw [hue, h0]) (hg.lower ⟨hu1, hi.le⟩)
            with rfl | rfl <;> simp at hi
        obtain ⟨y, hy, hye⟩ := hesemi.superset (mem_image_of_mem g ⟨hu1, hupper⟩)
        rw [← e.injOn (hHe ⟨hgcb hy.1.le, hy.2⟩) (hHe hz) (hye.trans hue)]
        exact hy.1)
    hsemi hax heA
  exact ⟨e, thickening δ upperHalfBall, he, he', isOpen_thickening, self_subset_thickening hδ _,
    hδS, heH.trans hgK, hsigns⟩

end Canon.PlaneCurves

end
