/-
Levels of a piecewise smooth function that cross the simplices.
-/
import Canon.Other.Proofs.Lemmas.Analysis.MorseSard
import Canon.Other.Proofs.Lemmas.Manifold.PL.Face
import Canon.Topology.ThreeManifold.Moise.Proofs.Smoothing.SmoothTriangulation

/-!
# Levels across the simplices

A function that is smooth on each closed simplex of a finite complex has only a null set of
values at which it is critical along an open simplex.  At a point of any other level some direction
of the open simplex at the point raises the function near the point on every simplex there.

## Main results

* `NormalSurfaces.Haken.volume_image_critical_face_eq_zero`
* `NormalSurfaces.Haken.exists_rising_direction`
-/

open Set Filter Topology Metric MeasureTheory
open Geometry (SimplicialComplex)
open Canon Manifold3
open scoped ContDiff

namespace NormalSurfaces.Haken

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {R : SimplicialComplex ℝ E}

/-- Near a point of an open simplex the short segments in its directions stay in the simplex. -/
theorem eventually_add_smul_mem_convexHull {σ : Finset E} {x w : E} (hx : x ∈ openFace σ)
    (hw : w ∈ vectorSpan ℝ (σ : Set E)) :
    ∀ᶠ u in 𝓝 (0 : ℝ), x + u • w ∈ convexHull ℝ (σ : Set E) := by
  induction hw using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hv
    obtain ⟨c, hc, hc1, rfl⟩ := hx
    classical
    have hpos : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ y ∈ σ,
        0 ≤ c y + u * ((if y = a then 1 else 0) - if y = b then 1 else 0) := by
      refine (Filter.eventually_all_finset σ).2 fun y hy => ?_
      exact (Filter.Tendsto.eventually_const_lt (by simpa using hc y hy)
        (ContinuousAt.tendsto (by fun_prop))).mono
        fun u hu => hu.le
    filter_upwards [hpos] with u hu
    refine Finset.mem_convexHull'.2 ⟨_, hu, ?_, ?_⟩
    · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hc1, Finset.mem_coe.1 ha,
        Finset.mem_coe.1 hb]
    · simp [add_smul, sub_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
        Finset.mem_coe.1 ha, Finset.mem_coe.1 hb]
  | zero => simpa using openFace_subset_convexHull σ hx
  | add v v' _ _ hv hv' =>
    have h2 : Tendsto (fun u : ℝ => 2 * u) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_const_mul (2 : ℝ)).tendsto 0
    filter_upwards [h2.eventually hv, h2.eventually hv'] with u hu hu'
    convert (convex_convexHull ℝ _).midpoint_mem hu hu' using 1
    rw [midpoint_eq_smul_add, invOf_eq_inv]
    module
  | smul c v _ hv =>
    have hc : Tendsto (fun u : ℝ => u * c) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_mul_const c).tendsto 0
    exact (hc.eventually hv).mono fun u hu => by rwa [mul_smul] at hu

/-- Along a direction of an open simplex the derivative is that of any smooth extension. -/
theorem deriv_line_eq {F G : E → ℝ} {σ : Finset E} {x w : E} (hx : x ∈ openFace σ)
    (hw : w ∈ vectorSpan ℝ (σ : Set E)) {V : Set E} (hV : V ∈ 𝓝 x)
    (hG : DifferentiableAt ℝ G x) (he : EqOn G F (V ∩ convexHull ℝ (σ : Set E))) :
    deriv (fun u : ℝ => F (x + u • w)) 0 = fderiv ℝ G x w := by
  have hline : HasDerivAt (fun u : ℝ => x + u • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
  have hd : HasDerivAt (fun u : ℝ => G (x + u • w)) (fderiv ℝ G x w) 0 :=
    hG.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  refine (hd.congr_of_eventuallyEq ?_).deriv
  filter_upwards [eventually_add_smul_mem_convexHull hx hw,
    hline.continuousAt.preimage_mem_nhds (show V ∈ 𝓝 (x + (0 : ℝ) • w) by simpa using hV)]
    with u hu hu'
  exact (he ⟨hu', hu⟩).symm

/-- The critical values along an open simplex of a piecewise smooth function form a null set. -/
theorem volume_image_critical_face_eq_zero [FiniteDimensional ℝ E] {F : E → ℝ} {σ : Finset E}
    (hF : ∀ x ∈ convexHull ℝ (σ : Set E), ∃ G : E → ℝ, ∃ V ∈ 𝓝 x,
      (∀ y ∈ V, ContDiffAt ℝ ∞ G y) ∧ EqOn G F (V ∩ convexHull ℝ (σ : Set E))) :
    volume (F '' {x ∈ openFace σ |
      ∀ w ∈ vectorSpan ℝ (σ : Set E), deriv (fun u : ℝ => F (x + u • w)) 0 = 0}) = 0 := by
  refine measure_image_eq_zero_of_locally F fun x hx => ?_
  obtain ⟨G, V, hV, hG, he⟩ := hF x (openFace_subset_convexHull σ hx.1)
  obtain ⟨O, hOV, hO, hxO⟩ := _root_.mem_nhds_iff.1 hV
  refine ⟨O, hO.mem_nhds hxO, ?_⟩
  let P : vectorSpan ℝ (σ : Set E) → E := fun v => x + v
  have hP : ∀ v, HasFDerivAt P (vectorSpan ℝ (σ : Set E)).subtypeL v := fun v =>
    (vectorSpan ℝ (σ : Set E)).subtypeL.hasFDerivAt.const_add x
  have hPs : ContDiff ℝ ∞ P :=
    contDiff_const.add (vectorSpan ℝ (σ : Set E)).subtypeL.contDiff
  refine measure_mono_null ?_ (volume_image_critical_eq_zero (hO.preimage hPs.continuous)
    (f := G ∘ P) fun v hv => ((hG _ (hOV hv)).comp v hPs.contDiffAt).contDiffWithinAt)
  rintro _ ⟨y, ⟨⟨hy, hcrit⟩, hyO⟩, rfl⟩
  have hyx : y - x ∈ vectorSpan ℝ (σ : Set E) := by
    rw [← direction_affineSpan]
    exact AffineSubspace.vsub_mem_direction
      (convexHull_subset_affineSpan _ (openFace_subset_convexHull σ hy))
      (convexHull_subset_affineSpan _ (openFace_subset_convexHull σ hx.1))
  refine ⟨⟨y - x, hyx⟩, ⟨by simpa [P] using hyO, ?_⟩, ?_⟩
  · ext w
    have hGy : DifferentiableAt ℝ G y := (hG y (hOV hyO)).differentiableAt (by simp)
    have hd := (show HasFDerivAt G (fderiv ℝ G y) (P ⟨y - x, hyx⟩) by
      simpa [P] using hGy.hasFDerivAt).comp _ (hP ⟨y - x, hyx⟩)
    rw [hd.fderiv]
    show fderiv ℝ G y w = 0
    rw [← deriv_line_eq hy w.2 (hO.mem_nhds hyO) hGy (he.mono (inter_subset_inter_left _ hOV))]
    exact hcrit w w.2
  · simpa [P] using he ⟨hOV hyO, openFace_subset_convexHull σ hy⟩

/-- At a point of an open simplex where a direction of the simplex raises the function, each
simplex at the point has a differentiable extension of the function that the direction raises
near the point. -/
theorem eventually_rising_extension {F : E → ℝ}
    (hF : ∀ σ ∈ R.faces, ∀ x ∈ convexHull ℝ (σ : Set E), ∃ G : E → ℝ, ∃ V ∈ 𝓝 x,
      (∀ y ∈ V, ContDiffAt ℝ ∞ G y) ∧ EqOn G F (V ∩ convexHull ℝ (σ : Set E)))
    {σ : Finset E} (hσ : σ ∈ R.faces) {x : E} (hx : x ∈ openFace σ) {w : E}
    (hw : w ∈ vectorSpan ℝ (σ : Set E))
    (hpos : 0 < deriv (fun u : ℝ => F (x + u • w)) 0) {s : Finset E} (hs : s ∈ R.faces)
    (hxs : x ∈ convexHull ℝ (s : Set E)) :
    ∃ G : E → ℝ, ∀ᶠ q in 𝓝 ((x, 0) : E × ℝ), q.1 ∈ convexHull ℝ (s : Set E) →
      G (q.1 + q.2 • w) = F (q.1 + q.2 • w) ∧ DifferentiableAt ℝ G (q.1 + q.2 • w) ∧
        0 < fderiv ℝ G (q.1 + q.2 • w) w := by
  classical
  obtain ⟨ε, hε, hεσ⟩ := Metric.eventually_nhds_iff.1 (eventually_add_smul_mem_convexHull hx hw)
  have hσs : convexHull ℝ (σ : Set E) ⊆ convexHull ℝ (s : Set E) :=
    convexHull_subset_of_openFace_mem hσ hs (subset_convexHull ℝ _) hx hxs
  obtain ⟨G, V, hV, hG, he⟩ := hF s hs x hxs
  obtain ⟨O, hOV, hO, hxO⟩ := _root_.mem_nhds_iff.1 hV
  have hGO : ContDiffOn ℝ ∞ G O := fun y hy => (hG y (hOV hy)).contDiffWithinAt
  have hGx : 0 < fderiv ℝ G x w := by
    rwa [deriv_line_eq hx hw (hO.mem_nhds hxO) ((hG x (hOV hxO)).differentiableAt (by simp))
      (fun y hy => he ⟨hOV hy.1, hσs hy.2⟩)] at hpos
  have hev : ∀ᶠ y in 𝓝 x, y ∈ O ∧ 0 < fderiv ℝ G y w :=
    (hO.eventually_mem hxO).and ((((hGO.continuousOn_fderiv_of_isOpen hO (by simp)).continuousAt
      (hO.mem_nhds hxO)).clm_apply continuousAt_const).tendsto.eventually_const_lt hGx)
  obtain ⟨A, hA, hdir⟩ := exists_affineWeights hs
  have hws : w ∈ vectorSpan ℝ (s : Set E) := vectorSpan_mono ℝ (Finset.coe_subset.2
    (SimplicialComplex.subset_of_convexHull_subset hσ hs hσs)) hw
  obtain ⟨hsum, hrep⟩ := hdir w hws
  have hAline : ∀ (p : E) (u : ℝ), A (p + u • w) = A p + u • A.contLinear w := fun p u => by
    rw [add_comm p, ← vadd_eq_add, A.map_vadd, vadd_eq_add, map_smul, add_comm]
  -- a weight that vanishes at the point does not move
  have hfix : ∀ b : s, A x b = 0 → A.contLinear w b = 0 := fun b hb => by
    have h1 := (bary_spec hs (hσs (hεσ (y := ε / 2) (by simp [abs_of_pos hε, hε])))).1 (b : E)
    have h2 := (bary_spec hs (hσs (hεσ (y := -(ε / 2)) (by simp [abs_of_pos hε, hε])))).1 (b : E)
    rw [← hA _ (hσs (hεσ (by simp [abs_of_pos hε, hε])))] at h1
    rw [← hA _ (hσs (hεσ (by simp [abs_of_pos hε, hε])))] at h2
    simp only [hAline, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hb, zero_add] at h1 h2
    nlinarith
  have hnn : ∀ᶠ q in 𝓝 ((x, 0) : E × ℝ), ∀ b : s, A x b ≠ 0 →
      0 ≤ A q.1 b + q.2 * A.contLinear w b := by
    refine eventually_all.2 fun b => ?_
    by_cases hb : A x b = 0
    · exact Eventually.of_forall fun q h => absurd hb h
    have hxb : 0 < A x b :=
      lt_of_le_of_ne (hA x hxs b ▸ (bary_spec hs hxs).1 (b : E)) (Ne.symm hb)
    exact (Filter.Tendsto.eventually_const_lt (f := fun q : E × ℝ =>
      A q.1 b + q.2 * A.contLinear w b) (by simpa using hxb)
      (ContinuousAt.tendsto (by fun_prop))).mono fun q hq _ => hq.le
  have hmove : Tendsto (fun q : E × ℝ => q.1 + q.2 • w) (𝓝 (x, 0)) (𝓝 x) := by
    simpa using (show Continuous fun q : E × ℝ => q.1 + q.2 • w by fun_prop).tendsto (x, 0)
  refine ⟨G, ?_⟩
  filter_upwards [hnn, hmove.eventually hev] with q hq hqO hqs
  refine ⟨he ⟨hOV hqO.1, ?_⟩, (hG _ (hOV hqO.1)).differentiableAt (by simp), hqO.2⟩
  obtain ⟨h0, -, h1, h2⟩ := bary_spec hs hqs
  have hmem : ∀ b : s, 0 ≤ A q.1 b + q.2 * A.contLinear w b := fun b => by
    by_cases hb : A x b = 0
    · simpa [hfix b hb, hA _ hqs b] using h0 (b : E)
    · exact hq b hb
  rw [← Finset.sum_coe_sort] at h1 h2
  simp_rw [← hA _ hqs] at h1 h2
  have hcomb := (convex_convexHull ℝ (s : Set E)).sum_mem (t := Finset.univ)
    (w := fun b : s => A q.1 b + q.2 * A.contLinear w b) (z := fun b : s => (b : E))
    (fun b _ => hmem b)
    (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, h1, hsum, mul_zero, add_zero])
    fun b _ => subset_convexHull ℝ _ b.2
  simp_rw [add_smul, mul_smul] at hcomb
  rwa [Finset.sum_add_distrib, ← Finset.smul_sum, h2, hrep] at hcomb

/-- At a point of an open simplex at which the function is not critical along it, some direction
of the simplex raises the function on every simplex near the point. -/
theorem exists_rising_direction (hR : R.faces.Finite) {F : E → ℝ}
    (hF : ∀ σ ∈ R.faces, ∀ x ∈ convexHull ℝ (σ : Set E), ∃ G : E → ℝ, ∃ V ∈ 𝓝 x,
      (∀ y ∈ V, ContDiffAt ℝ ∞ G y) ∧ EqOn G F (V ∩ convexHull ℝ (σ : Set E)))
    {σ : Finset E} (hσ : σ ∈ R.faces) {x : E} (hx : x ∈ openFace σ)
    (hreg : ∃ w ∈ vectorSpan ℝ (σ : Set E), deriv (fun u : ℝ => F (x + u • w)) 0 ≠ 0) :
    ∃ w ∈ vectorSpan ℝ (σ : Set E), w ≠ 0 ∧ ∃ ρ > 0, ∃ δ > 0,
      (∀ u ∈ Icc (-δ) δ, x + u • w ∈ convexHull ℝ (σ : Set E)) ∧
      ∀ p ∈ ball x ρ ∩ R.space, StrictMonoOn (fun u : ℝ => F (p + u • w)) (Icc (-δ) δ) := by
  classical
  have hxσ := openFace_subset_convexHull σ hx
  -- a direction with positive derivative
  obtain ⟨w, hw, hpos⟩ :
      ∃ w ∈ vectorSpan ℝ (σ : Set E), 0 < deriv (fun u : ℝ => F (x + u • w)) 0 := by
    obtain ⟨w, hw, h⟩ := hreg
    rcases h.lt_or_gt with h | h
    · obtain ⟨G, V, hV, hG, he⟩ := hF σ hσ x hxσ
      have hGx := (hG x (mem_of_mem_nhds hV)).differentiableAt (n := ∞) (by simp)
      refine ⟨-w, neg_mem hw, ?_⟩
      rw [deriv_line_eq hx (neg_mem hw) hV hGx he, map_neg, neg_pos]
      rwa [deriv_line_eq hx hw hV hGx he] at h
    · exact ⟨w, hw, h⟩
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hpos
  obtain ⟨ε, hε, hεσ⟩ := Metric.eventually_nhds_iff.1 (eventually_add_smul_mem_convexHull hx hw)
  choose! G hG using fun s hs hxs =>
    eventually_rising_extension hF hσ hx hw hpos (s := s) hs hxs
  -- no other simplex comes near the point
  set S := {s ∈ R.faces | x ∈ convexHull ℝ (s : Set E)}
  have hfar : ∀ᶠ p in 𝓝 x, ∀ s ∈ R.faces, p ∈ convexHull ℝ (s : Set E) → s ∈ S := by
    refine hR.eventually_all.2 fun s hs => ?_
    by_cases hxs : x ∈ convexHull ℝ (s : Set E)
    · exact Eventually.of_forall fun p _ => ⟨hs, hxs⟩
    · exact ((s.finite_toSet.isClosed_convexHull ℝ).isOpen_compl.eventually_mem hxs).mono
        fun p hp hps => absurd hps hp
  obtain ⟨r, hr, hrS⟩ := Metric.eventually_nhds_iff.1
    ((hR.subset (sep_subset _ _) : S.Finite).eventually_all.2 fun s hs => hG s hs.1 hs.2)
  obtain ⟨r', hr', hrfar⟩ := Metric.eventually_nhds_iff.1 hfar
  refine ⟨w, hw, hw0, min r r', lt_min hr hr', min (r / 2) (ε / 2), by positivity,
    fun u hu => hεσ ?_, fun p ⟨hp, hpR⟩ => ?_⟩
  · rw [dist_zero_right, Real.norm_eq_abs]
    calc |u| ≤ min (r / 2) (ε / 2) := abs_le.2 hu
      _ < ε := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨s, hs, hps⟩ := SimplicialComplex.mem_space_iff.1 hpR
  have hsS := hrfar (lt_of_lt_of_le hp (min_le_right _ _)) s hs hps
  have hline : ∀ u ∈ Icc (-min (r / 2) (ε / 2)) (min (r / 2) (ε / 2)),
      G s (p + u • w) = F (p + u • w) ∧ DifferentiableAt ℝ (G s) (p + u • w) ∧
        0 < fderiv ℝ (G s) (p + u • w) w := fun u hu => by
    refine hrS (y := (p, u)) ?_ s hsS hps
    rw [Prod.dist_eq, max_lt_iff, dist_zero_right, Real.norm_eq_abs]
    exact ⟨lt_of_lt_of_le hp (min_le_left _ _),
      ((abs_le.2 hu).trans (min_le_left _ _)).trans_lt (by linarith)⟩
  have hderiv : ∀ u ∈ Icc (-min (r / 2) (ε / 2)) (min (r / 2) (ε / 2)),
      HasDerivAt (fun u : ℝ => G s (p + u • w)) (fderiv ℝ (G s) (p + u • w) w) u := fun u hu =>
    (hline u hu).2.1.hasFDerivAt.comp_hasDerivAt u
      (by simpa using ((hasDerivAt_id u).smul_const w).const_add p)
  refine (strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun u hu => (hderiv u hu).continuousAt.continuousWithinAt) fun u hu => ?_).congr
      fun u hu => (hline u hu).1
  rw [(hderiv u (interior_subset hu)).deriv]
  exact (hline u (interior_subset hu)).2.2

end NormalSurfaces.Haken
