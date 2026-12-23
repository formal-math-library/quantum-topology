import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Analysis.Complex.Basic

/-!
# The side of a half disc along its arc

Let a closed disc be embedded in a surface with boundary so that the lower half of its boundary
circle lies in the boundary of the surface, and let a strip have the upper half of the circle as its
middle line, its two short ends in the boundary and the rest in the interior. Then one of the two
halves of the strip meets the disc only in the middle line: invariance of domain, in the surface
and, after reflection, in the half plane.

* `HalfDiscSide.exists_side_notMem`: that half of the strip.
-/

open Set Metric Function Topology Filter
open scoped Manifold

noncomputable section

namespace HalfDiscSide

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

/-- An injective continuous plane domain has open image in a surface and lies in its interior. -/
theorem isOpen_image_and_subset_interior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = 2) {γ : E → X} {U : Set E} (hU : IsOpen U)
    (hc : ContinuousOn γ U) (hi : InjOn γ U) :
    IsOpen (γ '' U) ∧ γ '' U ⊆ (𝓡∂ 2).interior X := by
  have key : ∀ p ∈ U, γ '' U ∈ 𝓝 (γ p) ∧ (𝓡∂ 2).IsInteriorPoint (γ p) := by
    intro p hp
    set e := extChartAt (𝓡∂ 2) (γ p)
    set V : Set E := U ∩ γ ⁻¹' e.source
    have hV : IsOpen V := hc.isOpen_inter_preimage hU (isOpen_extChartAt_source _)
    have hW : IsOpen ((fun v => e (γ v)) '' V) :=
      Brouwer.isOpen_image_of_injOn_of_finrank_eq (hE.trans finrank_euclideanSpace_fin.symm) hV
        ((continuousOn_extChartAt _).comp (hc.mono inter_subset_left) fun v hv => hv.2)
        fun v hv w hw h => hi hv.1 hw.1 (e.injOn hv.2 hw.2 h)
    have hsub : (fun v => e (γ v)) '' V ⊆ range (𝓡∂ 2) := by
      rintro _ ⟨v, hv, rfl⟩
      exact extChartAt_target_subset_range _ (e.map_source hv.2)
    refine ⟨mem_of_superset (((continuousOn_extChartAt (γ p)).isOpen_inter_preimage
      (isOpen_extChartAt_source _) hW).mem_nhds
        ⟨mem_extChartAt_source _, p, ⟨hp, mem_extChartAt_source _⟩, rfl⟩) ?_,
      ModelWithCorners.isInteriorPoint_iff.2 (mem_interior.2
        ⟨_, ?_, hW, p, ⟨hp, mem_extChartAt_source _⟩, rfl⟩)⟩
    · rintro y ⟨hy, v, hv, hvy⟩
      exact ⟨v, hv.1, e.injOn hv.2 hy hvy⟩
    · rintro _ ⟨v, hv, rfl⟩
      exact e.map_source hv.2
  exact ⟨isOpen_iff_mem_nhds.2 fun y ⟨p, hp, hy⟩ => hy ▸ (key p hp).1,
    fun y ⟨p, hp, hy⟩ => hy ▸ (key p hp).2⟩

/-- A map of the closed disc is open at a point of the circle that has, with the circle near it,
values in the boundary, when it is injective and sends the open disc to the interior. -/
theorem image_closedBall_mem_nhds [IsManifold (𝓡∂ 2) 1 X] {F : ℂ → X}
    (hc : ContinuousOn F (closedBall 0 1)) (hi : InjOn F (closedBall 0 1)) {w : ℂ}
    (hw : ‖w‖ = 1) {O : Set ℂ} (hO : IsOpen O) (hwO : w ∈ O)
    (hb : ∀ z ∈ O, ‖z‖ = 1 → (𝓡∂ 2).IsBoundaryPoint (F z)) :
    F '' closedBall 0 1 ∈ 𝓝 (F w) := by
  classical
  have hint : ∀ z : ℂ, ‖z‖ < 1 → (𝓡∂ 2).IsInteriorPoint (F z) := fun z hz =>
    (isOpen_image_and_subset_interior Complex.finrank_real_complex isOpen_ball
      (hc.mono ball_subset_closedBall) (hi.mono ball_subset_closedBall)).2
      (mem_image_of_mem F (mem_ball_zero_iff.2 hz))
  set x := F w
  set e := extChartAt (𝓡∂ 2) x with he
  -- the first coordinate tells interior from boundary
  have hnn : ∀ y ∈ e.source, 0 ≤ e y 0 := fun y hy => by
    have := extChartAt_target_subset_range (I := 𝓡∂ 2) x (e.map_source hy)
    rwa [range_modelWithCornersEuclideanHalfSpace] at this
  have hzero : ∀ y ∈ e.source, ((𝓡∂ 2).IsBoundaryPoint y ↔ e y 0 = 0) := by
    intro y hy
    have hy' : y ∈ (chartAt (EuclideanHalfSpace 2) x).source := by
      rwa [he, extChartAt_source] at hy
    rw [(𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint, not_iff_comm, (𝓡∂ 2).isInteriorPoint_iff_of_mem_atlas (n := 1) one_ne_zero
      (chart_mem_atlas _ x) hy']
    constructor
    · intro hne
      have hpos : 0 < e y 0 := lt_of_le_of_ne (hnn y hy) (Ne.symm hne)
      refine mem_interior_iff_mem_nhds.2 ?_
      have h1 : e.target ∈ 𝓝[range (𝓡∂ 2)] (e y) :=
        extChartAt_target_mem_nhdsWithin_of_mem (e.map_source hy)
      have h2 : range (𝓡∂ 2) ∈ 𝓝 (e y) := by
        rw [← mem_interior_iff_mem_nhds, interior_range_modelWithCornersEuclideanHalfSpace]
        exact hpos
      rw [nhdsWithin_eq_nhds.2 h2] at h1
      exact h1
    · intro hmem h0
      have h3 := interior_mono ((chartAt (EuclideanHalfSpace 2) x).extend_target_subset_range) hmem
      rw [interior_range_modelWithCornersEuclideanHalfSpace] at h3
      exact lt_irrefl (0 : ℝ) (lt_of_lt_of_eq h3 h0)
  -- reflection in the boundary line and inversion in the circle
  set R : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun v => v - (2 * v 0) •
      EuclideanSpace.single 0 (1 : ℝ) with hR
  have hR0 : ∀ v : EuclideanSpace ℝ (Fin 2), R v 0 = -(v 0) := fun v => by simp [hR]; ring
  have hRfix : ∀ v : EuclideanSpace ℝ (Fin 2), v 0 = 0 → R v = v := fun v hv => by simp [hR, hv]
  have hRi : Injective R := LeftInverse.injective (g := R) fun v => by
    ext i
    fin_cases i <;> simp [hR]; ring
  have hRc : Continuous R := by simp only [hR]; fun_prop
  set J : ℂ → ℂ := fun z => (‖z‖ ^ 2)⁻¹ • z with hJ
  have hJn : ∀ z : ℂ, ‖J z‖ = ‖z‖⁻¹ := fun z => by
    rcases eq_or_ne z 0 with rfl | hz
    · simp [hJ]
    · have := norm_ne_zero_iff.2 hz
      simp [hJ]
      field_simp
  have hJJ : ∀ z : ℂ, J (J z) = z := fun z => by
    rcases eq_or_ne z 0 with rfl | hz
    · simp [hJ]
    · have h0 := norm_ne_zero_iff.2 hz
      show (‖J z‖ ^ 2)⁻¹ • ((‖z‖ ^ 2)⁻¹ • z) = z
      rw [hJn, smul_smul]
      field_simp
      simp
  have hJfix : ∀ z : ℂ, ‖z‖ = 1 → J z = z := fun z hz => by simp [hJ, hz]
  have hJc : ContinuousOn J {0}ᶜ := by
    refine ContinuousOn.smul (ContinuousOn.inv₀
      ((continuous_norm.pow 2).continuousOn) fun z hz => ?_) continuousOn_id
    exact pow_ne_zero _ (norm_ne_zero_iff.2 hz)
  -- a small neighbourhood of the point
  obtain ⟨r, hr, hrsub⟩ : ∃ r > 0, ∀ z ∈ closedBall (0 : ℂ) 1, dist z w < r →
      F z ∈ e.source ∧ z ∈ O := by
    have h1 : F ⁻¹' e.source ∩ O ∈ 𝓝[closedBall 0 1] w :=
      inter_mem ((hc w (mem_closedBall_zero_iff.2 hw.le)).preimage_mem_nhdsWithin
        (extChartAt_source_mem_nhds x)) (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hwO))
    obtain ⟨r, hr, h⟩ := Metric.mem_nhdsWithin_iff.1 h1
    exact ⟨r, hr, fun z hz hd => h ⟨hd, hz⟩⟩
  set U : Set ℂ := ball w r ∩ {z | z ≠ 0 ∧ dist (J z) w < r}
  have hU : IsOpen U := isOpen_ball.inter
    (hJc.isOpen_inter_preimage isOpen_compl_singleton isOpen_ball)
  have hwU : w ∈ U := ⟨mem_ball_self hr, fun h0 => by simp [h0] at hw, by
    rwa [hJfix w hw, dist_self]⟩
  have hin : ∀ z ∈ U, ‖z‖ ≤ 1 → F z ∈ e.source ∧ z ∈ O := fun z hz hle =>
    hrsub z (mem_closedBall_zero_iff.2 hle) hz.1
  have hout : ∀ z ∈ U, 1 ≤ ‖z‖ →
      J z ∈ closedBall (0 : ℂ) 1 ∧ F (J z) ∈ e.source := fun z hz hle => by
    have h1 : J z ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, hJn]
      exact inv_le_one_of_one_le₀ hle
    exact ⟨h1, (hrsub _ h1 hz.2.2).1⟩
  set G : ℂ → EuclideanSpace ℝ (Fin 2) := fun z => if ‖z‖ ≤ 1 then e (F z) else R (e (F (J z)))
  have hneg : ∀ z ∈ U, 1 < ‖z‖ → G z 0 < 0 := fun z hz hlt => by
    obtain ⟨hz1, hz2⟩ := hout z hz hlt.le
    have hl : ‖J z‖ < 1 := by rw [hJn]; exact inv_lt_one_of_one_lt₀ hlt
    simp only [G, if_neg hlt.not_ge, hR0, neg_lt_zero]
    refine lt_of_le_of_ne (hnn _ hz2) fun h0 => ?_
    exact (𝓡∂ 2).disjoint_interior_boundary.le_bot ⟨hint _ hl, (hzero _ hz2).2 h0.symm⟩
  have hGc : ContinuousOn G U := by
    refine ContinuousOn.if (fun z hz => ?_) ?_ ?_
    · have h1 : ‖z‖ = 1 := frontier_le_subset_eq continuous_norm continuous_const hz.2
      obtain ⟨hs, hzO⟩ := hin z hz.1 h1.le
      rw [hJfix z h1, hRfix _ ((hzero _ hs).1 (hb z hzO h1))]
    · rw [(isClosed_le continuous_norm continuous_const).closure_eq]
      refine (continuousOn_extChartAt x).comp (hc.mono fun z hz => ?_) fun z hz => ?_
      · exact mem_closedBall_zero_iff.2 hz.2
      · exact (hin z hz.1 hz.2).1
    · have hge : ∀ z ∈ U ∩ closure {z : ℂ | ¬‖z‖ ≤ 1}, 1 ≤ ‖z‖ := fun z hz =>
        closure_lt_subset_le continuous_const continuous_norm
          (by simpa only [not_le] using hz.2)
      refine hRc.comp_continuousOn ((continuousOn_extChartAt x).comp
        (hc.comp (hJc.mono fun z hz => hz.1.2.1) fun z hz => ?_) fun z hz => ?_)
      · exact (hout z hz.1 (hge z hz)).1
      · exact (hout z hz.1 (hge z hz)).2
  have hGi : InjOn G U := by
    intro a ha b hb' hab
    have hnn' : ∀ z ∈ U, ‖z‖ ≤ 1 → 0 ≤ G z 0 := fun z hz hle => by
      simp only [G, if_pos hle]
      exact hnn _ (hin z hz hle).1
    rcases le_or_gt ‖a‖ 1 with ha1 | ha1 <;> rcases le_or_gt ‖b‖ 1 with hb1 | hb1
    · simp only [G, if_pos ha1, if_pos hb1] at hab
      exact hi (mem_closedBall_zero_iff.2 ha1) (mem_closedBall_zero_iff.2 hb1)
        (e.injOn (hin a ha ha1).1 (hin b hb' hb1).1 hab)
    · exact absurd (hab ▸ hnn' a ha ha1) (hneg b hb' hb1).not_ge
    · exact absurd (hab ▸ hneg a ha ha1) (hnn' b hb' hb1).not_gt
    · simp only [G, if_neg ha1.not_ge, if_neg hb1.not_ge] at hab
      obtain ⟨ha2, ha3⟩ := hout a ha ha1.le
      obtain ⟨hb2, hb3⟩ := hout b hb' hb1.le
      exact LeftInverse.injective (g := J) hJJ (hi ha2 hb2 (e.injOn ha3 hb3 (hRi hab)))
  have hopen : IsOpen (G '' U) := Brouwer.isOpen_image_of_injOn_of_finrank_eq
    (Complex.finrank_real_complex.trans finrank_euclideanSpace_fin.symm) hU hGc hGi
  refine mem_of_superset (((continuousOn_extChartAt x).isOpen_inter_preimage
    (isOpen_extChartAt_source _) hopen).mem_nhds
      ⟨mem_extChartAt_source _, w, hwU, if_pos hw.le⟩) ?_
  rintro y ⟨hy, z, hz, hzy⟩
  rcases le_or_gt ‖z‖ 1 with h1 | h1
  · refine ⟨z, mem_closedBall_zero_iff.2 h1, e.injOn (hin z hz h1).1 hy ?_⟩
    simpa only [G, if_pos h1] using hzy
  · exact absurd (hnn y hy) (hzy ▸ hneg z hz h1).not_ge

variable [T2Space X]

/-- One half of a strip about the arc of a half disc misses the half disc. -/
theorem exists_side_notMem [IsManifold (𝓡∂ 2) 1 X] {f : closedBall (0 : ℂ) 1 → X}
    (hf : IsEmbedding f) {φ : ℝ × ℝ → X} (hφc : ContinuousOn φ (Icc 0 1 ×ˢ Icc (-1) 1))
    (hφi : InjOn φ (Icc 0 1 ×ˢ Icc (-1) 1))
    (hφint : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, (𝓡∂ 2).IsInteriorPoint (φ p))
    (hφend : ∀ t, t = 0 ∨ t = 1 → ∀ s ∈ Icc (-1 : ℝ) 1, (𝓡∂ 2).IsBoundaryPoint (φ (t, s)))
    (hlow : f '' {z | ‖(z : ℂ)‖ = 1 ∧ (z : ℂ).im ≤ 0} ⊆ (𝓡∂ 2).boundary X)
    (hup : (fun t => φ (t, 0)) '' Icc 0 1 = f '' {z | ‖(z : ℂ)‖ = 1 ∧ 0 ≤ (z : ℂ).im}) :
    ∃ σ : ℝ, |σ| = 1 ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ioo (0 : ℝ) 1, φ (t, σ * s) ∉ range f := by
  classical
  set Q : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc (-1) 1
  set F : ℂ → X := fun z =>
    if h : z ∈ closedBall (0 : ℂ) 1 then f ⟨z, h⟩ else f ⟨0, mem_closedBall_self zero_le_one⟩
  have hFf : ∀ z : closedBall (0 : ℂ) 1, F z = f z := fun z => dif_pos z.2
  have hFc : ContinuousOn F (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hf.continuous.congr fun z => (hFf z).symm
  have hFi : InjOn F (closedBall 0 1) := fun z hz w hw e =>
    congrArg Subtype.val (hf.injective ((hFf ⟨z, hz⟩).symm.trans (e.trans (hFf ⟨w, hw⟩))))
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hball : IsOpen (F '' ball 0 1) ∧ F '' ball 0 1 ⊆ (𝓡∂ 2).interior X :=
    isOpen_image_and_subset_interior Complex.finrank_real_complex isOpen_ball
      (hFc.mono ball_subset_closedBall) (hFi.mono ball_subset_closedBall)
  have hnot : ∀ {x : X}, (𝓡∂ 2).IsInteriorPoint x → (𝓡∂ 2).IsBoundaryPoint x → False :=
    fun h1 h2 => (𝓡∂ 2).disjoint_interior_boundary.le_bot ⟨h1, h2⟩
  -- a point of the strip off the middle line is no point of the upper half circle
  have hupper : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1, s ≠ 0 →
      φ (t, s) ∉ f '' {z | ‖(z : ℂ)‖ = 1 ∧ 0 ≤ (z : ℂ).im} := by
    intro t ht s hs hs0 hmem
    rw [← hup] at hmem
    obtain ⟨t', ht', he⟩ := hmem
    exact hs0 (congrArg Prod.snd (hφi (show (t, s) ∈ Q from ⟨ht, hs⟩)
      (show (t', (0 : ℝ)) ∈ Q from ⟨ht', by norm_num⟩) he.symm))
  set H : ℝ → Set X := fun σ => (fun p : ℝ × ℝ => φ (p.1, σ * p.2)) '' (Ioo 0 1 ×ˢ Ioo 0 1)
  have hσmem : ∀ {σ : ℝ}, |σ| = 1 → ∀ {s : ℝ}, s ∈ Ioo (0 : ℝ) 1 →
      σ * s ∈ Ioo (-1 : ℝ) 1 ∧ σ * s ≠ 0 := by
    intro σ hσ s hs
    rcases eq_or_eq_neg_of_abs_eq hσ with rfl | rfl <;>
      exact ⟨⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩, by linarith [hs.1]⟩
  have hHside : ∀ σ : ℝ, |σ| = 1 → H σ ⊆ F '' ball 0 1 ∨ H σ ⊆ (range f)ᶜ := by
    intro σ hσ
    have hmaps : MapsTo (fun p : ℝ × ℝ => ((p.1, σ * p.2) : ℝ × ℝ))
        (Ioo 0 1 ×ˢ Ioo 0 1) Q := fun p hp =>
      ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self (hσmem hσ hp.2).1⟩
    have hconn : IsPreconnected (H σ) :=
      (((convex_Ioo 0 1).prod (convex_Ioo 0 1)).isPreconnected).image _
        (hφc.comp (by fun_prop) hmaps)
    refine hconn.subset_or_subset hball.1 (isCompact_range hf.continuous).isClosed.isOpen_compl
      ?_ ?_
    · refine disjoint_left.2 ?_
      rintro _ ⟨z, hz, rfl⟩ hzn
      exact hzn ⟨⟨z, ball_subset_closedBall hz⟩, (hFf _).symm⟩
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨h1, h2⟩ := hσmem hσ hp.2
      by_cases hr : φ (p.1, σ * p.2) ∈ range f
      · left
        obtain ⟨z, hz⟩ := hr
        rcases (mem_closedBall_zero_iff.1 z.2).lt_or_eq with hlt | heq
        · exact ⟨z, mem_ball_zero_iff.2 hlt, (hFf z).trans hz⟩
        · exfalso
          rcases le_total (z : ℂ).im 0 with him | him
          · exact hnot (hφint (p.1, σ * p.2) ⟨hp.1, h1⟩) (hz ▸ hlow ⟨z, ⟨heq, him⟩, rfl⟩)
          · exact hupper _ (Ioo_subset_Icc_self hp.1) _ (Ioo_subset_Icc_self h1) h2
              ⟨z, ⟨heq, him⟩, hz⟩
      · exact Or.inr hr
  obtain ⟨σ, hσ, hσH⟩ : ∃ σ : ℝ, |σ| = 1 ∧ H σ ⊆ (range f)ᶜ := by
    by_contra hcon
    push Not at hcon
    have hp : H 1 ⊆ F '' ball 0 1 := (hHside 1 (by norm_num)).resolve_right (hcon 1 (by norm_num))
    have hm : H (-1) ⊆ F '' ball 0 1 :=
      (hHside (-1) (by norm_num)).resolve_right (hcon (-1) (by norm_num))
    set S : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo (-1) 1
    have hSQ : S ⊆ Q := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
    have hS : ∀ q ∈ S, φ q ∈ range f := by
      rintro ⟨t, s⟩ ⟨ht, hs⟩
      rcases lt_trichotomy s 0 with h | rfl | h
      · obtain ⟨z, hz, he⟩ := hm ⟨(t, -s), ⟨ht, neg_pos.2 h, neg_lt.1 hs.1⟩, rfl⟩
        exact ⟨⟨z, ball_subset_closedBall hz⟩, (hFf _).symm.trans (he.trans (by simp))⟩
      · exact image_subset_range f _ (hup.subset ⟨t, Ioo_subset_Icc_self ht, rfl⟩)
      · obtain ⟨z, hz, he⟩ := hp ⟨(t, s), ⟨ht, h, hs.2⟩, rfl⟩
        exact ⟨⟨z, ball_subset_closedBall hz⟩, (hFf _).symm.trans (he.trans (by simp))⟩
    set g : ℝ × ℝ → ℂ := fun q => if h : φ q ∈ range f then (h.choose : ℂ) else 0
    have hg : ∀ q ∈ S, g q ∈ closedBall (0 : ℂ) 1 ∧ F (g q) = φ q := fun q hq => by
      simp only [g, dif_pos (hS q hq)]
      exact ⟨(hS q hq).choose.2, (hFf _).trans (hS q hq).choose_spec⟩
    have hgc : ContinuousOn g S := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : Continuous fun q : S => (⟨g q, (hg q q.2).1⟩ : closedBall (0 : ℂ) 1) := by
        refine hf.continuous_iff.2 ?_
        have he : (f ∘ fun q : S => (⟨g q, (hg q q.2).1⟩ : closedBall (0 : ℂ) 1)) =
            fun q : S => φ q := funext fun q => (hFf _).symm.trans (hg q q.2).2
        rw [he]
        exact (hφc.mono hSQ).domRestrict
      exact continuous_subtype_val.comp this
    have hgi : InjOn g S := fun a ha b hb h =>
      hφi (hSQ ha) (hSQ hb) ((hg a ha).2.symm.trans (h ▸ (hg b hb).2))
    have hgo : IsOpen (g '' S) := Brouwer.isOpen_image_of_injOn_of_finrank_eq
      (by rw [Module.finrank_prod, Complex.finrank_real_complex, Module.finrank_self])
      (isOpen_Ioo.prod isOpen_Ioo) hgc hgi
    have hx : ((1 / 2, 0) : ℝ × ℝ) ∈ S := ⟨by norm_num, by norm_num⟩
    have hlt : g (1 / 2, 0) ∈ interior (closedBall (0 : ℂ) 1) :=
      mem_interior.2 ⟨g '' S, fun y ⟨q, hq, hy⟩ => hy ▸ (hg q hq).1, hgo, _, hx, rfl⟩
    rw [interior_closedBall _ one_ne_zero, mem_ball_zero_iff] at hlt
    obtain ⟨z, ⟨hz, -⟩, hze⟩ := hup.subset ⟨1 / 2, by norm_num, rfl⟩
    have hzg : (z : ℂ) = g (1 / 2, 0) :=
      hFi z.2 (hg _ hx).1 ((hFf z).trans (hze.trans (hg _ hx).2.symm))
    rw [← hzg, hz] at hlt
    exact lt_irrefl _ hlt
  refine ⟨σ, hσ, fun t ht s hs hmem => ?_⟩
  obtain ⟨hs1, hs0⟩ := hσmem hσ hs
  by_cases htI : t ∈ Ioo (0 : ℝ) 1
  · exact hσH ⟨(t, s), ⟨htI, hs⟩, rfl⟩ hmem
  have ht01 : t = 0 ∨ t = 1 := by
    rcases ht.1.eq_or_lt with h | h
    · exact Or.inl h.symm
    · exact Or.inr (ht.2.eq_or_lt.resolve_right fun h' => htI ⟨h, h'⟩)
  have hbd := hφend t ht01 (σ * s) (Ioo_subset_Icc_self hs1)
  obtain ⟨z, hz⟩ := hmem
  have hn1 : ‖(z : ℂ)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 z.2) (not_lt.1 fun hlt =>
    hnot (hball.2 ⟨z, mem_ball_zero_iff.2 hlt, (hFf z).trans hz⟩) hbd)
  have him : (z : ℂ).im < 0 := not_le.1 fun h =>
    hupper t ht _ (Ioo_subset_Icc_self hs1) hs0 ⟨z, ⟨hn1, h⟩, hz⟩
  have hnhds : F '' closedBall 0 1 ∈ 𝓝 (F z) :=
    image_closedBall_mem_nhds hFc hFi hn1 (isOpen_lt Complex.continuous_im continuous_const) him
      fun u hu hu1 => by
        rw [show F u = f ⟨u, mem_closedBall_zero_iff.2 hu1.le⟩ from hFf ⟨u, _⟩]
        exact hlow ⟨_, ⟨hu1, hu.le⟩, rfl⟩
  rw [hFf z, hz] at hnhds
  have hline : ContinuousWithinAt (fun u => φ (u, σ * s)) (Icc 0 1) t :=
    (hφc.comp (by fun_prop) fun u hu =>
      (⟨hu, Ioo_subset_Icc_self hs1⟩ : (u, σ * s) ∈ Q)) t ht
  have hev : ∀ᶠ u in 𝓝[Ioo 0 1] t, φ (u, σ * s) ∈ F '' closedBall 0 1 :=
    (hline.mono Ioo_subset_Icc_self).eventually_mem hnhds
  have : (𝓝[Ioo (0 : ℝ) 1] t).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ioo zero_ne_one]; exact ht)
  obtain ⟨u, hu, hmemu⟩ := (hev.and self_mem_nhdsWithin).exists
  obtain ⟨y, hy, hye⟩ := hu
  exact hσH ⟨(u, s), ⟨hmemu, hs⟩, rfl⟩ ⟨⟨y, hy⟩, (hFf _).symm.trans hye⟩

end HalfDiscSide
