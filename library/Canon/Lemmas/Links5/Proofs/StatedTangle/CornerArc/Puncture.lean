/-
Corner arcs of the punctured surface lie at a marked boundary point.
-/
import Canon.Lemmas.Links5.Proofs.StatedTangle.CornerArc.Class
import Canon.Lemmas.QuantumTrace.BadArc.CornerCusp
import Canon.Lemmas.Skein.CornerEnd

/-!
# Corner arcs of the punctured surface lie at a marked boundary point

## Main results

* `Links5.exists_isCornerChart_of_isOrientedCorner`: near a boundary puncture every chart of the
  punctured surface there lies in a half plane chart at a marked boundary point, with the two
  boundary rays on the same sides.
-/

noncomputable section

open Set Function Filter Skein Skein.HalfPlaneBoundary
open Canon.Skein (IsCornerChart TangleClass)
open scoped Manifold ContDiff Topology

namespace Links5

/-- A function that increases on both sides of `0` and tends to `0` there has the sign of its
argument. -/
theorem sign_of_hasDerivAt_pos {g : ℝ → ℝ} {δ : ℝ} (h0 : Tendsto g (𝓝[≠] 0) (𝓝 0))
    (hd : ∀ t, t ≠ 0 → |t| < δ → ∃ d, 0 < d ∧ HasDerivAt g d t) {t : ℝ} (ht : |t| < δ) :
    (0 < t → 0 < g t) ∧ (t < 0 → g t < 0) := by
  set f : ℝ → ℝ := update g 0 0
  have hf : ∀ u, u ≠ 0 → |u| < δ → ∃ d, 0 < d ∧ HasDerivAt f d u := fun u hu hδ => by
    obtain ⟨d, hd, h⟩ := hd u hu hδ
    exact ⟨d, hd, h.congr_of_eventuallyEq
      (eventually_of_mem (isOpen_ne.mem_nhds hu) fun v hv => update_of_ne hv _ _)⟩
  have hm : ∀ a b : ℝ, a ≤ 0 → 0 ≤ b → |a| < δ → |b| < δ → (a = 0 ∨ b = 0) →
      StrictMonoOn f (Icc a b) := fun a b ha hb ha' hb' hab => by
    have hδ : ∀ u ∈ Icc a b, |u| < δ := fun u hu =>
      abs_lt.2 ⟨(abs_lt.1 ha').1.trans_le hu.1, hu.2.trans_lt (abs_lt.1 hb').2⟩
    refine strictMonoOn_of_deriv_pos (convex_Icc a b) (fun u hu => ?_) fun u hu => ?_
    · rcases eq_or_ne u 0 with rfl | hu0
      · exact (continuousAt_update_same.2 h0).continuousWithinAt
      · obtain ⟨d, -, h⟩ := hf u hu0 (hδ u hu)
        exact h.continuousAt.continuousWithinAt
    · rw [interior_Icc] at hu
      have hu0 : u ≠ 0 := by
        rintro rfl
        rcases hab with rfl | rfl
        exacts [lt_irrefl _ hu.1, lt_irrefl _ hu.2]
      obtain ⟨d, hd, h⟩ := hf u hu0 (hδ u (Ioo_subset_Icc_self hu))
      rwa [h.deriv]
  have hδ : |(0 : ℝ)| < δ := by
    rw [abs_zero]
    exact (abs_nonneg t).trans_lt ht
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simpa [f, h.ne'] using hm 0 t le_rfl h.le hδ ht (.inl rfl) (left_mem_Icc.2 h.le)
      (right_mem_Icc.2 h.le) h
  · simpa [f, h.ne] using hm t 0 h.le le_rfl ht hδ (.inr rfl) (left_mem_Icc.2 h.le)
      (right_mem_Icc.2 h.le) h

variable {S : Canon.MarkedSurface}

/-- **The two charts at a boundary puncture.**  Near a boundary puncture a chart of the punctured
surface lies in a half plane chart at a marked boundary point.  The lower boundary ray goes to the
lower one, and the upper boundary ray to the upper one. -/
theorem exists_isCornerChart_of_isOrientedCorner {ψ : EuclideanHalfSpace 2 → S.punctured}
    (hψ : IsOrientedCorner (puncturedOrientation S) ψ) :
    ∃ (p : S.carrier) (φ : EuclideanHalfSpace 2 → S.carrier) (c : ℝ), IsCornerChart S p φ ∧
      0 < c ∧ c < 3 ∧ (∀ x ≠ 0, ‖x.1‖ ≤ c → ∃ y ∈ cornerSquare, (ψ x : S.carrier) = φ y) ∧
      (∃ a ∈ Ioo (-3 : ℝ) 0, (ψ (halfPlanePt 0 (-c)) : S.carrier) = φ (halfPlanePt 0 a)) ∧
      ∃ b ∈ Ioo (0 : ℝ) 3, (ψ (halfPlanePt 0 c) : S.carrier) = φ (halfPlanePt 0 b) := by
  have hr : (range (Subtype.val : S.punctured → S.carrier))ᶜ = S.marked := by
    rw [Subtype.range_coe]
    exact compl_compl _
  obtain ⟨p, hp, hpb, hlim⟩ := hψ.exists_tendsto_marked (.subtypeVal)
    (hr ▸ S.marked.finite_toSet)
  rw [hr] at hp
  have hp' : p ∈ S.marked := hp
  have hb : p ∈ S.boundary := by
    refine closure_minimal ?_ ((𝓡∂ 2).isClosed_boundary (n := 1) one_ne_zero) hpb
    rintro _ ⟨x, hx, rfl⟩
    exact ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.1 hx
  obtain ⟨φ, hφ⟩ := Canon.Skein.exists_isCornerChart hp hb
  have hO := isOrientedHalfDisc_cornerChart hφ
  -- the first chart, read in the second
  let G : EuclideanHalfSpace 2 → EuclideanHalfSpace 2 := fun x => invFun φ (ψ x : S.carrier)
  have hG : Tendsto G (𝓝[≠] 0) (𝓝 0) := by
    have h := (hφ.chart.contMDiffAt_invFun 0).continuousAt.tendsto
    rw [leftInverse_invFun hφ.chart.1.injective 0, cornerChart_zero hφ] at h
    exact h.comp hlim
  obtain ⟨δ, hδ, hnear⟩ : ∃ δ > 0, ∀ x : EuclideanHalfSpace 2, x ≠ 0 → ‖x.1‖ < δ →
      φ (G x) = ψ x ∧ ∀ k, |(G x).1 k| < 3 := by
    have h3 : ∀ᶠ y in 𝓝 (0 : EuclideanHalfSpace 2), ∀ k, |y.1 k| < 3 :=
      eventually_all.2 fun k => (isOpen_lt ((EuclideanSpace.proj k).continuous.comp
        continuous_subtype_val).abs continuous_const).mem_nhds (show |(0 : ℝ)| < 3 by norm_num)
    obtain ⟨U, hU, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 ((hlim.eventually
      (hφ.chart.1.isOpen_range.mem_nhds ⟨0, cornerChart_zero hφ⟩)).and (hG.eventually h3))
    obtain ⟨V, hV, hVU⟩ := (mem_nhds_induced Subtype.val _ _).1 hU
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hV
    refine ⟨δ, hδ, fun x hx hxδ => ?_⟩
    obtain ⟨h1, h2⟩ := hsub ⟨hVU (hball (mem_ball_zero_iff.2 hxδ)), hx⟩
    exact ⟨invFun_eq h1, h2⟩
  have hbne : ∀ t : ℝ, t ≠ 0 → bpt t ≠ 0 := fun t ht h =>
    ht (congrArg (fun x : EuclideanHalfSpace 2 => x.1 1) h)
  have hbn : ∀ t : ℝ, ‖(bpt t).1‖ = |t| := fun t => by
    simp [bpt, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
  have hzero : ∀ t, t ≠ 0 → |t| < δ → (G (bpt t)).1 0 = 0 := fun t ht htδ => by
    rw [← hO.2.2.2, (hnear _ (hbne t ht) ((hbn t).trans_lt htδ)).1]
    exact ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.1
      ((hψ.2.2.2.1 _ (hbne t ht)).2 (bpt_val_zero t))
  have hder : ∀ t, t ≠ 0 → |t| < δ → ∃ d, 0 < d ∧ HasDerivAt (fun t => (G (bpt t)).1 1) d t := by
    intro t ht htδ
    have hx : bpt t ≠ 0 := hbne t ht
    have hn := isOpen_compl_zero.mem_nhds hx
    have hev : φ ∘ G =ᶠ[𝓝 (bpt t)] Subtype.val ∘ ψ := eventually_of_mem (inter_mem hn
      ((isOpen_lt continuous_subtype_val.norm continuous_const).mem_nhds ((hbn t).trans_lt htδ)))
        fun y hy => (hnear y hy.1 hy.2).1
    have hψd : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) ψ (bpt t) :=
      ((hψ.1 _ hx).contMDiffAt hn).mdifferentiableAt (by simp)
    have hvd : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : S.punctured → S.carrier)
        (ψ (bpt t)) := (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
    have hGd : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) G (bpt t) := by
      refine MDifferentiableAt.comp (bpt t) (g := invFun φ) ?_ (hvd.comp _ hψd)
      have h := (hφ.chart.contMDiffAt_invFun (G (bpt t))).mdifferentiableAt (by simp)
      rwa [show φ (G (bpt t)) = _ from hev.self_of_nhds] at h
    refine exists_hasDerivAt_pos_of_preservesAt hGd ((hO.2.1 _).of_comp_left
      (Manifold.Orientation.PreservesAt.congr_of_eventuallyEq ((preserves_subtypeVal S _).comp
        (hψ.2.1 _ hx) hvd hψd) hev.symm) (hO.1.mdifferentiableAt (by simp)) hGd) (hzero t ht htδ)
  have hg : Tendsto (fun t => (G (bpt t)).1 1) (𝓝[≠] 0) (𝓝 0) := by
    have hb : Tendsto bpt (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨tendsto_subtype_rng.2
        (tendsto_zero_iff_norm_tendsto_zero.2 ?_), eventually_nhdsWithin_of_forall hbne⟩
      simp only [hbn]
      exact (continuous_abs.tendsto' 0 0 abs_zero).mono_left nhdsWithin_le_nhds
    exact ((((EuclideanSpace.proj 1).continuous.comp continuous_subtype_val).tendsto
      (0 : EuclideanHalfSpace 2)).comp (hG.comp hb))
  have hray : ∀ t, t ≠ 0 → |t| < δ →
      (ψ (halfPlanePt 0 t) : S.carrier) = φ (halfPlanePt 0 ((G (bpt t)).1 1)) := fun t ht htδ => by
    rw [← eq_halfPlanePt_zero (hzero t ht htδ) rfl,
      ← eq_halfPlanePt_zero (bpt_val_zero t) (bpt_val_one t)]
    exact (hnear _ (hbne t ht) ((hbn t).trans_lt htδ)).1.symm
  set c := min (δ / 2) 1
  have hc : 0 < c := lt_min (half_pos hδ) one_pos
  have hcδ : c < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hn : |-c| < δ := by rwa [abs_neg, abs_of_pos hc]
  have hp : |c| < δ := by rwa [abs_of_pos hc]
  have h3 : ∀ t, t ≠ 0 → |t| < δ → |(G (bpt t)).1 1| < 3 := fun t ht htδ =>
    (hnear _ (hbne t ht) ((hbn t).trans_lt htδ)).2 1
  refine ⟨p, φ, c, hφ, hc, (min_le_right _ _).trans_lt (by norm_num), fun x hx hxc => ?_,
    ⟨_, ⟨(abs_lt.1 (h3 _ (neg_ne_zero.2 hc.ne') hn)).1,
      (sign_of_hasDerivAt_pos hg hder hn).2 (neg_lt_zero.2 hc)⟩, hray _ (neg_ne_zero.2 hc.ne') hn⟩,
    ⟨_, ⟨(sign_of_hasDerivAt_pos hg hder hp).1 hc, (abs_lt.1 (h3 _ hc.ne' hp)).2⟩,
      hray _ hc.ne' hp⟩⟩
  obtain ⟨h1, h2⟩ := hnear x hx (hxc.trans_lt hcδ)
  refine ⟨G x, ⟨fun h => ?_, h2⟩, h1.symm⟩
  rw [h, cornerChart_zero hφ] at h1
  exact (ψ x).2 (h1 ▸ hp')

end Links5
