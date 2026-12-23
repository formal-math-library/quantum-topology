/-
A slide seen on the framed cores.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.FrameExists.RealMaps
import Canon.Lemmas.Links5.Proofs.Cerf.SlideArc

/-!
# Slides of framed cores

The half-planes of the normal planes of a tube form an annulus about its core, in which the core is
the puncture.  If the core of another tube crosses this annulus once, passing above the puncture and
framed by the annulus, then it is a slide of the core which passes below the puncture.

## Main results

* `Links5.Cerf.exists_isSlide_of_window`.
-/

open Set Filter Function Metric Manifold HandleCalculus HandleCalculus.Cerf
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Links5.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] {h : M → ℝ} {m : ℕ}

/-- **A core which passes on the other side of the core of another tube differs by a slide.** -/
theorem exists_isSlide_of_window (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) h x ≠ 0) {T : Fin m → ℝ × ℂ → M}
    (hT : IsTubeSystem {x | h x = 0} T) {i j : Fin m} (hij : i ≠ j)
    -- a wide tube about the core `j`
    {W : ℝ × ℂ → M} (hW : IsTubeSystem {x | h x = 0} fun _ : Fin 1 => W)
    (hj : ∀ t, T j (t, 0) = W (t, 0) ∧ IsFramed W t (frameVec (T j) t))
    -- the core `i` passes over the graph of `slideGraph`
    {a ε c : ℝ} (hε : ε = 1 ∨ ε = -1) (hc : 0 < c) {t₀ t₁ : ℝ}
    (h10 : t₁ ≤ t₀ + 2 * π) {x : ℝ → ℝ} (hx : ContDiffOn ℝ ∞ x (Ioo t₀ t₁))
    (hx' : ∀ t ∈ Ioo t₀ t₁, 0 < deriv x t) (hx8 : Icc (-8) 8 ⊆ x '' Ioo t₀ t₁)
    (hi : ∀ t ∈ Ioo t₀ t₁, T i (t, 0) = meridianMap W a ε c 1 (⟨x t, slideGraph (x t)⟩, 0) ∧
      IsFramed (T i) t (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 4) (meridianMap W a ε c 1)
        (⟨x t, slideGraph (x t)⟩, 0) (Complex.I, (0 : ℝ))))
    -- nothing else is near
    (hrest : ∀ t ∈ Icc t₁ (t₀ + 2 * π), ∀ s w, ‖w‖ ≤ 12 * c → T i (t, 0) ≠ W (s, w))
    (hoff : ∀ k, k ≠ i → k ≠ j → ∀ t s w, ‖w‖ ≤ 12 * c → T k (t, 0) ≠ W (s, w)) :
    ∃ T' : Fin m → ℝ × ℂ → M, IsTubeSystem {x | h x = 0} T' ∧
      (∀ k, k ≠ i → ∀ t, T' k (t, 0) = T k (t, 0) ∧ IsFramed (T' k) t (frameVec (T k) t)) ∧
      (∀ t ∈ Icc t₁ (t₀ + 2 * π), T' i (t, 0) = T i (t, 0) ∧
        IsFramed (T' i) t (frameVec (T i) t)) ∧
      (∀ t ∈ Ioo t₀ t₁, T' i (t, 0) = meridianMap W a ε c 1 (⟨x t, -3⟩, 0) ∧
        IsFramed (T' i) t (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 4) (meridianMap W a ε c 1) (⟨x t, -3⟩, 0)
          (Complex.I, (0 : ℝ)))) ∧
      ∃ A B : Node M, Relation.EqvGen IsProofIsotopy ⟨h, m, T'⟩ A ∧ A.IsSlide B ∧
        Relation.EqvGen IsProofIsotopy B ⟨h, m, T⟩ := by
  have hπ := Real.pi_gt_three
  have hxm : StrictMonoOn x (Ioo t₀ t₁) := strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    hx.continuousOn fun t ht => hx' t (interior_subset ht)
  -- the arc reaches far out at its ends
  obtain ⟨p, hp, q, hq, hxp, hxq⟩ : ∃ p ∈ Ioo t₀ t₁, ∃ q ∈ Ioo t₀ t₁,
      x p = -(23 / 2) ∧ x q = 23 / 2 := by
    set L := W '' (univ ×ˢ closedBall (0 : ℂ) (12 * c))
    have hL : IsClosed L := (hW.isCompact_tube_image 0 _).isClosed
    have hmem : ∀ t ∈ Ioo t₀ t₁, |x t| ≤ 23 / 2 → T i (t, 0) ∈ L := fun t ht h => by
      obtain ⟨s, w, hw, e⟩ := exists_meridianMap_eq W a ε hc 1 (⟨x t, slideGraph (x t)⟩, 0)
      refine ⟨(s, w), ⟨mem_univ _, mem_closedBall_zero_iff.2 ?_⟩, ((hi t ht).1.trans e).symm⟩
      rw [hw, mul_comm]
      refine mul_le_mul_of_nonneg_right (le_of_not_gt fun h' => ?_) hc.le
      have h1 := Complex.sq_norm ⟨x t, slideGraph (x t)⟩
      rw [Complex.normSq_mk] at h1
      nlinarith [abs_le.1 h, abs_le.1 (abs_slideGraph_le (x t)), sq_abs (x t), abs_nonneg (x t),
        sq_abs (slideGraph (x t)), abs_nonneg (slideGraph (x t)), abs_slideGraph_le (x t)]
    have hlim : ∀ t ∈ Icc t₁ (t₀ + 2 * π), T i (t, 0) ∉ L := by
      rintro t ht ⟨⟨s, w⟩, ⟨-, hw⟩, e⟩
      exact hrest t ht s w (mem_closedBall_zero_iff.1 hw) e.symm
    have hc : Continuous fun t => T i (t, 0) :=
      (hT.contMDiff i).continuous.comp (continuous_id.prodMk continuous_const)
    obtain ⟨b, hb, hb0⟩ := hx8 (show (0 : ℝ) ∈ Icc (-8) 8 by norm_num)
    have hup : ∃ t ∈ Ioo t₀ t₁, 23 / 2 < x t := by
      by_contra! hle
      refine hlim t₁ ⟨le_rfl, h10⟩ (hL.mem_of_tendsto ((hc.tendsto t₁).mono_left nhdsWithin_le_nhds)
        (f := fun t => T i (t, 0)) (b := 𝓝[<] t₁) ?_)
      filter_upwards [Ioo_mem_nhdsLT hb.2] with t ht
      have ht' : t ∈ Ioo t₀ t₁ := ⟨hb.1.trans ht.1, ht.2⟩
      refine hmem t ht' (abs_le.2 ⟨?_, hle t ht'⟩)
      linarith [hxm hb ht' ht.1]
    have hdown : ∃ t ∈ Ioo t₀ t₁, x t < -(23 / 2) := by
      by_contra! hle
      have h0 : T i (t₀, 0) ∉ L := by
        rw [← hT.periodic]
        exact hlim _ ⟨h10, le_rfl⟩
      refine h0 (hL.mem_of_tendsto ((hc.tendsto t₀).mono_left nhdsWithin_le_nhds)
        (f := fun t => T i (t, 0)) (b := 𝓝[>] t₀) ?_)
      filter_upwards [Ioo_mem_nhdsGT hb.1] with t ht
      have ht' : t ∈ Ioo t₀ t₁ := ⟨ht.1, ht.2.trans hb.2⟩
      refine hmem t ht' (abs_le.2 ⟨hle t ht', ?_⟩)
      linarith [hxm ht' hb ht.2]
    obtain ⟨u, hu, hux⟩ := hup
    obtain ⟨l, hl, hlx⟩ := hdown
    have hI := isPreconnected_Ioo.intermediate_value hl hu hx.continuousOn
    obtain ⟨p, hp, hxp⟩ := hI (show -(23 / 2) ∈ Icc (x l) (x u) from ⟨hlx.le, by linarith⟩)
    obtain ⟨q, hq, hxq⟩ := hI (show 23 / 2 ∈ Icc (x l) (x u) from ⟨by linarith, hux.le⟩)
    exact ⟨p, hp, q, hq, hxp, hxq⟩
  have hpq : p < q := (hxm.lt_iff_lt hp hq).1 (by linarith)
  -- the parameter of the circle in which the abscissa grows evenly
  obtain ⟨ζ, hζ, hζd, hζp, hζx⟩ := FloerTheory.TorsionNonvanishing.exists_circleLift
    (v := fun t => x t / 16) (hx.div_const 16) (fun t ht => by
      rw [deriv_div_const]
      exact div_pos (hx' t ht) (by norm_num)) hp.1 hpq.le hq.2 (by linarith [hp.1, hq.2]) (by
      simp only [hxp, hxq]
      linarith)
  obtain ⟨θ, hθ, hθd, hθp, hθζ, hζθ⟩ := exists_inverse_lift hζ hζd hζp
  have hζm := strictMono_of_deriv_pos hζd
  have hζx' : ∀ t ∈ Icc p q, ζ t = x t / 16 := fun t ht => hζx ht
  have hζp' : ζ p = -(23 / 32) := by
    rw [hζx' p (left_mem_Icc.2 hpq.le), hxp]
    norm_num
  have hζq' : ζ q = 23 / 32 := by
    rw [hζx' q (right_mem_Icc.2 hpq.le), hxq]
    norm_num
  have hin : ∀ t, |ζ t| < 23 / 32 → t ∈ Ioo t₀ t₁ ∧ x t = 16 * ζ t := fun t ht => by
    have h1 : p < t := hζm.lt_iff_lt.1 (by rw [hζp']; exact (abs_lt.1 ht).1)
    have h2 : t < q := hζm.lt_iff_lt.1 (by rw [hζq']; exact (abs_lt.1 ht).2)
    refine ⟨⟨hp.1.trans h1, h2.trans hq.2⟩, ?_⟩
    rw [hζx' t ⟨h1.le, h2.le⟩]
    ring
  have hfar : ∀ t ∈ Ioo t₀ t₁, ∀ r : ℝ, r ≤ 23 / 32 → r ≤ |ζ t| → 16 * r ≤ |x t| :=
    fun t ht r hr h => by
      rcases lt_or_ge |ζ t| (23 / 32) with h1 | h1
      · rw [(hin t h1).2, abs_mul]
        norm_num
        exact h
      · rcases le_abs.1 h1 with h2 | h2
        · have h3 := hxm.monotoneOn hq ht (hζm.le_iff_le.1 (hζq' ▸ h2))
          linarith [le_abs_self (x t)]
        · have h3 := hxm.monotoneOn ht hp (hζm.le_iff_le.1 (by linarith))
          linarith [neg_le_abs (x t)]
  -- beyond the window the core is far from the core of the wide tube
  have hout : ∀ u ∈ Ioo t₀ t₁, 56 / 5 ≤ |x u| → ∀ s w, ‖w‖ ≤ 57 / 5 * c → T i (u, 0) ≠ W (s, w) :=
    fun u hu h s w hw => by
      rw [(hi u hu).1, slideGraph_of_three_le (by linarith)]
      refine meridianMap_ne hW hc ?_ hw
      rw [mul_comm]
      refine mul_lt_mul_of_pos_left (lt_of_not_ge fun h' => ?_) hc
      have h1 := Complex.sq_norm ⟨x u, -3⟩
      rw [Complex.normSq_mk] at h1
      nlinarith [sq_abs (x u), norm_nonneg (⟨x u, -3⟩ : ℂ)]
  have haway : ∀ r ∈ Icc (7 / 10) (2 * π - 7 / 10), ∀ s w, ‖w‖ ≤ 57 / 5 * c →
      T i (θ r, 0) ≠ W (s, w) := fun r hr s w hw => by
    have h0 : ζ (θ r - 2 * π) = r - 2 * π := by
      have := hζp (θ r - 2 * π)
      rw [sub_add_cancel, hζθ] at this
      linarith
    have h1 : p < θ r := hζm.lt_iff_lt.1 (by rw [hζp', hζθ]; linarith [hr.1])
    have h2 : θ r - 2 * π < q := hζm.lt_iff_lt.1 (by rw [hζq', h0]; linarith [hr.2])
    rcases lt_or_ge (θ r) t₁ with h3 | h3
    · have h4 : θ r ∈ Ioo t₀ t₁ := ⟨hp.1.trans h1, h3⟩
      refine hout _ h4 ?_ s w hw
      have := hfar _ h4 (7 / 10) (by norm_num) (by rw [hζθ]; exact hr.1.trans (le_abs_self r))
      linarith
    rcases le_or_gt (θ r) (t₀ + 2 * π) with h4 | h4
    · exact hrest _ ⟨h3, h4⟩ s w (by linarith)
    · have h5 : θ r - 2 * π ∈ Ioo t₀ t₁ := ⟨by linarith, h2.trans hq.2⟩
      have h6 := hfar _ h5 (7 / 10) (by norm_num) (by
        rw [h0]
        exact le_trans (by linarith [hr.2]) (neg_le_abs _))
      have h7 := hout _ h5 (by linarith) s w hw
      rwa [← hT.periodic i (θ r - 2 * π), sub_add_cancel] at h7
  -- the tubes in the new parameter
  obtain ⟨hT₁, hTT₁⟩ := areIsotopicTubes_update hT i hθ hθd hθp
  set T₁ : Fin m → ℝ × ℂ → M := update T i fun p => T i (θ p.1, p.2)
  have hT₁i : T₁ i = fun p => T i (θ p.1, p.2) := update_self ..
  have hT₁k : ∀ k, k ≠ i → T₁ k = T k := fun k hk => update_of_ne hk ..
  have hfr : ∀ t v, IsFramed (T₁ i) t v ↔ IsFramed (T i) (θ t) v := fun t v => by
    rw [hT₁i]
    exact isFramed_retime_iff (hT.contMDiff i) (hθd t).ne'
      (hθ.differentiable (by simp) t).hasDerivAt
  obtain ⟨T₂, hT₂, hT₂k, hT₂f, hT₂i, A, B, hA, hAB, hB⟩ := exists_isSlide_of_arc hh hreg hT₁ hij hW
    (fun t => hT₁k j hij.symm ▸ hj t) (a := a) hε hc
    (fun t ht => by
      obtain ⟨h1, h2⟩ := hin (θ t) (by rwa [hζθ])
      have h3 := hi (θ t) h1
      have e : slideArc 1 (t, 0) = (⟨16 * t, slideGraph (16 * t)⟩, 0) := by simp [slideArc_one]
      rw [h2, hζθ] at h3
      rw [e]
      exact ⟨by rw [hT₁i]; exact h3.1, (hfr t _).2 h3.2⟩)
    (fun t ht ht' s w hw => by
      rw [hT₁i]
      rcases le_abs.1 ht with h | h
      · exact haway t ⟨h, by linarith [(abs_le.1 ht').2]⟩ s w hw
      · have h1 := haway (t + 2 * π) ⟨by linarith [(abs_le.1 ht').1], by linarith⟩ s w hw
        rwa [hθp, hT.periodic] at h1)
    (fun k hki hkj t s w hw => by
      rw [hT₁k k hki]
      exact hoff k hki hkj t s w (by linarith))
  have hT₂f' : ∀ s, 1 / 4 ≤ |s| → |s| ≤ 2 * π - 1 / 4 → T₂ i (s, 0) = T₁ i (s, 0) ∧
      ∀ v, IsFramed (T₁ i) s v → IsFramed (T₂ i) s v := fun s hs hs' => by
    obtain ⟨r, n, hr, hr', rfl⟩ : ∃ (r : ℝ) (n : ℤ), 1 / 4 ≤ |r| ∧ |r| ≤ π ∧
        s = r + n * (2 * π) := by
      rw [abs_le] at hs'
      rcases le_or_gt |s| π with h | h
      · exact ⟨s, 0, hs, h, by simp⟩
      rcases lt_abs.1 h with h | h
      · exact ⟨s - 2 * π, 1, by rw [le_abs]; right; linarith, abs_le.2 ⟨by linarith, by linarith⟩,
          by push_cast; ring⟩
      · exact ⟨s + 2 * π, -1, by rw [le_abs]; left; linarith, abs_le.2 ⟨by linarith, by linarith⟩,
          by push_cast; ring⟩
    obtain ⟨h1, h2⟩ := coreVec_frameVec_add_int (hT₁.contMDiff i) (hT₁.periodic i) n r
    obtain ⟨h3, h4⟩ := coreVec_frameVec_add_int (hT₂.contMDiff i) (hT₂.periodic i) n r
    simp only [IsFramed, h1, h2, h3, h4, apply_add_int (hT₁.periodic i),
      apply_add_int (hT₂.periodic i)]
    exact hT₂f r hr hr'
  -- back to the old parameter
  obtain ⟨hT₃, hTT₃⟩ := areIsotopicTubes_update hT₂ i hζ hζd hζp
  set T₃ : Fin m → ℝ × ℂ → M := update T₂ i fun p => T₂ i (ζ p.1, p.2)
  have hT₃i : T₃ i = fun p => T₂ i (ζ p.1, p.2) := update_self ..
  have hfr' : ∀ t v, IsFramed (T₃ i) t v ↔ IsFramed (T₂ i) (ζ t) v := fun t v => by
    rw [hT₃i]
    exact isFramed_retime_iff (hT₂.contMDiff i) (hζd t).ne'
      (hζ.differentiable (by simp) t).hasDerivAt
  have hkey : ∀ t, 1 / 4 ≤ |ζ t| → |ζ t| ≤ 2 * π - 1 / 4 → T₃ i (t, 0) = T i (t, 0) ∧
      ∀ v, IsFramed (T i) t v → IsFramed (T₃ i) t v := fun t ht ht' => by
    obtain ⟨h1, h2⟩ := hT₂f' (ζ t) ht ht'
    refine ⟨?_, fun v hv => (hfr' t v).2 (h2 v ((hfr _ v).2 (by rwa [hθζ])))⟩
    rw [hT₃i]
    refine h1.trans ?_
    rw [hT₁i]
    simp only [hθζ]
  have hreg' : ∀ {P : Fin m → ℝ × ℂ → M}, IsTubeSystem {x | h x = 0} P →
      (⟨h, m, P⟩ : Node M).IsRegular := fun hP => ⟨hh, hreg, hP⟩
  have hnode : ∀ {P P' : Fin m → ℝ × ℂ → M}, IsTubeSystem {x | h x = 0} P →
      IsTubeSystem {x | h x = 0} P' → AreIsotopicTubes {x | h x = 0} P P' →
      Relation.EqvGen IsProofIsotopy ⟨h, m, P'⟩ ⟨h, m, P⟩ := fun hP hP' H =>
    .symm _ _ (.rel _ _ ⟨hreg' hP, hreg' hP', .inr (.inl
      (isTubeIsotopy_of_areIsotopicTubes rfl rfl (Equiv.refl _) (Equiv.refl _) H))⟩)
  have h0 : ζ t₀ < -(23 / 32) := hζp' ▸ hζm hp.1
  have h1 : 23 / 32 < ζ t₁ := hζq' ▸ hζm hq.2
  have h2 : ζ t₁ ≤ ζ t₀ + 2 * π := hζp t₀ ▸ hζm.monotone h10
  refine ⟨T₃, hT₃, fun k hk t => ?_, fun t ht => ?_, fun t ht => ?_, A, B,
    .trans _ _ _ (hnode hT₂ hT₃ hTT₃) hA, hAB, .trans _ _ _ hB (hnode hT hT₁ hTT₁)⟩
  · have h3 := hT₂k k hk t
    rwa [hT₁k k hk, ← show T₃ k = T₂ k from update_of_ne hk ..] at h3
  · have h3 := hζm.monotone ht.1
    have h4 := hζp t₀ ▸ hζm.monotone ht.2
    obtain ⟨h5, h6⟩ := hkey t (le_abs.2 (.inl (by linarith)))
      (abs_le.2 ⟨by linarith, by linarith⟩)
    exact ⟨h5, h6 _ (isFramed_frameVec _ _)⟩
  · rcases lt_or_ge |ζ t| (1 / 2) with h3 | h3
    · obtain ⟨h4, h5⟩ := hT₂i (ζ t) h3
      have e : slideArc 0 (ζ t, 0) = (⟨x t, -3⟩, 0) := by
        rw [(hin t (by linarith)).2]
        simp [slideArc_zero]
      rw [e] at h4 h5
      exact ⟨by rw [hT₃i]; exact h4, (hfr' t _).2 h5⟩
    · have h4 := hζm ht.1
      have h5 := hζm ht.2
      have h6 := hfar t ht (1 / 2) (by norm_num) h3
      obtain ⟨h7, h8⟩ := hkey t (by linarith) (abs_le.2 ⟨by linarith, by linarith⟩)
      obtain ⟨h9, h10⟩ := hi t ht
      rw [slideGraph_of_three_le (by linarith)] at h9 h10
      exact ⟨h7.trans h9, h8 _ h10⟩

end Links5.Cerf
