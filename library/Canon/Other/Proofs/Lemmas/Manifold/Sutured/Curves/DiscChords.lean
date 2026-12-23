import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.Bigon
import Canon.Other.Proofs.Lemmas.Manifold.Regular.PairArcs

/-!
# Chords of a one-manifold in a disc of a surface

Where a compact one-manifold crosses the rim of a disc of a surface it enters the disc along a
chord with both ends on the rim.

## Main results

* `Canon.Sutured.exists_sides_of_rim_axis`, `Canon.Sutured.exists_chord_of_axes`
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Real

namespace Canon.Sutured

variable {Z : Type*} [TopologicalSpace Z]

/-- Where the rim of a disc of a surface runs on the axis of a chart, one side of the axis is
inside and the other outside. -/
theorem exists_sides_of_rim_axis [T2Space Z] (hZ : HasPlaneCharts Z) {g : ℂ → Z}
    (hg : IsDiscMap g) {w : ℂ} (hw : ‖w‖ = 1)
    {c : OpenPartialHomeomorph Z (EuclideanSpace ℝ (Fin 2))} (hwc : g w ∈ c.source)
    (hc0 : c (g w) = 0) (haxis : ∀ᶠ v in 𝓝[sphere 0 1] w, g v ∈ c.source → c (g v) 0 = 0) :
    ∃ K, IsOpen K ∧ g w ∈ K ∧ K ⊆ c.source ∧ ∃ s : ℝ, s ≠ 0 ∧
      (∀ u ∈ K, 0 < s * c u 0 → u ∈ g '' ball 0 1) ∧
      ∀ u ∈ K, s * c u 0 < 0 → u ∉ g '' closedBall 0 1 := by
  set I := g '' ball 0 1
  set E := (g '' closedBall 0 1)ᶜ
  have hIo : IsOpen I := hg.isOpen_image_ball hZ
  have hEo : IsOpen E := hg.isCompact_image.isClosed.isOpen_compl
  have hdis : Disjoint I E := disjoint_compl_right.mono_left (image_mono ball_subset_closedBall)
  obtain ⟨W, hWW, hW, hwW⟩ := _root_.mem_nhds_iff.1 (eventually_nhdsWithin_iff.1 haxis)
  have hfar : IsClosed (g '' (sphere 0 1 \ W)) := (((isCompact_sphere _ _).diff hW)
    |>.image_of_continuousOn (hg.continuousOn.mono (sdiff_subset.trans sphere_subset_closedBall)))
      |>.isClosed
  have hwfar : g w ∉ g '' (sphere 0 1 \ W) := fun ⟨v, hv, h⟩ =>
    hv.2 (hg.injOn (sphere_subset_closedBall hv.1) (mem_closedBall_zero_iff.2 hw.le) h ▸ hwW)
  obtain ⟨ρ, hρ, hball⟩ : ∃ ρ > 0, ball (0 : EuclideanSpace ℝ (Fin 2)) ρ ⊆
      c.target ∩ c.symm ⁻¹' (g '' (sphere 0 1 \ W))ᶜ := by
    refine Metric.mem_nhds_iff.1 (inter_mem (c.open_target.mem_nhds (hc0 ▸ c.map_source hwc)) ?_)
    rw [← hc0]
    exact (c.continuousAt_symm (c.map_source hwc)).preimage_mem_nhds
      (by rw [c.left_inv hwc]; exact hfar.isOpen_compl.mem_nhds hwfar)
  set K := c.source ∩ c ⁻¹' ball 0 ρ
  have hKo : IsOpen K := c.isOpen_inter_preimage isOpen_ball
  have hwK : g w ∈ K := ⟨hwc, by rw [mem_preimage, hc0]; exact mem_ball_self hρ⟩
  have hKrim : ∀ u ∈ K, u ∈ g '' sphere 0 1 → c u 0 = 0 := fun u hu ⟨v, hv, hvu⟩ => by
    have hnot := (hball hu.2).2
    rw [mem_preimage, c.left_inv hu.1] at hnot
    have hvW : v ∈ W := by_contra fun h => hnot ⟨v, ⟨hv, h⟩, hvu⟩
    exact hvu ▸ hWW hvW hv (hvu ▸ hu.1)
  have hhalf : ∀ s : ℝ, (∀ u ∈ K, 0 < s * c u 0 → u ∈ I) ∨ ∀ u ∈ K, 0 < s * c u 0 → u ∈ E := by
    intro s
    have hC : Convex ℝ {v : EuclideanSpace ℝ (Fin 2) | 0 < s * v 0} :=
      convex_halfSpace_gt ⟨fun x y => by simp [mul_add], fun a x => by simp; ring⟩ 0
    have hsub : c.symm '' (ball 0 ρ ∩ {v | 0 < s * v 0}) ⊆ I ∪ E := by
      rintro _ ⟨v, hv, rfl⟩
      by_cases h : c.symm v ∈ g '' closedBall 0 1
      · obtain ⟨u, hu, e⟩ := h
        rcases (mem_closedBall_zero_iff.1 hu).lt_or_eq with h' | h'
        · exact .inl ⟨u, mem_ball_zero_iff.2 h', e⟩
        · have hvs := c.map_target (hball hv.1).1
          have h0 := hKrim _ ⟨hvs, by rw [mem_preimage, c.right_inv (hball hv.1).1]; exact hv.1⟩
            ⟨u, mem_sphere_zero_iff_norm.2 h', e⟩
          rw [c.right_inv (hball hv.1).1] at h0
          have := hv.2
          rw [mem_ofPred_eq, h0, mul_zero] at this
          exact absurd this (lt_irrefl _)
      · exact .inr h
    exact ((((convex_ball _ _).inter hC).isPreconnected.image _ (c.continuousOn_symm.mono
      fun v hv => (hball hv.1).1)).subset_or_subset hIo hEo hdis hsub).imp
        (fun h u hu hp => h ⟨c u, ⟨hu.2, hp⟩, c.left_inv hu.1⟩)
        fun h u hu hp => h ⟨c u, ⟨hu.2, hp⟩, c.left_inv hu.1⟩
  have hdense : ∀ u ∈ K, 0 ≤ c u 0 → u ∈ closure (K ∩ {u | 0 < c u 0}) := fun u hu h0 => by
    set v₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have hv₁ : v₁ 0 = 1 := by simp [v₁]
    have hcont : Tendsto (fun δ : ℝ => c u + δ • v₁) (𝓝[>] 0) (𝓝 (c u)) := by
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      simpa using (by fun_prop : Continuous fun δ : ℝ => c u + δ • v₁).tendsto 0
    have h2 := (c.continuousAt_symm (c.map_source hu.1)).tendsto.comp hcont
    rw [c.left_inv hu.1] at h2
    refine mem_closure_of_tendsto h2 ?_
    filter_upwards [hcont.eventually (isOpen_ball.mem_nhds hu.2), self_mem_nhdsWithin] with δ hδ hδ0
    refine ⟨⟨c.map_target (hball hδ).1, ?_⟩, ?_⟩
    · show c (c.symm _) ∈ ball 0 ρ
      rwa [c.right_inv (hball hδ).1]
    · show 0 < c (c.symm (c u + δ • v₁)) 0
      rw [c.right_inv (hball hδ).1, PiLp.add_apply, PiLp.smul_apply, hv₁, smul_eq_mul, mul_one]
      linarith [mem_Ioi.1 hδ0]
  refine ⟨K, hKo, hwK, fun u hu => hu.1, ?_⟩
  rcases hhalf 1 with hp | hp <;> rcases hhalf (-1) with hm | hm
  · refine absurd (mem_interior.2 ⟨K, fun u hu => ?_, hKo, hwK⟩) (hg.notMem_interior hZ hw)
    rcases lt_or_ge (c u 0) 0 with h | h
    · exact image_mono ball_subset_closedBall (hm u hu (by linarith))
    · refine closure_minimal ?_ hg.isCompact_image.isClosed (hdense u hu h)
      exact fun v hv =>
        image_mono ball_subset_closedBall (hp v hv.1 (by linarith [show 0 < c v 0 from hv.2]))
  · exact ⟨1, one_ne_zero, hp, fun u hu h => hm u hu (by linarith)⟩
  · exact ⟨-1, by norm_num, hm, fun u hu h => hp u hu (by linarith)⟩
  · exfalso
    obtain ⟨u, huK, huI⟩ := mem_closure_iff.1 (hg.mem_closure_image_ball hw.le) K hKo hwK
    rcases lt_or_ge (c u 0) 0 with h | h
    · exact disjoint_left.1 hdis huI (hm u huK (by linarith))
    · obtain ⟨v, hvI, hvK, hv0⟩ := mem_closure_iff.1 (hdense u huK h) I hIo huI
      exact disjoint_left.1 hdis hvI (hp v hvK (by linarith [show 0 < c v 0 from hv0]))

/-- A loop that meets a neighbourhood in an axis can be run into the inside first. -/
private theorem exists_entering_loop {I K : Set Z} {φ : Z → ℝ} (hK : IsOpen K)
    (hφ : ContinuousOn φ K) {τ : ℝ → Z} (hτ : Continuous τ) (hper : ∀ t, τ (t + 1) = τ t)
    (hτi : ∀ u v, |u - v| < 1 → τ u = τ v → u = v) (h0 : τ 0 ∈ K) (hφ0 : φ (τ 0) = 0)
    (hinj : InjOn φ (range τ ∩ K)) (hin : ∀ u ∈ K, 0 < φ u → u ∈ I)
    (hout : ∀ u ∈ K, φ u < 0 → u ∉ I) :
    ∃ σ : ℝ → Z, Continuous σ ∧ σ 0 = τ 0 ∧ range σ ⊆ range τ ∧ InjOn σ (Ico 0 1) ∧
      ∃ a b, 0 < a ∧ a < b ∧ b < 1 ∧ (∀ t ∈ Ioc 0 a, σ t ∈ I) ∧ σ b ∉ I := by
  obtain ⟨δ, hδ, hδK⟩ := Metric.mem_nhds_iff.1
    (hτ.continuousAt.preimage_mem_nhds (hK.mem_nhds h0))
  set η := min (δ / 2) (1 / 4)
  have hη : 0 < η := lt_min (by linarith) (by norm_num)
  have hη4 : η ≤ 1 / 4 := min_le_right _ _
  have hτK : ∀ t ∈ Icc (-η) η, τ t ∈ K := fun t ht => hδK (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact (abs_le.2 ht).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ)))
  have hf : InjOn (φ ∘ τ) (Icc (-η) η) := fun u hu v hv h => hτi u v
    (abs_lt.2 ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩)
    (hinj ⟨mem_range_self u, hτK u hu⟩ ⟨mem_range_self v, hτK v hv⟩ h)
  have h0I : (0 : ℝ) ∈ Icc (-η) η := ⟨by linarith, hη.le⟩
  have hηI : η ∈ Icc (-η) η := ⟨by linarith, le_rfl⟩
  rcases (hφ.comp hτ.continuousOn hτK).strictMonoOn_of_injOn_Icc' (by linarith) hf with hm | hm
  · refine ⟨τ, hτ, rfl, subset_rfl, fun u hu v hv => hτi u v
      (abs_lt.2 ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩), η, 1 - η, hη,
      by linarith, by linarith, fun t ht => ?_, ?_⟩
    · have hI : t ∈ Icc (-η) η := ⟨by linarith [ht.1], ht.2⟩
      exact hin _ (hτK t hI) (hφ0 ▸ hm h0I hI ht.1)
    · rw [show 1 - η = -η + 1 by ring, hper]
      exact hout _ (hτK _ ⟨le_rfl, by linarith⟩)
        (hφ0 ▸ hm ⟨le_rfl, by linarith⟩ h0I (by linarith))
  · refine ⟨fun t => τ (-t), hτ.comp continuous_neg, by simp, range_subset_iff.2 fun t =>
      mem_range_self _, fun u hu v hv h => neg_injective (hτi (-u) (-v)
        (abs_lt.2 ⟨by linarith [hu.2, hv.1], by linarith [hu.1, hv.2]⟩) h), η, 1 - η, hη,
      by linarith, by linarith, fun t ht => ?_, ?_⟩
    · have hI : -t ∈ Icc (-η) η := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      exact hin _ (hτK _ hI) (hφ0 ▸ hm hI h0I (by linarith [ht.1]))
    · show τ (-(1 - η)) ∉ I
      rw [← hper, show -(1 - η) + 1 = η by ring]
      exact hout _ (hτK η hηI) (hφ0 ▸ hm h0I hηI hη)


/-- A compact one-manifold that crosses the rim of a disc of a surface at a point enters the disc
there and leaves it at another point, along a chord. -/
theorem exists_chord_of_axes [T2Space Z] (hZ : HasPlaneCharts Z) {g : ℂ → Z} (hg : IsDiscMap g)
    {A : Set Z} (hA : IsCompact A) (hArcs : HasArcs A) {w : ℂ} (hw : ‖w‖ = 1)
    {c : OpenPartialHomeomorph Z (EuclideanSpace ℝ (Fin 2))} (hwc : g w ∈ c.source)
    (hc0 : c (g w) = 0) (hcA : ∀ u ∈ c.source, u ∈ A ↔ c u 1 = 0)
    (haxis : ∀ᶠ v in 𝓝[sphere 0 1] w, g v ∈ c.source → c (g v) 0 = 0) :
    ∃ e : ℝ → ℂ, IsDiscArc e ∧ e 0 = w ∧ MapsTo (g ∘ e) (Icc 0 1) A := by
  classical
  obtain ⟨K, hKo, hwK, hKc, s, hs, hin, hout⟩ :=
    exists_sides_of_rim_axis hZ hg hw hwc hc0 haxis
  have hwD : w ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hw.le
  have hwA : g w ∈ A := (hcA _ hwc).2 (by rw [hc0]; simp)
  set I := g '' ball 0 1
  have hIo : IsOpen I := hg.isOpen_image_ball hZ
  -- the component of the curve as a loop
  obtain ⟨γ, hγi, hγr⟩ := exists_circle_range_eq hA hArcs hwA
  obtain ⟨θ, hθ⟩ : g w ∈ range γ := hγr ▸ mem_connectedComponentIn hwA
  obtain ⟨y, -, rfl⟩ := exists_exp_pi_mul_eq θ
  have hγA : ∀ u, γ u ∈ A := fun u =>
    connectedComponentIn_subset A (g w) (hγr.subset (mem_range_self u))
  set τ : ℝ → Z := fun t => γ (Circle.exp (π * y + 2 * π * t))
  have hτ0 : τ 0 = g w := by simp [τ, hθ]
  have hcont : ContinuousOn (fun u => s * c u 0) K :=
    continuousOn_const.mul ((continuous_apply (0 : Fin 2)).comp_continuousOn
      ((PiLp.continuous_ofLp 2 _).comp_continuousOn (c.continuousOn.mono hKc)))
  obtain ⟨σ, hσc, hσ0, hσr, hσi, a, b, ha, hab, hb, hpos, hneg⟩ := exists_entering_loop
    (I := I) hKo hcont (τ := τ) (γ.continuous.comp (by fun_prop))
    (fun t => by
      simp only [τ, mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi])
    (fun u v huv h => by
      have := eq_of_exp_eq_exp (a := π * y + 2 * π * u) (b := π * y + 2 * π * v) (by
        rw [show π * y + 2 * π * u - (π * y + 2 * π * v) = 2 * π * (u - v) by ring, abs_mul,
          abs_of_pos Real.two_pi_pos]
        exact mul_lt_of_lt_one_right Real.two_pi_pos huv) (hγi h)
      exact mul_left_cancel₀ Real.two_pi_pos.ne' (add_left_cancel this))
    (hτ0 ▸ hwK) (by rw [hτ0, hc0]; simp)
    (by
      rintro u ⟨⟨t, rfl⟩, hu⟩ v ⟨⟨t', rfl⟩, hv⟩ h
      refine c.injOn (hKc hu) (hKc hv) ?_
      ext i
      fin_cases i
      · exact mul_left_cancel₀ hs h
      · exact ((hcA _ (hKc hu)).1 (hγA _)).trans ((hcA _ (hKc hv)).1 (hγA _)).symm)
    hin (fun u hu h hI => hout u hu h (image_mono ball_subset_closedBall hI))
  have hσA : ∀ t, σ t ∈ A := fun t => by
    obtain ⟨t', ht'⟩ := hσr (mem_range_self t)
    rw [← ht']
    exact hγA _
  rw [hτ0] at hσ0
  -- the first exit
  set S := Icc a b ∩ σ ⁻¹' Iᶜ
  have hScl : IsClosed S := isClosed_Icc.inter (hIo.isClosed_compl.preimage hσc)
  have hSne : b ∈ S := ⟨right_mem_Icc.2 hab.le, hneg⟩
  have hSb : BddBelow S := ⟨a, fun t ht => ht.1.1⟩
  set T := sInf S
  have hTS : T ∈ S := hScl.csInf_mem ⟨_, hSne⟩ hSb
  have hT1 : T < 1 := (csInf_le hSb hSne).trans_lt hb
  have hT0 : 0 < T := ha.trans_le hTS.1.1
  have hmid : ∀ t ∈ Ioo 0 T, σ t ∈ I := fun t ht => by
    by_contra h
    rcases le_or_gt t a with h' | h'
    · exact h (hpos t ⟨ht.1, h'⟩)
    · exact ht.2.not_ge (csInf_le hSb ⟨⟨h'.le, ht.2.le.trans (csInf_le hSb hSne)⟩, h⟩)
  have hcl : ∀ t ∈ Icc 0 T, σ t ∈ g '' closedBall 0 1 := fun t ht => by
    have h := map_mem_closure hσc (by rwa [closure_Ioo hT0.ne] : t ∈ closure (Ioo 0 T)) hmid
    exact closure_minimal (image_mono ball_subset_closedBall) hg.isCompact_image.isClosed h
  set e : ℝ → ℂ := fun t => invFunOn g (closedBall 0 1) (σ (t * T))
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, t * T ∈ Icc 0 T := fun t ht =>
    ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have hev : ∀ t ∈ Icc (0 : ℝ) 1, g (e t) = σ (t * T) ∧ e t ∈ closedBall 0 1 := fun t ht =>
    ⟨invFunOn_eq (hcl _ (hmem t ht)), invFunOn_mem (hcl _ (hmem t ht))⟩
  have he0 : e 0 = w := by
    show invFunOn g _ (σ (0 * T)) = w
    rw [zero_mul, hσ0]
    exact hg.injOn.leftInvOn_invFunOn hwD
  refine ⟨e, ⟨?_, fun u hu v hv h => ?_, he0 ▸ hw, ?_, fun t ht => ?_⟩, he0, fun t ht => ?_⟩
  · exact (continuousOn_invFunOn (isCompact_closedBall _ _) hg.continuousOn hg.injOn).comp
      (hσc.comp (continuous_id.mul continuous_const)).continuousOn fun t ht => hcl _ (hmem t ht)
  · have h' : σ (u * T) = σ (v * T) := by rw [← (hev u hu).1, h, (hev v hv).1]
    exact mul_right_cancel₀ hT0.ne' (hσi ⟨(hmem u hu).1, (hmem u hu).2.trans_lt hT1⟩
      ⟨(hmem v hv).1, (hmem v hv).2.trans_lt hT1⟩ h')
  · obtain ⟨h1, h2⟩ := hev 1 (right_mem_Icc.2 zero_le_one)
    rcases (mem_closedBall_zero_iff.1 h2).lt_or_eq with h | h
    · exact absurd ⟨_, mem_ball_zero_iff.2 h, h1.trans (by rw [one_mul])⟩ hTS.2
    · exact h
  · obtain ⟨h1, h2⟩ := hev t (Ioo_subset_Icc_self ht)
    obtain ⟨v, hv, hvσ⟩ := hmid (t * T) ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    rwa [hg.injOn h2 (ball_subset_closedBall hv) (h1.trans hvσ.symm)]
  · obtain ⟨h1, h2⟩ := hev t ht
    rw [comp_apply, h1]
    exact hσA _

end Canon.Sutured
