/-
Connected Riemann surfaces have a countable basis.
-/
import Canon.Lemmas.FloerAnalysis.NICE.Green
import Canon.Lemmas.RiemannSurface.Conjugates

/-!
# Radó's theorem

Riemann surfaces are not asked to have a countable basis, because they have one.

## Main results

* `RiemannSurface.secondCountableTopology`: **Radó's theorem**, a connected Riemann surface has a
  countable basis.
* `RiemannSurface.secondCountableTopology_iff`: a Riemann surface has a countable basis exactly when
  it has at most countably many components.
-/

open Set Filter Topology Metric TopologicalSpace FloerAnalysis

namespace RiemannSurface

/-- A connected set stays connected without a closed set that has a neighbourhood in it which stays
connected. -/
theorem isPreconnected_sdiff {X : Type*} [TopologicalSpace X] {V D K : Set X}
    (hV : IsPreconnected V) (hVo : IsOpen V) (hD : IsOpen D) (hK : IsClosed K) (hKD : K ⊆ D)
    (hDV : D ⊆ V) (hDK : IsPreconnected (D \ K)) : IsPreconnected (V \ K) := by
  have key : ∀ A B : Set X, IsOpen A → IsOpen B → V \ K ⊆ A ∪ B → (V \ K) ∩ (A ∩ B) = ∅ →
      D \ K ⊆ A → V \ K ⊆ A ∨ V \ K ⊆ B := by
    intro A B hA hB hAB hd hDA
    refine (isPreconnected_iff_subset_of_disjoint.1 hV _ _ (((hVo.sdiff hK).inter hA).union hD)
      ((hVo.sdiff hK).inter hB) (fun x hx => ?_) (eq_empty_of_forall_notMem ?_)).imp
        (fun h x hx => (h hx.1).elim (fun h => h.2) fun h => hDA ⟨h, hx.2⟩) fun h x hx => (h hx.1).2
    · by_cases hxK : x ∈ K
      · exact Or.inl (Or.inr (hKD hxK))
      · exact (hAB ⟨hx, hxK⟩).imp (fun h => Or.inl ⟨⟨hx, hxK⟩, h⟩) fun h => ⟨⟨hx, hxK⟩, h⟩
    · rintro x ⟨-, h1, h2⟩
      exact hd.subset ⟨h2.1, h1.elim (fun h => h.2) fun h => hDA ⟨h, h2.1.2⟩, h2.2⟩
  refine isPreconnected_iff_subset_of_disjoint.2 fun A B hA hB hAB hd => ?_
  have hDV' : D \ K ⊆ V \ K := sdiff_subset_sdiff_left hDV
  rcases isPreconnected_iff_subset_of_disjoint.1 hDK A B hA hB (hDV'.trans hAB)
    (subset_empty_iff.1 ((inter_subset_inter_left _ hDV').trans hd.subset)) with h | h
  · exact key A B hA hB hAB hd h
  · exact (key B A hB hA (by rwa [union_comm]) (by rwa [inter_comm B A]) h).symm

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- Harmonic functions on an open subset, as functions on this subset. -/
theorem harmonicInCharts_subtype {u : S → ℝ} {W : Opens S} (h : HarmonicInCharts u W) :
    HarmonicInCharts (fun x : W => u x) univ := by
  intro x _
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 (h x x.2)
  rw [Opens.chartAt_eq]
  filter_upwards [((chartAt ℂ x.1).subtypeRestr ⟨x⟩).open_target.mem_nhds
    (mem_chart_target ℂ x)] with z hz
  exact congrArg u ((chartAt ℂ x.1).subtypeRestr_symm_eqOn ⟨x⟩ hz)

/-- A round annulus in a chart is connected. -/
theorem isPreconnected_chartAnnulus {y : S} {c : ℂ} {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (hsub : closedBall c R ⊆ (chartAt ℂ y).target) : IsPreconnected
      ((chartAt ℂ y).symm '' ball c R \ (chartAt ℂ y).symm '' closedBall c r) := by
  have hR := ball_subset_closedBall.trans hsub
  rw [← InjOn.image_sdiff_subset ((chartAt ℂ y).symm.injOn.mono hR) (closedBall_subset_ball hrR)]
  refine IsPreconnected.image ?_ _ ((chartAt ℂ y).continuousOn_symm.mono (sdiff_subset.trans hR))
  -- polar coordinates
  have e : ball c R \ closedBall c r =
      (fun p : ℝ × ℝ => c + p.1 * Complex.exp (p.2 * Complex.I)) '' (Ioo r R ×ˢ univ) := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      rw [mem_ball, dist_eq_norm] at h1
      rw [mem_closedBall, dist_eq_norm, not_le] at h2
      exact ⟨(‖z - c‖, Complex.arg (z - c)), ⟨⟨h2, h1⟩, trivial⟩, by
        simp [Complex.norm_mul_exp_arg_mul_I]⟩
    · rintro ⟨⟨s, t⟩, ⟨⟨h1, h2⟩, -⟩, rfl⟩
      have hs : 0 < s := hr.trans_lt h1
      simp [dist_eq_norm, Complex.norm_exp_ofReal_mul_I, abs_of_pos hs, h1, h2]
  rw [e]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)

variable [RiemannSurface S]

/-- The complement of a disk in a chart has a barrier. -/
theorem exists_barrier {y : S} {c : ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hsub : closedBall c R ⊆ (chartAt ℂ y).target) : ∃ b : S → ℝ,
      ContinuousOn b ((chartAt ℂ y).symm '' closedBall c r)ᶜ ∧
      (∀ x ∈ ((chartAt ℂ y).symm '' closedBall c r)ᶜ, 0 < b x) ∧
      SupportedAbove ((chartAt ℂ y).symm '' closedBall c r)ᶜ b ∧
      ∀ ζ ∈ (chartAt ℂ y).symm '' sphere c r, Tendsto b (𝓝 ζ) (𝓝 0) := by
  classical
  set φ := chartAt ℂ y
  obtain ⟨hDo, -, hEc, -⟩ := chartDisk (hr.trans hrR) hsub
  have hR := ball_subset_closedBall.trans hsub
  have hlog : Real.log r < Real.log R := Real.log_lt_log hr hrR
  set A := 2 / (Real.log R - Real.log r)
  have hA : 0 < A := div_pos two_pos (sub_pos.2 hlog)
  let g : S → ℝ := fun x => A * (Real.log ‖φ x - c‖ - Real.log r)
  have hgz : ∀ {z}, z ∈ ball c R → g (φ.symm z) = A * (Real.log ‖z - c‖ - Real.log r) :=
    fun hz => by simp only [g, φ.right_inv (hR hz)]
  have hg : ∀ {z}, z ∈ φ.target → z ≠ c → ContinuousAt g (φ.symm z) := fun {z} hz hzc => by
    refine continuousAt_const.mul ((ContinuousAt.log (((φ.continuousAt (φ.map_target hz)).fun_sub
      continuousAt_const).norm) ?_).sub continuousAt_const)
    rwa [φ.right_inv hz, norm_ne_zero_iff, sub_ne_zero]
  let b : S → ℝ := fun x => if x ∈ φ.symm '' ball c R then min (g x) 1 else 1
  have hb1 : ∀ x, b x ≤ 1 := fun x => by
    simp only [b]
    split_ifs
    exacts [min_le_right _ _, le_rfl]
  have hb : ∀ {z}, z ∈ ball c R → b =ᶠ[𝓝 (φ.symm z)] fun x => min (g x) 1 := fun hz => by
    filter_upwards [hDo.mem_nhds (mem_image_of_mem _ hz)] with x hx
    exact if_pos hx
  have hb' : ∀ {x}, x ∉ φ.symm '' ball c R → b =ᶠ[𝓝 x] fun _ => 1 := fun {x} hx => by
    by_cases hxE : x ∈ φ.symm '' closedBall c R
    · obtain ⟨z, hz, rfl⟩ := hxE
      have hzR : ‖z - c‖ = R := by
        rw [← dist_eq_norm]
        exact le_antisymm hz (not_lt.1 fun h => hx ⟨z, h, rfl⟩)
      have h1 : 1 < g (φ.symm z) := by
        simp only [g, φ.right_inv (hsub hz), hzR, A, div_mul_cancel₀ _ (sub_pos.2 hlog).ne']
        exact one_lt_two
      filter_upwards [(hg (hsub hz) (by
        rintro rfl
        simp [(hr.trans hrR).ne] at hzR)).eventually_const_lt h1] with x hx
      simp only [b, min_eq_right hx.le, ite_self]
    · filter_upwards [hEc.isClosed.isOpen_compl.mem_nhds hxE] with x hx
      exact if_neg fun h => hx (image_mono ball_subset_closedBall h)
  have hU : ∀ {z}, φ.symm z ∉ φ.symm '' closedBall c r → r < ‖z - c‖ := fun h =>
    not_le.1 fun h' => h ⟨_, by rwa [mem_closedBall, dist_eq_norm], rfl⟩
  have hc : ∀ {z}, r < ‖z - c‖ → z ≠ c := fun h e => by
    rw [e, sub_self, norm_zero] at h
    exact hr.not_gt h
  refine ⟨b, fun x hx => ContinuousAt.continuousWithinAt ?_, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · by_cases hxD : x ∈ φ.symm '' ball c R
    · obtain ⟨z, hz, rfl⟩ := hxD
      exact ContinuousAt.congr ((hg (hR hz) (hc (hU hx))).min continuousAt_const) (hb hz).symm
    · exact continuousAt_const.congr (hb' hxD).symm
  · by_cases hxD : x ∈ φ.symm '' ball c R
    · obtain ⟨z, hz, rfl⟩ := hxD
      rw [(hb hz).self_of_nhds]
      exact lt_min (hgz hz ▸ mul_pos hA (sub_pos.2 (Real.log_lt_log hr (hU hx)))) one_pos
    · rw [(hb' hxD).self_of_nhds]
      exact one_pos
  · by_cases hx1 : b x = 1
    · exact ⟨fun _ => 1, Eventually.of_forall fun _ => harmonicInCharts_const _,
        Eventually.of_forall hb1, hx1⟩
    · have hxD : x ∈ φ.symm '' ball c R := by
        by_contra hxD
        exact hx1 (hb' hxD).self_of_nhds
      obtain ⟨z, hz, rfl⟩ := hxD
      refine ⟨g, ?_, (hb hz).mono fun x hx => hx.trans_le (min_le_left _ _), ?_⟩
      · have hφ := φ.continuousAt (φ.map_target (hR hz))
        filter_upwards [φ.open_source.mem_nhds (φ.map_target (hR hz)), hφ.eventually_ne (by
          rw [φ.right_inv (hR hz)]
          exact hc (hU hx))] with x h1 h2
        exact (((harmonicInCharts_log_chartAt y c).sub (harmonicInCharts_const _)).const_mul A).mono
          (singleton_subset_iff.2 ⟨h1, h2⟩)
      · rw [(hb hz).self_of_nhds] at hx1 ⊢
        exact min_eq_left (le_of_not_ge fun h => hx1 (min_eq_right h))
  · rintro _ ⟨z, hz, rfl⟩
    have hzr : ‖z - c‖ = r := by rwa [← dist_eq_norm]
    have hzR : z ∈ ball c R := (mem_sphere.1 hz).trans_lt hrR
    refine Tendsto.congr' (hb hzR).symm ?_
    have h1 : Tendsto (fun x => min (g x) 1) (𝓝 (φ.symm z)) (𝓝 (min (g (φ.symm z)) 1)) :=
      (hg (hR hzR) (ne_of_mem_sphere hz hr.ne')).min continuousAt_const
    rwa [hgz hzR, hzr, sub_self, mul_zero, min_eq_left zero_le_one] at h1

/-- **Radó's theorem**: a connected Riemann surface has a countable basis. -/
theorem secondCountableTopology (S : Type*) [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [PreconnectedSpace S] : SecondCountableTopology S := by
  obtain _ | ⟨⟨x₀⟩⟩ := isEmpty_or_nonempty S
  · infer_instance
  set φ := chartAt ℂ x₀
  set c := φ x₀
  obtain ⟨R, hR, hsub⟩ := exists_closedBall_subset isOpen_univ (mem_univ x₀)
  replace hsub : closedBall c R ⊆ φ.target := fun z hz => (hsub hz).1
  have hr : 0 < R / 2 := half_pos hR
  have hrR : R / 2 < R := half_lt_self hR
  obtain ⟨hDo, -, -, -⟩ := chartDisk hR hsub
  obtain ⟨hBo, hBK, hKc, hKs⟩ := chartDisk hr ((closedBall_subset_closedBall hrR.le).trans hsub)
  set K := φ.symm '' closedBall c (R / 2)
  have hU : IsOpen Kᶜ := hKc.isClosed.isOpen_compl
  have hUc : IsPreconnected Kᶜ := by
    rw [compl_eq_univ_sdiff]
    exact isPreconnected_sdiff isPreconnected_univ isOpen_univ hDo hKc.isClosed
      (image_mono (closedBall_subset_ball hrR)) (subset_univ _)
      (isPreconnected_chartAnnulus hr.le hrR hsub)
  have hUne : closure Kᶜ ≠ univ := by
    rw [closure_compl]
    exact fun h => (compl_univ_iff.1 h).subset (mem_interior.2 ⟨_,
      image_mono ball_subset_closedBall, hBo, c, mem_ball_self hr,
        φ.left_inv (mem_chart_source ℂ x₀)⟩)
  obtain ⟨b, hbc, hb0, hbs, hbt⟩ := exists_barrier hr hrR hsub
  -- a point outside of the disk
  obtain ⟨p, hp⟩ : (Kᶜ).Nonempty := by
    refine ⟨φ.symm (c + (3 / 4 * R : ℝ)), ?_⟩
    have h1 : c + (3 / 4 * R : ℝ) ∈ closedBall c R := by
      simp only [mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (show 0 < 3 / 4 * R by positivity)]
      linarith
    rintro ⟨z, hz, e⟩
    rw [φ.symm.injOn (hsub (closedBall_subset_closedBall hrR.le hz)) (hsub h1) e, mem_closedBall,
      dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)] at hz
    linarith
  obtain ⟨g, hg, -, ⟨h, hh, hgh⟩, -⟩ := exists_green hU hUc hUne (fun ζ hζ => ⟨b, hbc, hb0, hbs,
    (hbt ζ (hKs (frontier_closure_subset (by rwa [hBK, ← frontier_compl])))).mono_left
      nhdsWithin_le_nhds⟩) hp
  set ψ := chartAt ℂ p
  obtain ⟨ρ, hρ, hρs⟩ := exists_closedBall_subset hU hp
  have hρt : closedBall (ψ p) ρ ⊆ ψ.target := fun z hz => (hρs hz).1
  have hψp : ψ.symm (ψ p) = p := ψ.left_inv (mem_chart_source ℂ p)
  -- the complement of the disk and of the point
  let W : Opens S := ⟨Kᶜ \ {p}, hU.sdiff isClosed_singleton⟩
  have hWc : PreconnectedSpace W := isPreconnected_iff_preconnectedSpace.1 <|
    isPreconnected_sdiff hUc hU (chartDisk hρ hρt).1 isClosed_singleton
      (singleton_subset_iff.2 ⟨_, mem_ball_self hρ, hψp⟩)
      (image_subset_iff.2 fun z hz => (hρs (ball_subset_closedBall hz)).2) (by
        have h1 := isPreconnected_chartAnnulus le_rfl hρ hρt
        rwa [closedBall_zero, image_singleton, hψp] at h1)
  have hlim : Tendsto (fun z => g (ψ.symm z)) (𝓝[≠] ψ p) atTop := by
    refine Tendsto.congr' (hgh.mono fun _ h => h.symm) ?_
    simp only [sub_eq_add_neg (h _)]
    exact (hh.1.continuousAt.mono_left nhdsWithin_le_nhds).add_atTop (tendsto_neg_atBot_atTop.comp
      (Real.tendsto_log_nhdsNE_zero.comp ((tendsto_norm_sub_self_nhdsNE _).mono_right
        (nhdsWithin_mono _ fun _ h => ne_of_gt h))))
  have hW : ∀ᶠ z in 𝓝[≠] ψ p, ψ.symm z ∈ W := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ hρ), self_mem_nhdsWithin]
      with z hz hne
    exact ⟨(hρs hz).2, fun h => hne (ψ.symm.injOn (hρt hz) (mem_chart_target ℂ p)
      (h.trans hψp.symm))⟩
  obtain ⟨z₁, hz₁⟩ := hW.exists
  obtain ⟨z₂, hz₂, hlt⟩ := (hW.and (hlim.eventually_gt_atTop (g (ψ.symm z₁)))).exists
  have hWs : SecondCountableTopology W := secondCountableTopology_of_harmonicInCharts
    (harmonicInCharts_subtype hg) (x₁ := ⟨_, hz₁⟩) (x₂ := ⟨_, hz₂⟩) hlt.ne
  have (i : Fin 3) : SecondCountableTopology (![(W : Set S), φ.source, ψ.source] i) := by
    fin_cases i
    exacts [hWs, φ.secondCountableTopology_source, ψ.secondCountableTopology_source]
  refine secondCountableTopology_of_countable_cover (fun i => ?_)
    (iUnion_eq_univ_iff.2 fun x => ?_ : ⋃ i, ![(W : Set S), φ.source, ψ.source] i = univ)
  · fin_cases i
    exacts [W.isOpen, φ.open_source, ψ.open_source]
  · by_cases hxK : x ∈ K
    · obtain ⟨z, hz, rfl⟩ := hxK
      exact ⟨1, φ.map_target (hsub (closedBall_subset_closedBall hrR.le hz))⟩
    · by_cases hxp : x = p
      · exact ⟨2, hxp ▸ mem_chart_source ℂ p⟩
      · exact ⟨0, hxK, hxp⟩

/-- **Countable bases.**  A Riemann surface has a countable basis exactly when it has at most
countably many components. -/
theorem secondCountableTopology_iff :
    SecondCountableTopology S ↔ Countable (ConnectedComponents S) := by
  have hL := ChartedSpace.locallyConnectedSpace ℂ S
  constructor
  · intro h
    have := ConnectedComponents.discreteTopology_iff.2 fun x : S => isOpen_connectedComponent
    exact separableSpace_iff_countable.1
      (inferInstanceAs (SeparableSpace (Quotient (connectedComponentSetoid S))))
  · intro h
    have (c : ConnectedComponents S) :
        SecondCountableTopology ((↑) ⁻¹' {c} : Set S) := by
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
      rw [connectedComponents_preimage_singleton]
      have := isPreconnected_iff_preconnectedSpace.1 (isPreconnected_connectedComponent (x := x))
      exact secondCountableTopology (⟨connectedComponent x, isOpen_connectedComponent⟩ : Opens S)
    refine secondCountableTopology_of_countable_cover (fun c => ?_)
      (iUnion_eq_univ_iff.2 fun x => ⟨(x : ConnectedComponents S), rfl⟩ :
        ⋃ c : ConnectedComponents S, ((↑) ⁻¹' {c} : Set S) = univ)
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [connectedComponents_preimage_singleton]
    exact isOpen_connectedComponent

end RiemannSurface
