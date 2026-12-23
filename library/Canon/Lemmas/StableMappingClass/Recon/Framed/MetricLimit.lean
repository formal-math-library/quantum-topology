/-
Differentials of holomorphic functions on the curves of converging metrics.
-/
import Canon.Lemmas.StableMappingClass.Recon.Framed.MetricCurves
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Holomorphic functions on the curves of converging metrics

Let metrics on a surface converge in a smooth family and let functions holomorphic for them
converge locally uniformly near a point to a function holomorphic for the limit.  In isothermal
coordinates of the family they are holomorphic functions converging locally uniformly on a disc,
so their differentials on a fixed tangent vector converge too.

## Main results

* `StableMappingClass.Recon.eventually_subset_image`: a family of coordinates covers a fixed
  neighbourhood.
* `StableMappingClass.Recon.tendsto_curveDeriv_tangentVector`: the differentials converge.
-/

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

/-- **A continuous family of coordinates covers a fixed neighbourhood** of each value: near a
parameter the images of a neighbourhood of the point contain one neighbourhood of its image. -/
theorem eventually_subset_image {P X : Type*} [TopologicalSpace P] [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] {F : P → X → ℂ} {U : Set P} {N : Set X} {p₀ : P} (hU : U ∈ 𝓝 p₀)
    (hN : IsOpen N) (hc : ContinuousOn (fun w : P × X => F w.1 w.2) (U ×ˢ N))
    (he : ∀ p ∈ U, ∃ e : OpenPartialHomeomorph X ℂ, e.source = N ∧ EqOn e (F p) N) {x : X}
    (hx : x ∈ N) {V : Set X} (hV : V ∈ 𝓝 x) :
    ∃ W ∈ 𝓝 (F p₀ x), ∀ᶠ p in 𝓝 p₀, W ⊆ F p '' (V ∩ N) := by
  obtain ⟨K, hK, hKV, hKc⟩ := local_compact_nhds (inter_mem hV (hN.mem_nhds hx))
  set O := interior K
  have hxO : x ∈ O := mem_interior_iff_mem_nhds.2 hK
  obtain ⟨e₀, hs₀, heq₀⟩ := he p₀ (mem_of_mem_nhds hU)
  set z := F p₀ x
  have hS : IsCompact (K \ O) := hKc.diff isOpen_interior
  have hne : ∀ y ∈ K \ O, F p₀ y ≠ z := fun y hy h => hy.2 (by
    have hyN : y ∈ N := (hKV hy.1).2
    rw [← heq₀ hyN, ← show e₀ x = z from heq₀ hx] at h
    rwa [e₀.injOn (hs₀ ▸ hyN) (hs₀ ▸ hx) h])
  obtain ⟨δ, hδ, hδS⟩ : ∃ δ > (0 : ℝ), ∀ y ∈ K \ O, 2 * δ < dist (F p₀ y) z := by
    rcases (K \ O).eq_empty_or_nonempty with h0 | h0
    · exact ⟨1, one_pos, by simp [h0]⟩
    have hF : ContinuousOn (F p₀) (K \ O) :=
      hc.comp (f := fun y => (p₀, y)) (continuous_const.prodMk continuous_id).continuousOn
        fun y hy => ⟨mem_of_mem_nhds hU, (hKV hy.1).2⟩
    have hd : ContinuousOn (fun y => dist (F p₀ y) z) (K \ O) :=
      (continuous_id.dist continuous_const).comp_continuousOn hF
    obtain ⟨y₀, hy₀, hmin⟩ := hS.exists_isMinOn h0 hd
    have hpos : 0 < dist (F p₀ y₀) z := dist_pos.2 (hne y₀ hy₀)
    exact ⟨dist (F p₀ y₀) z / 3, by positivity, fun y hy => by
      have : dist (F p₀ y₀) z ≤ dist (F p₀ y) z := hmin hy
      linarith⟩
  have hat : ∀ y ∈ N, ContinuousAt (fun w : P × X => F w.1 w.2) (p₀, y) := fun y hy =>
    hc.continuousAt (prod_mem_nhds hU (hN.mem_nhds hy))
  have hev : ∀ᶠ p in 𝓝 p₀, ∀ y ∈ K \ O, δ < dist (F p y) z := by
    refine hS.eventually_forall_of_forall_eventually fun y hy => ?_
    exact ((hat y (hKV hy.1).2).dist continuousAt_const).eventually_const_lt (by
      linarith [hδS y hy])
  have hevx : ∀ᶠ p in 𝓝 p₀, dist (F p x) z < δ :=
    (ContinuousAt.comp (g := fun w : P × X => F w.1 w.2) (f := fun p => (p, x)) (hat x hx)
      (continuousAt_id.prodMk continuousAt_const)).eventually (ball_mem_nhds _ hδ)
  refine ⟨ball z δ, ball_mem_nhds _ hδ, ?_⟩
  filter_upwards [hev, hevx, hU] with p hp hpx hpU
  obtain ⟨e, hs, heq⟩ := he p hpU
  have hKs : K ⊆ e.source := fun y hy => hs ▸ (hKV hy).2
  have hcl : IsClosed (e '' K) := (hKc.image_of_continuousOn (e.continuousOn.mono hKs)).isClosed
  have hsub : ball z δ ⊆ e '' O := by
    refine (convex_ball z δ).isPreconnected.subset_left_of_subset_union
      (e.isOpen_image_of_subset_source isOpen_interior (interior_subset.trans hKs))
      hcl.isOpen_compl (disjoint_compl_right.mono_left (image_mono interior_subset))
      (fun u hu => ?_) ⟨e x, ?_, mem_image_of_mem _ hxO⟩
    · by_cases h : u ∈ e '' K
      · obtain ⟨y, hy, rfl⟩ := h
        by_cases hyO : y ∈ O
        · exact Or.inl (mem_image_of_mem _ hyO)
        · have := hp y ⟨hy, hyO⟩
          rw [heq (hKV hy).2, mem_ball] at hu
          linarith
      · exact Or.inr h
    · rw [heq hx]
      exact hpx
  refine hsub.trans ?_
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨y, hKV (interior_subset hy), (heq (hKV (interior_subset hy)).2).symm⟩

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace Plane X]
  [IsManifold (𝓡 2) ∞ X] (o : Manifold.Orientation (𝓡 2) X) {P : Type*} [NormedAddCommGroup P]
  [NormedSpace ℝ P] {U : Set P} {g : P → MetricField X}

/-- **The differentials of converging holomorphic functions converge** on a fixed vector. -/
theorem tendsto_curveDeriv_tangentVector (hU : IsOpen U) (hg : IsMetricFamilyOn U g) {α : Type*}
    {l : Filter α} {p : α → U} {p₀ : U} (hp : Tendsto p l (𝓝 p₀)) {H : α → X → ℂ} {H₀ : X → ℂ}
    {x : X} {N : Set X} (hN : IsOpen N) (hx : x ∈ N)
    (hH : ∀ᶠ a in l, ∀ y ∈ N, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      (H a ∘ (toIsothermal o (hg.isMetric (p a).2)).symm)
      (toIsothermal o (hg.isMetric (p a).2) y))
    (hH₀ : ∀ y ∈ N, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (H₀ ∘ (toIsothermal o (hg.isMetric p₀.2)).symm)
      (toIsothermal o (hg.isMetric p₀.2) y))
    (hlim : TendstoLocallyUniformlyOn H H₀ l N) (w : Plane) :
    Tendsto (fun a => curveDeriv (H a ∘ (toIsothermal o (hg.isMetric (p a).2)).symm)
        (toIsothermal o (hg.isMetric (p a).2) x) (tangentVector o (hg.isMetric (p a).2) x w)) l
      (𝓝 (curveDeriv (H₀ ∘ (toIsothermal o (hg.isMetric p₀.2)).symm)
        (toIsothermal o (hg.isMetric p₀.2) x) (tangentVector o (hg.isMetric p₀.2) x w))) := by
  obtain ⟨U', M, F, hU', hU'U, hM, hxM, hMc, he, hFc, hDc⟩ :=
    exists_isothermalChart_family o hU hg p₀.2 x
  have hpU : ∀ᶠ a in l, (p a : P) ∈ U' :=
    ((continuous_subtype_val.tendsto p₀).comp hp).eventually_mem hU'
  have : Nonempty (OpenPartialHomeomorph X ℂ) := (he p₀ (mem_of_mem_nhds hU')).nonempty
  choose! e hes heF hei using he
  have hp₀U : (p₀ : P) ∈ U' := mem_of_mem_nhds hU'
  -- the functions in the coordinates of the family
  set G : α → ℂ → ℂ := fun a => H a ∘ (e (p a)).symm
  set G₀ : ℂ → ℂ := H₀ ∘ (e p₀).symm
  have hfac : ∀ (q : U) (h : X → ℂ) (y : X), (q : P) ∈ U' → y ∈ M →
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (h ∘ (toIsothermal o (hg.isMetric q.2)).symm)
        (toIsothermal o (hg.isMetric q.2) y) →
      DifferentiableAt ℂ (h ∘ (e q).symm) (F q y) ∧
        ∀ D : Plane →L[ℝ] ℂ, mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (e q) y = D →
          curveDeriv (h ∘ (toIsothermal o (hg.isMetric q.2)).symm)
              (toIsothermal o (hg.isMetric q.2) y) (tangentVector o (hg.isMetric q.2) y w) =
            deriv (h ∘ (e q).symm) (F q y) * D w := by
    intro q h y hq hy hh
    have hys : y ∈ (e q).source := (hes q hq).symm ▸ hy
    set E : OpenPartialHomeomorph (IsothermalSurface o (hg.isMetric q.2)) ℂ := e q
    have hEat : E ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (IsothermalSurface o (hg.isMetric q.2)) :=
      mem_maximalAtlas_of_isIsothermalChart (hei q hq)
    have hsym : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) E.symm (E (toIsothermal o (hg.isMetric q.2) y)) :=
      ((contMDiffOn_symm_of_mem_maximalAtlas hEat).mdifferentiableOn (n := ω) (by simp)
        ).mdifferentiableAt (E.open_target.mem_nhds (E.map_source hys))
    obtain ⟨hEd, hEL⟩ := (hei q hq).curveDeriv_coe (hg := hg.isMetric q.2) hys w
    rw [← heF q hq hy]
    have hl : E.symm (E (toIsothermal o (hg.isMetric q.2) y)) =
        toIsothermal o (hg.isMetric q.2) y := E.left_inv hys
    have hG : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (h ∘ (e q).symm) (e q y) :=
      MDifferentiableAt.comp (g := h ∘ (toIsothermal o (hg.isMetric q.2)).symm) (f := E.symm)
        (e q y) (hl.symm ▸ hh) hsym
    refine ⟨mdifferentiableAt_iff_differentiableAt.1 hG, fun D hD => ?_⟩
    rw [show D w = _ from (congrArg (fun T : Plane →L[ℝ] ℂ => T w) hD).symm]
    have hev : h ∘ (toIsothermal o (hg.isMetric q.2)).symm
        =ᶠ[𝓝 (toIsothermal o (hg.isMetric q.2) y)]
          (h ∘ (e q).symm) ∘ (e q ∘ (toIsothermal o (hg.isMetric q.2)).symm) := by
      filter_upwards [E.open_source.mem_nhds hys] with u hu
      exact congrArg h (E.left_inv hu).symm
    change (mfderiv 𝓘(ℂ) 𝓘(ℂ) (h ∘ (toIsothermal o (hg.isMetric q.2)).symm)
      (toIsothermal o (hg.isMetric q.2) y) : ℂ →L[ℂ] ℂ) _ = _
    rw [hev.mfderiv_eq, mfderiv_comp (toIsothermal o (hg.isMetric q.2) y)
      (g := h ∘ (e q).symm) (f := e q ∘ (toIsothermal o (hg.isMetric q.2)).symm) hG hEd,
      mfderiv_eq_fderiv]
    change fderiv ℂ (h ∘ (e q).symm) (e q y) (curveDeriv _ _ _) = _
    rw [hEL, ← toSpanSingleton_deriv]
    exact mul_comm _ _
  -- they converge locally uniformly near the value at the point
  have hcM : ∀ V ∈ 𝓝 x, ∃ W ∈ 𝓝 (F p₀ x), ∀ᶠ a in l, W ⊆ F (p a) '' (V ∩ M) := fun V hV => by
    obtain ⟨W, hW, hev⟩ := eventually_subset_image hU' hM hFc
      (fun q hq => ⟨e q, hes q hq, heF q hq⟩) hxM hV
    exact ⟨W, hW, ((continuous_subtype_val.tendsto p₀).comp hp).eventually hev⟩
  have hinv : ∀ (q : P), q ∈ U' → ∀ y ∈ M, (e q).symm (F q y) = y := fun q hq y hy => by
    rw [← heF q hq hy]
    exact (e q).left_inv ((hes q hq).symm ▸ hy)
  obtain ⟨W, hW, hWa⟩ := hcM N (hN.mem_nhds hx)
  obtain ⟨W₀, hW₀, hW₀a⟩ : ∃ W₀ ∈ 𝓝 (F p₀ x), W₀ ⊆ F p₀ '' (N ∩ M) := by
    refine ⟨_, ?_, subset_rfl⟩
    rw [← image_congr fun y (hy : y ∈ N ∩ M) => heF p₀ hp₀U hy.2]
    refine ((e p₀).isOpen_image_of_subset_source (hN.inter hM) ?_).mem_nhds ?_
    · exact fun y hy => (hes p₀ hp₀U).symm ▸ hy.2
    · exact ⟨x, ⟨hx, hxM⟩, heF p₀ hp₀U hxM⟩
  obtain ⟨t, ht, htW⟩ := Metric.mem_nhds_iff.1 (inter_mem hW hW₀)
  have hG₀ : DifferentiableOn ℂ G₀ (ball (F p₀ x) t) := fun u hu => by
    obtain ⟨y, ⟨hyN, hyM⟩, rfl⟩ := hW₀a (htW hu).2
    exact (hfac p₀ H₀ y hp₀U hyM (hH₀ y hyN)).1.differentiableWithinAt
  have hGd : ∀ᶠ a in l, DifferentiableOn ℂ (G a) (ball (F p₀ x) t) := by
    filter_upwards [hWa, hpU, hH] with a ha hau haH u hu
    obtain ⟨y, ⟨hyN, hyM⟩, rfl⟩ := ha (htW hu).1
    exact (hfac (p a) (H a) y hau hyM (haH y hyN)).1.differentiableWithinAt
  have hlu : TendstoLocallyUniformlyOn G G₀ l (ball (F p₀ x) t) := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro η hη u hu
    obtain ⟨y, ⟨hyN, hyM⟩, rfl⟩ := hW₀a (htW hu).2
    have hH₀c : ContinuousAt H₀ y :=
      ((hH₀ y hyN).continuousAt.comp (f := toIsothermal o (hg.isMetric p₀.2))
        (toIsothermal o (hg.isMetric p₀.2)).continuous.continuousAt :)
    obtain ⟨T, hT, hTev⟩ := (Metric.tendstoLocallyUniformlyOn_iff.1 hlim) (η / 3) (by positivity)
      y hyN
    rw [nhdsWithin_eq_nhds.2 (hN.mem_nhds hyN)] at hT
    obtain ⟨S, hS, hSev⟩ := eventually_subset_image hU' hM hFc
      (fun q hq => ⟨e q, hes q hq, heF q hq⟩) hyM
      (inter_mem hT (hH₀c.preimage_mem_nhds (ball_mem_nhds (H₀ y) (by positivity : 0 < η / 3))))
    have hGc : ContinuousAt G₀ (F p₀ y) :=
      (hG₀.continuousOn _ hu).continuousAt (isOpen_ball.mem_nhds hu)
    refine ⟨S ∩ G₀ ⁻¹' ball (G₀ (F p₀ y)) (η / 3), mem_nhdsWithin_of_mem_nhds (inter_mem hS
      (hGc.preimage_mem_nhds (ball_mem_nhds _ (by positivity)))), ?_⟩
    filter_upwards [hTev, ((continuous_subtype_val.tendsto p₀).comp hp).eventually hSev, hpU]
      with a ha haS hau v hv
    obtain ⟨z, ⟨⟨hzT, hz⟩, hzM⟩, rfl⟩ := haS hv.1
    simp only [comp_apply] at *
    have h1 : dist (G₀ (F (p a) z)) (H₀ y) < η / 3 := by
      have := mem_ball.1 hv.2
      rwa [show G₀ (F p₀ y) = H₀ y from congrArg H₀ (hinv p₀ hp₀U y hyM)] at this
    have h2 : dist (H₀ z) (H₀ y) < η / 3 := mem_ball.1 hz
    have h3 : dist (H₀ z) (H a z) < η / 3 := ha z hzT
    rw [show G a (F (p a) z) = H a z from congrArg (H a) (hinv _ hau z hzM)]
    linarith [dist_triangle_right (G₀ (F (p a) z)) (H₀ z) (H₀ y),
      dist_triangle (G₀ (F (p a) z)) (H₀ z) (H a z)]
  -- so do their derivatives, and the differentials of the coordinates
  have hFx : Tendsto (fun a => F (p a) x) l (𝓝 (F p₀ x)) :=
    (ContinuousAt.tendsto (ContinuousAt.comp (g := fun w : P × X => F w.1 w.2)
      (f := fun q : P => (q, x)) (hFc.continuousAt (prod_mem_nhds hU' (hM.mem_nhds hxM)))
      (continuousAt_id.prodMk continuousAt_const))).comp
      ((continuous_subtype_val.tendsto p₀).comp hp)
  have h0 : F p₀ x ∈ ball (F p₀ x) t := mem_ball_self ht
  have hder : Tendsto (fun a => deriv (G a) (F (p a) x)) l (𝓝 (deriv G₀ (F p₀ x))) :=
    (hlu.deriv hGd isOpen_ball).tendsto_comp ((hG₀.deriv isOpen_ball).continuousOn _ h0) h0
      (tendsto_nhdsWithin_iff.2 ⟨hFx, hFx.eventually_mem (isOpen_ball.mem_nhds h0)⟩)
  set φ := extChartAt (𝓡 2) x
  have hmf : ∀ q ∈ U', (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (e q) x : Plane →L[ℝ] ℂ) =
      fderiv ℝ (F q ∘ φ.symm) (φ x) := fun q hq => by
    have hd := ((hei q hq).isIsothermalAt x ((hes q hq).symm ▸ hxM)).1
    rw [hd.mfderiv]
    simp only [writtenInExtChartAt, ModelWithCorners.range_eq_univ, fderivWithin_univ,
      extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_comp]
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [(continuousAt_extChartAt_symm x).preimage_mem_nhds (hM.mem_nhds
      (show φ.symm (φ x) ∈ M by rwa [extChartAt_to_inv]))] with z hz
    exact heF q hq hz
  have hmM : M ∈ 𝓝 x := hM.mem_nhds hxM
  have hDx : Tendsto (fun a => fderiv ℝ (F (p a) ∘ φ.symm) (φ x) w) l
      (𝓝 (fderiv ℝ (F p₀ ∘ φ.symm) (φ x) w)) := by
    have hnhds : φ '' M ∈ 𝓝 (φ x) := by
      simp only [φ, extChartAt, OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe, id_comp]
      exact mem_of_superset ((chartAt Plane x).image_mem_nhds (mem_chart_source _ x) hmM) subset_rfl
    exact ((ContinuousAt.comp (g := fun w : P × Plane => fderiv ℝ (F w.1 ∘ φ.symm) w.2)
      (f := fun q : P => (q, φ x)) (hDc.continuousAt (prod_mem_nhds hU' hnhds))
      (continuousAt_id.prodMk continuousAt_const)).clm_apply continuousAt_const).tendsto.comp
      ((continuous_subtype_val.tendsto p₀).comp hp)
  have hlimw := hder.mul hDx
  rw [(hfac p₀ H₀ x hp₀U hxM (hH₀ x hx)).2 _ (hmf p₀ hp₀U)]
  refine hlimw.congr' ?_
  filter_upwards [hpU, hH] with a hau haH
  rw [(hfac (p a) (H a) x hau hxM (haH x hx)).2 _ (hmf (p a) hau)]

end StableMappingClass.Recon
