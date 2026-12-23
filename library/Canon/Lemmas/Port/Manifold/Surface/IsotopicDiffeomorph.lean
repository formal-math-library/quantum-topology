import Canon.Lemmas.Port.Manifold.IdealFlip.TriangleBoundary
import Canon.Topology.Isotopy
import Canon.Lemmas.Port.Manifold.Surface.SmoothDiscParam
import Canon.Lemmas.Port.Topology.Plane.Smoothing.Small
import Canon.Lemmas.Port.Notions.Manifold.Isotopy

/-!
# A homeomorphism of compact surfaces is isotopic to a diffeomorphism

A homeomorphism of compact smooth surfaces is made smooth in one chart after another, each time by
a motion with compact support in the chart that is small enough for the homeomorphism to go on
carrying every chart piece into its target chart.

Route: no triangulation is used; the step in a chart is `exists_small_motion_regular`.

## Main results

* `Port.exists_diffeomorph_areIsotopic`
* `Port.exists_motion_localDiffeomorphAt`: the same relative to a closed set, with support in an
  open set, for any model.
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology unitInterval

namespace Port

section Model

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {S S' : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace H S]
  [TopologicalSpace S'] [ChartedSpace H S']

omit [T2Space S] in
/-- A chart followed by its inverse is the identity on its source. -/
private theorem chart_symm_apply (c : PartialDiffeomorph J 𝓘(ℝ, ℂ) S ℂ ∞) {x : S}
    (hx : x ∈ c.source) : c.symm (c x) = x :=
  c.left_inv hx

omit [T2Space S] in
/-- The inverse of a chart takes the target into the source. -/
private theorem chart_symm_mem (c : PartialDiffeomorph J 𝓘(ℝ, ℂ) S ℂ ∞) {z : ℂ}
    (hz : z ∈ c.target) : c.symm z ∈ c.source :=
  c.map_target hz

omit [T2Space S] in
/-- The inverse of a chart followed by the chart is the identity on the target. -/
private theorem chart_apply_symm (c : PartialDiffeomorph J 𝓘(ℝ, ℂ) S ℂ ∞) {z : ℂ}
    (hz : z ∈ c.target) : c (c.symm z) = z :=
  c.right_inv hz

omit [T2Space S] in
/-- The points at which a map is a local diffeomorphism form an open set. -/
theorem isOpen_setOf_localDiffeomorphAt {f : S → S'} :
    IsOpen {x | IsLocalDiffeomorphAt J J ∞ f x} :=
  isOpen_iff_mem_nhds.2 fun _ ⟨Φ, hx, he⟩ =>
    mem_of_superset (Φ.open_source.mem_nhds hx) fun _ hy => ⟨Φ, hy, he⟩

omit [T2Space S] in
/-- A map is a local diffeomorphism where it is regular in charts. -/
theorem isLocalDiffeomorphAt_of_chart {f : S → S'}
    (c : PartialDiffeomorph J 𝓘(ℝ, ℂ) S ℂ ∞) (c' : PartialDiffeomorph J 𝓘(ℝ, ℂ) S' ℂ ∞)
    {U : Set ℂ} (hU : IsOpen U)
    (hreg : ∀ z ∈ U, IsRegularAt (c' ∘ f ∘ c.symm) z)
    (hf : ∀ z ∈ U, f (c.symm z) ∈ c'.source) {x : S} (hx : x ∈ c.source) (hxU : c x ∈ U) :
    IsLocalDiffeomorphAt J J ∞ f x := by
  have hg := isLocalDiffeomorphAt_of_isRegularAt hU hreg hxU
  have hgx : (c' ∘ f ∘ c.symm) (c x) = c' (f x) :=
    congrArg (fun y => c' (f y)) (chart_symm_apply c hx)
  have hc : IsLocalDiffeomorphAt J 𝓘(ℝ, ℂ) ∞ c x := ⟨c, hx, fun _ _ => rfl⟩
  have hc' : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) J ∞ c'.symm ((c' ∘ f ∘ c.symm) (c x)) :=
    ⟨c'.symm, by
      show (c' ∘ f ∘ c.symm) (c x) ∈ c'.target
      rw [hgx]
      exact c'.map_source (chart_symm_apply c hx ▸ hf _ hxU), fun _ _ => rfl⟩
  have h1 := hc.comp (K := 𝓘(ℝ, ℂ)) (P := ℂ) hg
  have h2 : IsLocalDiffeomorphAt J J ∞ (c'.symm ∘ (c' ∘ f ∘ c.symm) ∘ c) x :=
    h1.comp (K := J) (P := S') hc'
  refine IsLocalDiffeomorphAt.congr_of_eventuallyEq h2 ?_
  have ho : IsOpen (c.source ∩ c ⁻¹' U) :=
    c.contMDiffOn.continuousOn.isOpen_inter_preimage c.open_source hU
  filter_upwards [ho.mem_nhds ⟨hx, hxU⟩] with y hy
  have hfy := hf _ hy.2
  rw [chart_symm_apply c hy.1] at hfy
  show f y = c'.symm (c' (f (c.symm (c y))))
  rw [chart_symm_apply c hy.1, chart_symm_apply c' hfy]

omit [T2Space S] in
/-- A local diffeomorphism is regular in charts. -/
theorem isRegularAt_chart {f : S → S'} (c : PartialDiffeomorph J 𝓘(ℝ, ℂ) S ℂ ∞)
    (c' : PartialDiffeomorph J 𝓘(ℝ, ℂ) S' ℂ ∞) {z : ℂ} (hz : z ∈ c.target)
    (hf : IsLocalDiffeomorphAt J J ∞ f (c.symm z)) (hfz : f (c.symm z) ∈ c'.source) :
    IsRegularAt (c' ∘ f ∘ c.symm) z := by
  have hs : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) J ∞ c.symm z := ⟨c.symm, hz, fun _ _ => rfl⟩
  have hc' : IsLocalDiffeomorphAt J 𝓘(ℝ, ℂ) ∞ c' ((f ∘ c.symm) z) :=
    ⟨c', hfz, fun _ _ => rfl⟩
  have hd : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (c' ∘ f ∘ c.symm) z :=
    IsLocalDiffeomorphAt.comp (K := 𝓘(ℝ, ℂ)) (P := ℂ)
      (IsLocalDiffeomorphAt.comp (K := J) (P := S') hs hf) hc'
  refine ⟨hd.contMDiffAt.contDiffAt, ?_⟩
  have h := (hd.mfderivToContinuousLinearEquiv (by simp)).bijective
  rwa [← mfderiv_eq_fderiv, ← hd.mfderivToContinuousLinearEquiv_coe (by simp)]

/-- One chart: a motion of the surface after which the homeomorphism is a local diffeomorphism
also near `C`, while finitely many compact pieces still go into their open sets. -/
theorem exists_smoothing_step {ι : Type*} (t : Finset ι) {D : ι → Set S} (hD : ∀ i, IsCompact (D i))
    {U : ι → Set S'} (hU : ∀ i, IsOpen (U i)) (b : S ≃ₜ S') (hb : ∀ i ∈ t, b '' D i ⊆ U i)
    {K : Set S} (hK : IsClosed K) (hKreg : ∀ x ∈ K, IsLocalDiffeomorphAt J J ∞ b x)
    (c : PartialDiffeomorph J 𝓘(ℝ, ℂ) S ℂ ∞) (c' : PartialDiffeomorph J 𝓘(ℝ, ℂ) S' ℂ ∞)
    {D₀ C : Set S} (hD₀ : IsCompact D₀) (hD₀c : D₀ ⊆ c.source) (hD₀c' : b '' D₀ ⊆ c'.source)
    (hC : IsCompact C) (hCD : C ⊆ interior D₀) :
    ∃ T : I → S → S, Continuous (fun p : I × S => T p.1 p.2) ∧ (∀ s, Bijective (T s)) ∧
      (∀ x, T 0 x = x) ∧ (∀ s, ∀ x ∉ c.source, T s x = x) ∧ (∀ i ∈ t, ∀ x ∈ D i, b (T 1 x) ∈ U i) ∧
      ∀ x ∈ K ∪ C, IsLocalDiffeomorphAt J J ∞ (b ∘ T 1) x := by
  classical
  set V : Set ℂ := c.target ∩ c.symm ⁻¹' interior D₀
  have hV : IsOpen V :=
    c.symm.contMDiffOn.continuousOn.isOpen_inter_preimage c.open_target isOpen_interior
  have hVD : ∀ z ∈ V, c.symm z ∈ D₀ := fun z hz => interior_subset hz.2
  have hVc' : ∀ z ∈ V, b (c.symm z) ∈ c'.source := fun z hz =>
    hD₀c' (mem_image_of_mem b (hVD z hz))
  set g : ℂ → ℂ := c' ∘ b ∘ c.symm
  have hcs : ContinuousOn c.symm c.target := c.symm.contMDiffOn.continuousOn
  have hg : ContinuousOn g V := c'.contMDiffOn.continuousOn.comp
    (b.continuous.comp_continuousOn (hcs.mono inter_subset_left)) hVc'
  have hi : InjOn g V := fun z hz w hw h =>
    c.symm.injOn hz.1 hw.1 (b.injective (c'.injOn (hVc' z hz) (hVc' w hw) h))
  set O : Set ℂ := V ∩ (c.target ∩ c.symm ⁻¹' {x | IsLocalDiffeomorphAt J J ∞ b x})
  have hKc : closure (V ∩ c.symm ⁻¹' K) ∩ V ⊆ V ∩ c.symm ⁻¹' K := fun z hz => ⟨hz.2,
    hK.closure_subset ((hcs.continuousAt (c.open_target.mem_nhds hz.2.1)).continuousWithinAt
      |>.mem_closure hz.1 fun w hw => hw.2)⟩
  -- the margin left by each piece
  have hη : ∀ i ∈ t, ∃ η > 0, ∀ z ∈ c '' (D₀ ∩ D i),
      ∀ w, ‖w - g z‖ < η → w ∈ c'.target → c'.symm w ∈ U i := by
    intro i hi'
    have hA : IsCompact (c '' (D₀ ∩ D i)) := (hD₀.inter (hD i)).image_of_continuousOn
      (c.contMDiffOn.continuousOn.mono (inter_subset_left.trans hD₀c))
    have hgA : ContinuousOn g (c '' (D₀ ∩ D i)) := c'.contMDiffOn.continuousOn.comp
      (b.continuous.comp_continuousOn (hcs.mono (image_subset_iff.2 fun x hx =>
        c.map_source (hD₀c hx.1))))
      fun z hz => by
        obtain ⟨x, hx, rfl⟩ := hz
        show b (c.symm (c x)) ∈ c'.source
        rw [chart_symm_apply c (hD₀c hx.1)]
        exact hD₀c' (mem_image_of_mem b hx.1)
    have hUo : IsOpen (c'.target ∩ c'.symm ⁻¹' U i) :=
      c'.symm.contMDiffOn.continuousOn.isOpen_inter_preimage c'.open_target (hU i)
    obtain ⟨η, hη, hηs⟩ := (hA.image_of_continuousOn hgA).exists_thickening_subset_open hUo
      (by
        rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        have hbx : b x ∈ c'.source := hD₀c' (mem_image_of_mem b hx.1)
        show c' (b (c.symm (c x))) ∈ c'.target ∩ c'.symm ⁻¹' U i
        rw [chart_symm_apply c (hD₀c hx.1)]
        exact ⟨c'.map_source hbx, by
          show c'.symm (c' (b x)) ∈ U i
          rw [chart_symm_apply c' hbx]
          exact hb i hi' (mem_image_of_mem b hx.2)⟩)
    exact ⟨η, hη, fun z hz w hw _ => (hηs (mem_thickening_iff.2
      ⟨g z, mem_image_of_mem g hz, by rwa [dist_eq_norm]⟩)).2⟩
  obtain ⟨η, hη0, hηi⟩ : ∃ η > 0, ∀ i ∈ t, ∀ z ∈ c '' (D₀ ∩ D i),
      ∀ w, ‖w - g z‖ < η → w ∈ c'.target → c'.symm w ∈ U i := by
    choose! η hη using hη
    rcases t.eq_empty_or_nonempty with rfl | ht
    · exact ⟨1, one_pos, by simp⟩
    obtain ⟨j, hj, hmin⟩ := t.exists_min_image η ht
    exact ⟨η j, (hη j hj).1, fun i hi' z hz w hw =>
      (hη i hi').2 z hz w (hw.trans_le (hmin i hi'))⟩
  obtain ⟨τ, hτ, hsmall, O', hO', hO'V, hKO', hreg⟩ := exists_small_motion_regular (V := V)
    (O := O) (K := V ∩ c.symm ⁻¹' K) hV hg hi
    (hV.inter (hcs.isOpen_inter_preimage c.open_target isOpen_setOf_localDiffeomorphAt))
    inter_subset_left
    (fun z hz => isRegularAt_chart c c' hz.2.1 hz.2.2 (hVc' z hz.1)) hKc
    (fun z hz => ⟨hz.1, hz.1.1, hKreg _ hz.2⟩)
    (C := c '' C) (hC.image_of_continuousOn (c.contMDiffOn.continuousOn.mono
      ((hCD.trans interior_subset).trans hD₀c)))
    (image_subset_iff.2 fun x hx => ⟨c.map_source (hD₀c (interior_subset (hCD hx))), by
      show c.symm (c x) ∈ interior D₀
      rw [chart_symm_apply c (hD₀c (interior_subset (hCD hx)))]
      exact hCD hx⟩) hη0
  obtain ⟨Q, hQ, hQV, hQe⟩ := hτ.exists_support
  set P : Set S := c.symm '' Q
  have hP : IsClosed P :=
    (hQ.image_of_continuousOn (hcs.mono (hQV.trans inter_subset_left))).isClosed
  have hmt : ∀ s, MapsTo (τ s) c.target c.target := fun s z hz => by
    by_cases hzV : z ∈ V
    · exact (hτ.mapsTo s hzV).1
    · rwa [hτ.apply_of_notMem s hzV]
  let T : I → S → S := fun s x => if x ∈ c.source then c.symm (τ s (c x)) else x
  have hTP : ∀ s x, x ∉ P → T s x = x := fun s x hx => by
    by_cases h : x ∈ c.source
    · show ite _ _ _ = _
      rw [if_pos h, hQe s _ fun hq => hx ⟨_, hq, chart_symm_apply c h⟩, chart_symm_apply c h]
    · exact if_neg h
  have hPc : P ⊆ c.source := image_subset_iff.2 fun z hz => chart_symm_mem c (hQV hz).1
  have hTin : ∀ s, ∀ x ∈ c.source, T s x ∈ c.source ∧ c (T s x) = τ s (c x) := fun s x hx => by
    rw [show T s x = c.symm (τ s (c x)) from if_pos hx]
    exact ⟨chart_symm_mem c (hmt s (c.map_source hx)), chart_apply_symm c (hmt s (c.map_source hx))⟩
  refine ⟨T, continuous_iff_continuousAt.2 fun p => ?_, fun s => ⟨fun x y h => ?_, fun y => ?_⟩,
    fun x => ?_, fun s x hx => if_neg hx, fun i hi' x hx => ?_, fun x hx => ?_⟩
  · by_cases h : p.2 ∈ c.source
    · refine ((hcs.comp (hτ.continuous.comp_continuousOn (continuousOn_fst.prodMk
        (c.contMDiffOn.continuousOn.comp continuousOn_snd fun q hq => hq.2)))
        (s := univ ×ˢ c.source) fun q hq => hmt q.1 (c.map_source hq.2)).congr
        fun q hq => ?_).continuousAt ((isOpen_univ.prod c.open_source).mem_nhds ⟨mem_univ _, h⟩)
      exact if_pos hq.2
    · refine continuousAt_snd.congr (eventually_of_mem ((hP.isOpen_compl.preimage
        continuous_snd).mem_nhds fun hp => h (hPc hp)) fun q hq => (hTP q.1 q.2 hq).symm)
  · by_cases hx : x ∈ c.source <;> by_cases hy : y ∈ c.source
    · have h' := congrArg c h
      rw [(hTin s x hx).2, (hTin s y hy).2] at h'
      exact c.injOn hx hy ((hτ.bijective s).1 h')
    · rw [show T s y = y from if_neg hy] at h
      exact absurd (h ▸ (hTin s x hx).1) hy
    · rw [show T s x = x from if_neg hx] at h
      exact absurd (h.symm ▸ (hTin s y hy).1) hx
    · rwa [show T s x = x from if_neg hx, show T s y = y from if_neg hy] at h
  · by_cases hy : y ∈ c.source
    · obtain ⟨w, hw⟩ := (hτ.bijective s).2 (c y)
      have hwt : w ∈ c.target := by
        by_contra hwt
        rw [hτ.apply_of_notMem s fun h => hwt h.1] at hw
        exact hwt (hw ▸ c.map_source hy)
      refine ⟨c.symm w, ?_⟩
      show ite _ _ _ = _
      rw [if_pos (chart_symm_mem c hwt), chart_apply_symm c hwt, hw, chart_symm_apply c hy]
    · exact ⟨y, if_neg hy⟩
  · by_cases h : x ∈ c.source
    · show ite _ _ _ = _
      rw [if_pos h, hτ.zero, chart_symm_apply c h]
    · exact if_neg h
  · by_cases hxP : x ∈ P
    · obtain ⟨z, hz, rfl⟩ := hxP
      have hz' := hQV hz
      have hs : c.symm z ∈ c.source := chart_symm_mem c hz'.1
      show b (T 1 (c.symm z)) ∈ U i
      rw [show T 1 (c.symm z) = c.symm (τ 1 z) by
        show ite _ _ _ = _
        rw [if_pos hs, chart_apply_symm c hz'.1]]
      have hτz := hτ.mapsTo 1 hz'
      rw [← chart_symm_apply c' (hVc' _ hτz)]
      exact hηi i hi' z ⟨c.symm z, ⟨hVD z hz', hx⟩, chart_apply_symm c hz'.1⟩ _ (hsmall z)
        (c'.map_source (hVc' _ hτz))
    · rw [hTP 1 x hxP]
      exact hb i hi' (mem_image_of_mem b hx)
  · by_cases hxV : x ∈ c.source ∧ c x ∈ O'
    · refine isLocalDiffeomorphAt_of_chart c c' hO'
        (fun z hz => (hreg z hz).congr_of_eventuallyEq ?_) (fun z hz => ?_) hxV.1 hxV.2
      · filter_upwards [c.open_target.mem_nhds (hO'V hz).1] with w hw
        show c' (b (T 1 (c.symm w))) = c' (b (c.symm (τ 1 w)))
        rw [show T 1 (c.symm w) = c.symm (τ 1 w) by
          show ite _ _ _ = _
          rw [if_pos (chart_symm_mem c hw), chart_apply_symm c hw]]
      · show b (T 1 (c.symm z)) ∈ c'.source
        rw [show T 1 (c.symm z) = c.symm (τ 1 z) by
          show ite _ _ _ = _
          rw [if_pos (chart_symm_mem c (hO'V hz).1), chart_apply_symm c (hO'V hz).1]]
        exact hVc' _ (hτ.mapsTo 1 (hO'V hz))
    · have hxK : x ∈ K := hx.resolve_right fun hxC => hxV
        ⟨hD₀c (interior_subset (hCD hxC)), hKO' (.inr (mem_image_of_mem c hxC))⟩
      have hxP : x ∉ P := by
        rintro ⟨z, hz, rfl⟩
        have hz' := hQV hz
        refine hxV ⟨chart_symm_mem c hz'.1, hKO' (.inl ?_)⟩
        rw [chart_apply_symm c hz'.1]
        exact ⟨hz', hxK⟩
      exact IsLocalDiffeomorphAt.congr_of_eventuallyEq (hKreg x hxK) (eventually_of_mem
        (hP.isOpen_compl.mem_nhds hxP) fun y hy => congrArg b (hTP 1 y hy))

/-- A homeomorphism of compact manifolds that is a local diffeomorphism on a closed set is made one
also on a compact set covered by plane charts in an open set, by a motion supported in the open
set. -/
theorem exists_motion_localDiffeomorphAt [CompactSpace S] [T2Space S'] (b : S ≃ₜ S') {K C U : Set S}
    (hK : IsClosed K) (hKreg : ∀ x ∈ K, IsLocalDiffeomorphAt J J ∞ b x) (hC : IsCompact C)
    (hchart : ∀ x ∈ C, ∃ c : PartialDiffeomorph J 𝓘(ℝ, ℂ) S ℂ ∞, x ∈ c.source ∧ c.source ⊆ U)
    (hchart' : ∀ x ∈ C, ∃ c : PartialDiffeomorph J 𝓘(ℝ, ℂ) S' ℂ ∞, b x ∈ c.source) :
    ∃ T : I → S → S, Continuous (fun p : I × S => T p.1 p.2) ∧ (∀ s, Bijective (T s)) ∧
      (∀ x, T 0 x = x) ∧ (∀ s, ∀ x ∉ U, T s x = x) ∧
      ∀ x ∈ K ∪ C, IsLocalDiffeomorphAt J J ∞ (b ∘ T 1) x := by
  classical
  choose c hc hcU using fun x : C => hchart x x.2
  choose c' hc' using fun x : C => hchart' x x.2
  have hD : ∀ x : C, ∃ D, IsCompact D ∧ D ∈ 𝓝 (x : S) ∧
      D ⊆ (c x).source ∩ b ⁻¹' (c' x).source := by
    intro x
    obtain ⟨D, hD, hDs, hDc⟩ := local_compact_nhds
      (((c x).open_source.inter ((c' x).open_source.preimage b.continuous)).mem_nhds
        ⟨hc x, hc' x⟩)
    exact ⟨D, hDc, hD, hDs⟩
  choose D hDc hDn hDs using hD
  have hC' : ∀ x : C, ∃ C', IsCompact C' ∧ C' ∈ 𝓝 (x : S) ∧ C' ⊆ interior (D x) := by
    intro x
    obtain ⟨C', hC', hCs, hCc⟩ := local_compact_nhds (interior_mem_nhds.2 (hDn x))
    exact ⟨C', hCc, hC', hCs⟩
  choose C' hCc hCn hCD using hC'
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover (fun x : C => interior (C' x))
    (fun x => isOpen_interior) fun x hx =>
      mem_iUnion.2 ⟨⟨x, hx⟩, mem_interior_iff_mem_nhds.2 (hCn ⟨x, hx⟩)⟩
  suffices h : ∀ s : Finset C, s ⊆ t → ∃ T : I → S → S,
      Continuous (fun p : I × S => T p.1 p.2) ∧ (∀ r, Bijective (T r)) ∧ (∀ x, T 0 x = x) ∧
      (∀ r, ∀ x ∉ U, T r x = x) ∧ (∀ i ∈ t, ∀ x ∈ D i, b (T 1 x) ∈ (c' i).source) ∧
      ∀ x ∈ K ∪ ⋃ i ∈ s, C' i, IsLocalDiffeomorphAt J J ∞ (b ∘ T 1) x by
    obtain ⟨T, hT, hTb, hT0, hTU', -, hTd⟩ := h t subset_rfl
    exact ⟨T, hT, hTb, hT0, hTU', fun x hx => hTd x
      (union_subset_union_right K (ht.trans (iUnion₂_mono fun _ _ => interior_subset)) hx)⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact fun _ => ⟨fun _ x => x, continuous_snd, fun _ => bijective_id, fun _ => rfl,
      fun _ _ _ => rfl, fun i _ x hx => (hDs i hx).2, fun x hx => hKreg x (by simpa using hx)⟩
  | insert j s _ ih =>
    intro hs
    obtain ⟨T, hT, hTb, hT0, hTU', hTU, hTd⟩ := ih ((Finset.subset_insert j s).trans hs)
    have hT1 : Continuous (b ∘ T 1) :=
      b.continuous.comp (hT.comp (continuous_const.prodMk continuous_id))
    let b₁ : S ≃ₜ S' := Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective _ (b.bijective.comp (hTb 1))) hT1
    obtain ⟨T', hT', hT'b, hT'0, hT'U', hT'U, hT'd⟩ := exists_smoothing_step t hDc
      (fun i => (c' i).open_source) b₁
      (fun i hi => image_subset_iff.2 fun x hx => hTU i hi x hx)
      (K := K ∪ ⋃ i ∈ s, C' i) (hK.union (s.isCompact_biUnion fun i _ => hCc i).isClosed) hTd
      (c j) (c' j) (hDc j) (fun x hx => (hDs j hx).1)
      (image_subset_iff.2 fun x hx => hTU j (hs (Finset.mem_insert_self j s)) x hx) (hCc j) (hCD j)
    refine ⟨fun r x => T r (T' r x), hT.comp (continuous_fst.prodMk hT'),
      fun r => (hTb r).comp (hT'b r), fun x => by simp only [hT'0, hT0], fun r x hx => ?_, hT'U,
      fun x hx => ?_⟩
    · simp only [hT'U' r x fun h => hx (hcU j h), hTU' r x hx]
    · exact hT'd x (by rwa [Finset.set_biUnion_insert, union_comm (C' j), ← union_assoc] at hx)

end Model

variable {S S' : Type*} [TopologicalSpace S] [T2Space S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [TopologicalSpace S']
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S'] [IsManifold (𝓡 2) ∞ S']

omit [T2Space S] in
/-- A chart into the plane of complex numbers, smooth both ways, about a point of a surface. -/
theorem exists_complexChart (x : S) :
    ∃ Φ : PartialDiffeomorph (𝓡 2) 𝓘(ℝ, ℂ) S ℂ ∞, x ∈ Φ.source := by
  have hx : (𝓡 2).IsInteriorPoint x := BoundarylessManifold.isInteriorPoint
  obtain ⟨Φ, hΦ, -⟩ := isLocalDiffeomorphAt_extChartAt hx
  exact ⟨Φ.trans
    Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.toDiffeomorph.toPartialDiffeomorph,
    hΦ, mem_univ _⟩

/-- A homeomorphism of compact surfaces is isotopic to a diffeomorphism. -/
theorem exists_diffeomorph_areIsotopic [CompactSpace S] [T2Space S'] (b : S ≃ₜ S') :
    ∃ Φ : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S', AreIsotopic b Φ.toHomeomorph := by
  obtain ⟨T, hT, hTb, hT0, -, hTd⟩ := exists_motion_localDiffeomorphAt (J := 𝓡 2) b
    (K := ∅) (C := univ) (U := univ) isClosed_empty (fun x hx => absurd hx (notMem_empty x))
    isCompact_univ
    (fun x _ => (exists_complexChart x).imp fun _ h => ⟨h, subset_univ _⟩)
    (fun x _ => exists_complexChart (b x))
  have hf : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (b ∘ T 1) := fun x => hTd x (.inr (mem_univ x))
  refine ⟨hf.diffeomorphOfBijective (b.bijective.comp (hTb 1)), ?_⟩
  have hbij : Bijective fun p : I × S => (p.1, b (T p.1 p.2)) :=
    ⟨fun p q h => by
      simp only [Prod.ext_iff] at h
      obtain ⟨h₁, h₂⟩ := h
      exact Prod.ext h₁ ((hTb p.1).1 (b.injective (by rwa [← h₁] at h₂))),
    fun p => by
      obtain ⟨x, hx⟩ := (hTb p.1).2 (b.symm p.2)
      exact ⟨(p.1, x), Prod.ext rfl (by simp [hx])⟩⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij)
    (continuous_fst.prodMk (b.continuous.comp hT)), fun _ => rfl,
    fun x => Prod.ext rfl (congrArg b (hT0 x)), fun x => Prod.ext rfl rfl⟩

/-- A homeomorphism of compact surfaces is isotopic to a diffeomorphism. -/
theorem exists_diffeomorph_isotopic_of_surface [CompactSpace S] [T2Space S'] (b : S ≃ₜ S') :
    ∃ Φ : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S', Homeomorph.IsotopicB b Φ.toHomeomorph := by
  obtain ⟨T, hT, hTb, hT0, -, hTd⟩ := exists_motion_localDiffeomorphAt (J := 𝓡 2) b
    (K := ∅) (C := univ) (U := univ) isClosed_empty (fun x hx => absurd hx (notMem_empty x))
    isCompact_univ
    (fun x _ => (exists_complexChart x).imp fun _ h => ⟨h, subset_univ _⟩)
    (fun x _ => exists_complexChart (b x))
  have hf : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (b ∘ T 1) := fun x => hTd x (.inr (mem_univ x))
  refine ⟨hf.diffeomorphOfBijective (b.bijective.comp (hTb 1)),
    ⟨⟨⟨⟨fun p => b (T p.1 p.2), b.continuous.comp hT⟩, fun x => congrArg b (hT0 x),
      fun x => rfl⟩, fun t => ?_⟩⟩⟩
  have ht : Continuous (b ∘ T t) :=
    b.continuous.comp (hT.comp (continuous_const.prodMk continuous_id))
  exact isHomeomorph_iff_continuous_bijective.2 ⟨ht, b.bijective.comp (hTb t)⟩

end Port
