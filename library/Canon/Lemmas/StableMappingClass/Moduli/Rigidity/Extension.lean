/-
Biholomorphisms of punctured compact surfaces extend.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.PolarTestPoints
import Canon.Lemmas.StableMappingClass.Moduli.Rigidity.Cut
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Extension over punctures

Inverse holomorphic maps between the complements of finite sets in two compact Riemann surfaces
extend to a biholomorphism, which carries the one finite set onto the other.

## Main results

* `StableMappingClass.Moduli.exists_tendsto_puncture`
* `StableMappingClass.Moduli.exists_biholomorph_extend`
-/

open Set Function Metric Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] [CompactSpace Y]

/-- A map of punctured compact surfaces with a continuous left inverse tends to a puncture at each
puncture. -/
theorem exists_tendsto_puncture {S : Set X} {T : Set Y} (hS : S.Finite) (hT : T.Finite)
    {F : X → Y} {G : Y → X} (hF : ContinuousOn F Sᶜ) (hG : ContinuousOn G Tᶜ)
    (hGm : MapsTo G Tᶜ Sᶜ) (hGF : ∀ x ∈ Sᶜ, G (F x) = x) {x : X}
    (hx : x ∈ S) : ∃ y ∈ T, Tendsto F (𝓝[≠] x) (𝓝 y) := by
  have hU : Sᶜ ∈ 𝓝[≠] x := by
    rw [mem_nhdsWithin]
    refine ⟨(S \ {x})ᶜ, (hS.subset sdiff_subset).isClosed.isOpen_compl, fun h => h.2 rfl, ?_⟩
    exact fun v hv hvS => hv.1 ⟨hvS, hv.2⟩
  have hev : ∀ W : Set Y, IsOpen W → T ⊆ W → ∀ᶠ v in 𝓝[≠] x, F v ∈ W := by
    intro W hW hTW
    have hK : IsCompact (G '' Wᶜ) :=
      hW.isClosed_compl.isCompact.image_of_continuousOn (hG.mono fun y hy => fun h => hy (hTW h))
    have hxK : x ∉ G '' Wᶜ := fun ⟨y, hy, he⟩ => hGm (fun h => hy (hTW h)) (he ▸ hx)
    filter_upwards [hU, mem_nhdsWithin_of_mem_nhds (hK.isClosed.isOpen_compl.mem_nhds hxK)]
      with v hv hvK
    by_contra hvW
    exact hvK ⟨F v, hvW, hGF v hv⟩
  obtain ⟨W, hW, hWd⟩ := hT.t2_separation
  set e := chartAt ℂ x
  obtain ⟨s, hs, hse⟩ : ∃ s > 0, ∀ v ∈ ball (e x) s \ {e x},
      v ∈ e.target ∧ e.symm v ∈ Sᶜ ∧ F (e.symm v) ∈ ⋃ y ∈ T, W y := by
    have hevW := (hev _ (isOpen_biUnion fun y _ => (hW y).2)
      fun y hy => mem_biUnion hy (hW y).1).and hU
    rw [eventually_nhdsWithin_iff] at hevW
    obtain ⟨s, hs, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem
      (e.open_target.mem_nhds (e.map_source (mem_chart_source ℂ x)))
      ((e.tendsto_symm (mem_chart_source ℂ x)).eventually hevW))
    refine ⟨s, hs, fun v hv => ?_⟩
    obtain ⟨hvT, hv'⟩ := hball hv.1
    have hne : e.symm v ∈ ({x}ᶜ : Set X) := fun h => hv.2 (by
      have h' : e.symm v = x := h
      show v = e x
      rw [← h', e.right_inv hvT])
    exact ⟨hvT, (hv' hne).2, (hv' hne).1⟩
  set B := e.symm '' (ball (e x) s \ {e x})
  have hBc : IsPreconnected B := by
    have h0 : ball (e x) s \ {e x} = (fun u => e x + u) '' (norm ⁻¹' Ioo 0 s : Set ℂ) := by
      ext v
      refine ⟨fun hv => ⟨v - e x, ⟨norm_pos_iff.2 (sub_ne_zero.2 hv.2),
        by simpa [dist_eq_norm] using mem_ball.1 hv.1⟩, add_sub_cancel _ _⟩, ?_⟩
      rintro ⟨u, hu, rfl⟩
      exact ⟨by simpa [dist_eq_norm] using hu.2, fun h => norm_pos_iff.1 hu.1 (by simpa using h)⟩
    refine IsPreconnected.image ?_ _ (e.continuousOn_symm.mono fun v hv => (hse v hv).1)
    rw [h0]
    exact (isPreconnected_norm_preimage ordConnected_Ioo fun t ht => ht.1.le).image _
      (by fun_prop)
  have hB : B ∈ 𝓝[≠] x := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (inter_mem (e.open_source.mem_nhds
        (mem_chart_source ℂ x)) ((e.continuousAt (mem_chart_source ℂ x)).preimage_mem_nhds
          (ball_mem_nhds _ hs))), self_mem_nhdsWithin] with v hv hvx
    exact ⟨e v, ⟨hv.2, fun h => hvx (e.injOn hv.1 (mem_chart_source ℂ x) h)⟩, e.left_inv hv.1⟩
  obtain ⟨v₀, hv₀, hv₀s⟩ : ∃ v ∈ ball (e x) s, v ≠ e x := ⟨e x + (s / 2 : ℝ), by
    rw [mem_ball_iff_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_of_nonneg (half_pos hs).le]
    linarith, by simpa using (half_pos hs).ne'⟩
  obtain ⟨y, hy, hyW⟩ := mem_iUnion₂.1 (hse v₀ ⟨hv₀, hv₀s⟩).2.2
  have hsub : F '' B ⊆ W y := by
    refine IsPreconnected.subset_left_of_subset_union (hW y).2
      (isOpen_biUnion (s := T \ {y}) fun t _ => (hW t).2) ?_ ?_
      ⟨F (e.symm v₀), mem_image_of_mem F (mem_image_of_mem _ ⟨hv₀, hv₀s⟩), hyW⟩
      (hBc.image _ (hF.mono (by rintro _ ⟨v, hv, rfl⟩; exact (hse v hv).2.1)))
    · exact disjoint_iUnion₂_right.2 fun t ht => hWd hy ht.1 (Ne.symm ht.2)
    · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      obtain ⟨t, ht, htv⟩ := mem_iUnion₂.1 (hse v hv).2.2
      by_cases hty : t = y
      exacts [Or.inl (hty ▸ htv), Or.inr (mem_biUnion ⟨ht, hty⟩ htv)]
  refine ⟨y, hy, tendsto_def.2 fun V hV => ?_⟩
  obtain ⟨V', hV', hV'o, hyV'⟩ := mem_nhds_iff.1 hV
  filter_upwards [hB, hev ((V' ∩ W y) ∪ ⋃ t ∈ T \ {y}, W t)
    ((hV'o.inter (hW y).2).union (isOpen_biUnion fun t _ => (hW t).2)) fun t ht => by
      by_cases hty : t = y
      exacts [Or.inl ⟨hty ▸ hyV', hty ▸ (hW t).1⟩, Or.inr (mem_biUnion ⟨ht, hty⟩ (hW t).1)]]
    with v hvB hv
  rcases hv with hv | hv
  · exact hV' hv.1
  · obtain ⟨t, ht, htv⟩ := mem_iUnion₂.1 hv
    exact absurd htv
      (disjoint_left.1 (hWd hy ht.1 (Ne.symm ht.2)) (hsub (mem_image_of_mem F hvB)))

omit [CompactSpace Y] in
/-- A map continuous at a point and holomorphic round it is holomorphic there. -/
theorem mdifferentiableAt_of_eventually {F : X → Y} {x : X}
    (hc : ContinuousAt F x) (hd : ∀ᶠ v in 𝓝[≠] x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F v) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F x := by
  set e := chartAt ℂ x
  set e' := chartAt ℂ (F x)
  have he : e.MDifferentiable 𝓘(ℂ) 𝓘(ℂ) := mdifferentiable_chart x
  have he' : e'.MDifferentiable 𝓘(ℂ) 𝓘(ℂ) := mdifferentiable_chart (F x)
  have hT : e.target ∈ 𝓝 (e x) := e.open_target.mem_nhds (e.map_source (mem_chart_source ℂ x))
  have hsymm : Tendsto e.symm (𝓝[≠] e x) (𝓝[≠] x) := by
    refine tendsto_nhdsWithin_iff.2
      ⟨(e.tendsto_symm (mem_chart_source ℂ x)).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds hT, self_mem_nhdsWithin] with u hu hne h
    exact hne (show u = e x by rw [← show e.symm u = x from h, e.right_inv hu])
  set G : ℂ → ℂ := fun u => e' (F (e.symm u))
  have hG : AnalyticAt ℂ G (e x) := by
    refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_
    · filter_upwards [hsymm.eventually hd, mem_nhdsWithin_of_mem_nhds hT,
        (hsymm.mono_right nhdsWithin_le_nhds).eventually
          (hc.preimage_mem_nhds (e'.open_source.mem_nhds (mem_chart_source ℂ (F x))))]
        with u hu huT huS
      exact mdifferentiableAt_iff_differentiableAt.1
        ((he'.mdifferentiableAt huS).comp u (hu.comp u (he.mdifferentiableAt_symm huT)))
    · have hx : e.symm (e x) = x := e.left_inv (mem_chart_source ℂ x)
      exact ContinuousAt.comp (hx.symm ▸ e'.continuousAt (mem_chart_source ℂ (F x)) :
          ContinuousAt e' (F (e.symm (e x))))
        (ContinuousAt.comp (g := F) (hx.symm ▸ hc : ContinuousAt F (e.symm (e x)))
          (e.continuousAt_symm (e.map_source (mem_chart_source ℂ x))))
  have hGx : G (e x) = e' (F x) :=
    congrArg (fun v => e' (F v)) (e.left_inv (mem_chart_source ℂ x))
  refine (((he'.mdifferentiableAt_symm
    (hGx.symm ▸ e'.map_source (mem_chart_source ℂ (F x)) : G (e x) ∈ e'.target)).comp x
      (hG.differentiableAt.mdifferentiableAt.comp x
        (he.mdifferentiableAt (mem_chart_source ℂ x))))).congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds (mem_chart_source ℂ x),
    hc.preimage_mem_nhds (e'.open_source.mem_nhds (mem_chart_source ℂ (F x)))] with v hv hvF
  show F v = e'.symm (e' (F (e.symm (e v))))
  rw [e.left_inv hv, e'.left_inv hvF]

/-- A holomorphic map of punctured compact surfaces with a left inverse extends holomorphically,
punctures going to punctures. -/
theorem exists_mdifferentiable_extend {S : Set X} {T : Set Y} (hS : S.Finite) (hT : T.Finite)
    {F : X → Y} {G : Y → X} (hF : ∀ x ∈ Sᶜ, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F x)
    (hG : ContinuousOn G Tᶜ) (hGm : MapsTo G Tᶜ Sᶜ)
    (hGF : ∀ x ∈ Sᶜ, G (F x) = x) :
    ∃ F' : X → Y, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F' ∧ EqOn F' F Sᶜ ∧ MapsTo F' S T := by
  classical
  choose y hyT hy using fun x (hx : x ∈ S) => exists_tendsto_puncture hS hT
    (fun x hx => (hF x hx).continuousAt.continuousWithinAt) hG hGm hGF hx
  set F' : X → Y := fun x => if hx : x ∈ S then y x hx else F x
  have heq : EqOn F' F Sᶜ := fun v hv => dif_neg hv
  have hd : ∀ x ∈ Sᶜ, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F' x := fun x hx =>
    (hF x hx).congr_of_eventuallyEq (eventually_of_mem (hS.isClosed.isOpen_compl.mem_nhds hx) heq)
  refine ⟨F', fun x => ?_, heq, fun x hx => by
    simpa [F', dif_pos hx] using hyT x hx⟩
  by_cases hx : x ∈ S
  · have hU : Sᶜ ∈ 𝓝[≠] x := by
      rw [mem_nhdsWithin]
      exact ⟨(S \ {x})ᶜ, (hS.subset sdiff_subset).isClosed.isOpen_compl, fun h => h.2 rfl,
        fun v hv hvS => hv.1 ⟨hvS, hv.2⟩⟩
    refine mdifferentiableAt_of_eventually ?_ (eventually_of_mem hU hd)
    rw [continuousAt_iff_punctured_nhds, show F' x = y x hx from dif_pos hx]
    exact (hy x hx).congr' (eventually_of_mem hU fun v hv => (heq hv).symm)
  · exact hd x hx

/-- **Inverse holomorphic maps of punctured compact surfaces extend to a biholomorphism.** -/
theorem exists_biholomorph_extend [CompactSpace X] {S : Set X} {T : Set Y} (hS : S.Finite)
    (hT : T.Finite)
    {F : X → Y} {G : Y → X} (hF : ∀ x ∈ Sᶜ, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F x)
    (hG : ∀ y ∈ Tᶜ, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G y) (hFm : MapsTo F Sᶜ Tᶜ)
    (hGm : MapsTo G Tᶜ Sᶜ) (hGF : ∀ x ∈ Sᶜ, G (F x) = x) (hFG : ∀ y ∈ Tᶜ, F (G y) = y) :
    ∃ e : RiemannSurface.Biholomorph X Y, EqOn e.toEquiv F Sᶜ ∧ e.toEquiv '' S = T := by
  obtain ⟨F', hF', heF, hF'S⟩ := exists_mdifferentiable_extend hS hT hF
    (fun y hy => (hG y hy).continuousAt.continuousWithinAt) hGm hGF
  obtain ⟨G', hG', heG, hG'T⟩ := exists_mdifferentiable_extend hT hS hG
    (fun x hx => (hF x hx).continuousAt.continuousWithinAt) hFm hFG
  have hl : LeftInverse G' F' := congrFun <| Continuous.ext_on (dense_compl_of_finite hS)
    (hG'.continuous.comp hF'.continuous) continuous_id fun x hx => by
      show G' (F' x) = x
      rw [heF hx, heG (hFm hx), hGF x hx]
  have hr : Function.RightInverse G' F' := congrFun <| Continuous.ext_on (dense_compl_of_finite hT)
    (hF'.continuous.comp hG'.continuous) continuous_id fun y hy => by
      show F' (G' y) = y
      rw [heG hy, heF (hGm hy), hFG y hy]
  exact ⟨⟨⟨F', G', hl, hr⟩, hF', hG'⟩, heF, Subset.antisymm (image_subset_iff.2 hF'S)
    fun y hy => ⟨G' y, hG'T hy, hr y⟩⟩

end StableMappingClass.Moduli
