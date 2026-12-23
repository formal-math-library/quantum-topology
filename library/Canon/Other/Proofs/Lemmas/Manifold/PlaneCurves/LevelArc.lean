import Canon.Other.Proofs.Lemmas.Analysis.DiffeomorphStep
import Canon.Other.Proofs.Lemmas.Analysis.GlobalIntegralCurve
import Canon.Other.Proofs.Lemmas.Knot.Alexander.PlaneLevel
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.HalfPlaneArc

/-!
# Level arcs in the half plane

A topological arc in the closed upper half plane that consists of regular zeros of a smooth
function, meets the axis in its ends only, where the function varies along the axis, and has no
other zeros of the function of the closed half plane near it, is run through by a smooth embedded
arc: an integral curve of the turned gradient.

## Main results

* `Canon.PlaneCurves.exists_levelArc`
-/

noncomputable section

open Complex Set Filter Metric
open scoped ContDiff Topology NNReal

namespace Canon.PlaneCurves

/-- A curve with a velocity that tends to a non-zero limit does not converge. -/
private lemma not_tendsto_of_tendsto_deriv {γ : ℝ → ℂ} {v : ℝ → ℂ} {z w : ℂ} (hw : w ≠ 0)
    (hγ : ∀ t, HasDerivAt γ (v t) t) (hv : Tendsto v atTop (𝓝 w)) :
    ¬ Tendsto γ atTop (𝓝 z) := by
  intro h
  set ℓ : ℂ →L[ℝ] ℝ := w.re • reCLM + w.im • imCLM with hℓ
  have hw' : 0 < ℓ w := by
    simpa [hℓ, normSq_apply] using Complex.normSq_pos.2 hw
  have hℓd : ∀ t, HasDerivAt (ℓ ∘ γ) (ℓ (v t)) t := fun t =>
    ℓ.hasFDerivAt.comp_hasDerivAt t (hγ t)
  obtain ⟨a, ha⟩ := eventually_atTop.1
    (((ℓ.continuous.tendsto w).comp hv).eventually (lt_mem_nhds (half_lt_self hw')))
  have hgrow : ∀ t, a ≤ t → ℓ w / 2 * (t - a) ≤ ℓ (γ t) - ℓ (γ a) := fun t ht =>
    (convex_Ici a).mul_sub_le_image_sub_of_le_deriv
      (fun s _ => (hℓd s).continuousAt.continuousWithinAt)
      (fun s _ => (hℓd s).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [interior_Ici] at hs
        rw [(hℓd s).deriv]
        exact (ha s (le_of_lt hs)).le) a self_mem_Ici t ht ht
  obtain ⟨b, hb⟩ := eventually_atTop.1
    (((ℓ.continuous.tendsto z).comp h).eventually (gt_mem_nhds (lt_add_one (ℓ z))))
  have hc : 0 < ℓ w / 2 := half_pos hw'
  set d := |ℓ z + 1 - ℓ (γ a)| + 1 with hd
  set t := max b a + d / (ℓ w / 2) with ht
  have hdpos : 0 ≤ d / (ℓ w / 2) := by positivity
  have h1 := hgrow t (by linarith [le_max_right b a])
  have h2 : ℓ (γ t) < ℓ z + 1 := hb t (by linarith [le_max_left b a])
  have h3 : d ≤ ℓ w / 2 * (t - a) := by
    have h4 : d / (ℓ w / 2) ≤ t - a := by linarith [le_max_right b a]
    rwa [div_le_iff₀ hc, mul_comm] at h4
  linarith [le_abs_self (ℓ z + 1 - ℓ (γ a))]

/-- **Level arcs.** A topological arc of regular zeros of a smooth function in the closed half
plane, with its ends alone on the axis, transversally, and with no other zeros of the closed half
plane near it, is the image of a smooth embedded arc with the same ends. -/
theorem exists_levelArc {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) {e : ℝ → ℂ}
    (he : ContinuousOn e (Icc 0 1)) (hei : InjOn e (Icc 0 1))
    (hpos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (e t).im) (him₀ : (e 0).im = 0) (him₁ : (e 1).im = 0)
    (hzero : ∀ t ∈ Icc (0 : ℝ) 1, f (e t) = 0)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, fderiv ℝ f (e t) ≠ 0)
    (hd₀ : fderiv ℝ f (e 0) 1 ≠ 0) (hd₁ : fderiv ℝ f (e 1) 1 ≠ 0)
    (hiso : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ z in 𝓝 (e t), f z = 0 → 0 ≤ z.im → z ∈ e '' Icc 0 1) :
    ∃ u, IsHalfPlaneArc u ∧ u '' Icc 0 1 = e '' Icc 0 1 ∧ u 0 = e 0 ∧ u 1 = e 1 := by
  set A := e '' Icc (0 : ℝ) 1 with hA
  have hAc : IsCompact A := isCompact_Icc.image_of_continuousOn he
  have hA0 : e 0 ∈ A := mem_image_of_mem e (left_mem_Icc.2 zero_le_one)
  have hAim : ∀ z ∈ A, 0 ≤ z.im ∧ (z.im = 0 → z = e 0 ∨ z = e 1) := by
    rintro _ ⟨t, ht, rfl⟩
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · exact ⟨him₀.ge, fun _ => .inl rfl⟩
    rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · exact ⟨him₁.ge, fun _ => .inr rfl⟩
    · exact ⟨(hpos t ⟨ht0, ht1⟩).le, fun h => absurd h (hpos t ⟨ht0, ht1⟩).ne'⟩
  -- the field: the turned gradient, cut off and entering the half plane at the first end
  obtain ⟨χ, hχ, hχ1, hχs, -⟩ := exists_contDiff_bump hAc isOpen_univ (subset_univ A)
  set c : ℝ := (fderiv ℝ f (e 0) 1)⁻¹ with hc
  set V : ℂ → ℂ := fun z => (c * χ z) • Alexander.turned (fderiv ℝ f z) with hV'
  have hV : ContDiff ℝ ∞ V := (contDiff_const.mul hχ).smul
    (Alexander.contDiff_turned.comp (hf.fderiv_right (by simp)))
  have hVs : HasCompactSupport V := (hχs.mul_left).smul_right
  have hVf : ∀ z, fderiv ℝ f z (V z) = 0 := fun z => by
    simp only [hV', map_smul, Alexander.apply_turned, smul_zero]
  have hVA : ∀ z ∈ A, V z = c • Alexander.turned (fderiv ℝ f z) := fun z hz => by
    simp [hV', hχ1.self_of_nhdsSet z hz]
  have hVne : ∀ z ∈ A, V z ≠ 0 := by
    rintro _ ⟨t, ht, rfl⟩
    rw [hVA _ (mem_image_of_mem e ht)]
    exact smul_ne_zero (inv_ne_zero hd₀) (Alexander.turned_ne_zero (hreg t ht))
  have hVim : ∀ z ∈ A, (V z).im = c * fderiv ℝ f z 1 := fun z hz => by
    rw [hVA z hz]
    simp [Alexander.turned]
  obtain ⟨B, hB⟩ := hVs.exists_bound_of_continuous hV.continuous
  obtain ⟨K, hK⟩ := (hV.of_le (by simp) : ContDiff ℝ 1 V).lipschitzWith_of_hasCompactSupport
    hVs one_ne_zero
  obtain ⟨γ, hγ0, hγ⟩ := exists_integralCurve hK
    (L := ⟨B, (norm_nonneg _).trans (hB 0)⟩) hB (e 0)
  have hγs : ContDiff ℝ ∞ γ := contDiff_integralCurve hV hγ
  have hγc : Continuous γ := hγs.continuous
  -- the function is constant along it
  have hfd : ∀ t, HasDerivAt (fun t => f (γ t)) 0 t := fun t => by
    simpa [hVf, Function.comp_def] using
      ((hf.differentiable (by simp)) (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ t)
  have hf0 : ∀ t, f (γ t) = 0 := fun t =>
    (is_const_of_deriv_eq_zero (fun t => (hfd t).differentiableAt) (fun t => (hfd t).deriv) t
      0).trans (by rw [hγ0]; exact hzero 0 (left_mem_Icc.2 zero_le_one))
  -- at first it is in the open half plane
  have him : HasDerivAt (fun t => (γ t).im) 1 0 := by
    have h := imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hγ 0)
    rw [hγ0, imCLM_apply, hVim _ hA0, hc, inv_mul_cancel₀ hd₀] at h
    exact h
  have hstart : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < (γ t).im := by
    have h0 : (γ 0).im = 0 := by rw [hγ0, him₀]
    filter_upwards [((hasDerivAt_iff_tendsto_slope_left_right.1 him).2).eventually_const_lt
      zero_lt_one, self_mem_nhdsWithin] with t ht (ht0 : (0 : ℝ) < t)
    rw [slope_def_field, h0, sub_zero, sub_zero] at ht
    exact (div_pos_iff_of_pos_right ht0).1 ht
  have hbefore : ∀ᶠ t in 𝓝[<] (0 : ℝ), (γ t).im < 0 := by
    have h0 : (γ 0).im = 0 := by rw [hγ0, him₀]
    filter_upwards [((hasDerivAt_iff_tendsto_slope_left_right.1 him).1).eventually_const_lt
      zero_lt_one, self_mem_nhdsWithin] with t ht (ht0 : t < (0 : ℝ))
    rw [slope_def_field, h0, sub_zero, sub_zero] at ht
    exact (div_pos_iff.1 ht).elim (fun h => absurd ht0 h.2.le.not_gt) (·.1)
  -- as long as it is in the open half plane it stays in the arc
  have hstay : ∀ T > 0, (∀ t ∈ Ioo (0 : ℝ) T, 0 < (γ t).im) → ∀ t ∈ Icc (0 : ℝ) T, γ t ∈ A := by
    intro T hT h
    have hcl : IsClosed {t : ℝ | γ t ∈ A} := hAc.isClosed.preimage hγc
    have hsub : Ioo (0 : ℝ) T ⊆ {t | γ t ∈ A} := by
      refine isPreconnected_Ioo.subset_of_closure_inter_subset
        (u := interior {t : ℝ | γ t ∈ A}) isOpen_interior ?_ ?_ |>.trans interior_subset
      · -- near zero
        have h0 : ∀ᶠ t in 𝓝 (0 : ℝ), f (γ t) = 0 → 0 ≤ (γ t).im → γ t ∈ A :=
          hγc.continuousAt.eventually (hγ0 ▸ hiso 0 (left_mem_Icc.2 zero_le_one))
        obtain ⟨a, b, ⟨ha, hb⟩, hab⟩ := mem_nhds_iff_exists_Ioo_subset.1 h0
        obtain ⟨t, ht⟩ := exists_between (lt_min hb hT)
        refine ⟨t, ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩, mem_interior.2
          ⟨Ioo 0 (min b T), fun s hs => ?_, isOpen_Ioo, ht⟩⟩
        exact hab ⟨ha.trans hs.1, hs.2.trans_le (min_le_left _ _)⟩ (hf0 s)
          (h s ⟨hs.1, hs.2.trans_le (min_le_right _ _)⟩).le
      · rintro t ⟨ht, htT⟩
        obtain ⟨s, hs, e'⟩ := closure_minimal interior_subset hcl ht
        have h' : ∀ᶠ r in 𝓝 t, f (γ r) = 0 → 0 ≤ (γ r).im → γ r ∈ A :=
          hγc.continuousAt.eventually (e' ▸ hiso s hs)
        refine mem_interior_iff_mem_nhds.2 ?_
        filter_upwards [h', isOpen_Ioo.mem_nhds htT] with r hr hrT using hr (hf0 r) (h r hrT).le
    intro t ht
    refine closure_minimal hsub hcl ?_
    rwa [closure_Ioo hT.ne]
  -- it comes back to an earlier point only after leaving the open half plane
  have hinj : ∀ T : ℝ, (∀ t ∈ Ioo (0 : ℝ) T, 0 < (γ t).im) →
      InjOn γ (Icc 0 T) := by
    intro T h
    suffices H : ∀ a b, 0 ≤ a → b ≤ T → a < b → γ a ≠ γ b by
      intro a ha b hb hab
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      exacts [H a b ha.1 hb.2 hlt hab, H b a hb.1 ha.2 hlt hab.symm]
    intro a b ha hb hlt hab
    have hper : Function.Periodic γ (b - a) := periodic_integralCurve hK hγ hab
    obtain ⟨d, ⟨hd0 : (γ d).im < 0, hda⟩, hd'⟩ :=
      ((hbefore.and (eventually_nhdsWithin_of_eventually_nhds
        (eventually_gt_nhds (show -(b - a) < 0 by linarith)))).and self_mem_nhdsWithin).exists
    have hd'' : d < 0 := hd'
    refine not_lt.2 hd0.le ?_
    rw [← hper d]
    exact h _ ⟨by linarith, by linarith⟩
  -- its parameter on the arc
  have : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.1 isCompact_Icc
  let E : Icc (0 : ℝ) 1 ≃ₜ A := ((he.domRestrict).isClosedEmbedding fun x y h =>
    Subtype.ext (hei x.2 y.2 h)).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (range_domRestrict e _))
  have hE : ∀ x, (E x : ℂ) = e x := fun x => rfl
  classical
  let s : ℝ → ℝ := fun t => if h : γ t ∈ A then (E.symm ⟨γ t, h⟩ : ℝ) else 0
  have hes : ∀ t, γ t ∈ A → s t ∈ Icc (0 : ℝ) 1 ∧ e (s t) = γ t := fun t h => by
    simp only [s, dif_pos h]
    exact ⟨Subtype.coe_prop _, by rw [← hE, E.apply_symm_apply]⟩
  have hs0 : s 0 = 0 := by
    obtain ⟨h1, h2⟩ := hes 0 (hγ0 ▸ hA0)
    exact hei h1 (left_mem_Icc.2 zero_le_one) (h2.trans hγ0)
  have hsc : ∀ S : Set ℝ, MapsTo γ S A → ContinuousOn s S := fun S hS => by
    rw [continuousOn_iff_continuous_domRestrict]
    have : S.domRestrict s = fun t : S => ((E.symm ⟨γ t, hS t.2⟩ : Icc (0 : ℝ) 1) : ℝ) := by
      funext t
      simp [s, hS t.2]
    rw [this]
    exact continuous_subtype_val.comp (E.symm.continuous.comp
      ((hγc.comp continuous_subtype_val).subtype_mk _))
  -- it leaves the open half plane
  obtain ⟨t₁, ht₁, hopen, hcross⟩ : ∃ t₁ > 0,
      (∀ t ∈ Ioo (0 : ℝ) t₁, 0 < (γ t).im) ∧ (γ t₁).im ≤ 0 := by
    obtain ⟨r, hr, hr'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hstart
    have hr0 : (0 : ℝ) < r := hr
    by_cases hne : ∃ t > 0, (γ t).im ≤ 0
    · obtain ⟨t₀, ht₀, ht₀'⟩ := hne
      set S := Ici (r / 2) ∩ {t | (γ t).im ≤ 0}
      have hS : IsClosed S := isClosed_Ici.inter
        (isClosed_le (continuous_im.comp hγc) continuous_const)
      have ht₀S : t₀ ∈ S := ⟨not_lt.1 fun (h : t₀ < r / 2) =>
        ht₀'.not_gt (hr' ⟨ht₀, by linarith⟩), ht₀'⟩
      have hbdd : BddBelow S := ⟨r / 2, fun t ht => ht.1⟩
      obtain ⟨hge, him'⟩ := hS.csInf_mem ⟨t₀, ht₀S⟩ hbdd
      refine ⟨sInf S, lt_of_lt_of_le (half_pos hr0) hge, fun t ht => ?_, him'⟩
      by_contra hle
      rcases lt_or_ge t (r / 2) with h | h
      · exact hle (hr' ⟨ht.1, by linarith⟩)
      · exact (csInf_le hbdd ⟨h, not_lt.1 hle⟩).not_gt ht.2
    · push Not at hne
      exfalso
      have hall : MapsTo γ (Ici 0) A := fun t ht => hstay (t + 1)
        (by linarith [show (0 : ℝ) ≤ t from ht]) (fun u hu => hne u hu.1) t ⟨ht, by linarith⟩
      have hsinj : InjOn s (Ici 0) := fun a ha b hb hab => by
        refine hinj (max a b) (fun u hu => hne u hu.1) ⟨ha, le_max_left _ _⟩
          ⟨hb, le_max_right _ _⟩ ?_
        rw [← (hes a (hall ha)).2, ← (hes b (hall hb)).2, hab]
      have hmono : MonotoneOn s (Ici 0) := by
        intro a ha b hb hab
        have ha0 : (0 : ℝ) ≤ a := ha
        rcases eq_or_lt_of_le hab with rfl | hlt
        · exact le_rfl
        have hb0 : (0 : ℝ) < b := ha0.trans_lt hlt
        have hle : s 0 ≤ s b := hs0.symm ▸ (hes b (hall hb)).1.1
        exact ((hsc _ hall).mono Icc_subset_Ici_self).strictMonoOn_of_injOn_Icc hb0.le hle
          (hsinj.mono Icc_subset_Ici_self) ⟨ha, hab⟩ (right_mem_Icc.2 hb0.le) hlt |>.le
      have hm : Monotone fun t => s (max t 0) := fun a b hab =>
        hmono (le_max_right a 0) (le_max_right b 0) (max_le_max hab le_rfl)
      have hbd : BddAbove (range fun t => s (max t 0)) :=
        ⟨1, forall_mem_range.2 fun t => (hes _ (hall (mem_Ici.2 (le_max_right t 0)))).1.2⟩
      set L := ⨆ t, s (max t 0)
      have hL : L ∈ Icc (0 : ℝ) 1 :=
        ⟨(hes (max (0 : ℝ) 0) (hall (mem_Ici.2 (le_max_right _ _)))).1.1.trans (le_ciSup hbd 0),
          ciSup_le fun t => (hes _ (hall (mem_Ici.2 (le_max_right t 0)))).1.2⟩
      have hlim : Tendsto γ atTop (𝓝 (e L)) := by
        have h1 : Tendsto s atTop (𝓝[Icc 0 1] L) := tendsto_nhdsWithin_iff.2
          ⟨(tendsto_atTop_ciSup hm hbd).congr' (eventually_atTop.2 ⟨0, fun t ht => by
            rw [max_eq_left ht]⟩), eventually_atTop.2 ⟨0, fun t ht => (hes t (hall ht)).1⟩⟩
        exact ((he L hL).tendsto.comp h1).congr'
          (eventually_atTop.2 ⟨0, fun t ht => (hes t (hall ht)).2⟩)
      exact not_tendsto_of_tendsto_deriv (hVne _ (mem_image_of_mem e hL)) hγ
        ((hV.continuous.tendsto _).comp hlim) hlim
  -- it has run through the whole arc
  have hmem : MapsTo γ (Icc 0 t₁) A := hstay t₁ ht₁ hopen
  have hend : γ t₁ = e 1 := by
    have h := hmem (right_mem_Icc.2 ht₁.le)
    refine ((hAim _ h).2 (le_antisymm hcross (hAim _ h).1)).resolve_left fun h' => ?_
    exact ht₁.ne' (hinj t₁ hopen (right_mem_Icc.2 ht₁.le) (left_mem_Icc.2 ht₁.le)
      (h'.trans hγ0.symm))
  set u : ℝ → ℂ := fun t => γ (t₁ * t) with hu
  have hmaps : ∀ t ∈ Icc (0 : ℝ) 1, t₁ * t ∈ Icc 0 t₁ := fun t ht =>
    ⟨mul_nonneg ht₁.le ht.1, mul_le_of_le_one_right ht₁.le ht.2⟩
  have hud : ∀ t, deriv u t = t₁ • V (u t) := fun t =>
    ((hγ (t₁ * t)).scomp t (by simpa using (hasDerivAt_id t).const_mul t₁)).deriv
  have hu0 : u 0 = e 0 := by simp [hu, hγ0]
  have hu1 : u 1 = e 1 := by simp [hu, hend]
  have himg : u '' Icc 0 1 = A := by
    refine subset_antisymm (image_subset_iff.2 fun t ht => hmem (hmaps t ht)) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hs1 : s t₁ = 1 := by
      obtain ⟨h1, h2⟩ := hes t₁ (hmem (right_mem_Icc.2 ht₁.le))
      exact hei h1 (right_mem_Icc.2 zero_le_one) (h2.trans hend)
    obtain ⟨t, ht, hst⟩ := intermediate_value_Icc ht₁.le (hsc _ hmem) (by rwa [hs0, hs1])
    refine ⟨t / t₁, ⟨div_nonneg ht.1 ht₁.le, (div_le_one₀ ht₁).2 ht.2⟩, ?_⟩
    rw [hu]
    simp only [mul_div_cancel₀ t ht₁.ne']
    rw [← (hes t (hmem ht)).2, hst]
  refine ⟨u, ⟨⟨univ, isOpen_univ, subset_univ _,
      (hγs.comp (contDiff_const.mul contDiff_id)).contDiffOn⟩, fun t ht => ?_, fun a ha b hb h =>
      mul_left_cancel₀ ht₁.ne' (hinj t₁ hopen (hmaps a ha) (hmaps b hb) h), fun t ht => ?_,
      hu0 ▸ him₀, hu1 ▸ him₁, ?_, ?_⟩, himg, hu0, hu1⟩
  · rw [hud]
    exact smul_ne_zero ht₁.ne' (hVne _ (hmem (hmaps t ht)))
  · exact hopen _ ⟨mul_pos ht₁ ht.1, mul_lt_of_lt_one_right ht₁ ht.2⟩
  · rw [hud, hu0, smul_im, hVim _ hA0, hc, inv_mul_cancel₀ hd₀]
    simpa using ht₁.ne'
  · rw [hud, hu1, smul_im, hVim _ (mem_image_of_mem e (right_mem_Icc.2 zero_le_one))]
    exact smul_ne_zero ht₁.ne' (mul_ne_zero (inv_ne_zero hd₀) hd₁)

end Canon.PlaneCurves

end
