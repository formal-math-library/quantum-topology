import Canon.Other.Proofs.Lemmas.Analysis.SmoothFlow
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.DiscTheorem
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.RegularCurve
import Canon.Other.Proofs.Lemmas.Topology.InverseOn
import Canon.Other.Proofs.Lemmas.Knot.Alexander.PlaneLevel

/-!
# An arc of a regular curve is a segment of the axis

An arc along which a set of the plane is a regular curve is run through with velocity not zero by
an integral curve of the turned gradient of a defining function. Thickened along its normals and
extended by the disc theorem, this gives a diffeomorphism of the plane under which the set is the
real axis near the arc.

## Main results

* `Canon.PlaneCurves.exists_arc_parameter`
* `Canon.PlaneCurves.exists_diffeomorph_straight_arc`
-/

noncomputable section

open Complex Set Filter Function Metric
open scoped Topology ContDiff Manifold NNReal

namespace Canon.PlaneCurves

variable {A : Set ℂ} {e : ℝ → ℂ} {f : ℂ → ℝ}

/-- An arc of regular zeros of a function is run through by an immersed path of zeros. -/
theorem exists_arc_parameter (hf : ContDiff ℝ ∞ f) (he : ContinuousOn e (Icc 0 1))
    (hei : InjOn e (Icc 0 1)) (heA : MapsTo e (Icc 0 1) A) (hfA : ∀ z ∈ A, f z = 0)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, fderiv ℝ f (e t) ≠ 0 ∧ ∀ᶠ z in 𝓝 (e t), f z = 0 → z ∈ A)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, IsRegularCurveAt A (e t)) :
    ∃ Γ : ℝ → ℂ, ContDiff ℝ ∞ Γ ∧ (∀ x, f (Γ x) = 0) ∧ Γ (-1) = e 0 ∧ Γ 1 = e 1 ∧
      InjOn Γ (Icc (-1) 1) ∧ Γ '' Icc (-1) 1 = e '' Icc 0 1 ∧
      ∀ x ∈ Icc (-1 : ℝ) 1, deriv Γ x ≠ 0 := by
  classical
  obtain ⟨χ, hχ, hχ1, hχc, -⟩ := exists_contDiff_bump (isCompact_Icc.image_of_continuousOn he)
    isOpen_univ (subset_univ _)
  set V : ℂ → ℂ := fun z => χ z • Alexander.turned (fderiv ℝ f z) with hVdef
  have hV : ContDiff ℝ ∞ V :=
    hχ.smul (Alexander.contDiff_turned.comp (hf.fderiv_right (by simp)))
  have hVc : HasCompactSupport V := hχc.smul_right
  have hVf : ∀ z, fderiv ℝ f z (V z) = 0 := fun z => by
    rw [hVdef, map_smul, Alexander.apply_turned, smul_zero]
  have hVne : ∀ t ∈ Icc (0 : ℝ) 1, V (e t) ≠ 0 := fun t ht => by
    have h1 : χ (e t) = 1 := hχ1.self_of_nhdsSet _ (mem_image_of_mem e ht)
    rw [hVdef]
    simpa [h1] using Alexander.turned_ne_zero (hd t ht).1
  obtain ⟨B, hB⟩ := hVc.exists_bound_of_continuous hV.continuous
  obtain ⟨L, hL⟩ := (hV.of_le (by simp) : ContDiff ℝ 1 V).lipschitzWith_of_hasCompactSupport
    hVc one_ne_zero
  obtain ⟨Φ, hΦ, hΦ0, hΦadd, hΦd⟩ :=
    exists_smoothFlow hL (L := ⟨B, (norm_nonneg _).trans (hB 0)⟩) hB hV
  have hc : ∀ x, Continuous fun u => Φ u x := fun x =>
    hΦ.continuous.comp (Continuous.prodMk_left x)
  have hconst : ∀ x u, f (Φ u x) = f x := fun x u => by
    have h : ∀ u, HasDerivAt (fun u => f (Φ u x)) 0 u := fun u => by
      simpa [hVf, comp_def] using
        ((hf.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt u (hΦd x u)
    rw [is_const_of_deriv_eq_zero (fun u => (h u).differentiableAt) (fun u => (h u).deriv) u 0,
      hΦ0]
  -- near each point of the arc the arc is a piece of its orbit
  have hloc : ∀ s ∈ Icc (0 : ℝ) 1, ∃ u : ℝ → ℝ, ∃ W ∈ 𝓝[Icc 0 1] s, ContinuousOn u W ∧
      ∀ r ∈ W, Φ (u r) (e s) = e r := fun s hs => by
    obtain ⟨ψ, hxψ, -, -, hψA⟩ := (hreg s hs).exists_curveChart
    set c : ℝ → ℝ := fun u => (ψ (Φ u (e s))).2
    have hev : ∀ᶠ u in 𝓝 (0 : ℝ), Φ u (e s) ∈ ψ.source ∧ Φ u (e s) ∈ A := by
      have ht : Tendsto (fun u => Φ u (e s)) (𝓝 0) (𝓝 (e s)) := by
        simpa [hΦ0] using (hc (e s)).tendsto 0
      filter_upwards [ht.eventually (ψ.open_source.eventually_mem hxψ),
        ht.eventually (hd s hs).2] with u hu hu'
      exact ⟨hu, hu' (by rw [hconst]; exact hfA _ (heA hs))⟩
    have hinj : ∀ᶠ ε in 𝓝[>] (0 : ℝ), InjOn (fun u => Φ u (e s)) (Icc (-ε) ε) := by
      set ℓ : ℂ →L[ℝ] ℝ := innerSL ℝ (V (e s))
      have h0 : 0 < ℓ (V (Φ 0 (e s))) := by
        rw [hΦ0]
        exact (real_inner_self_pos).2 (hVne s hs)
      have hcont : Continuous fun u => ℓ (V (Φ u (e s))) :=
        ℓ.continuous.comp (hV.continuous.comp (hc _))
      obtain ⟨ε, hε, hpos⟩ := Metric.eventually_nhds_iff.1
        (hcont.continuousAt.eventually_const_lt h0)
      filter_upwards [Ioo_mem_nhdsGT hε] with η hη
      have hmono : StrictMonoOn (fun u => ℓ (Φ u (e s))) (Icc (-η) η) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (ℓ.continuous.comp (hc _)).continuousOn
          fun u hu => ?_
        rw [interior_Icc] at hu
        have hd' : HasDerivAt (fun u => ℓ (Φ u (e s))) (ℓ (V (Φ u (e s)))) u :=
          ℓ.hasFDerivAt.comp_hasDerivAt u (hΦd (e s) u)
        rw [hd'.deriv]
        exact hpos (by rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;>
          linarith [hu.1, hu.2, hη.2])
      exact fun a ha b hb h => hmono.injOn ha hb (congrArg ℓ h)
    obtain ⟨ε, hεinj, hεmem, hε⟩ : ∃ ε, InjOn (fun u => Φ u (e s)) (Icc (-ε) ε) ∧
        (∀ u ∈ Icc (-ε) ε, Φ u (e s) ∈ ψ.source ∧ Φ u (e s) ∈ A) ∧ 0 < ε := by
      obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 hev
      obtain ⟨ε, ⟨h1, h2⟩, h3⟩ :=
        ((hinj.and (Ioo_mem_nhdsGT hδ)).and self_mem_nhdsWithin).exists
      exact ⟨ε, h1, fun u hu => hδ' (by rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;>
        linarith [hu.1, hu.2, h2.2]), h3⟩
    have hcc : ContinuousOn c (Icc (-ε) ε) :=
      continuous_snd.comp_continuousOn (ψ.continuousOn.comp (hc (e s)).continuousOn
        fun u hu => (hεmem u hu).1)
    have hψeq : ∀ u ∈ Icc (-ε) ε, ψ (Φ u (e s)) = (0, c u) := fun u hu =>
      Prod.ext ((hψA _ (hεmem u hu).1).1 (hεmem u hu).2) rfl
    have hci : InjOn c (Icc (-ε) ε) := fun a ha b hb h => hεinj ha hb (ψ.injOn (hεmem a ha).1
      (hεmem b hb).1 (by rw [hψeq a ha, hψeq b hb, h]))
    have himg : c '' Icc (-ε) ε ∈ 𝓝 (c 0) := by
      rcases hcc.strictMonoOn_of_injOn_Icc' (by linarith) hci with h | h
      · rw [hcc.image_Icc_of_monotoneOn (by linarith) h.monotoneOn]
        exact Icc_mem_nhds (h ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith))
          (h ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ hε)
      · rw [hcc.image_Icc_of_antitoneOn (by linarith) h.antitoneOn]
        exact Icc_mem_nhds (h ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ hε)
          (h ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith))
    set C : ℝ → ℝ := fun r => (ψ (e r)).2
    have hCs : C s = c 0 := by simp [C, c, hΦ0]
    have hCc : ContinuousWithinAt C (Icc 0 1) s :=
      continuous_snd.continuousAt.comp_continuousWithinAt
        ((ψ.continuousAt hxψ).comp_continuousWithinAt (he s hs))
    refine ⟨fun r => invFunOn c (Icc (-ε) ε) (C r),
      Icc 0 1 ∩ e ⁻¹' ψ.source ∩ C ⁻¹' (c '' Icc (-ε) ε),
      inter_mem (inter_mem self_mem_nhdsWithin
        ((he s hs).preimage_mem_nhdsWithin (ψ.open_source.mem_nhds hxψ)))
        (hCc.preimage_mem_nhdsWithin (hCs ▸ himg)), ?_, ?_⟩
    · exact (continuousOn_invFunOn isCompact_Icc hcc hci).comp
        (continuous_snd.comp_continuousOn (ψ.continuousOn.comp
          (he.mono fun r hr => hr.1.1) fun r hr => hr.1.2)) fun r hr => hr.2
    · rintro r ⟨⟨hr, hrψ⟩, hrC⟩
      have hu := invFunOn_mem hrC
      refine ψ.injOn (hεmem _ hu).1 hrψ ?_
      rw [hψeq _ hu, invFunOn_eq hrC]
      exact Prod.ext ((hψA _ hrψ).1 (heA hr)).symm rfl
  -- the time along the arc
  choose u W hW huc hu using fun s : Icc (0 : ℝ) 1 => hloc s s.2
  choose O hOo hOs hOW using fun s : Icc (0 : ℝ) 1 =>
    mem_nhdsWithin.1 (hW s)
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_Icc hOo
    fun t ht => mem_iUnion.2 ⟨⟨t, ht⟩, hOs _⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  set N : ℝ := (n : ℝ) + 1
  have hN : 0 < N := by positivity
  have hstep : ∀ k : ℕ, k ≤ n + 1 → ∃ τ : ℝ → ℝ, ContinuousOn τ (Icc 0 (k / N)) ∧ τ 0 = 0 ∧
      ∀ r ∈ Icc 0 ((k : ℝ) / N), Φ (τ r) (e 0) = e r := by
    intro k
    induction k with
    | zero =>
      refine fun _ => ⟨0, continuousOn_const, rfl, fun r hr => ?_⟩
      obtain rfl : r = 0 := by simpa using hr
      simp [hΦ0]
    | succ k ih =>
      intro hk
      obtain ⟨τ, hτc, hτ0, hτ⟩ := ih (by omega)
      have hk' : (k : ℝ) + 1 ≤ N := by simpa [N] using (Nat.cast_le (α := ℝ)).2 hk
      have ha : (k : ℝ) / N ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hN).2 (by linarith)⟩
      obtain ⟨i, hi⟩ := hball _ ha
      have hsub : Icc ((k : ℝ) / N) ((k + 1) / N) ⊆ W i := fun r hr => by
        refine hOW i ⟨hi ?_, ha.1.trans hr.1, hr.2.trans ((div_le_one hN).2 hk')⟩
        have hlen : ((k : ℝ) + 1) / N - k / N = 1 / N := by ring
        rw [mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hr.1, hr.2]
      set a : ℝ := (k : ℝ) / N
      have hab : a ≤ (k + 1) / N := by
        show (k : ℝ) / N ≤ _
        gcongr
        linarith
      refine ⟨fun r => if r ≤ a then τ r else τ a + (u i r - u i a), ?_, ?_, ?_⟩
      · rw [Nat.cast_succ, ← Icc_union_Icc_eq_Icc ha.1 hab]
        refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
        · exact hτc.congr fun r hr => if_pos hr.2
        · refine ((continuousOn_const (c := τ a)).add
            (((huc i).mono hsub).sub (continuousOn_const (c := u i a)))).congr fun r hr => ?_
          rcases hr.1.eq_or_lt with rfl | h
          · simp
          · exact if_neg h.not_ge
      · simp [ha.1, hτ0]
      · intro r hr
        rcases le_or_gt r a with h | h
        · simpa [h] using hτ r ⟨hr.1, h⟩
        · have hr' : r ∈ Icc a ((k + 1) / N) := ⟨h.le, by simpa using hr.2⟩
          simp only [if_neg h.not_ge]
          rw [show τ a + (u i r - u i a) = (u i r - u i a) + τ a by ring,
            hΦadd, hτ a ⟨ha.1, le_rfl⟩, ← hu i a (hsub (left_mem_Icc.2 hab)), ← hΦadd,
            sub_add_cancel, hu i r (hsub hr')]
  obtain ⟨τ, hτc, hτ0, hτ⟩ := hstep (n + 1) le_rfl
  rw [show ((n + 1 : ℕ) : ℝ) / N = 1 by simp [N, div_self hN.ne']] at hτc hτ
  set γ : ℝ → ℂ := fun u => Φ u (e 0)
  set T := τ 1
  have himg : τ '' Icc 0 1 = uIcc 0 T := by
    have hi : InjOn τ (Icc 0 1) := fun a ha b hb h =>
      hei ha hb (by rw [← hτ a ha, ← hτ b hb, h])
    rcases hτc.strictMonoOn_of_injOn_Icc' zero_le_one hi with h | h
    · rw [hτc.image_Icc_of_monotoneOn zero_le_one h.monotoneOn, hτ0, uIcc_of_le
        (hτ0 ▸ h.monotoneOn (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one)]
    · rw [hτc.image_Icc_of_antitoneOn zero_le_one h.antitoneOn, hτ0, uIcc_of_ge
        (hτ0 ▸ h.antitoneOn (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one)]
  have hT : T ≠ 0 := fun h => zero_ne_one (hei (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one) (by
      rw [← hτ 1 (right_mem_Icc.2 zero_le_one), show τ 1 = 0 from h, hΦ0]))
  set ρ : ℝ → ℝ := fun x => (T / 2) * x + T / 2
  have hρ : ρ '' Icc (-1) 1 = τ '' Icc 0 1 := by
    rw [himg, ← uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      show ρ = (fun y => y + T / 2) ∘ fun x => T / 2 * x from rfl, image_comp,
      image_const_mul_uIcc, image_add_const_uIcc]
    ring_nf
  refine ⟨γ ∘ ρ, (hΦ.comp (contDiff_id.prodMk contDiff_const)).comp
    ((contDiff_const.mul contDiff_id).add contDiff_const), fun x => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show f (Φ _ _) = 0
    rw [hconst]
    exact hfA _ (heA (left_mem_Icc.2 zero_le_one))
  · show Φ _ _ = _
    rw [show ρ (-1) = 0 by simp [ρ], hΦ0]
  · show Φ _ _ = _
    rw [show ρ 1 = T by simp [ρ]]
    exact hτ 1 (right_mem_Icc.2 zero_le_one)
  · intro a ha b hb h
    obtain ⟨p, hp, hp'⟩ := hρ.subset (mem_image_of_mem ρ ha)
    obtain ⟨q, hq, hq'⟩ := hρ.subset (mem_image_of_mem ρ hb)
    have : p = q := hei hp hq (by rw [← hτ p hp, ← hτ q hq, hp', hq']; exact h)
    have hρab : ρ a = ρ b := by rw [← hp', ← hq', this]
    simpa [ρ, hT] using hρab
  · rw [image_comp, hρ, image_image]
    exact image_congr fun r hr => hτ r hr
  · intro x hx
    obtain ⟨p, hp, hp'⟩ := hρ.subset (mem_image_of_mem ρ hx)
    rw [((hΦd (e 0) (ρ x)).scomp x (((hasDerivAt_id x).const_mul (T / 2)).add_const (T / 2))).deriv,
      ← hp', hτ p hp]
    exact smul_ne_zero (by simpa using hT) (hVne p hp)

/-- **An arc of a regular curve is straight in suitable coordinates of the plane**: some
diffeomorphism of the plane carries the segment `[-1, 1]` onto the arc and, near the segment,
exactly the axis into the set. -/
theorem exists_diffeomorph_straight_arc (he : ContinuousOn e (Icc 0 1))
    (hei : InjOn e (Icc 0 1)) (heA : MapsTo e (Icc 0 1) A)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, IsRegularCurveAt A (e t)) :
    ∃ J : ℂ ≃ₘ[ℝ] ℂ, J (-1) = e 0 ∧ J 1 = e 1 ∧
      J '' (ofReal '' Icc (-1) 1) = e '' Icc 0 1 ∧
      ∀ᶠ z in 𝓝ˢ (ofReal '' Icc (-1) 1), J z ∈ A ↔ z.im = 0 := by
  obtain ⟨f, hf, hfA, hd⟩ := exists_arc_definingFunction he hei heA hreg
  obtain ⟨Γ, hΓ, hΓf, hΓ0, hΓ1, hΓi, hΓimg, hΓne⟩ :=
    exists_arc_parameter hf he hei heA hfA hd hreg
  set σ : Set ℂ := ofReal '' Icc (-1) 1 with hσdef
  have hσ : ∀ z ∈ σ, z.im = 0 ∧ z.re ∈ Icc (-1 : ℝ) 1 := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨ofReal_im x, by simpa using hx⟩
  have hσc : IsCompact σ := isCompact_Icc.image continuous_ofReal
  set G : ℂ → ℂ := fun w => Γ w.re + (w.im : ℂ) * (I * deriv Γ w.re)
  have hΓ' : ContDiff ℝ ∞ (deriv Γ) := (contDiff_infty_iff_deriv.1 hΓ).2
  have hG : ContDiff ℝ ∞ G := (hΓ.comp reCLM.contDiff).add
    ((ofRealCLM.contDiff.comp imCLM.contDiff).mul (contDiff_const.mul (hΓ'.comp reCLM.contDiff)))
  have hGd : ∀ z : ℂ, z.im = 0 → HasFDerivAt G (deriv Γ z.re • (1 : ℂ →L[ℝ] ℂ)) z := fun z hz => by
    have h1 := ((hΓ.differentiable (by simp) z.re).hasDerivAt.hasFDerivAt).comp z
      (reCLM.hasFDerivAt (x := z))
    have h2 := (((hΓ'.differentiable (by simp) z.re).hasDerivAt.hasFDerivAt).comp z
      (reCLM.hasFDerivAt (x := z))).const_mul I
    have h3 := (ofRealCLM.hasFDerivAt.comp z (imCLM.hasFDerivAt (x := z))).mul h2
    refine (h1.add h3).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [hz]
    linear_combination deriv Γ z.re * re_add_im v
  have hGsurj : ∀ z ∈ σ, Injective (fderiv ℝ G z) := fun z hz a b hab => by
    rw [(hGd z (hσ z hz).1).fderiv] at hab
    simpa [hΓne _ (hσ z hz).2] using hab
  obtain ⟨O, hO, hσO, hOinj⟩ : ∃ O, IsOpen O ∧ σ ⊆ O ∧ InjOn G O ∧
      ∀ z ∈ O, Injective (fderiv ℝ G z) := by
    have hinj : InjOn G σ := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
      rw [hΓi ha hb (by simpa [G] using h)]
    have hloc : ∀ z ∈ σ, ∃ u ∈ 𝓝 z, InjOn G u := fun z hz => by
      have hbij : Bijective (fderiv ℝ G z) := ⟨hGsurj z hz,
        (LinearMap.injective_iff_surjective (f := (fderiv ℝ G z : ℂ →ₗ[ℝ] ℂ))).1 (hGsurj z hz)⟩
      obtain ⟨ψ, hzψ, -, hψ, -, -⟩ :=
        exists_smoothChart isOpen_univ hG.contDiffOn (mem_univ z) hbij
      exact ⟨ψ.source, ψ.open_source.mem_nhds hzψ, ψ.injOn.congr hψ⟩
    obtain ⟨t, ht, hti⟩ :=
      hinj.exists_mem_nhdsSet hσc (fun z _ => hG.continuous.continuousAt) hloc
    obtain ⟨o, ho, hσo, hot⟩ := mem_nhdsSet_iff_exists.1 ht
    refine ⟨o ∩ {z | Injective (fderiv ℝ G z)}, ho.inter ?_, fun z hz => ⟨hσo hz, hGsurj z hz⟩,
      hti.mono (inter_subset_left.trans hot), fun z hz => hz.2⟩
    exact (ContinuousLinearMap.isOpen_injective (𝕜 := ℝ) (E := ℂ) (F := ℂ)).preimage
      (hG.continuous_fderiv (by simp))
  obtain ⟨δ, hδ, hδO⟩ := hσc.exists_cthickening_subset_open hO hσO
  -- squeeze a disc towards the segment
  set R : ℝ := 1 + δ / 2
  set ε : ℝ := δ / (2 * R) with hεdef
  have hR : 1 < R := by simp [R, hδ]
  have hε : 0 < ε := by positivity
  let S : ℂ →L[ℝ] ℂ := ofRealCLM.comp reCLM + ε • (I • ofRealCLM.comp imCLM)
  have hS : ∀ w : ℂ, S w = (w.re : ℂ) + (ε * w.im : ℝ) * I := fun w => by
    simp [S]
    ring
  have hSi : Injective S := fun a b h => by
    rw [hS, hS] at h
    exact Complex.ext (by simpa using congrArg re h) (by simpa [hε.ne'] using congrArg im h)
  have hSσ : ∀ z ∈ σ, S z = z := fun z hz => by
    rw [hS, (hσ z hz).1]
    exact Complex.ext (by simp) (by simp [(hσ z hz).1])
  have hSO : MapsTo S (ball 0 R) O := fun w hw => by
    refine hδO (mem_cthickening_of_dist_le (S w) (max (-1) (min w.re 1) : ℝ) δ σ
      (mem_image_of_mem _ ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩) ?_)
    rw [mem_ball_zero_iff] at hw
    have hre := (abs_re_le_norm w).trans hw.le
    have him := (abs_im_le_norm w).trans hw.le
    have h1 : |w.re - max (-1) (min w.re 1)| ≤ δ / 2 := by
      rw [abs_le] at hre ⊢
      simp only [R] at hre
      rcases le_total w.re 1 with h | h
      · rw [min_eq_left h]
        rcases le_total (-1) w.re with h' | h'
        · rw [max_eq_right h']; constructor <;> linarith
        · rw [max_eq_left h']; constructor <;> linarith [hre.1]
      · rw [min_eq_right h, max_eq_right (by norm_num)]
        constructor <;> linarith [hre.2]
    have h2 : |ε * w.im| ≤ δ / 2 := by
      rw [abs_mul, abs_of_pos hε]
      calc ε * |w.im| ≤ ε * R := by gcongr
        _ = δ / 2 := by simp only [ε]; field_simp
    rw [dist_eq_norm]
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    rw [hS]
    simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, sub_im, add_im,
      mul_im, mul_one, sub_zero, add_zero, zero_add]
    linarith
  obtain ⟨J, hJ⟩ := exists_diffeomorph_eqOn_disc (g := G ∘ S) (r := (1 + R) / 2) (R := R)
    (by linarith) (by linarith) (hG.comp S.contDiff).contDiffOn
    (fun a ha b hb h => hSi (hOinj.1 (hSO ha) (hSO hb) h)) fun w hw => by
      rw [fderiv_comp w (hG.differentiable (by simp) _) S.differentiableAt, S.fderiv]
      exact (hOinj.2 _ (hSO hw)).comp hSi
  have hσr : σ ⊆ ball 0 ((1 + R) / 2) := fun z hz => by
    obtain ⟨hi, hr⟩ := hσ z hz
    rw [mem_ball_zero_iff, ← abs_re_eq_norm.2 hi]
    exact (abs_le.2 hr).trans_lt (by linarith)
  have hJG : ∀ z ∈ σ, J z = Γ z.re := fun z hz => by
    rw [hJ (ball_subset_closedBall (hσr hz)), comp_apply, hSσ z hz]
    simp [G, (hσ z hz).1]
  refine ⟨J, ?_, ?_, ?_, ?_⟩
  · rw [hJG _ ⟨-1, by norm_num, by simp⟩]
    simpa using hΓ0
  · rw [hJG _ ⟨1, by norm_num, by simp⟩]
    simpa using hΓ1
  · rw [hσdef, image_image, ← hΓimg]
    exact image_congr fun x hx => by simpa using hJG _ (mem_image_of_mem _ hx)
  -- the set near the segment
  have hh : ContDiff ℝ ∞ fun z => f (J z) := hf.comp J.contMDiff.contDiff
  have key : ∀ z ∈ σ, ∀ᶠ w in 𝓝 z, J w ∈ A ↔ w.im = 0 := fun z hz => by
    obtain ⟨hzi, hzr⟩ := hσ z hz
    obtain ⟨t, ht, hte⟩ := hΓimg.subset (mem_image_of_mem Γ hzr)
    have hJz : J z = e t := by rw [hJG z hz, hte]
    -- zeros on the axis
    have hax : ∀ᶠ w in 𝓝 z, w.im = 0 → f (J w) = 0 := by
      filter_upwards [isOpen_ball.mem_nhds (hσr hz)] with w hw hwi
      rw [hJ (ball_subset_closedBall hw), comp_apply, hS, hwi]
      simp [G, hΓf]
    have hdI : fderiv ℝ (fun w => f (J w)) z I ≠ 0 := by
      have hd' : HasFDerivAt J ((deriv Γ z.re • (1 : ℂ →L[ℝ] ℂ)).comp S) z := by
        have := (hGd (S z) (by rw [hSσ z hz]; exact hzi)).comp z S.hasFDerivAt
        rw [hSσ z hz] at this
        exact this.congr_of_eventuallyEq (eventually_of_mem (isOpen_ball.mem_nhds (hσr hz))
          fun w hw => hJ (ball_subset_closedBall hw))
      have hfd := (hf.differentiable (by simp) (J z)).hasFDerivAt
      have hh' : HasFDerivAt (fun w => f (J w)) _ z := hfd.comp z hd'
      rw [hh'.fderiv]
      simp only [ContinuousLinearMap.coe_comp, comp_apply, smul_apply,
        hS, I_re, I_im, mul_one, ofReal_zero, zero_add, smul_eq_mul]
      have htan : fderiv ℝ f (J z) (deriv Γ z.re) = 0 := by
        have hg : HasFDerivAt f (fderiv ℝ f (J z)) (Γ z.re) := by rwa [hJG z hz] at hfd ⊢
        have h := hg.comp_hasDerivAt z.re (hΓ.differentiable (by simp) z.re).hasDerivAt
        exact h.unique ((hasDerivAt_const z.re (0 : ℝ)).congr_of_eventuallyEq
          (Eventually.of_forall fun x => hΓf x))
      intro h0
      simp only [ContinuousLinearMap.one_def, ContinuousLinearMap.coe_id', id_eq] at h0
      refine (hd t ht).1 (ContinuousLinearMap.ext fun v => ?_)
      rw [← hJz]
      set q := v / deriv Γ z.re
      have hv : v = q.re • deriv Γ z.re + (q.im / ε) • (deriv Γ z.re * ((ε : ℂ) * I)) := by
        rw [real_smul, real_smul, show ((q.im / ε : ℝ) : ℂ) * (deriv Γ z.re * ((ε : ℂ) * I)) =
          (q.im : ℂ) * I * deriv Γ z.re by
            have : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
            push_cast
            field_simp, ← add_mul, re_add_im, div_mul_cancel₀ _ (hΓne _ hzr)]
      rw [hv, map_add, map_smul, map_smul, htan, h0]
      simp
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
      ((((hh.continuous_fderiv (by simp)).clm_apply continuous_const).continuousAt.eventually_ne
        hdI).and (hax.and ((J.continuous.tendsto z).eventually (hJz.symm ▸ (hd t ht).2))))
    filter_upwards [ball_mem_nhds z hr] with w hw
    obtain ⟨-, hwax, hwA⟩ := hball w hw
    refine ⟨fun hwJ => ?_, fun hwi => hwA (hwax hwi)⟩
    by_contra hwi
    set seg : ℝ → ℂ := fun y => (w.re : ℂ) + (y : ℂ) * I
    have hmem : ∀ y ∈ uIcc 0 w.im, seg y ∈ ball z r := fun y hy => by
      rw [mem_ball, dist_eq_norm] at hw ⊢
      refine lt_of_le_of_lt ?_ hw
      rw [norm_def, norm_def, normSq_apply, normSq_apply]
      refine Real.sqrt_le_sqrt ?_
      simp only [seg, sub_re, sub_im, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re,
        I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add, hzi]
      have hyw : |y| ≤ |w.im| := by simpa using abs_sub_left_of_mem_uIcc hy
      nlinarith [sq_le_sq.2 hyw]
    have hder : ∀ y, HasDerivAt (fun y => f (J (seg y)))
        (fderiv ℝ (fun w => f (J w)) (seg y) I) y := fun y => by
      have hs : HasDerivAt seg I y := by
        simpa [seg] using ((ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (w.re : ℂ)
      exact (hh.differentiable (by simp) (seg y)).hasFDerivAt.comp_hasDerivAt y hs
    have h0 : f (J (seg 0)) = 0 := (hball _ (hmem 0 left_mem_uIcc)).2.1 (by simp [seg])
    have h1 : f (J (seg w.im)) = 0 := by
      rw [show seg w.im = w from re_add_im w]
      exact hfA _ hwJ
    rcases lt_or_gt_of_ne hwi with hlt | hlt
    · obtain ⟨y, hy, hye⟩ := exists_hasDerivAt_eq_zero hlt
        (fun y _ => (hder y).continuousAt.continuousWithinAt) (h1.trans h0.symm) fun y _ => hder y
      exact (hball _ (hmem y (uIcc_of_ge hlt.le ▸ Ioo_subset_Icc_self hy))).1 hye
    · obtain ⟨y, hy, hye⟩ := exists_hasDerivAt_eq_zero hlt
        (fun y _ => (hder y).continuousAt.continuousWithinAt) (h0.trans h1.symm) fun y _ => hder y
      exact (hball _ (hmem y (uIcc_of_le hlt.le ▸ Ioo_subset_Icc_self hy))).1 hye
  exact eventually_nhdsSet_iff_forall.2 key

end Canon.PlaneCurves

end
