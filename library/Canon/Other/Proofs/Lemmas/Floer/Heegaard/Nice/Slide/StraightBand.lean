import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Frame
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Slide.ChartGerm
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.GermBand

/-!
# A straight band along a beta circle

Along a circle of the beta family there is a band in which the alpha curves are fibres, the beta
curves are the core alone and the base points are absent, with a prescribed germ at a time off
the crossings.

## Main results

* `Canon.Floer.Heegaard.CurveSystem.CurveFrame.exists_straightBand`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Floer.Heegaard.CurveSystem.CurveFrame

open Nice
open Canon.Skein.Torus (planeOrientation planeManifoldOrientation)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {m k : ℕ} {H : CurveSystem S m k}
  {o : ManifoldOrientation (𝓡 2) S} (F : H.CurveFrame o)

omit [T2Space S] in
/-- A band of a frame run from a time on in either direction is an oriented band. -/
theorem isOrientedBand_shift (a : Bool) (i : Fin m) (u₀ : ℝ) (σ : Bool) :
    IsOrientedBand o fun q : ℝ × ℝ => F.band a i (u₀ + sgn σ * q.1, sgn σ * q.2) := by
  obtain ⟨he, hpos⟩ := F.isOrientedBand a i
  set A : ℝ × ℝ → ℝ × ℝ := fun q => (u₀ + sgn σ * q.1, sgn σ * q.2) with hA
  have hAd : ∀ q, HasFDerivAt A (sgn σ • ContinuousLinearMap.id ℝ (ℝ × ℝ)) q := fun q => by
    have h := ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).hasFDerivAt (x := q)).const_smul (sgn σ)
      |>.const_add ((u₀, 0) : ℝ × ℝ)
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    ext <;> simp [A]
  have hAs : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ A :=
    ((contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk
      (contDiff_const.mul contDiff_snd)).contMDiff
  have hp : ∀ q, PreservesOrientationAt (ManifoldOrientation.ofVectorSpace pairOrientation) o
      (F.band a i ∘ A) q := fun q => by
    refine PreservesOrientationAt.comp (hpos (A q)) ?_
      (he.contMDiff.mdifferentiableAt (by simp)) (hAs.mdifferentiableAt (by simp))
    unfold PreservesOrientationAt differential
    rw [mfderiv_eq_fderiv, (hAd q).fderiv]
    refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
    rw [show (sgn σ • ContinuousLinearMap.id ℝ (ℝ × ℝ)).toLinearMap =
      sgn σ • (LinearMap.id : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) from rfl, LinearMap.det_smul, LinearMap.det_id]
    simp [Module.finrank_prod]
    cases σ <;> simp
  refine ⟨⟨he.contMDiff.comp hAs, fun x s => ?_, fun p q h => ?_, fun q => (hp q).bijective⟩, hp⟩
  · show F.band a i (u₀ + sgn σ * (x + 1), _) = F.band a i (u₀ + sgn σ * x, _)
    rw [show u₀ + sgn σ * (x + 1) = u₀ + sgn σ * x + ((if σ then 1 else -1 : ℤ) : ℝ) by
      cases σ <;> simp <;> ring, F.band_add_int]
  · obtain ⟨h2, n, hn⟩ := F.eq_of_band_eq h
    refine ⟨mul_left_cancel₀ (by cases σ <;> simp) h2, if σ then n else -n, ?_⟩
    cases σ <;> simp at hn ⊢ <;> linarith

/-- Along a beta circle a band with the given germ at a time off the crossings has the alpha
curves as fibres, the beta curves as its core alone and no base points. -/
theorem exists_straightBand (i : Fin m) {u₀ : ℝ} (hu : u₀ ∉ F.times false i) (σ : Bool)
    (hw : ∀ l, H.base l ∈ H.complement) {g : ℝ × ℝ → S}
    (hg : ∀ᶠ q in 𝓝 0, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g q)
    (hgpos : PreservesOrientationAt planeManifoldOrientation o g 0)
    (haxis : ∀ᶠ u in 𝓝 0, g (u, 0) = F.core false i (u₀ + sgn σ * u)) :
    ∃ (e : ℝ × ℝ → S) (w : ℝ), IsBandOn (EuclideanSpace ℝ (Fin 2)) e w ∧
      (∀ q ∈ strip w, PreservesOrientationAt planeManifoldOrientation o e q) ∧
      (∀ x, e (x, 0) = F.core false i (u₀ + sgn σ * x)) ∧ (∀ᶠ q in 𝓝 0, e q = g q) ∧
      ∀ q ∈ strip w, (e q ∈ H.alphaUnion ↔ e (q.1, 0) ∈ H.alphaUnion) ∧
        (e q ∈ H.betaUnion ↔ q.2 = 0) ∧ e q ∉ range H.base := by
  classical
  set core : ℝ → S := fun x => F.core false i (u₀ + sgn σ * x) with hcored
  have he₀ := F.isOrientedBand_shift false i u₀ σ
  set e₀ : ℝ × ℝ → S := fun q => F.band false i (u₀ + sgn σ * q.1, sgn σ * q.2)
  have he₀core : ∀ x, e₀ (x, 0) = core x := fun x => by simp [e₀, hcored]
  have he₀pos : ∀ q, PreservesOrientationAt planeManifoldOrientation o e₀ q := fun q => by
    have := he₀.2 q
    rwa [pairOrientation_eq] at this
  have hint : ∀ a b, core a = core b → ∃ n : ℤ, b = a + n := fun a b h =>
    (he₀.1.injective_mod (a, 0) (b, 0) (by rwa [he₀core, he₀core])).2
  have hcoremem : ∀ x, core x ∈ H.betaUnion := fun x => F.core_mem_circleUnion false i _
  set Z : Set ℝ := {t | t ∈ Ico (0 : ℝ) 1 ∧ core t ∈ H.alphaUnion}
  have h0 : core 0 ∉ H.alphaUnion := fun h => hu (show F.core false i u₀ ∈ H.crossings from
    ⟨by simpa [hcored] using h, F.core_mem_circleUnion false i u₀⟩)
  have hZ : Z.Finite := by
    refine Set.Finite.of_finite_image (f := core) (F.finite_crossings.subset ?_) ?_
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨ht.2, hcoremem t⟩
    · intro a ha b hb h
      obtain ⟨n, rfl⟩ := hint a b h
      obtain rfl : n = 0 := int_eq_zero_of_abs_lt (abs_lt.2
        ⟨by linarith [ha.1.2, hb.1.1], by linarith [ha.1.1, hb.1.2]⟩)
      simp
  suffices key : ∀ T ⊆ Z, T.Finite → ∃ e w, IsBandOn (EuclideanSpace ℝ (Fin 2)) e w ∧
      (∀ q ∈ strip w, PreservesOrientationAt planeManifoldOrientation o e q) ∧
      (∀ x, e (x, 0) = core x) ∧ (∀ᶠ q in 𝓝 0, e q = g q) ∧
      ∀ t ∈ T, ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), e (t + q.1, q.2) ∈ H.alphaUnion ↔ q.1 = 0 by
    obtain ⟨e, w, he, hpos, hcore, hgerm, hfib⟩ := key Z subset_rfl hZ
    set others : Set S := range H.base ∪ ⋃ l : {l : Fin m // l ≠ i}, H.beta l
    have hothers : IsOpen othersᶜ := ((finite_range H.base).isClosed.union
      (isClosed_iUnion_of_finite fun l : {l : Fin m // l ≠ i} =>
        (F.isCompact_circle false l).isClosed)).isOpen_compl
    have hcoreO : ∀ x, core x ∈ othersᶜ := fun x h => by
      rcases h with ⟨l, hl⟩ | h
      · exact ((mem_complement_iff false).1 (hl ▸ hw l)).1 (hcoremem x)
      · obtain ⟨l, hl⟩ := mem_iUnion.1 h
        exact Set.disjoint_left.1 (F.disjoint false l.2) hl (F.core_mem_circle false i _)
    have hcont : ∀ x, ContinuousAt e (x, 0) := fun x =>
      (he.contMDiffAt _ (mk_zero_mem_strip he.pos x)).continuousAt
    have hper : ∀ (x : ℝ) (n : ℤ), core (x + n) = core x := fun x n => by
      rw [← hcore, ← hcore, he.apply_add_int]
    have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x ∈ Icc (0 : ℝ) 1, e (x, s) ∈ othersᶜ ∧
        (e (x, s) ∈ H.alphaUnion ↔ core x ∈ H.alphaUnion) := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun x _ => ?_
      have hswap : Tendsto (fun p : ℝ × ℝ => ((p.2, p.1) : ℝ × ℝ)) (𝓝 (0, x)) (𝓝 (x, 0)) :=
        (continuous_snd.prodMk continuous_fst).tendsto _
      refine (hswap.eventually ((hcont x).eventually
        (hothers.mem_nhds (by rw [hcore]; exact hcoreO x)))).and ?_
      by_cases hx : core x ∈ H.alphaUnion
      · have hfx : Int.fract x ∈ Z :=
          ⟨⟨Int.fract_nonneg x, Int.fract_lt_one x⟩, by rwa [Int.fract, sub_eq_add_neg,
            ← Int.cast_neg, hper]⟩
        have hsh : Tendsto (fun p : ℝ × ℝ => ((p.2 - x, p.1) : ℝ × ℝ)) (𝓝 (0, x)) (𝓝 0) :=
          ((continuous_snd.sub continuous_const).prodMk continuous_fst).tendsto' _ _ (by simp)
        have hsh0 : Tendsto (fun p : ℝ × ℝ => ((p.2 - x, (0 : ℝ)) : ℝ × ℝ)) (𝓝 (0, x)) (𝓝 0) :=
          ((continuous_snd.sub continuous_const).prodMk continuous_const).tendsto' _ _ (by simp)
        filter_upwards [hsh.eventually (hfib _ hfx), hsh0.eventually (hfib _ hfx)] with p hp hp0
        have e1 : ∀ s, e (Int.fract x + (p.2 - x), s) = e (p.2, s) := fun s => by
          rw [show Int.fract x + (p.2 - x) = p.2 + ((-⌊x⌋ : ℤ) : ℝ) by
            rw [Int.fract]; push_cast; ring, he.apply_add_int]
        rw [e1] at hp hp0
        rw [hp, ← hcore, hp0]
      · have hopen := (F.isClosed_circleUnion true).isOpen_compl
        filter_upwards [hswap.eventually ((hcont x).eventually
            (hopen.mem_nhds (show e (x, 0) ∉ H.alphaUnion by rwa [hcore]))),
          (continuous_snd.tendsto ((0, x) : ℝ × ℝ)).eventually (((hcont x).comp
            (f := fun y : ℝ => ((y, 0) : ℝ × ℝ))
                (Continuous.prodMk_left (0 : ℝ)).continuousAt).eventually
            (hopen.mem_nhds (show e (x, 0) ∉ H.alphaUnion by rwa [hcore])))] with p hp hp'
        rw [← hcore]
        exact iff_of_false hp hp'
    obtain ⟨δ, hδ, hδe⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨e, min δ w, he.mono (lt_min hδ he.pos) (min_le_right _ _),
      fun q hq => hpos q (show |q.2| < w from lt_of_lt_of_le hq (min_le_right _ _)), hcore, hgerm,
          fun q hq => ?_⟩
    have hqw : q ∈ strip w := show |q.2| < w from lt_of_lt_of_le hq (min_le_right _ _)
    obtain ⟨ho, ha⟩ := hδe (show dist q.2 0 < δ by
        simpa [Real.dist_eq] using lt_of_lt_of_le hq (min_le_left _ _))
      (Int.fract q.1) ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    rw [show e (Int.fract q.1, q.2) = e q by
      rw [← he.apply_add_int (Int.fract q.1) q.2 ⌊q.1⌋, Int.fract_add_floor]] at ho ha
    rw [show core (Int.fract q.1) = e (q.1, 0) by
      rw [hcore, ← hper (Int.fract q.1) ⌊q.1⌋, Int.fract_add_floor]] at ha
    refine ⟨ha, ⟨fun hb => ?_, fun h2 => ?_⟩, fun h => ho (Or.inl h)⟩
    · obtain ⟨l, hl⟩ := mem_iUnion.1 hb
      by_cases hli : l = i
      · subst hli
        obtain ⟨y, hy⟩ : e q ∈ range fun t => F.band false l (t, (0 : ℝ)) := by
          rw [F.range_core false l]; exact hl
        have : e q = e (sgn σ * (y - u₀), 0) := by
          rw [hcore, hcored]
          show _ = F.core false l _
          rw [← mul_assoc, sgn_mul_self, one_mul, add_sub_cancel]
          exact hy.symm
        exact (he.injective_mod q hqw _ (mk_zero_mem_strip he.pos _) this).1
      · exact absurd (Or.inr (mem_iUnion.2 ⟨⟨l, hli⟩, hl⟩)) ho
    · rw [show q = (q.1, 0) from Prod.ext rfl h2, hcore]
      exact hcoremem q.1
  intro T hT hTf
  induction T, hTf using Set.Finite.induction_on with
  | empty =>
    obtain ⟨e, w, he, hcore, hpos, hnew, -⟩ := (he₀.1.isBandOn (w := 1) one_pos).exists_insert_germ
      (fun q _ => he₀pos q) hg hgpos (x₀ := 0)
      (haxis.mono fun u h => by rw [h, zero_add, he₀core]) one_pos
    refine ⟨e, w, he, hpos, fun x => (hcore x).trans (he₀core x), ?_,
        fun t h => absurd h (notMem_empty t)⟩
    simpa using hnew
  | @insert t₀ T₀ ht₀ hT₀ ih =>
    obtain ⟨e, w, he, hpos, hcore, hgerm, hfib⟩ := ih ((subset_insert _ _).trans hT)
    obtain ⟨htI, htα⟩ := hT (mem_insert t₀ T₀)
    have hcr : core t₀ ∈ H.crossings := ⟨htα, hcoremem t₀⟩
    set d := dartChart F.isTransverse (⟨_, hcr⟩ : H.crossings)
    have hdt : d.chart.target = univ := eq_univ_of_forall d.mem_target
    have hp : e₀ (t₀, 0) ∈ d.chart.source := by rw [he₀core]; exact d.mem_source
    set γ := coreInChart d.chart e₀ t₀
    have hsrc : ∀ᶠ u in 𝓝 (0 : ℝ), e₀ (t₀ + u, 0) ∈ d.chart.source :=
      (he₀.1.contMDiff.continuous.comp
        (by fun_prop : Continuous fun u : ℝ => ((t₀ + u, 0) : ℝ × ℝ))).continuousAt.eventually
        (d.chart.open_source.mem_nhds (by simpa using hp))
    have hγ0 : ∀ᶠ u in 𝓝 (0 : ℝ), γ u 0 = 0 := hsrc.mono fun u hu =>
      (d.beta_iff _ hu).1 (by rw [he₀core]; exact hcoremem _)
    have hder0 : deriv γ 0 0 = 0 := by
      have h1 := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (γ 0) (0 : Fin 2)).comp_hasDerivAt (0 : ℝ)
        ((he₀.contDiffAt_coreInChart d.isPositive (by simpa using hp)).differentiableAt
          (by simp)).hasDerivAt
      exact h1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hγ0)
    have hder1 : deriv γ 0 1 ≠ 0 := fun h =>
      he₀.deriv_coreInChart_ne_zero d.isPositive (x₀ := t₀) (u := 0) (by simpa using hp)
        (by ext l; fin_cases l <;> simp [γ] at hder0 h ⊢ <;> assumption)
    set v : EuclideanSpace ℝ (Fin 2) := !₂[-(deriv γ 0 1), 0] with hvd
    obtain ⟨hGs, hGpos⟩ := he₀.chartGerm_spec d.isPositive hdt hp (v := v) (by
      show 0 < deriv γ 0 0 * v 1 - deriv γ 0 1 * v 0
      rw [hder0, hvd]
      simpa using mul_self_pos.2 hder1)
    set G := chartGerm d.chart e₀ t₀ v with hGd
    have hGaxis : ∀ᶠ u in 𝓝 0, G (u, 0) = e (t₀ + u, 0) := hsrc.mono fun u hu => by
      rw [hcore, ← he₀core]
      simp [G, chartGerm, coreInChart, d.chart.left_inv hu]
    obtain ⟨ρ, hρ, hfar⟩ : ∃ ρ > 0, ∀ t ∈ insert 0 T₀, 2 * ρ ≤ |t - t₀ - round (t - t₀)| := by
      have hne : ∀ t ∈ insert 0 T₀, t ∈ Ico (0 : ℝ) 1 ∧ t ≠ t₀ := by
        rintro t (rfl | h)
        · exact ⟨⟨le_rfl, one_pos⟩, fun e => h0 (e ▸ htα)⟩
        · exact ⟨(hT (mem_insert_of_mem _ h)).1, fun e => ht₀ (e ▸ h)⟩
      have hpos' : ∀ t ∈ insert 0 T₀, 0 < |t - t₀ - round (t - t₀)| := fun t ht' => by
        obtain ⟨hI, htt⟩ := hne t ht'
        rw [abs_pos, sub_ne_zero]
        intro h
        have hm : round (t - t₀) = 0 := int_eq_zero_of_abs_lt (m := round (t - t₀))
          (by rw [← h, abs_lt]; constructor <;> linarith [hI.1, hI.2, htI.1, htI.2])
        rw [hm, Int.cast_zero, sub_eq_zero] at h
        exact htt h
      have hev : ∀ᶠ ρ in 𝓝 (0 : ℝ), ∀ t ∈ insert 0 T₀, 2 * ρ < |t - t₀ - round (t - t₀)| :=
        (eventually_all_finite (hT₀.insert 0)).2 fun t ht' =>
          ((continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0 (by simp)).eventually
            (gt_mem_nhds (hpos' t ht'))
      obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 hev
      exact ⟨ε / 2, by positivity, fun t ht' => (@hb (ε / 2)
        (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith) t ht').le⟩
    obtain ⟨e', w', he', hcore', hpos', hnew, hold⟩ :=
      he.exists_insert_germ hpos hGs hGpos hGaxis hρ
    have hkeep : ∀ t ∈ insert 0 T₀, ∀ᶠ q in 𝓝 (0 : ℝ × ℝ),
        e' (t + q.1, q.2) = e (t + q.1, q.2) := fun t ht => by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) hρ] with q hq
      rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs] at hq
      refine hold _ _ ?_
      have h₁ := round_le (t - t₀) (round (t + q.1 - t₀))
      have h₂ := abs_sub_le (t - t₀) (t + q.1 - t₀) (round (t + q.1 - t₀))
      rw [show t - t₀ - (t + q.1 - t₀) = -q.1 by ring, abs_neg] at h₂
      linarith [hfar t ht, hq.1]
    refine ⟨e', w', he', hpos', fun x => (hcore' x).trans (hcore x), ?_, fun t ht => ?_⟩
    · filter_upwards [hgerm, hkeep 0 (mem_insert _ _)] with q h1 h2
      rw [← h1]
      simpa using h2
    rcases mem_insert_iff.1 ht with rfl | ht
    · have hu1 : ∀ᶠ u in 𝓝 (0 : ℝ), γ u 1 = 0 → u = 0 := by
        filter_upwards [hsrc, hγ0, Metric.ball_mem_nhds (0 : ℝ) one_pos] with u hu h0' h1 h2
        have hz : γ u = γ 0 := by
          have e0 : γ 0 = 0 := by
            simp only [γ, coreInChart, add_zero, he₀core]
            exact d.apply_eq_zero
          rw [e0]
          ext l; fin_cases l
          · simpa using h0'
          · simpa using h2
        have := d.chart.injOn hu (by simpa using hp) hz
        obtain ⟨n, hn⟩ := hint t (t + u) (by
          rw [← he₀core, ← he₀core, this, add_zero])
        have : (n : ℝ) = u := by linarith
        rw [← this]
        rw [Real.ball_eq_Ioo, zero_sub, zero_add] at h1
        have hn0 : n = 0 :=
            int_eq_zero_of_abs_lt (abs_lt.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩)
        simp [hn0]
      filter_upwards [hnew, (continuous_fst.tendsto (0 : ℝ × ℝ)).eventually hu1] with q hq hq1
      rw [hq, hGd, chartGerm, d.alpha_iff _ (d.chart.map_target (hdt ▸ mem_univ _)),
        d.chart.right_inv (hdt ▸ mem_univ _)]
      simp only [hvd, PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, smul_eq_mul, mul_zero, add_zero]
      refine ⟨hq1, fun h => ?_⟩
      show γ q.1 1 = 0
      rw [h]
      simp only [γ, coreInChart, add_zero, he₀core]
      simp [show d.chart (core t) = 0 from d.apply_eq_zero]
    · filter_upwards [hfib t ht, hkeep t (mem_insert_of_mem _ ht)] with q hq hq'
      rw [hq']
      exact hq

end Canon.Floer.Heegaard.CurveSystem.CurveFrame

end
