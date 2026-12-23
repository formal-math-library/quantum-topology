import Canon.Other.Proofs.Lemmas.Analysis.CornerChart
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.BandPush
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.ChildFrame
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Screen

/-!
# Push patterns after a cut

Where the mouth of a core lies beside the sheet on the favourable side, the cuts of small width
round the corner of edge and sheet: in coordinates along the rounded edge the new suture is a line
that all squares at the mouth cross. So a push pattern becomes a box of the child in which the
mouth can be pushed across a suture.

## Main results

* `Canon.Sutured.Frame.HasPushPattern.eventually_hasPushBox`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable {O : Set N} {P : Piece N} {φ : N → ℂ}

/-- A differential is the one read in a chart after that of the coordinates. -/
private theorem mfderiv_eq_fderiv_comp_symm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {h : N → ℝ} {e : OpenPartialHomeomorph (ℂ × ℝ) N} (he : IsLevelChart h e) {f : N → V}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f) {p : ℂ × ℝ} (hp : p ∈ e.source) :
    mfderiv (𝓡 3) 𝓘(ℝ, V) f (e p) =
      (fderiv ℝ (fun q => f (e q)) p).comp (mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℝ) e.symm (e p)) := by
  have hfe : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, V) (fun q => f (e q)) p :=
    ((hf.contMDiffAt).comp p (he.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hp))
      ).mdifferentiableAt (by simp)
  have hes : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ × ℝ) e.symm (e p) :=
    (he.contMDiffOn_symm.contMDiffAt (e.open_target.mem_nhds (e.map_source hp))).mdifferentiableAt
      (by simp)
  have heq : f =ᶠ[𝓝 (e p)] (fun q => f (e q)) ∘ e.symm := eventually_of_mem
    (e.open_target.mem_nhds (e.map_source hp)) fun y hy => congrArg f (e.right_inv hy).symm
  rw [heq.mfderiv_eq, mfderiv_comp_of_eq hfe hes (e.left_inv hp), mfderiv_eq_fderiv,
    e.left_inv hp]
  rfl

/-- A function that vanishes along a segment has no slope along it, ends included. -/
private theorem fderiv_eq_zero_of_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {p v : E} (hf : DifferentiableAt ℝ f p) {a b : ℝ} (hab : a < b)
    (h0 : (0 : ℝ) ∈ Icc a b) (h : ∀ t ∈ Icc a b, f (p + t • v) = 0) : fderiv ℝ f p v = 0 := by
  have h1 : HasDerivAt (fun t : ℝ => f (p + t • v)) (fderiv ℝ f p v) 0 :=
    hf.hasFDerivAt.comp_hasDerivAt_of_eq 0
      (by simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add p) (by simp)
  exact (uniqueDiffOn_Icc hab 0 h0).eq_deriv _ h1.hasDerivWithinAt
    ((hasDerivWithinAt_const 0 (Icc a b) (0 : ℝ)).congr h (h 0 h0))

namespace Frame.HasPushPattern

variable {F : Frame O P} {i : Fin F.card} {n : ℕ} {c : Fin n → ℝ}
  {e : OpenPartialHomeomorph (ℂ × ℝ) N} (h : F.HasPushPattern φ i c e)
include h

/-- At the corner the height rises from the edge and the sheet is transversal to it. -/
private theorem corner_slopes (hφ : P.IsSheet φ) {p : ℂ × ℝ} (hp : p ∈ pushBox) (hp0 : p.2 = 0) :
    0 < fderiv ℝ (fun r => P.height (e r)) p (0, 1) ∧
      (p.1.re = 0 → fderiv ℝ (fun r => (φ (e r)).im) p (1, 0) ≠ 0) := by
  have hps := h.box_subset hp
  have hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ P.height := P.isCompactSide.contMDiff
  have hv : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (φ y).im :=
    Complex.imCLM.contMDiff.comp hφ.contMDiff
  have hd : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
      DifferentiableAt ℝ (fun r => f (e r)) p := fun hf =>
    ((contMDiffAt_iff_contDiffAt.1 (hf.contMDiffAt.comp p
      (h.isLevelChart.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hps)))).differentiableAt
        (by simp))
  obtain ⟨hx, hy, hz⟩ := hp
  have hz0 := (h.isLevelChart.eq_zero_iff p hps).2 hp0
  have hmem : ∀ x y z : ℝ, x ∈ Icc (-2 : ℝ) 2 → y ∈ Icc (-1 : ℝ) 1 → z ∈ Icc (-1 : ℝ) 1 →
      ((⟨x, y⟩, z) : ℂ × ℝ) ∈ pushBox := fun x y z a b d =>
    ⟨abs_le.2 a, abs_le.2 b, abs_le.2 d⟩
  -- along the edge the height has no slope
  have hX : fderiv ℝ (fun r => P.height (e r)) p (1, 0) = 0 := by
    refine fderiv_eq_zero_of_segment (hd hh) (show (-2 - p.1.re) < 2 - p.1.re by linarith)
      ⟨by linarith [(abs_le.1 hx).1], by linarith [(abs_le.1 hx).2]⟩ fun t ht => ?_
    have he : p + t • ((1 : ℂ), (0 : ℝ)) = (⟨p.1.re + t, p.1.im⟩, 0) :=
      Prod.ext (Complex.ext (by simp) (by simp)) (by simp [hp0])
    rw [he]
    exact (h.isLevelChart.eq_zero_iff _ (h.box_subset (hmem _ _ _
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ (abs_le.1 hy) (by norm_num)))).2 rfl
  have hY : fderiv ℝ (fun r => P.height (e r)) p (Complex.I, 0) = 0 := by
    refine fderiv_eq_zero_of_segment (hd hh) (show (-1 - p.1.im) < 1 - p.1.im by linarith)
      ⟨by linarith [(abs_le.1 hy).1], by linarith [(abs_le.1 hy).2]⟩ fun t ht => ?_
    have he : p + t • (Complex.I, (0 : ℝ)) = (⟨p.1.re, p.1.im + t⟩, 0) :=
      Prod.ext (Complex.ext (by simp) (by simp)) (by simp [hp0])
    rw [he]
    exact (h.isLevelChart.eq_zero_iff _ (h.box_subset (hmem _ _ _ (abs_le.1 hx)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ (by norm_num)))).2 rfl
  have hdec : ∀ v : ℂ × ℝ, v = v.1.re • ((1 : ℂ), (0 : ℝ)) + v.1.im • (Complex.I, (0 : ℝ)) +
      v.2 • ((0 : ℂ), (1 : ℝ)) := fun v =>
    Prod.ext (Complex.ext (by simp) (by simp)) (by simp)
  have hpos : 0 < fderiv ℝ (fun r => P.height (e r)) p (0, 1) := by
    refine lt_of_le_of_ne ?_ fun h0 => ?_
    · have h1 : HasDerivAt (fun t : ℝ => P.height (e (p + t • ((0 : ℂ), (1 : ℝ)))))
          (fderiv ℝ (fun r => P.height (e r)) p (0, 1)) 0 :=
        (hd hh).hasFDerivAt.comp_hasDerivAt_of_eq 0
          (by simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const ((0 : ℂ), (1 : ℝ))).const_add p)
          (by simp)
      refine ge_of_tendsto h1.tendsto_slope_zero_right ?_
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
      have he : p + t • ((0 : ℂ), (1 : ℝ)) = (⟨p.1.re, p.1.im⟩, t) :=
        Prod.ext (Complex.ext (by simp) (by simp)) (by simp [hp0])
      rw [zero_add, zero_smul, add_zero, hz0, sub_zero, he, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 ht.1.le) ((h.isLevelChart.pos_iff _ (h.box_subset
        (hmem _ _ _ (abs_le.1 hx) (abs_le.1 hy) ⟨by linarith [ht.1], ht.2.le⟩))).2 ht.1).le
    · refine P.isCompactSide.regular _ hz0 ?_
      rw [mfderiv_eq_fderiv_comp_symm h.isLevelChart hh hps,
        show fderiv ℝ (fun r => P.height (e r)) p = 0 from ContinuousLinearMap.ext fun v => by
          rw [hdec v, map_add, map_add, map_smul, map_smul, map_smul, hX, hY, ← h0]
          simp]
      exact ContinuousLinearMap.zero_comp _
  refine ⟨hpos, fun hx0 hsx => ?_⟩
  have hzero : ∀ q : ℂ × ℝ, q ∈ pushBox → 0 ≤ q.2 → q.1.re = 0 → (φ (e q)).im = 0 :=
    fun q hq h0 hq0 => by rw [(h.sheet_iff q hq h0).2 hq0]; exact Complex.one_im
  have sY : fderiv ℝ (fun r => (φ (e r)).im) p (Complex.I, 0) = 0 := by
    refine fderiv_eq_zero_of_segment (hd hv) (show (-1 - p.1.im) < 1 - p.1.im by linarith)
      ⟨by linarith [(abs_le.1 hy).1], by linarith [(abs_le.1 hy).2]⟩ fun t ht => ?_
    have he : p + t • (Complex.I, (0 : ℝ)) = (⟨0, p.1.im + t⟩, 0) :=
      Prod.ext (Complex.ext (by simp [hx0]) (by simp)) (by simp [hp0])
    rw [he]
    exact hzero _ (hmem _ _ _ (by norm_num) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      (by norm_num)) le_rfl rfl
  have sZ : fderiv ℝ (fun r => (φ (e r)).im) p (0, 1) = 0 := by
    refine fderiv_eq_zero_of_segment (hd hv) (zero_lt_one' ℝ) ⟨le_rfl, zero_le_one⟩ fun t ht => ?_
    have he : p + t • ((0 : ℂ), (1 : ℝ)) = (⟨0, p.1.im⟩, t) :=
      Prod.ext (Complex.ext (by simp [hx0]) (by simp)) (by simp [hp0])
    rw [he]
    exact hzero _ (hmem _ _ _ (by norm_num) (abs_le.1 hy) ⟨by linarith [ht.1], ht.2⟩) ht.1 rfl
  obtain ⟨w, hw⟩ := hφ.transverse _ hz0 ((h.sheet_iff p ⟨hx, hy, hz⟩ hp0.ge).2 hx0) (0, 1)
  rw [mfderiv_eq_fderiv_comp_symm h.isLevelChart (hh.prodMk_space hv) hps] at hw
  obtain ⟨v, hv1⟩ : ∃ v, fderiv ℝ (fun r => (P.height (e r), (φ (e r)).im)) p v = (0, 1) :=
    ⟨_, hw⟩
  rw [((hd hh).hasFDerivAt.prodMk (hd hv).hasFDerivAt).fderiv] at hv1
  have h2 : fderiv ℝ (fun r => (φ (e r)).im) p v = 1 := congrArg Prod.snd hv1
  rw [hdec v, map_add, map_add, map_smul, map_smul, map_smul, hsx, sY, sZ] at h2
  simp at h2

variable [T2Space N] [IsManifold (𝓡 3) ∞ N]

omit [IsManifold (𝓡 3) ∞ N] in
/-- Narrow margins: the scale `l` and the error `ζ` of the new coordinates. -/
private theorem exists_scale : ∃ l ζ : ℝ, 1 < l ∧ l ≤ 5 / 4 ∧ 0 < ζ ∧ ζ ≤ 1 / 10 ∧
    (∀ j, |l * c j| < 1 / 2) ∧ ∀ p ∈ pushBox, 0 ≤ p.2 →
      ((∃ j, 0 ≤ F.core j (e p)) ∨ e p ∈ discSet P F.core F.disc) →
        |l * p.1.im| < 1 / 2 ∧ -(3 / 2) < l * p.1.re - ζ := by
  set K := {p ∈ pushBox | 0 ≤ p.2} ∩
    e ⁻¹' ((⋃ j, {y | 0 ≤ F.core j y}) ∪ discSet P F.core F.disc) with hKdef
  have hK : IsCompact K := by
    have hbox : IsCompact {p ∈ pushBox | 0 ≤ p.2} :=
      isCompact_pushBox.inter_right (isClosed_le continuous_const continuous_snd)
    exact hbox.of_isClosed_subset ((e.continuousOn.mono fun p hp => h.box_subset hp.1
      ).preimage_isClosed_of_isClosed hbox.isClosed ((isClosed_iUnion_of_finite fun j =>
        isClosed_le continuous_const (F.continuous_core j)).union F.isCompact_discSet.isClosed))
      inter_subset_left
  have hin : ∀ p ∈ K, 0 < min (1 / 2 - |p.1.im|) (p.1.re + 3 / 2) := by
    rintro p ⟨⟨hp, h0⟩, hj | hd⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hj
      obtain ⟨-, h1, h2, -⟩ := h.core_left j p hp h0 hj
      exact lt_min (sub_pos.2 h1) (by linarith)
    · obtain ⟨h1, h2⟩ := h.disc_narrow p hp h0 hd
      exact lt_min (sub_pos.2 h1) (by linarith)
  obtain ⟨σ, hσ, hσK⟩ := hK.exists_forall_le' (f := fun p : ℂ × ℝ =>
    min (1 / 2 - |p.1.im|) (p.1.re + 3 / 2))
    (Continuous.continuousOn (by fun_prop)) hin
  have key : ∀ {f : ℝ → ℝ} {a : ℝ}, Continuous f → f 1 < a → ∀ᶠ l in 𝓝[>] (1 : ℝ), f l < a :=
    fun hf ha => ((hf.tendsto 1).mono_left nhdsWithin_le_nhds).eventually (eventually_lt_nhds ha)
  set σ' := min σ (1 / 4)
  have hσ' : 0 < σ' := by positivity
  have hev := ((eventually_all.2 fun j => key (f := fun l => |l * c j|)
      (a := 1 / 2) (by fun_prop) (by simpa using h.abs_lt j)).and
    ((key (f := fun l => l * (1 / 2 - σ')) (by fun_prop) (show (1 : ℝ) * (1 / 2 - σ') < 1 / 2 by
      linarith)).and (key (f := fun l => l * (3 / 2 - σ')) (by fun_prop)
      (show (1 : ℝ) * (3 / 2 - σ') < 3 / 2 - σ' / 2 by linarith)))).and
    (Ioo_mem_nhdsGT (show (1 : ℝ) < 5 / 4 by norm_num))
  obtain ⟨l, ⟨hc, hl1, hl2⟩, hl⟩ := hev.exists
  refine ⟨l, min (σ' / 4) (1 / 10), hl.1, hl.2.le, by positivity, min_le_right _ _, hc,
    fun p hp h0 hor => ?_⟩
  have hb := hσK p ⟨⟨hp, h0⟩, hor.imp mem_iUnion.2 id⟩
  obtain ⟨b1, b2⟩ := le_min_iff.1 hb
  have hl0 : 0 < l := zero_lt_one.trans hl.1
  refine ⟨?_, ?_⟩
  · rw [abs_mul, abs_of_pos hl0]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hl0.le) hl1
    linarith [min_le_left σ (1 / 4 : ℝ)]
  · have := mul_le_mul_of_nonneg_left
      (show -(3 / 2 - σ') ≤ p.1.re by linarith [min_le_left σ (1 / 4 : ℝ)]) hl0.le
    linarith [min_le_left (σ' / 4) (1 / 10 : ℝ)]

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- Near the corner the imaginary part falls on the side on which the suture function is positive;
there the real part is not `-1`. -/
private theorem exists_near_corner (hφ : P.IsSheet φ) :
    ∃ σ : ℝ, σ * σ = 1 ∧ (∀ p ∈ pushBox, p.2 = 0 → p.1.re ≤ 0 → 0 < σ * P.sign (e p)) ∧
      ∃ c > (0 : ℝ), c ≤ 1 / 2 ∧ ∀ p ∈ pushBox, p.1.re ∈ Icc (-c) 0 → p.2 ∈ Icc 0 c →
        0 < 1 + (φ (e p)).re ∧ (p.1.re < 0 → 0 < σ * (φ (e p)).im) := by
  set R := fun r => (φ (e r)).re with hRdef
  set s := fun r => (φ (e r)).im with hsdef
  set S := fun r => P.sign (e r) with hSdef
  have hsmooth : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
      ContDiffOn ℝ ∞ (fun r => f (e r)) e.source := fun hf =>
    contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn h.isLevelChart.contMDiffOn)
  have hR : ContDiffOn ℝ ∞ R e.source := hsmooth (Complex.reCLM.contMDiff.comp hφ.contMDiff)
  have hs : ContDiffOn ℝ ∞ s e.source := hsmooth (Complex.imCLM.contMDiff.comp hφ.contMDiff)
  have hS : ContDiffOn ℝ ∞ S e.source := hsmooth P.contMDiff_sign
  have hd : ∀ {f : ℂ × ℝ → ℝ}, ContDiffOn ℝ ∞ f e.source → ∀ q ∈ pushBox,
      HasFDerivAt f (fderiv ℝ f q) q := fun hf q hq =>
    ((hf.contDiffAt (e.open_source.mem_nhds (h.box_subset hq))).differentiableAt
      (by simp)).hasFDerivAt
  -- the suture function keeps its sign on the edge left of the sheet
  set E₀ := {p ∈ pushBox | p.2 = 0 ∧ p.1.re ≤ 0}
  have hE₀ : IsPreconnected E₀ := by
    refine Convex.isPreconnected fun p ⟨⟨p1, p2, p3⟩, p4, p5⟩ q ⟨⟨q1, q2, q3⟩, q4, q5⟩ a b ha hb
      hab => ?_
    have key : ∀ {m x y : ℝ}, |x| ≤ m → |y| ≤ m → |a * x + b * y| ≤ m := fun hx hy =>
      abs_le.2 (by simpa using convex_Icc _ _ (abs_le.1 hx) (abs_le.1 hy) ha hb hab)
    refine ⟨⟨by simpa using key p1 q1, by simpa using key p2 q2, by simpa using key p3 q3⟩,
      by simp [p4, q4], ?_⟩
    simpa using add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha p5)
      (mul_nonpos_of_nonneg_of_nonpos hb q5)
  have h0mem : (0 : ℂ × ℝ) ∈ E₀ := ⟨by simp [pushBox], rfl, le_rfl⟩
  obtain ⟨σ, hσ, hσS⟩ : ∃ σ : ℝ, σ * σ = 1 ∧ ∀ p ∈ E₀, 0 < σ * S p := by
    have hne : ∀ p ∈ E₀, S p ≠ 0 := fun p hp => h.off_sutures p hp.1 hp.2.1
    have hcont : ContinuousOn S E₀ := hS.continuousOn.mono fun p hp => h.box_subset hp.1
    rcases lt_or_gt_of_ne (hne 0 h0mem) with h0 | h0
    · refine ⟨-1, by norm_num, fun p hp => ?_⟩
      by_contra hle
      obtain ⟨r, hr, hr0⟩ := hE₀.intermediate_value h0mem hp hcont ⟨h0.le, by linarith⟩
      exact hne r hr hr0
    · refine ⟨1, by norm_num, fun p hp => ?_⟩
      by_contra hle
      obtain ⟨r, hr, hr0⟩ := hE₀.intermediate_value hp h0mem hcont ⟨by linarith, h0.le⟩
      exact hne r hr hr0
  -- at the corner
  have hedge : ∀ p ∈ pushBox, p.2 = 0 → p.1.re = 0 →
      R p = 1 ∧ σ * fderiv ℝ s p (1, 0) < 0 := fun p hp hz hx => by
    have h1 := (h.sheet_iff p hp hz.ge).2 hx
    refine ⟨by rw [hRdef]; simp only [h1, Complex.one_re], ?_⟩
    have hs0 : s p = 0 := by rw [hsdef]; simp only [h1, Complex.one_im]
    have hσp := hσS p ⟨hp, hz, hx.le⟩
    have hline : HasDerivAt (fun t : ℝ => p + t • ((1 : ℂ), (0 : ℝ))) ((1 : ℂ), (0 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const ((1 : ℂ), (0 : ℝ))).const_add p
    have hder : HasDerivAt (fun t : ℝ => S (p + t • ((1 : ℂ), (0 : ℝ))) *
        s (p + t • ((1 : ℂ), (0 : ℝ)))) (S p * fderiv ℝ s p (1, 0)) 0 :=
      (((hd hS p hp).comp_hasDerivAt_of_eq 0 hline (by simp)).mul
        ((hd hs p hp).comp_hasDerivAt_of_eq 0 hline (by simp))).congr_deriv
          (by simp only [Function.comp_apply, zero_smul, add_zero, hs0]; ring)
    have hle : S p * fderiv ℝ s p (1, 0) ≤ 0 := by
      by_contra hpos
      have hev := (hline.continuousAt.tendsto.eventually
        (by simpa using h.favourable p hp hz hx :
          ∀ᶠ q in 𝓝 (p + (0 : ℝ) • ((1 : ℂ), (0 : ℝ))), q ∈ pushBox → q.2 = 0 → q.1.re < 0 →
            0 < P.sign (e q) * (φ (e q)).im)).filter_mono (nhdsWithin_le_nhds (s := Iio 0))
      obtain ⟨t, ⟨ht, hpos'⟩, ht'⟩ := (((hder.tendsto_slope_zero_left.eventually
        (eventually_gt_nhds (not_le.1 hpos))).and hev).and
          (Ioo_mem_nhdsLT (show (-1 : ℝ) < 0 by norm_num))).exists
      rw [zero_add, zero_smul, add_zero, hs0, mul_zero, sub_zero, smul_eq_mul] at ht
      obtain ⟨hx', hy', hz'⟩ := hp
      have hqbox : p + t • ((1 : ℂ), (0 : ℝ)) ∈ pushBox := by
        refine ⟨?_, by simpa using hy', by simpa using hz'⟩
        simp [hx]
        exact abs_le.2 ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
      have hfav : 0 < S (p + t • ((1 : ℂ), (0 : ℝ))) * s (p + t • ((1 : ℂ), (0 : ℝ))) :=
        hpos' hqbox (by simp [hz]) (by simpa [hx] using ht'.2)
      nlinarith [mul_neg_of_neg_of_pos (inv_lt_zero.2 ht'.2) hfav]
    have hne := (h.corner_slopes hφ hp hz).2 hx
    nlinarith [lt_of_le_of_ne hle (mul_ne_zero (h.off_sutures p hp hz) hne)]
  set K := {p ∈ pushBox | 0 ≤ p.2 ∧ p.1.re ≤ 0}
  have hK : IsCompact K := isCompact_pushBox.inter_right
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le (Complex.continuous_re.comp continuous_fst) continuous_const))
  have hdc : ContinuousOn (fun q => min (1 + R q) (-(σ * fderiv ℝ s q (1, 0)))) K := by
    have h1 : ContinuousOn (fun q => fderiv ℝ s q (1, 0)) e.source :=
      (hs.continuousOn_fderiv_of_isOpen e.open_source (by simp)).clm_apply continuousOn_const
    exact (continuous_min.comp_continuousOn ((continuousOn_const.add hR.continuousOn).prodMk
      (continuousOn_const.mul h1).neg)).mono fun q hq => h.box_subset hq.1
  have hbad : IsCompact
      (K ∩ (fun q => min (1 + R q) (-(σ * fderiv ℝ s q (1, 0)))) ⁻¹' Iic 0) :=
    hK.of_isClosed_subset (hdc.preimage_isClosed_of_isClosed hK.isClosed isClosed_Iic)
      inter_subset_left
  obtain ⟨m, hm, hm'⟩ := hbad.exists_forall_le' (f := fun q : ℂ × ℝ => -q.1.re + q.2)
    (Continuous.continuousOn (by fun_prop)) (a := (0 : ℝ)) fun q hq => by
      by_contra hle
      obtain ⟨hq1, hq2, hq3⟩ := hq.1
      obtain ⟨hR1, hneg⟩ := hedge q hq1 (by linarith) (by linarith)
      have h2 : min (1 + R q) (-(σ * fderiv ℝ s q (1, 0))) ≤ 0 := hq.2
      rcases min_le_iff.1 h2 with h3 | h3 <;> linarith
  set c := min (m / 3) (1 / 2)
  have hc : 0 < c := by positivity
  have hgood : ∀ q ∈ pushBox, q.1.re ∈ Icc (-c) 0 → q.2 ∈ Icc 0 c →
      0 < 1 + R q ∧ σ * fderiv ℝ s q (1, 0) < 0 := fun q hq hx hz => by
    by_contra hbd
    have hle : min (1 + R q) (-(σ * fderiv ℝ s q (1, 0))) ≤ 0 := by
      rcases not_and_or.1 hbd with h1 | h1
      · exact min_le_of_left_le (not_lt.1 h1)
      · exact min_le_of_right_le (neg_nonpos.2 (not_lt.1 h1))
    have := hm' q ⟨⟨hq, hz.1, hx.2⟩, hle⟩
    linarith [hx.1, hz.2, min_le_left (m / 3) (1 / 2 : ℝ)]
  refine ⟨σ, hσ, fun p hp hz hx => hσS p ⟨hp, hz, hx⟩, c, hc, min_le_right _ _,
    fun p hp hx hz => ⟨(hgood p hp hx hz).1, fun hx0 => ?_⟩⟩
  obtain ⟨hpx, hpy, hpz⟩ := hp
  have hmem : ∀ t ∈ Icc (-c) 0, ((⟨t, p.1.im⟩, p.2) : ℂ × ℝ) ∈ pushBox := fun t ht =>
    ⟨abs_le.2 ⟨by linarith [ht.1, min_le_right (m / 3) (1 / 2 : ℝ)],
      by linarith [ht.2]⟩, hpy, hpz⟩
  have hdl : ∀ t ∈ Icc (-c) 0, HasDerivAt (fun t : ℝ => σ * s ((⟨t, p.1.im⟩, p.2) : ℂ × ℝ))
      (σ * fderiv ℝ s ((⟨t, p.1.im⟩, p.2) : ℂ × ℝ) (1, 0)) t := fun t ht => by
    suffices hl : HasDerivAt (fun t : ℝ => ((⟨t, p.1.im⟩, p.2) : ℂ × ℝ)) ((1 : ℂ), (0 : ℝ)) t from
      ((hd hs _ (hmem t ht)).comp_hasDerivAt_of_eq t hl rfl).const_mul σ
    have he : (fun t : ℝ => ((⟨t, p.1.im⟩, p.2) : ℂ × ℝ)) = fun t : ℝ =>
        ((⟨0, p.1.im⟩, p.2) : ℂ × ℝ) + t • ((1 : ℂ), (0 : ℝ)) := funext fun t =>
      Prod.ext (Complex.ext (by simp) (by simp)) (by simp)
    rw [he]
    simpa using ((hasDerivAt_id' t).smul_const ((1 : ℂ), (0 : ℝ))).const_add
      ((⟨0, p.1.im⟩, p.2) : ℂ × ℝ)
  have hanti : StrictAntiOn (fun t : ℝ => σ * s ((⟨t, p.1.im⟩, p.2) : ℂ × ℝ)) (Icc (-c) 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun t ht => (hdl t ht).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hdl t (Ioo_subset_Icc_self ht)).deriv]
    exact (hgood _ (hmem t (Ioo_subset_Icc_self ht)) (Ioo_subset_Icc_self ht) hz).2
  have := hanti hx (right_mem_Icc.2 (by linarith)) hx0
  have h0 : s ((⟨0, p.1.im⟩, p.2) : ℂ × ℝ) = 0 := by
    rw [hsdef]
    simp only [(h.sheet_iff _ (hmem 0 (right_mem_Icc.2 (by linarith))) hz.1).2 rfl, Complex.one_im]
  simp only [h0, mul_zero] at this
  exact this

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- Near the edge and left of the sheet the gauge is the square of a smooth function, a multiple
of which is the imaginary part, that vanishes to first order at the sheet. -/
private theorem exists_signed_root (hφ : P.IsSheet φ) :
    ∃ (U : Set (ℂ × ℝ)) (a w : ℂ × ℝ → ℝ) (η : ℝ), IsOpen U ∧ U ⊆ e.source ∧ 0 < η ∧ η ≤ 1 ∧
      ContDiffOn ℝ ∞ a U ∧ ContDiffOn ℝ ∞ w U ∧ ∀ p ∈ pushBox, p.1.re ≤ 0 → p.2 ∈ Icc 0 η →
        p ∈ U ∧ Piece.cutGauge φ (e p) = a p ^ 2 ∧ (φ (e p)).im = w p * a p ∧
        (p.1.re = 0 → a p = 0) ∧ (p.1.re < 0 → a p ≠ 0) ∧
        (p.2 = 0 → p.1.re < 0 → 0 < P.sign (e p) * a p) ∧
        (p.2 = 0 → p.1.re = 0 → 0 < w p ∧ fderiv ℝ a p (1, 0) ≠ 0) := by
  obtain ⟨σ, hσ, hσS, c, hc, hc2, hcorner⟩ := h.exists_near_corner hφ
  set R := fun r => (φ (e r)).re with hRdef
  set s := fun r => (φ (e r)).im with hsdef
  set g := fun r => (R r - 1) * (R r - 1) + s r * s r with hgdef
  have hsmooth : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
      ContDiffOn ℝ ∞ (fun r => f (e r)) e.source := fun hf =>
    contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn h.isLevelChart.contMDiffOn)
  have hR : ContDiffOn ℝ ∞ R e.source := hsmooth (Complex.reCLM.contMDiff.comp hφ.contMDiff)
  have hs : ContDiffOn ℝ ∞ s e.source := hsmooth (Complex.imCLM.contMDiff.comp hφ.contMDiff)
  have hg : ContDiffOn ℝ ∞ g e.source :=
    ((hR.sub contDiffOn_const).mul (hR.sub contDiffOn_const)).add (hs.mul hs)
  set χ := fun r : ℂ × ℝ => Real.smoothTransition ((r.1.re + c) / (c / 2))
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp
    (((Complex.reCLM.contDiff.comp contDiff_fst).add contDiff_const).div_const _)
  have hχ0 : ∀ r : ℂ × ℝ, r.1.re ≤ -c → χ r = 0 := fun r hr =>
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  have hχ1 : ∀ r : ℂ × ℝ, -(c / 2) ≤ r.1.re → χ r = 1 := fun r hr =>
    Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).2 (by linarith))
  have hre : Continuous fun r : ℂ × ℝ => r.1.re := Complex.continuous_re.comp continuous_fst
  set U := ((e.source ∩ (fun r => 1 + R r) ⁻¹' Ioi 0) ∪ (e.source ∩ {r | r.1.re < -c})) ∩
    ((e.source ∩ g ⁻¹' Ioi 0) ∪ (e.source ∩ {r | -(c / 2) < r.1.re})) with hUdef
  have hU : IsOpen U :=
    (((continuousOn_const.add hR.continuousOn).isOpen_inter_preimage e.open_source isOpen_Ioi).union
      (e.open_source.inter (isOpen_lt hre continuous_const))).inter
    ((hg.continuousOn.isOpen_inter_preimage e.open_source isOpen_Ioi).union
      (e.open_source.inter (isOpen_lt continuous_const hre)))
  have hUs : U ⊆ e.source := fun r hr => hr.1.elim (fun h => h.1) fun h => h.1
  -- smoothness of a blend
  have blend : ∀ {f₁ f₂ : ℂ × ℝ → ℝ}, (∀ r ∈ U, 0 < 1 + R r → ContDiffAt ℝ ∞ f₁ r) →
      (∀ r ∈ U, 0 < g r → ContDiffAt ℝ ∞ f₂ r) →
      ContDiffOn ℝ ∞ (fun r => χ r * f₁ r + (1 - χ r) * f₂ r) U := fun {f₁ f₂} h₁ h₂ r hr => by
    refine (ContDiffAt.add ?_ ?_).contDiffWithinAt
    · rcases hr.1 with h' | h'
      · exact hχ.contDiffAt.mul (h₁ r hr h'.2)
      · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (eventually_of_mem
          ((isOpen_lt hre continuous_const).mem_nhds h'.2) fun t (ht : t.1.re < -c) => by
            simp only [hχ0 t ht.le, zero_mul])
    · rcases hr.2 with h' | h'
      · exact (contDiffAt_const.sub hχ.contDiffAt).mul (h₂ r hr h'.2)
      · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (eventually_of_mem
          ((isOpen_lt continuous_const hre).mem_nhds h'.2) fun t (ht : -(c / 2) < t.1.re) => by
            simp only [hχ1 t ht.le, sub_self, zero_mul])
  have hat : ∀ {f : ℂ × ℝ → ℝ}, ContDiffOn ℝ ∞ f e.source → ∀ r ∈ U, ContDiffAt ℝ ∞ f r :=
    fun hf r hr => hf.contDiffAt (e.open_source.mem_nhds (hUs hr))
  have hq : ∀ r ∈ U, 0 < 1 + R r → ContDiffAt ℝ ∞ (fun r => Real.sqrt (2 / (1 + R r))) r :=
    fun r hr hr0 => (contDiffAt_const.div (contDiffAt_const.add (hat hR r hr)) hr0.ne').sqrt
      (div_pos two_pos hr0).ne'
  have hsq : ∀ r ∈ U, 0 < g r → ContDiffAt ℝ ∞ (fun r => Real.sqrt (g r)) r :=
    fun r hr hr0 => (hat hg r hr).sqrt hr0.ne'
  set a := fun r => χ r * (s r * Real.sqrt (2 / (1 + R r))) + (1 - χ r) * (σ * Real.sqrt (g r))
    with hadef
  set w := fun r => χ r * (Real.sqrt (2 / (1 + R r)))⁻¹ + (1 - χ r) * (σ * s r / Real.sqrt (g r))
    with hwdef
  refine ⟨U, a, w, c, hU, hUs, hc, by linarith, blend
      (fun r hr h0 => (hat hs r hr).mul (hq r hr h0))
      (fun r hr h0 => contDiffAt_const.mul (hsq r hr h0)),
    blend (fun r hr h0 => (hq r hr h0).inv (Real.sqrt_pos.2 (div_pos two_pos h0)).ne')
      (fun r hr h0 => (contDiffAt_const.mul (hat hs r hr)).div (hsq r hr h0)
        (Real.sqrt_pos.2 h0).ne'), fun p hp hx hz => ?_⟩
  have hpU : p ∈ e.source := h.box_subset hp
  have hn : R p * R p + s p * s p = 1 := by
    have h1 : 0 ≤ P.height (e p) := (le_iff_lt_or_eq.1 hz.1).elim
      (fun h' => ((h.isLevelChart.pos_iff p hpU).2 h').le)
      fun h' => ((h.isLevelChart.eq_zero_iff p hpU).2 h'.symm).ge
    rw [hRdef, hsdef, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hφ.norm_eq_one _ h1,
      one_pow]
  have hgauge : Piece.cutGauge φ (e p) = g p := by
    simp only [Piece.cutGauge, Complex.normSq_apply, hgdef, hRdef, hsdef, Complex.sub_re,
      Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero]
  rcases hx.lt_or_eq with hx0 | hx0
  · -- left of the sheet both branches agree
    have hgpos : 0 < g p := hgauge ▸ Complex.normSq_pos.2
      (sub_ne_zero.2 fun h1 => hx0.ne ((h.sheet_iff p hp hz.1).1 h1))
    have hboth : a p = σ * Real.sqrt (g p) ∧ w p = σ * s p / Real.sqrt (g p) := by
      rcases le_or_gt p.1.re (-c) with hc' | hc'
      · simp only [hadef, hwdef, hχ0 p hc', zero_mul, sub_zero, one_mul, zero_add, and_self]
      · obtain ⟨hR0, hσs⟩ := hcorner p hp ⟨hc'.le, hx⟩ hz
        replace hR0 : 0 < 1 + R p := hR0
        replace hσs : 0 < σ * s p := hσs hx0
        have hq0 : 0 < 2 / (1 + R p) := div_pos two_pos hR0
        have hroot : Real.sqrt (g p) = σ * s p * Real.sqrt (2 / (1 + R p)) := by
          rw [← Real.sqrt_sq hσs.le, ← Real.sqrt_mul (sq_nonneg _), mul_pow, sq σ, hσ, one_mul]
          congr 1
          simp only [hgdef]
          field_simp
          linear_combination (R p - 1) * hn
        have hs0 : σ * s p ≠ 0 := hσs.ne'
        have hq1 := (Real.sqrt_pos.2 hq0).ne'
        have e1 : σ * Real.sqrt (g p) = s p * Real.sqrt (2 / (1 + R p)) := by
          rw [hroot]; linear_combination s p * Real.sqrt (2 / (1 + R p)) * hσ
        have e2 : σ * s p / Real.sqrt (g p) = (Real.sqrt (2 / (1 + R p)))⁻¹ := by
          rw [hroot, ← div_div, div_self hs0, one_div]
        simp only [hadef, hwdef, e1, e2]
        constructor <;> ring
    have hsg := Real.sqrt_pos.2 hgpos
    obtain ⟨ha, hw⟩ := hboth
    refine ⟨⟨?_, .inl ⟨hpU, hgpos⟩⟩, ?_, ?_, fun h0 => absurd h0 hx0.ne, fun _ => ?_,
      fun h0 _ => ?_, fun _ h0 => absurd h0 hx0.ne⟩
    · rcases lt_or_ge p.1.re (-c) with hc' | hc'
      · exact .inr ⟨hpU, hc'⟩
      · exact .inl ⟨hpU, (hcorner p hp ⟨hc', hx⟩ hz).1⟩
    · rw [hgauge, ha, mul_pow, sq σ, hσ, one_mul, Real.sq_sqrt hgpos.le]
    · rw [ha, hw, show σ * s p / Real.sqrt (g p) * (σ * Real.sqrt (g p)) = σ * σ * s p by
        field_simp, hσ, one_mul]
    · rw [ha]
      exact mul_ne_zero (fun h0 => by simp [h0] at hσ) hsg.ne'
    · rw [ha]
      have := mul_pos (hσS p hp h0 hx) hsg
      linarith
  · have h1 := (h.sheet_iff p hp hz.1).2 hx0
    have hs0 : s p = 0 := by rw [hsdef]; simp only [h1, Complex.one_im]
    have hR1 : R p = 1 := by rw [hRdef]; simp only [h1, Complex.one_re]
    have hχp : χ p = 1 := hχ1 p (by linarith)
    have hpmem : p ∈ U := ⟨.inl ⟨hpU, show 0 < 1 + R p by rw [hR1]; norm_num⟩,
      .inr ⟨hpU, show -(c / 2) < p.1.re by linarith⟩⟩
    have hap : a p = 0 := by simp only [hadef, hχp, hs0]; ring
    refine ⟨hpmem, by rw [hgauge, hap]; simp [hgdef, hs0, hR1], ?_, fun _ => hap,
      fun h0 => absurd hx0 h0.ne, fun _ h0 => absurd hx0 h0.ne, fun hz0 _ => ⟨?_, ?_⟩⟩
    · show s p = _
      rw [hs0, hap, mul_zero]
    · simp only [hwdef, hχp, hR1]
      norm_num
    · have heq : a =ᶠ[𝓝 p] fun r => s r * Real.sqrt (2 / (1 + R r)) := eventually_of_mem
        ((isOpen_lt continuous_const hre).mem_nhds (show -(c / 2) < p.1.re by linarith))
        fun r (hr : -(c / 2) < r.1.re) => by
          simp only [hadef, hχ1 r hr.le]
          ring
      have hd1 := ((hat hs p hpmem).differentiableAt (by simp)).hasFDerivAt.mul
        (((hq p hpmem (by rw [hR1]; norm_num)).differentiableAt (by simp)).hasFDerivAt)
      rw [heq.fderiv_eq, show fderiv ℝ (fun r => s r * Real.sqrt (2 / (1 + R r))) p = _ from
        hd1.fderiv]
      simpa [hs0, hR1, show (2 : ℝ) / (1 + 1) = 1 by norm_num] using
        (h.corner_slopes hφ hp hz0).2 hx0

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- In the box, left of the sheet and near the edge, the cut is the rounded corner. -/
private theorem exists_corner (hφ : P.IsSheet φ) {l ζ : ℝ} (hl : 1 < l) (hl' : l ≤ 5 / 4)
    (hζ : 0 < ζ) (hζ' : ζ ≤ 1 / 10) :
    ∃ δ > 0, δ ≤ 1 ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ e' : OpenPartialHomeomorph (ℂ × ℝ) N,
      e'.source = {p | |p.1.re| < 1 + l ∧ |p.1.im| < (1 + l) / 2 ∧ |p.2| < 5 / 4} ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ e' e'.source ∧
      ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ e'.symm e'.target ∧
      (∀ p ∈ e'.source, ∃ r ∈ pushBox, 0 < r.2 ∧ r.1.re < 0 ∧ e r = e' p ∧
        p.1.im = l * r.1.im ∧ P.cutHeight φ ε (e r) = p.2 * (ε / 2) ∧
        (P.cutSign φ (e r) = 0 ↔ p.1.re = 0) ∧
        (r.1.re < -(1 / 2) → p.1.re < -(1 / 2)) ∧ min (l * r.1.re - ζ) 0 ≤ p.1.re) ∧
      ∀ r : ℂ × ℝ, r.1.re ∈ Ioo (-(3 / 2) : ℝ) (-(1 / 2)) → |r.1.im| < 1 / 2 → r.2 ∈ Ioo 0 δ →
        P.cutHeight φ ε (e r) = 0 → e r ∈ e' '' e'.source := by
  obtain ⟨U, a, w, η, hU, hUs, hη, hη1, ha, hw, hprop⟩ := h.exists_signed_root hφ
  have hsmooth : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
      ContDiffOn ℝ ∞ (fun r => f (e r)) U := fun hf =>
    (contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn h.isLevelChart.contMDiffOn)).mono hUs
  have hmem : ∀ p : ℂ × ℝ, p.1.re ∈ Icc (-2 : ℝ) 0 → p.1.im ∈ Icc (-1 : ℝ) 1 → p.2 ∈ Icc 0 η →
      p ∈ pushBox := fun p hx hy hz =>
    ⟨abs_le.2 ⟨hx.1, hx.2.trans two_pos.le⟩, abs_le.2 hy,
      abs_le.2 ⟨by linarith [hz.1], hz.2.trans hη1⟩⟩
  obtain ⟨δ, hδ, hδη, hev⟩ := exists_roundedCornerChart hU (hsmooth P.isCompactSide.contMDiff)
    ha hw (hsmooth P.contMDiff_sign) hη
    (fun p hx hy hz => by
      have hp := hmem p hx hy hz
      obtain ⟨hpU, -, -, hzero, -, hfav, hedge⟩ := hprop p hp hx.2 hz
      exact ⟨hpU, fun h0 => ⟨(h.isLevelChart.eq_zero_iff p (h.box_subset hp)).2 h0,
        (h.corner_slopes hφ hp h0).1, hfav h0,
        fun hx0 => ⟨(hedge h0 hx0).1, h.off_sutures p hp h0, (hedge h0 hx0).2⟩⟩, hzero⟩)
    hl hl' hζ hζ'
  refine ⟨δ, hδ, hδη.trans hη1, ?_⟩
  -- the cut in the slab
  have hcut : ∀ r : ℂ × ℝ, r.1.re ∈ Ioo (-2 : ℝ) 0 → |r.1.im| < 1 → r.2 ∈ Ioo 0 δ →
      r ∈ pushBox ∧ Piece.cutGauge φ (e r) = a r ^ 2 ∧ (φ (e r)).im = w r * a r ∧ a r ≠ 0 := by
    intro r hx hy hz
    have hz' : r.2 ∈ Icc 0 η := ⟨hz.1.le, hz.2.le.trans hδη⟩
    have hr := hmem r (Ioo_subset_Icc_self hx) (_root_.abs_le.1 hy.le) hz'
    obtain ⟨-, hg, hi, -, hne, -⟩ := hprop r hr hx.2.le hz'
    exact ⟨hr, hg, hi, hne hx.2⟩
  filter_upwards [hev] with ε hε
  obtain ⟨ψ, hψs, hψ, hψ', hψp, hψim⟩ := hε
  have hsrc : (ψ.trans e).source = ψ.source :=
    inter_eq_left.2 fun p hp => h.box_subset
      (hcut _ (hψp p hp).1 (hψp p hp).2.1 (hψp p hp).2.2.1).1
  refine ⟨ψ.trans e, hsrc.trans hψs, ?_, ?_, fun p hp => ?_, fun r hx hy hz hr0 => ?_⟩
  · exact h.isLevelChart.contMDiffOn.comp
      ((contMDiffOn_iff_contDiffOn.2 hψ).mono hsrc.le) fun p hp => hp.2
  · exact (contMDiffOn_iff_contDiffOn.2 hψ').comp
      (h.isLevelChart.contMDiffOn_symm.mono fun y hy => hy.1) fun y hy => hy.2
  · obtain ⟨hx, hy, hz, him, hlev, hsign, hhalf, hlow⟩ := hψp p (hsrc.le hp)
    obtain ⟨hr, hg, hi, hs0⟩ := hcut _ hx hy hz
    refine ⟨ψ p, hr, hz.1, hx.2, rfl, him, ?_, ?_, hhalf, hlow⟩
    · rw [Piece.cutHeight, hg]
      linarith [show a (ψ p) ^ 2 * P.height (e (ψ p)) = ε + p.2 * (ε / 2) from hlev]
    · have key : P.cutSign φ (e (ψ p)) = -a (ψ p) *
          (w (ψ p) * P.height (e (ψ p)) - a (ψ p) * P.sign (e (ψ p))) := by
        rw [Piece.cutSign, hg, hi]
        ring
      rw [key, mul_eq_zero, or_iff_right (neg_ne_zero.2 hs0)]
      exact hsign
  · have hr := hcut r ⟨by linarith [hx.1], by linarith [hx.2]⟩ (by linarith) hz
    rw [Piece.cutHeight, hr.2.1, sub_eq_zero] at hr0
    obtain ⟨p, hp, rfl⟩ := hψim r hx hy hz hr0
    exact ⟨p, hsrc.ge hp, rfl⟩

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- Mouths of the core in the children lie over the mouth in the piece. -/
private theorem eventually_mouth (hF : F.IsTransversal φ) (hφ : P.IsSheet φ) {δ : ℝ}
    (hδ : 0 < δ) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x, 0 < P.height x → 0 ≤ F.core i x →
      P.cutHeight φ ε x = 0 → ∃ r : ℂ × ℝ, r.1.re ∈ Ioo (-(3 / 2) : ℝ) (-(1 / 2)) ∧
        |r.1.im| < 1 / 2 ∧ r.2 ∈ Ioo 0 δ ∧ e r = x := by
  set M := P.side ∩ {x | 0 ≤ F.core i x}
  have hM : IsCompact M :=
    P.isCompact_side.inter_right (isClosed_le continuous_const (F.continuous_core i))
  have hg : Continuous (Piece.cutGauge φ) := (Piece.contMDiff_cutGauge hφ.contMDiff).continuous
  obtain ⟨g₀, hg₀, hg₀'⟩ := hM.exists_forall_le' hg.continuousOn (a := (0 : ℝ)) fun x hx =>
    Complex.normSq_pos.2 (sub_ne_zero.2 (hF.off_cores i x hx.1 hx.2))
  set W := {r : ℂ × ℝ | r.1.re ∈ Ioo (-(3 / 2) : ℝ) (-(1 / 2)) ∧ |r.1.im| < 1 / 2 ∧ r.2 < δ}
  have hW : IsOpen (e '' (e.source ∩ W)) :=
    e.isOpen_image_source_inter ((isOpen_Ioo.preimage (Complex.continuous_re.comp continuous_fst)
      ).inter ((isOpen_lt (Complex.continuous_im.comp continuous_fst).abs continuous_const).inter
        (isOpen_lt continuous_snd continuous_const)))
  obtain ⟨m, hm, hm'⟩ := (hM.diff hW).exists_forall_le' P.continuous_height.continuousOn
    (a := (0 : ℝ)) fun x hx => by
      refine (show 0 ≤ P.height x from hx.1.1).lt_of_ne' fun h0 => hx.2 ?_
      obtain ⟨p, hp, rfl⟩ := h.mouth_subset x h0 hx.1.2
      have hp0 := (h.isLevelChart.eq_zero_iff p (h.box_subset hp)).1 h0
      obtain ⟨-, h1, h2⟩ := h.core_left i p hp hp0.ge hx.1.2
      exact ⟨p, ⟨h.box_subset hp, h2, h1, by rw [hp0]; exact hδ⟩, rfl⟩
  filter_upwards [Ioo_mem_nhdsGT (mul_pos hg₀ hm)] with ε hε x hx0 hxk hxc
  have hxM : x ∈ M := ⟨hx0.le, hxk⟩
  by_cases hxW : x ∈ e '' (e.source ∩ W)
  · obtain ⟨r, ⟨hrs, h1, h2, h3⟩, rfl⟩ := hxW
    exact ⟨r, h1, h2, ⟨(h.isLevelChart.pos_iff r hrs).1 hx0, h3⟩, rfl⟩
  · have h1 := mul_le_mul (hg₀' x hxM) (hm' x ⟨hxM, hxW⟩) hm.le (hg₀.le.trans (hg₀' x hxM))
    rw [Piece.cutHeight, sub_eq_zero] at hxc
    linarith [hε.2]

variable [SigmaCompactSpace N]

/-- What of the discs left of the sheet is above a small width reaches the core there. -/
private theorem eventually_reach (hF : F.IsTransversal φ) (hφ : P.IsSheet φ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ r ∈ pushBox, 0 < r.2 → r.1.re < 0 →
      e r ∈ discSet P F.core F.disc → P.cutHeight φ ε (e r) = 0 →
      ∃ S, IsPreconnected S ∧ e r ∈ S ∧
        S ⊆ discSet P F.core F.disc ∩ {y | 0 ≤ P.cutHeight φ ε y} ∧
        (S ∩ {y | F.core i y = 0}).Nonempty := by
  obtain ⟨η, hη, hdef⟩ :=
    mem_nhdsGT_iff_exists_Ioc_subset.1 (hF.eventually_deformation_offCores hφ)
  filter_upwards [Ioc_mem_nhdsGT hη] with ε hε r hr hr0 hrx hrd hrc
  obtain ⟨y, hy, hjoin⟩ := h.reach r hr hr0 hrx hrd
  set γ := hjoin.somePath
  have hu : Continuous fun z => Piece.cutGauge φ z * P.height z :=
    (Piece.contMDiff_cutGauge hφ.contMDiff).continuous.mul P.continuous_height
  obtain ⟨a, ha, haγ⟩ := (isCompact_range γ.continuous).exists_forall_le' hu.continuousOn
    (a := (0 : ℝ)) fun z hz => by
      obtain ⟨t, rfl⟩ := hz
      obtain ⟨hd, q, ⟨hq, hq0, hqx⟩, hqe⟩ := hjoin.somePath_mem t
      rw [← hqe]
      exact mul_pos (Complex.normSq_pos.2 (sub_ne_zero.2 fun h1 =>
        hqx.ne ((h.sheet_iff q hq hq0.le).1 h1)))
        ((h.isLevelChart.pos_iff q (h.box_subset hq)).2 hq0)
  obtain ⟨H, hH, -, hfix, hmove⟩ := hdef ⟨hη, le_rfl⟩ (min a ε) (lt_min ha hε.1) ε
    (min_le_right _ _) hε.2
  have hmove' : ∀ t, ε ≤ Piece.cutGauge φ (H (1, γ t)) * P.height (H (1, γ t)) ∧
      H (1, γ t) ∈ discSet P F.core F.disc ∧
        (F.core i (H (1, γ t)) = 0 ↔ F.core i (γ t) = 0) := fun t => by
    have hd := (hjoin.somePath_mem t).1
    obtain ⟨h1, h2⟩ := hmove (γ t) hd.1 ((min_le_left _ _).trans (haγ _ ⟨t, rfl⟩))
    obtain ⟨-, -, h3, h4⟩ := h2 1 ⟨zero_le_one, le_rfl⟩
    exact ⟨h1, h3.2 hd, h4 i⟩
  have hstart : H (1, γ 0) = e r := by
    rw [γ.source]
    exact hfix _ (sub_eq_zero.1 hrc).ge 1
  refine ⟨range fun t => H (1, γ t),
    isPreconnected_range (hH.comp (continuous_const.prodMk γ.continuous)), ⟨0, hstart⟩,
    ?_, ⟨H (1, γ 1), ⟨1, rfl⟩, ?_⟩⟩
  · rintro _ ⟨t, rfl⟩
    exact ⟨(hmove' t).2.1, sub_nonneg.2 (hmove' t).1⟩
  · exact (hmove' 1).2.2.2 (by rw [γ.target]; exact hy)

/-- **A push pattern becomes a push box.** At small width the child with the core has a push box
at its mouth, inside the box of the pattern, in every frame that keeps what reaches the cores. -/
theorem eventually_hasPushBox (hφ : P.IsSheet φ) (hF : F.IsTransversal φ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ P', P.IsChildOfWidth φ ε P' → ∀ F' : Frame O P',
      F.IsPrunedFrameOfChild F' → ∀ j, F'.core j = F.core i →
        ∃ (c' : Fin n → ℝ) (e' : OpenPartialHomeomorph (ℂ × ℝ) N),
          F'.HasPushBox j c' e' ∧ e' '' pushBox ⊆ e '' pushBox := by
  obtain ⟨l, ζ, hl, hl', hζ, hζ', hlc, hmargin⟩ := h.exists_scale
  obtain ⟨δ, hδ, hδ1, hcorner⟩ := h.exists_corner hφ hl hl' hζ hζ'
  filter_upwards [hcorner, h.eventually_mouth hF hφ hδ, h.eventually_reach hF hφ,
    self_mem_nhdsWithin] with ε hε hmouth hreach hεpos P' hc F' hF' j hj
  obtain ⟨e', hsrc, hsm, hsm', hpt, himage⟩ := hε
  obtain ⟨⟨σ, hσinj, hσ, -⟩, hdiscSet, hmax⟩ := hF'
  have hε2 : (0 : ℝ) < ε / 2 := half_pos hεpos
  obtain ⟨d⟩ := F'.mouth j
  obtain ⟨x₀, hx₀, hx₀k⟩ := d.symm ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  -- a mouth point of the child lies in the new box
  have hmouth' : ∀ x, P'.height x = 0 → 0 ≤ F'.core j x → ∃ p ∈ e'.source, p.2 = 0 ∧ e' p = x ∧
      p ∈ pushBox := fun x hx hxk => by
    obtain ⟨hxs, hxc⟩ := hc.edge_eq.le hx
    obtain ⟨r, hrx, hry, hrz, rfl⟩ := hmouth x (hc.side_subset hxs).1 (hj ▸ hxk) hxc
    obtain ⟨p, hp, hpe⟩ := himage r hrx hry hrz hxc
    obtain ⟨r', hr', -, -, hre, him, hcut, -, hhalf, hlow⟩ := hpt p hp
    have hrbox : r ∈ pushBox := ⟨abs_le.2 ⟨by linarith [hrx.1], by linarith [hrx.2]⟩,
      hry.le.trans (by norm_num), abs_le.2 ⟨by linarith [hrz.1], by linarith [hrz.2]⟩⟩
    obtain rfl : r' = r :=
      e.injOn (h.box_subset hr') (h.box_subset hrbox) (hre.trans hpe)
    have hp0 : p.2 = 0 := by
      have := hcut.symm.trans hxc
      exact (mul_eq_zero.1 this).resolve_right hε2.ne'
    refine ⟨p, hp, hp0, hpe, abs_le.2 ⟨?_, by linarith [hhalf hrx.2]⟩, ?_, by simp [hp0]⟩
    · refine le_trans ?_ hlow
      exact le_min (by nlinarith [hrx.1]) (by norm_num)
    · rw [him, abs_mul, abs_of_pos (zero_lt_one.trans hl)]
      nlinarith [abs_nonneg r'.1.im]
  obtain ⟨p₀, hp₀, hp₀z, hp₀e, -⟩ := hmouth' x₀ hx₀ hx₀k
  have hup : e' '' (e'.source ∩ {p | 0 ≤ p.2}) ⊆ P'.side := by
    refine hc.subset_side_of_isPreconnected ?_ ?_ ⟨x₀, ⟨p₀, ⟨hp₀, hp₀z.ge⟩, hp₀e⟩, hx₀.ge⟩
    · refine (Convex.isPreconnected ?_).image _ (e'.continuousOn.mono inter_subset_left)
      rw [hsrc]
      rintro p ⟨⟨p1, p2, p3⟩, p4⟩ q ⟨⟨q1, q2, q3⟩, q4⟩ a b ha hb hab
      have key : ∀ {m x y : ℝ}, |x| < m → |y| < m → |a * x + b * y| < m := fun hx hy =>
        _root_.abs_lt.2 (by
          simpa using convex_Ioo _ _ (_root_.abs_lt.1 hx) (_root_.abs_lt.1 hy) ha hb hab)
      exact ⟨⟨by simpa using key p1 q1, by simpa using key p2 q2, by simpa using key p3 q3⟩,
        by simpa using add_nonneg (mul_nonneg ha p4) (mul_nonneg hb q4)⟩
    · rintro _ ⟨p, ⟨hp, hp0⟩, rfl⟩
      obtain ⟨r, -, -, -, hre, -, hcut, -⟩ := hpt p hp
      show 0 ≤ P.cutHeight φ ε (e' p)
      rw [← hre, hcut]
      exact mul_nonneg hp0 hε2.le
  have hlevel : IsLevelChart P'.height e' := by
    have key : ∀ p ∈ e'.source, (0 < P'.height (e' p) ↔ 0 < p.2) ∧
        (P'.height (e' p) = 0 ↔ p.2 = 0) := fun p hp => by
      obtain ⟨r, -, -, -, hre, -, hcut, -⟩ := hpt p hp
      rcases le_or_gt 0 p.2 with h0 | h0
      · rw [hc.height_eq (hup ⟨p, ⟨hp, h0⟩, rfl⟩), ← hre, hcut, mul_pos_iff_of_pos_right hε2,
          mul_eq_zero_iff_right hε2.ne']
        exact ⟨Iff.rfl, Iff.rfl⟩
      · have hns : P'.height (e' p) < 0 := not_le.1 fun hge => by
          have h1 : 0 ≤ P.cutHeight φ ε (e r) := by
            rw [hre]
            exact hc.cutHeight_nonneg hge
          rw [hcut] at h1
          nlinarith
        exact ⟨iff_of_false hns.not_gt h0.not_gt, iff_of_false hns.ne h0.ne⟩
    exact ⟨hsm, hsm', fun p hp => (key p hp).1, fun p hp => (key p hp).2⟩
  have hsub : pushBox ⊆ e'.source := fun p hp => by
    rw [hsrc]
    exact ⟨hp.1.trans_lt (by linarith), hp.2.1.trans_lt (by linarith),
      hp.2.2.trans_lt (by norm_num)⟩
  have hside : ∀ p ∈ pushBox, p.2 = 0 → e' p ∈ P'.side := fun p hp h0 =>
    ((hlevel.eq_zero_iff p (hsub hp)).2 h0).ge
  -- what of the discs is on the mouth left of the sheet reaches the core in the child
  have hkeep : ∀ r ∈ pushBox, 0 < r.2 → r.1.re < 0 → e r ∈ discSet P F.core F.disc →
      P.cutHeight φ ε (e r) = 0 → e r ∈ P'.side → ∃ S, IsPreconnected S ∧ e r ∈ S ∧
        S ⊆ discSet P' F'.core F'.disc ∧ (S ∩ {y | F.core i y = 0}).Nonempty := by
    intro r hr hrz hrx hd hcut hrs
    obtain ⟨S, hS, hrS, hSsub, hne⟩ := hreach r hr hrz hrx hd hcut
    have hS' : S ⊆ P'.side :=
      hc.subset_side_of_isPreconnected hS (fun z hz => (hSsub hz).2) ⟨e r, hrS, hrs⟩
    exact ⟨S, hS, hrS, hmax S hS (fun z hz => ⟨hS' hz, (hSsub hz).1⟩) ⟨i, hne⟩, hne⟩
  refine ⟨fun a => l * c a, e', ⟨hlevel, hsub, fun p hp h0 => ?_, fun x hx hxk => ?_,
    fun k p hp h0 hk => ?_, fun p hp h0 hd => ?_,
    fun a b hab => h.injective (mul_left_cancel₀ (by positivity) hab), hlc,
    fun p hp h0 hp2 => ?_⟩, ?_⟩
  · obtain ⟨r, -, -, -, hre, -, -, hsign, -⟩ := hpt p (hsub hp)
    rw [(hc.2.2.2.1 _ ((hlevel.eq_zero_iff p (hsub hp)).2 h0)).2, ← hre]
    exact hsign
  · obtain ⟨p, hp, -, hpe, hpbox⟩ := hmouth' x hx hxk
    exact ⟨p, hpbox, hpe⟩
  · obtain ⟨r, hr, hrz, -, hre, him, -, -, hhalf, hlow⟩ := hpt p (hsub hp)
    have hk' : 0 ≤ F.core (σ k) (e r) := by rw [hre, ← (hσ k).1]; exact hk
    obtain ⟨hki, h1, h2⟩ := h.core_left (σ k) r hr hrz.le hk'
    obtain ⟨m1, m2⟩ := hmargin r hr hrz.le (.inl ⟨_, hk'⟩)
    refine ⟨hσinj ?_, him ▸ m1, lt_of_lt_of_le (lt_min m2 (by norm_num)) hlow, hhalf h2.2⟩
    have hji : σ j = i := by_contra fun hne => (F.disjoint hne).le_bot
      (show x₀ ∈ _ ∩ _ from ⟨by rw [← (hσ j).1]; exact hx₀k, by rw [← hj]; exact hx₀k⟩)
    rw [hki, hji]
  · obtain ⟨r, hr, hrz, hrx, hre, him, hcut, -, -, hlow⟩ := hpt p (hsub hp)
    have hd' : e r ∈ discSet P F.core F.disc := hre ▸ (hdiscSet hd).2
    obtain ⟨m1, m2⟩ := hmargin r hr hrz.le (.inr hd')
    refine ⟨him ▸ m1, lt_of_lt_of_le (lt_min m2 (by norm_num)) hlow, mem_image_of_mem _ hd, j, ?_⟩
    have hcut0 : P.cutHeight φ ε (e r) = 0 := by rw [hcut, h0, zero_mul]
    obtain ⟨S, hS, hrS, hSd, y, hyS, hy⟩ :=
      hkeep r hr hrz hrx hd' hcut0 (hre ▸ hside p hp h0)
    refine ⟨y, (hS.subset_connectedComponentIn (hre ▸ hrS) hSd) hyS, ?_⟩
    show F'.core j y = 0
    rw [hj]
    exact hy
  · obtain ⟨r, hr, hrz, hrx, hre, him, hcut, -, hhalf, -⟩ := hpt p (hsub hp)
    have hre' : -(1 / 2) ≤ r.1.re := not_lt.1 fun hlt => (hhalf hlt).not_ge hp2
    have hiff : e r ∈ discSet P' F'.core F'.disc ↔ e r ∈ discSet P F.core F.disc :=
      ⟨fun hd => (hdiscSet hd).2, fun hd =>
        have ⟨_, _, hrS, hSd, _⟩ :=
          hkeep r hr hrz hrx hd (by rw [hcut, h0, zero_mul]) (hre ▸ hside p hp h0)
        hSd hrS⟩
    rw [← hre, hiff, h.disc_iff r hr hrz.le hre', him]
    exact ⟨fun ⟨a, ha⟩ => ⟨a, by simp [ha]⟩,
      fun ⟨a, ha⟩ => ⟨a, mul_left_cancel₀ (by positivity) ha⟩⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨r, hr, -, -, hre, -⟩ := hpt p (hsub hp)
    exact ⟨r, hr, hre⟩

end Frame.HasPushPattern

end Canon.Sutured

end
