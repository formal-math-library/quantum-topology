/-
The mass of a sequence of solutions in flow boxes with few zeros.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.BoxCount
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ChartForms
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineChart
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MovedMass
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SequenceMass
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SteadyForm

/-!
# The mass in flow boxes

The mass of a sequence of solutions is bounded in a flow box if the zeros stay away from its sides
and their number across the lines is bounded.

## Main results

* `SeibergWitten.HeegaardPlug.PathSequence.isBoundedAt_of_discDensity`: boxes with few zeros.
* `SeibergWitten.HeegaardPlug.PathSequence.isBoundedAt_of_notMem`: boxes without zeros.
* `SeibergWitten.HeegaardPlug.PathSequence.IsBoundedAt.of_line`: the mass along a line.
-/

open Complex EmbeddedContact Filter Manifold MeasureTheory Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M}

namespace PathSequence

variable {P : PathSequence o} {D : ℝ}

section

variable {f : ℂ × ℝ → M} {U : Set (ℂ × ℝ)} (hU : IsOpen U) (hinj : InjOn f U)
  (hf : ∀ p ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ f p)
  (hfv : ∀ p ∈ U, ∀ᶠ q in atTop ×ˢ 𝓝 p, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f q.2 (0, 1) =
    (P.field q.1).vector ((P.field q.1).field (f q.2)) (f q.2))
  (h : ∀ p ∈ U, P.IsSteadyAt D (f p)) {R₀ R δ : ℝ} (hδ : 0 < δ)
  (hRU : closedBall 0 R ×ˢ Icc (-δ) δ ⊆ U)

include hU hinj hf hfv h hδ hRU

/-- The mass in a flow box, from the zeros at the times near zero. -/
private theorem isBoundedAt_of_discDensity_aux (h0 : 0 < R₀) (h1 : R₀ < R)
    (hp : ∀ᶠ n in atTop, ∀ t ∈ Ioo (-2 : ℝ) 2, ∀ p ∈ closedBall (0 : ℂ) R ×ˢ Icc (-δ) δ,
      R₀ ≤ ‖p.1‖ → (t, f p) ∉ P.smallSet n) {C : ℝ}
    (hC : ∀ᶠ n in atTop, ∀ t ∈ Ioo (-2 : ℝ) 2,
      ∫ w in ball 0 1, discDensity (P.form n) (fun w => (t, f (R * w, 0))) w = C)
    {w : ℂ} (hw : ‖w‖ ≤ R₀) : P.IsBoundedAt (f (w, 0)) := by
  set K : Set (ℂ × ℝ) := closedBall 0 R ×ˢ Icc (-δ) δ with hKdef
  have hK : IsCompact K := (isCompact_closedBall 0 R).prod isCompact_Icc
  have hK0 : (0 : ℂ × ℝ) ∈ K := ⟨mem_closedBall_self (h0.trans h1).le, by simpa using hδ.le⟩
  obtain ⟨D', N, O, hO, hKO⟩ := exists_isSteadyOn (hK.image_of_continuousOn fun p hp =>
    (hf p (hRU hp)).contMDiffAt.continuousAt.continuousWithinAt) (by
      rintro _ ⟨p, hp, rfl⟩
      exact h p (hRU hp))
  -- a chart near `K`
  have h2 : ∀ᶠ q in atTop ×ˢ 𝓝ˢ K, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f q.2 (0, 1) =
      (P.field q.1).vector ((P.field q.1).field (f q.2)) (f q.2) := by
    rw [hK.prod_nhdsSet_eq_biSup]
    simpa only [eventually_iSup] using fun p hp => hfv p (hRU hp)
  obtain ⟨pa, hpa, pb, hpb, h2⟩ := eventually_prod_iff.1 h2
  obtain ⟨W, hW, hKW, hWb⟩ := mem_nhdsSet_iff_exists.1 hpb
  obtain ⟨η, hη, hηW⟩ := hK.exists_thickening_subset_open (hW.inter hU) (subset_inter hKW hRU)
  have hKV : K ⊆ thickening η K := self_subset_thickening hη K
  obtain ⟨f', hf', hfs, hff⟩ := exists_isSmoothChart (U := thickening η K) (I := 𝓘(ℝ, ℂ × ℝ))
    (I' := 𝓡 3) isOpen_thickening (hinj.mono fun p hp => (hηW hp).2) fun p hp => hf p (hηW hp).2
  have hsV : StarConvex ℝ 0 f'.source := by
    rw [hfs]
    exact (((convex_closedBall (0 : ℂ) R).prod (convex_Icc (-δ) δ)).thickening η).starConvex
      (hKV hK0)
  -- the weight
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 3 / 2, one_pos, by norm_num⟩
  let β : ContDiffBump (0 : ℂ) := ⟨R₀, R, h0, h1⟩
  let ξ : ContDiffBump (0 : ℝ) := ⟨δ / 2, δ, by positivity, by linarith⟩
  let g (q : ℝ × ℂ × ℝ) : ℝ := χ q.1 * ξ q.2.2 * β q.2.1
  have hχ {t : ℝ} (ht : χ t ≠ 0) : t ∈ Ioo (-2 : ℝ) 2 := by
    have h3 : t ∈ ball (0 : ℝ) (3 / 2) := χ.support_eq ▸ ht
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt] at h3
    exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
  have hξ {s : ℝ} (hs : ξ s ≠ 0) : s ∈ Icc (-δ) δ := by
    have h3 : s ∈ ball (0 : ℝ) δ := ξ.support_eq ▸ hs
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt] at h3
    exact ⟨h3.1.le, h3.2.le⟩
  have hβ {w : ℂ} (hw : β w ≠ 0) : w ∈ ball (0 : ℂ) R := β.support_eq ▸ hw
  have hgs : Function.support g ⊆ Icc (-2) 2 ×ˢ K := fun q hq => by
    have h3 := left_ne_zero_of_mul hq
    exact ⟨Ioo_subset_Icc_self (hχ (left_ne_zero_of_mul h3)),
      ball_subset_closedBall (hβ (right_ne_zero_of_mul hq)), hξ (right_ne_zero_of_mul h3)⟩
  have hwK : (w, (0 : ℝ)) ∈ K :=
    ⟨mem_closedBall_zero_iff.2 (hw.trans h1.le), by simpa using hδ.le⟩
  have hg1 : 0 < g (0, w, 0) := by
    have h3 : χ 0 = 1 := χ.one_of_mem_closedBall (mem_closedBall_self χ.rIn_pos.le)
    have h4 : β w = 1 := β.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hw)
    have h5 : ξ 0 = 1 := ξ.one_of_mem_closedBall (mem_closedBall_self ξ.rIn_pos.le)
    simp [g, h3, h4, h5]
  rw [← hff]
  refine isBoundedAt_of_integral (D := D) (g := g) (C := |∫ t, ∫ s, (χ t * ξ s) ^ 2 * C|) hf' hsV
    ?_ (fun y hy => ?_) ?_ (fun q => mul_nonneg (mul_nonneg χ.nonneg ξ.nonneg) β.nonneg)
    (.of_support_subset_isCompact (isCompact_Icc.prod hK) hgs)
    ((closure_minimal hgs (isClosed_Icc.prod hK.isClosed)).trans
      (prod_mono (subset_univ _) (hfs ▸ hKV))) ?_ (hfs ▸ hKV hwK) hg1
  · filter_upwards [hpa] with n hn p hp
    rw [hff]
    exact h2 hn (hWb (hηW (hfs ▸ hp)).1)
  · rw [← f'.right_inv hy, hff]
    exact h _ (hηW (hfs ▸ f'.map_target hy)).2
  · exact ((χ.contDiff.comp contDiff_fst).mul (ξ.contDiff.comp
      (contDiff_snd.comp contDiff_snd))).mul (β.contDiff.comp (contDiff_fst.comp contDiff_snd))
  rw [hff]
  filter_upwards [eventually_ge_atTop N, hp, hC, hO.isPathOn 1, hO.eventually_form_eq_zero]
    with n hn hp hC hz hform
  have hz := (hz.isPathAt 0 (by simp) _ (hKO ⟨0, hK0, rfl⟩)).smooth
  -- the number of zeros across the lines
  have h4 (t : ℝ) (ht : t ∈ Ioo (-2 : ℝ) 2) (s : ℝ) (hs : s ∈ Icc (-δ) δ) :
      ∫ w in ball 0 R, discDensity (P.form n) (fun w => (t, f (w, s))) w = C := by
    have hs0 : closedBall (0 : ℂ) R ×ˢ uIcc 0 s ⊆ K :=
      prod_mono subset_rfl (uIcc_subset_Icc (by simpa using hδ.le) hs)
    rw [← integral_discDensity_mul (h0.trans h1) fun w hw => ?_, ← hC t ht, ← hff]
    · refine integral_discDensity_eq hz hf' (h0.trans h1) (hfs ▸ hs0.trans hKV) (fun p hp => ?_)
        fun w hw s' hs' => hff ▸ hp t ht (w, s') (hs0 ⟨mem_closedBall_zero_iff.2 hw.le, hs'⟩)
          (h1.le.trans hw.ge)
      filter_upwards [hO.isOpen.mem_nhds (hff ▸ hKO ⟨p, hs0 hp, rfl⟩)] with y hy
      rw [hO.field_eq n hn y hy]
      exact hO.dotProduct_self y hy
    · exact contMDiffAt_const.prodMk (((hf _ (hRU
        ⟨ball_subset_closedBall hw, hs⟩)).contMDiffAt.of_le (by simp)).comp w
          (contDiff_prodMk_left s).contMDiff.contMDiffAt)
  have h5 (t s : ℝ) : ∫ w, g (t, w, s) ^ 2 * discDensity (P.form n) (fun w => (t, f (w, s))) w =
      (χ t * ξ s) ^ 2 * C := by
    by_cases h6 : χ t * ξ s = 0
    · simp [g, h6]
    have ht := hχ (left_ne_zero_of_mul h6)
    have hs := hξ (right_ne_zero_of_mul h6)
    rw [← h4 t ht s hs, ← integral_indicator measurableSet_ball, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun w => ?_)
    beta_reduce
    by_cases hw : w ∈ ball (0 : ℂ) R
    · rw [indicator_of_mem hw]
      obtain hw0 | hw0 := le_total ‖w‖ R₀
      · simp [g, show β w = 1 from β.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hw0)]
      · have hwK : (w, s) ∈ K := ⟨ball_subset_closedBall hw, hs⟩
        simp [discDensity, hform.1 (t, f (w, s)) (hKO ⟨_, hwK, rfl⟩) (hp t ht _ hwK hw0)]
    · rw [indicator_of_notMem hw, mul_zero]
      simp [g, show β w = 0 from by_contra fun h => hw (hβ h)]
  by_cases hi : Integrable fun p : ℝ × ℂ × ℝ => g p ^ 2 *
    discDensity (P.form n) (fun w => (p.1, f (w, p.2.2))) p.2.1
  · rw [Measure.volume_eq_prod, integral_prod _ hi]
    refine (congrArg abs (integral_congr_ae ?_)).le
    filter_upwards [hi.prod_right_ae] with t ht
    exact (integral_prod_symm _ ht).trans (integral_congr_ae (.of_forall (h5 t)))
  · rw [integral_undef hi, abs_zero]
    exact abs_nonneg _

/-- **The mass in a flow box** is bounded if the number of zeros across the lines is bounded and the
zeros stay away from the boundary. -/
theorem isBoundedAt_of_discDensity (a : ℝ) (h0 : 0 < R₀) (h1 : R₀ < R)
    (hp : ∀ᶠ n in atTop, ∀ t ∈ Ioo (a - 2) (a + 2), ∀ p ∈ closedBall (0 : ℂ) R ×ˢ Icc (-δ) δ,
      R₀ ≤ ‖p.1‖ → (t, f p) ∉ P.smallSet n) {C : ℝ}
    (hC : ∀ᶠ n in atTop, ∀ t ∈ Ioo (a - 2) (a + 2),
      ∫ w in ball 0 1, discDensity (P.form n) (fun w => (t, f (R * w, 0))) w = C)
    {w : ℂ} (hw : ‖w‖ ≤ R₀) : P.IsBoundedAt (f (w, 0)) := by
  have h2 {t : ℝ} (ht : t ∈ Ioo (-2 : ℝ) 2) : t + a ∈ Ioo (a - 2) (a + 2) :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h3 : (P.shift fun _ => a).IsBoundedAt (f (w, 0)) := by
    refine isBoundedAt_of_discDensity_aux (P := P.shift fun _ => a) (C := C) hU hinj hf hfv
      (fun p hp => (h p hp).shift a) hδ hRU h0 h1 (hp.mono fun n hn t ht p hp h3 =>
        mem_smallSet_shift.not.2 (hn (t + a) (h2 ht) p hp h3)) (hC.mono fun n hn t ht => ?_) hw
    rw [← hn _ (h2 ht)]
    exact integral_congr_ae (.of_forall fun w => discDensity_raise (P.form n) _ a w)
  exact h3.of_shift (h (w, 0) (hRU
    ⟨mem_closedBall_zero_iff.2 (hw.trans h1.le), by simpa using hδ.le⟩))

/-- The mass is bounded near a point of a flow box without zeros. -/
theorem isBoundedAt_of_notMem (a : ℝ) (hR : 0 < R)
    (hp : ∀ᶠ n in atTop, ∀ t ∈ Ioo (a - 2) (a + 2), ∀ p ∈ closedBall (0 : ℂ) R ×ˢ Icc (-δ) δ,
      (t, f p) ∉ P.smallSet n) : P.IsBoundedAt (f 0) := by
  refine isBoundedAt_of_discDensity hU hinj hf hfv h hδ hRU a (C := 0) (half_pos hR)
    (half_lt_self hR) (hp.mono fun n hn t ht p hp _ => hn t ht p hp) ?_ (w := 0)
      (by simpa using (half_pos hR).le)
  obtain ⟨D', N, O, hO, hKO⟩ := exists_isSteadyOn (((isCompact_closedBall 0 R).prod
    isCompact_Icc).image_of_continuousOn fun p hp =>
      (hf p (hRU hp)).contMDiffAt.continuousAt.continuousWithinAt) (by
        rintro _ ⟨p, hp, rfl⟩
        exact h p (hRU hp))
  filter_upwards [hp, hO.eventually_form_eq_zero] with n hn hform t ht
  refine setIntegral_eq_zero_of_forall_eq_zero fun w hw => ?_
  have hw' : ((R * w, 0) : ℂ × ℝ) ∈ closedBall (0 : ℂ) R ×ˢ Icc (-δ) δ := by
    refine ⟨?_, by simpa using hδ.le⟩
    rw [mem_closedBall_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hR.le]
    exact mul_le_of_le_one_right hR.le (mem_ball_zero_iff.1 hw).le
  rw [discDensity, hform.1 _ (hKO ⟨_, hw', rfl⟩) (hn t ht _ hw')]
  rfl

end

/-- **The mass along a line** of the fields. -/
theorem IsBoundedAt.of_line {γ : ℝ → M} {s t : ℝ} (hs : P.IsBoundedAt (γ s))
    (hγ : ∀ s' ∈ uIcc s t, ∀ᶠ q in atTop ×ˢ 𝓝 s', HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) γ q.2
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((P.field q.1).vector ((P.field q.1).field (γ q.2)) (γ q.2))))
    (h : ∀ s' ∈ uIcc s t, P.IsSteadyAt D (γ s')) : P.IsBoundedAt (γ t) := by
  have h1 (s' : ℝ) (hs' : s' ∈ uIcc 0 (t - s)) : s' + s ∈ uIcc s t := by
    rwa [← mem_preimage (f := (· + s)), preimage_add_const_uIcc, sub_self]
  have h2 := IsBoundedAt.of_isMIntegralCurveOn (D := D) (P := P) (γ := γ ∘ (· + s)) (L := t - s)
    (by simpa using hs) ?_ fun s' hs' => h _ (h1 s' hs')
  · simpa using h2
  have h3 : ∀ᶠ q in atTop ×ˢ 𝓝ˢ (uIcc s t), HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) γ q.2
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((P.field q.1).vector ((P.field q.1).field (γ q.2)) (γ q.2))) := by
    rw [isCompact_uIcc.prod_nhdsSet_eq_biSup]
    simpa only [eventually_iSup] using hγ
  obtain ⟨pa, hpa, pb, hpb, h3⟩ := eventually_prod_iff.1 h3
  filter_upwards [hpa] with n hn s' hs'
  have h4 : IsMIntegralCurveOn γ (fun x => (P.field n).vector ((P.field n).field x) x)
    (uIcc s t) := fun s' hs' => (h3 hn (subset_of_mem_nhdsSet hpb hs')).hasMFDerivWithinAt
  exact ((h4.comp_add s).mono fun s' hs' => h1 s' hs') s' hs'

namespace IsLineChart

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {φ : OpenPartialHomeomorph (X × ℝ) M}

/-- The mass along the lines. -/
theorem isBoundedAt_line (hφ : P.IsLineChart D φ) {p : X} {s t : ℝ}
    (hst : ∀ s' ∈ uIcc s t, (p, s') ∈ φ.source) (h : P.IsBoundedAt (φ (p, s))) :
    P.IsBoundedAt (φ (p, t)) := by
  refine IsBoundedAt.of_line (γ := fun s => φ (p, s)) h (fun s' hs' => ?_) fun s' hs' =>
    hφ.isSteadyAt _ (hst s' hs')
  have h1 : Tendsto (fun s : ℝ => (p, s)) (𝓝 s') (𝓝 (p, s')) :=
    (Continuous.prodMk_right p).tendsto s'
  have h2 : Tendsto (fun q : ℕ × ℝ => (q.1, (p, q.2))) (atTop ×ˢ 𝓝 s') (atTop ×ˢ 𝓝 (p, s')) :=
    tendsto_fst.prodMk (h1.comp tendsto_snd)
  filter_upwards [h2.eventually (hφ.eventually_eq _ (hst s' hs')),
    (h1.comp tendsto_snd).eventually (φ.open_source.mem_nhds (hst s' hs'))] with q hq hq'
  exact hq ▸ hφ.hasMFDerivAt hq'

variable [IsManifold 𝓘(ℝ, ℂ) ∞ X]

/-- The mass in a flow box with few zeros. -/
theorem isBoundedAt_of_discDensity (hφ : P.IsLineChart D φ) (a : ℝ) {R₀ R δ : ℝ} (h0 : 0 < R₀)
    (h1 : R₀ < R) (hδ : 0 < δ) {p : X} {t : ℝ}
    (hR : closedBall (0 : ℂ) R ×ˢ Icc (-δ) δ ⊆ ((lineChart p t).trans φ).source)
    (hp : ∀ᶠ n in atTop, ∀ t' ∈ Ioo (a - 2) (a + 2), ∀ q ∈ closedBall (0 : ℂ) R ×ˢ Icc (-δ) δ,
      R₀ ≤ ‖q.1‖ → (t', φ (lineChart p t q)) ∉ P.smallSet n) {C : ℝ}
    (hC : ∀ᶠ n in atTop, ∀ t' ∈ Ioo (a - 2) (a + 2),
      ∫ w in ball 0 1, discDensity (P.form n) (fun w => (t', φ (lineChart p t (R * w, 0)))) w = C)
    {w : ℂ} (hw : ‖w‖ ≤ R₀) : P.IsBoundedAt (φ (lineChart p t (w, 0))) :=
  PathSequence.isBoundedAt_of_discDensity (f := (lineChart p t).trans φ)
    ((lineChart p t).trans φ).open_source ((lineChart p t).trans φ).injOn
    (fun _ hq => (isSmoothChart_lineChart.trans hφ.isSmoothChart).isLocalDiffeomorphAt hq)
    (fun _ hq => hφ.mfderiv_trans hq) (fun _ hq => hφ.isSteadyAt _ hq.2) hδ hR a h0 h1 hp hC hw

/-- The mass near a point without zeros. -/
theorem isBoundedAt_of_notMem (hφ : P.IsLineChart D φ) (a : ℝ) {x : X × ℝ} (hx : x ∈ φ.source)
    {V : Set (X × ℝ)} (hV : V ∈ 𝓝 x)
    (h : ∀ᶠ n in atTop, ∀ t ∈ Ioo (a - 2) (a + 2), ∀ y ∈ V, (t, φ y) ∉ P.smallSet n) :
    P.IsBoundedAt (φ x) := by
  have h0 : lineChart x.1 x.2 0 = x := by simp [lineChart_apply]
  have h1 : (0 : ℂ × ℝ) ∈ ((lineChart x.1 x.2).trans φ).source :=
    ⟨mem_lineChart_source.2 (by simp), by simpa [h0] using hx⟩
  have h2 := (lineChart x.1 x.2).continuousAt h1.1
  obtain ⟨R, hR, hRV⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem
    (((lineChart x.1 x.2).trans φ).open_source.mem_nhds h1) (h2 (h0.symm ▸ hV)))
  rw [Prod.zero_eq_mk, ← closedBall_prod_same, Real.closedBall_eq_Icc, zero_sub, zero_add] at hRV
  have h3 := PathSequence.isBoundedAt_of_notMem (D := D) (P := P) (f := (lineChart x.1 x.2).trans φ)
    ((lineChart x.1 x.2).trans φ).open_source ((lineChart x.1 x.2).trans φ).injOn
    (fun _ hq => (isSmoothChart_lineChart.trans hφ.isSmoothChart).isLocalDiffeomorphAt hq)
    (fun _ hq => hφ.mfderiv_trans hq) (fun _ hq => hφ.isSteadyAt _ hq.2) hR
    (fun q hq => (hRV hq).1) a hR (h.mono fun n hn t ht q hq => hn t ht _ (hRV hq).2)
  exact h0 ▸ h3

end IsLineChart

end PathSequence

end SeibergWitten.HeegaardPlug
