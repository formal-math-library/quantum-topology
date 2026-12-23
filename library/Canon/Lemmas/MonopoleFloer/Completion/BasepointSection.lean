/-
Smooth sections of the line bundle of a basepoint over the Sobolev completion.
-/
import Canon.Lemmas.Analysis.Seeley.HalfSpace
import Canon.Lemmas.MonopoleFloer.Completion.TamePerturbation
import Canon.Lemmas.MonopoleFloer.SectionDeriv

/-!
# Sections over the Sobolev completion

The blown-up configuration space of a closed three-manifold is a Hilbert manifold with boundary, of
triples `(a, r, φ)` with `a` and `φ` of class `L²_k`.  A smooth section of the line bundle of a
basepoint over it agrees on smooth triples with a function that is defined for all smooth triples,
also for those with negative `r` and for those whose spinor has another norm or vanishes.

## Main definitions

* `MonopoleFloer.sobolevConfigurations he k`: the configuration space.
* `MonopoleFloer.IsSobolevSection he u k p s`: the smooth sections.

## Main result

* `MonopoleFloer.IsSobolevSection.exists_isBasepointSection`: **their restrictions**.
-/

open Set Filter Manifold MeasureTheory FurtherProofs.MonopoleKnot
open EllipticFredholm (toCompletion)
open SeibergWitten (direction)
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace MonopoleFloer

/-- Functions on the closed half-line extend to the line by one linear formula, which extends smooth
families of smooth functions to smooth families. -/
private theorem exists_extension : ∃ E : (ℝ → ℂ) → ℝ → ℂ,
    (∀ f r, 0 ≤ r → E f r = f r) ∧
    (∀ (a : ℂ) (f g : ℝ → ℂ), (∀ r, 0 ≤ r → g r = a * f r) → ∀ r, E g r = a * E f r) ∧
    ∀ (m : ℕ) (S : Set (Fin m → ℝ)) (f : (Fin m → ℝ) × ℝ → ℂ), Convex ℝ S → (interior S).Nonempty →
      IsClosed S → ContDiffOn ℝ ∞ f (S ×ˢ Ici 0) →
        ContDiffOn ℝ ∞ (fun x => E (fun r => f (x.1, r)) x.2) (S ×ˢ univ) := by
  obtain ⟨c, hc⟩ := SeeleyExtension.exists_isSeeleySeq
  refine ⟨fun f r => if 0 ≤ r then f r else ∑' k : ℕ, c k •
    Real.smoothTransition (2 ^ k * r + 2) • f (-(2 ^ k * r)), fun f r hr => if_pos hr,
      fun a f g h r => ?_, fun m S f hS hSi hSc hf => ?_⟩
  · by_cases hr : 0 ≤ r
    · simp only [if_pos hr, h r hr]
    · simp only [if_neg hr]
      rw [← tsum_mul_left]
      refine tsum_congr fun k => ?_
      have hk : 0 ≤ -(2 ^ k * r) :=
        neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_le.1 hr).le)
      rw [h _ hk, mul_smul_comm, mul_smul_comm]
  · set h : (Fin m → ℝ) × ℝ → ℂ := fun x => Real.smoothTransition (x.2 + 2) • f (x.1, -x.2)
    have hf' : ContDiffOn ℝ ∞ (fun x : (Fin m → ℝ) × ℝ => f (x.1, -x.2)) (S ×ˢ Iic 0) :=
      hf.comp (contDiff_fst.prodMk contDiff_snd.neg).contDiffOn fun x hx =>
        ⟨hx.1, show 0 ≤ -x.2 from neg_nonneg.2 hx.2⟩
    have hh : SeeleyExtension.IsSeeleyData S h := by
      refine ⟨((Real.smoothTransition.contDiff.comp
        (contDiff_snd.add contDiff_const)).contDiffOn).smul hf', fun p hp t ht => ?_⟩
      show Real.smoothTransition (t + 2) • _ = _
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul]
    have hs : ContDiffOn ℝ ∞ (SeeleyExtension.seeley c h) (S ×ˢ univ) :=
      contDiffOn_infty.2 fun n => SeeleyExtension.contDiffOn_seeley_nat hS hSi hSc n hc hh
    have hs' : ContDiffOn ℝ ∞ (fun x : (Fin m → ℝ) × ℝ => SeeleyExtension.seeley c h (x.1, -x.2))
        (S ×ˢ univ) :=
      hs.comp (contDiff_fst.prodMk contDiff_snd.neg).contDiffOn fun x hx => ⟨hx.1, trivial⟩
    refine contDiffOn_of_locally_contDiffOn fun x _ => ?_
    obtain hx | hx := lt_or_ge 0 x.2
    · refine ⟨{y | 0 < y.2}, isOpen_lt continuous_const continuous_snd, hx,
        (hf.mono fun y hy => ⟨hy.1.1, le_of_lt (show 0 < y.2 from hy.2)⟩).congr fun y hy =>
          if_pos (le_of_lt (show 0 < y.2 from hy.2))⟩
    · refine ⟨{y | y.2 < 1}, isOpen_lt continuous_snd continuous_const, by
        show x.2 < 1
        linarith, (hs'.mono inter_subset_left).congr fun y hy => ?_⟩
      by_cases h0 : 0 ≤ y.2
      · rw [SeeleyExtension.seeley_of_nonpos c h (neg_nonpos.2 h0)]
        simp only [if_pos h0, h, neg_neg]
        have hy2 : y.2 < 1 := hy.2
        rw [Real.smoothTransition.one_of_one_le (by linarith), one_smul]
      · rw [SeeleyExtension.seeley_of_pos c h (neg_pos.2 (not_le.1 h0))]
        simp only [if_neg h0, h, neg_mul_neg]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x)

/-- A smooth point of the blow-up in the completion for the norm of `L²_k`. -/
def sobolevPoint (k : ℕ) (c : {c : BlownUp Y // IsConfiguration e c}) : FieldSpace he k × ℝ :=
  (toCompletion (fieldSeminorm he k) ⟨(c.1.form, c.1.spinor), c.2.1⟩, c.1.radius)

/-- The *blown-up configuration space* of triples `(a, r, φ)` with `a` and `φ` of class `L²_k`: the
closure of the set of smooth points, for which `r` is not negative and `φ` has unit `L²` norm.

See more: kmos-monopoles-lens-space-surgeries p.15 -/
def sobolevConfigurations (k : ℕ) : Set (FieldSpace he k × ℝ) :=
  closure (range (sobolevPoint he k))

/-- The function `s` is a *smooth section of the line bundle of the basepoint* `p` over the blown-up
configuration space of class `L²_k`.  Near each point it is the restriction of a function which is
smooth where `r` is not negative, and a gauge transformation `g` multiplies its values by `g p`.
This is asked for smooth `g` at the smooth points, which are dense.

See more: kmos-monopoles-lens-space-surgeries p.29 -/
structure IsSobolevSection (k : ℕ) (p : Y) (s : FieldSpace he k × ℝ → ℂ) : Prop where
  smooth (z : FieldSpace he k × ℝ) : z ∈ sobolevConfigurations he k →
    ∃ f : FieldSpace he k × ℝ → ℂ, ContDiffWithinAt ℝ ∞ f {w | 0 ≤ w.2} z ∧
      s =ᶠ[𝓝[sobolevConfigurations he k] z] f
  apply_gauge (g : Y → ℂ) (c c' : {c : BlownUp Y // IsConfiguration e c}) : g ∈ gaugeGroup Y →
    c'.1 = c.1.gauge he u g → s (sobolevPoint he k c') = g p * s (sobolevPoint he k c)

variable {he u}

/-- Smooth families of fields are smooth families in the completion. -/
theorem contDiff_toCompletion {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] (k : ℕ) {z : P → smoothFields Y}
    (hz : IsSmoothFamily fun p => (z p).1) :
    ContDiff ℝ ∞ fun p => toCompletion (fieldSeminorm he k) (z p) := by
  have h0 : fieldNorm e k (0 : Field Y) = 0 := by
    simpa using (norm_toCompletion_fieldSeminorm he k 0).symm
  have h1 : IsContinuousOnFamilies (toCompletion (fieldSeminorm he k) ∘ₗ startField Y) :=
    isContinuousOnFamilies_of_le (N := fun z => fieldNorm e k (z 0)) h0
      (fun n w hw => (continuous_fieldNorm_sq_family he (isSmoothFamily_comp hw
        (contDiff_id.prodMk (contDiff_const (c := (0 : ℝ))))) k).sqrt.congr fun p =>
          Real.sqrt_sq (Real.sqrt_nonneg _))
      fun z => (norm_toCompletion_fieldSeminorm he k _).le
  exact contDiff_apply_family h1 (w := fun p => constantPath Y (z p))
    (isSmoothFamily_comp hz contDiff_fst)

/-- **A smooth section over the Sobolev completion** agrees at the smooth points with a section of
the line bundle of the basepoint over the smooth triples. -/
theorem IsSobolevSection.exists_isBasepointSection
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {k : ℕ} {p : Y}
    {s : FieldSpace he k × ℝ → ℂ} (hs : IsSobolevSection he u k p s) :
    ∃ σ : BlownUp Y → ℂ, IsBasepointSection e (direction he u) p σ ∧
      ∀ c : {c : BlownUp Y // IsConfiguration e c}, σ c.1 = s (sobolevPoint he k c) := by
  classical
  obtain ⟨E, hE, hEa, hEs⟩ := exists_extension
  -- the norm, the cut-off and the unit spinor
  let N (c : BlownUp Y) : ℝ := ∫ x, ‖c.spinor x‖ ^ 2 ∂frameVolume e
  let ψ (t : ℝ) : ℝ := Real.smoothTransition (8 * t - 1) * (√t)⁻¹
  let n (c : BlownUp Y) : Field Y := (c.form, ψ (N c) • c.spinor)
  let J (x : Field Y) : FieldSpace he k :=
    if h : IsSmoothField x then toCompletion (fieldSeminorm he k) ⟨x, h⟩ else 0
  let V (c : BlownUp Y) (r : ℝ) : ℂ := s (J (n c), r)
  have hψ {t : ℝ} (ht : 1 / 4 ≤ t) : ψ t = (√t)⁻¹ := by
    simp only [ψ]
    rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul]
  have hψs : ContDiff ℝ ∞ ψ := contDiff_iff_contDiffAt.2 fun t => by
    obtain ht | ht := lt_or_ge t (1 / 8)
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds ht] with t ht
      simp only [ψ]
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
    · have ht0 : 0 < t := by linarith
      exact (Real.smoothTransition.contDiff.comp (by fun_prop :
        ContDiff ℝ ∞ fun t : ℝ => 8 * t - 1)).contDiffAt.mul
          ((Real.contDiffAt_sqrt ht0.ne').inv (Real.sqrt_pos.2 ht0).ne')
  have hn {c : BlownUp Y} (hc : IsSmoothField (c.form, c.spinor)) : IsSmoothField (n c) :=
    ⟨hc.1, (contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := ψ (N c))).smul hc.2⟩
  have hV {c : BlownUp Y} (hc : IsSmoothField (c.form, c.spinor)) (h : 1 / 4 ≤ N c) {r : ℝ}
      (hr : 0 ≤ r) : ∃ h' : IsConfiguration e ⟨c.form, r, ψ (N c) • c.spinor⟩,
        V c r = s (sobolevPoint he k ⟨_, h'⟩) := by
    refine ⟨⟨hn hc, hr, ?_⟩, congrArg (fun x => s (x, r)) (dif_pos (hn hc))⟩
    have h0 : 0 < N c := by linarith
    simp only [BlownUp.spinor_mk, Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [integral_const_mul, hψ h, inv_pow, Real.sq_sqrt h0.le]
    exact inv_mul_cancel₀ h0.ne'
  refine ⟨fun c => Real.smoothTransition (2 * N c - 1) • E (V c) c.radius,
    (isBasepointSection_direction_iff he u).2 ⟨fun c g hg hc => ?_, fun m F hF => ?_⟩, fun c => ?_⟩
  · have hn' := fun x => SeibergWitten.direction_sq_add_sq_add_sq he u (hu0 x)
    have hN : N (c.gauge he u g) = N c := integral_congr_ae (ae_of_all _ fun x =>
      congrArg (· ^ 2) (SeibergWitten.norm_spinorSMul (hn' x) (hg.2 x) (c.spinor x)))
    simp only [hN]
    rw [mul_smul_comm]
    obtain h | h := lt_or_ge (N c) (1 / 4)
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul, zero_smul]
    congr 1
    refine hEa _ _ _ (fun r hr => ?_) _
    obtain ⟨h1, h2⟩ := hV hc h hr
    obtain ⟨h3, h4⟩ := hV (c := c.gauge he u g) (isSmoothField_gaugeField
      (SeibergWitten.contMDiff_direction he u hu hu0) hg hc) (h.trans_eq hN.symm) hr
    rw [h2, h4]
    refine hs.apply_gauge g ⟨_, h1⟩ ⟨_, h3⟩ hg (BlownUp.ext rfl rfl (funext fun x => ?_))
    exact (congrArg (fun t => ψ t • _) hN).trans (SeibergWitten.spinorSMul_smul _ _ _ _).symm
  · have hN : ContDiff ℝ ∞ fun x => N (F x) := by
      have h1 : IsSmoothFamily fun x => ((0, (F x).spinor) : Field Y) := ⟨contMDiff_const, hF.1.2⟩
      simpa [fieldInner, N] using contDiff_fieldInner he h1 h1
    refine contDiff_iff_contDiffAt.2 fun x₀ => ?_
    obtain h | h := lt_or_ge (N (F x₀)) (1 / 2)
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hN.continuous.continuousAt.eventually (gt_mem_nhds h)] with x hx
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul]
    refine (Real.smoothTransition.contDiff.comp ((contDiff_const.mul hN).sub
      contDiff_const)).contDiffAt.smul ?_
    obtain ⟨ρ, hρ, hB⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (hN.continuous.continuousAt.eventually (lt_mem_nhds (show 1 / 4 < N (F x₀) by linarith)))
    have hF' (x) : IsSmoothField ((F x).form, (F x).spinor) := isSmoothField_slice hF.1 x
    let Φ (z : (Fin m → ℝ) × ℝ) : FieldSpace he k × ℝ := (J (n (F z.1)), z.2)
    have hJ (x) : J (n (F x)) = toCompletion (fieldSeminorm he k) ⟨n (F x), hn (hF' x)⟩ :=
      dif_pos _
    have hΦ : ContDiff ℝ ∞ Φ := by
      simp only [Φ, hJ]
      exact (contDiff_toCompletion (he := he) k (z := fun x => ⟨n (F x), hn (hF' x)⟩)
        ⟨hF.1.1, ((hψs.comp hN).contMDiff.comp contMDiff_fst).smul hF.1.2⟩ |>.comp
          contDiff_fst).prodMk contDiff_snd
    have hmem (z) (hz : z ∈ Metric.closedBall x₀ ρ ×ˢ Ici (0 : ℝ)) :
        Φ z ∈ sobolevConfigurations he k := by
      obtain ⟨h1, -⟩ := hV (hF' z.1) (le_of_lt (hB hz.1)) hz.2
      exact subset_closure ⟨⟨_, h1⟩, Prod.ext (hJ z.1).symm rfl⟩
    have hf : ContDiffOn ℝ ∞ (fun z : (Fin m → ℝ) × ℝ => V (F z.1) z.2)
        (Metric.closedBall x₀ ρ ×ˢ Ici 0) := fun z hz => by
      obtain ⟨f, hf, hsf⟩ := hs.smooth (Φ z) (hmem z hz)
      refine (hf.comp z hΦ.contDiffAt.contDiffWithinAt fun w hw => hw.2).congr_of_eventuallyEq
        ?_ (hsf.self_of_nhdsWithin (hmem z hz))
      exact (hΦ.continuous.continuousWithinAt.tendsto_nhdsWithin hmem).eventually hsf
    have h1 := hEs m _ _ (convex_closedBall x₀ ρ)
      ⟨x₀, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self hρ)⟩
      Metric.isClosed_closedBall hf
    refine ((h1 (x₀, (F x₀).radius) ⟨Metric.mem_closedBall_self hρ.le, trivial⟩).contDiffAt
      (prod_mem_nhds (Metric.closedBall_mem_nhds x₀ hρ) univ_mem)).comp x₀
        (contDiffAt_id.prodMk hF.2.contDiffAt)
  · have hN : N c.1 = 1 := c.2.2.2
    have hc : n c.1 = (c.1.form, c.1.spinor) := by
      simp only [n, hN]
      rw [hψ (by norm_num), Real.sqrt_one, inv_one, one_smul]
    simp only [hN]
    rw [Real.smoothTransition.one_of_one_le (by norm_num), one_smul, hE _ _ c.2.2.1]
    simp only [V, hc]
    exact congrArg (fun x => s (x, c.1.radius)) (dif_pos c.2.1)

end MonopoleFloer
