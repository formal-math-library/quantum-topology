/-
Motions along the real line of a holomorphic family of pointed curves, with analytic expansions.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Motions.Family
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Motions.HolomorphicCritical
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.FamilyBridge
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.HolomorphicFamily

/-!
# Analytic motions

When the functions regular off the points extend to families holomorphic in the parameter, a
holomorphic family of pointed curves has a frame of such families.  The coefficients of its
motion in the real direction solve linear equations with holomorphic data, and the series of the
motion times the derivative of the expansions of the frame is holomorphic, so the series is
holomorphic in the parameter and analytic along the real line.

## Main results

* `FarTopology.ConformalBlocks.PointedCurve.IsFunctionFamily.exists_holomorphic_seriesFamily`: the
  expansions of holomorphic families of functions.
* `FarTopology.ConformalBlocks.PointedCurve.IsHolomorphicFamily.exists_isMotionSeries`: motions.
-/

noncomputable section

open BordismB Filter Set Metric HahnSeries CFT StableMappingClass.Moduli
open scoped Manifold ContDiff Topology

namespace FarTopology.ConformalBlocks

/-- If a combination of functions with holomorphic coefficients is holomorphic, then the failures
of the functions to be holomorphic combine to zero with the same coefficients. -/
theorem sum_fderiv_sub_mul_eq_zero {ι : Type*} (s : Finset ι) {α β : ι → ℂ → ℂ} {r : ℂ → ℂ}
    {p : ℂ} (hα : ∀ j ∈ s, DifferentiableAt ℝ (α j) p) (hβ : ∀ j ∈ s, DifferentiableAt ℂ (β j) p)
    (hr : DifferentiableAt ℂ r p) (h : (fun t => ∑ j ∈ s, α j t * β j t) =ᶠ[𝓝 p] r) :
    ∑ j ∈ s, (fderiv ℝ (α j) p Complex.I - Complex.I * fderiv ℝ (α j) p 1) * β j p = 0 := by
  have h1 := HasFDerivAt.fun_sum (u := s) fun j hj =>
    (hα j hj).hasFDerivAt.fun_mul (hβ j hj).hasDerivAt.complexToReal_fderiv
  have h2 := h1.unique (hr.hasDerivAt.complexToReal_fderiv.congr_of_eventuallyEq h)
  have hI := DFunLike.congr_fun h2 Complex.I
  have h0 := DFunLike.congr_fun h2 (1 : ℂ)
  simp [Finset.sum_add_distrib] at hI h0
  rw [← h0] at hI
  rw [Finset.sum_congr rfl fun j _ => show
    (fderiv ℝ (α j) p Complex.I - Complex.I * fderiv ℝ (α j) p 1) * β j p =
      (α j p * (deriv (β j) p * Complex.I) + β j p * fderiv ℝ (α j) p Complex.I) -
        Complex.I * (α j p * deriv (β j) p + β j p * fderiv ℝ (α j) p 1) by ring,
    Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
  linear_combination hI

/-- **A smooth family of series is holomorphic** if its product with a holomorphic family without
zero is. -/
theorem IsSeriesFamily.differentiableOn_coeff_of_mul {W : Set ℂ} (hW : IsOpen W)
    {l b r : ℂ → LaurentSeries ℂ} (hl : IsSeriesFamily ∞ W l) (hb : IsSeriesFamily ∞ W b)
    (hbd : ∀ k, DifferentiableOn ℂ (fun t => (b t).coeff k) W)
    (hrd : ∀ k, DifferentiableOn ℂ (fun t => (r t).coeff k) W)
    (h : ∀ t ∈ W, l t * b t = r t) (h0 : ∀ t ∈ W, b t ≠ 0) (k : ℤ) :
    DifferentiableOn ℂ (fun t => (l t).coeff k) W := by
  intro p hp
  have hld : ∀ j, DifferentiableAt ℝ (fun t => (l t).coeff j) p := fun j =>
    ((hl.1 j).contDiffAt (hW.mem_nhds hp)).differentiableAt (by simp)
  obtain ⟨a, ha⟩ := hl.2
  obtain ⟨bb, hbb⟩ := hb.2
  let δ : LaurentSeries ℂ := HahnSeries.ofSuppBddBelow
    (fun j => fderiv ℝ (fun t => (l t).coeff j) p Complex.I -
      Complex.I * fderiv ℝ (fun t => (l t).coeff j) p 1)
    ⟨a, fun j hj => not_lt.1 fun hlt => hj (by simp [ha _ j hlt])⟩
  have hδ : δ * b p = 0 := HahnSeries.ext (funext fun n => by
    rw [IsSeriesFamily.coeff_mul_eq_sum (a := a) (b := bb) (fun j hj => by
      show fderiv ℝ (fun t => (l t).coeff j) p Complex.I -
        Complex.I * fderiv ℝ (fun t => (l t).coeff j) p 1 = 0
      simp [ha _ j hj]) (hbb p), HahnSeries.coeff_zero]
    refine sum_fderiv_sub_mul_eq_zero _ (fun j _ => hld j)
      (fun j _ => (hbd _).differentiableAt (hW.mem_nhds hp))
      ((hrd n).differentiableAt (hW.mem_nhds hp)) ?_
    filter_upwards [hW.mem_nhds hp] with t ht
    rw [← h t ht, IsSeriesFamily.coeff_mul_eq_sum (ha t) (hbb t)])
  have hk := congrArg (fun x : LaurentSeries ℂ => x.coeff k)
    ((mul_eq_zero.1 hδ).resolve_right (h0 p hp))
  refine (differentiableAt_complex_iff_differentiableAt_real.2 ⟨hld k, ?_⟩
    ).differentiableWithinAt
  exact sub_eq_zero.1 hk

namespace PointedCurve

variable {S : MarkedSurface} {m : ℕ} {c : ℂ → PointedCurve S m}
  {C₀ : ComplexStructure S.surface} {U : Set ℂ}

/-- **The expansions of a holomorphic family of functions** are holomorphic in the parameter. -/
theorem IsFunctionFamily.exists_holomorphic_seriesFamily (hc : IsHolomorphicFamily c C₀ U)
    {N : PointIndex S m → ℕ} {f : ℂ → S.surface.carrier → ℂ} (hf : IsFunctionFamily c U N f)
    (hfh : IsHolomorphicInParameter c U f) :
    ∃ φ : ℂ → PointIndex S m → LaurentSeries ℂ, (∀ i, IsSeriesFamily ∞ U fun p => φ p i) ∧
      (∀ p ∈ U, ∀ i, (φ p i).IsExpansionAtZero fun s => f p ((c p).coordInv i s)) ∧
      ∀ i k, DifferentiableOn ℂ (fun p => (φ p i).coeff k) U := by
  obtain ⟨φ, hφ, hφe, -⟩ := hf.exists_seriesFamily hc.isOpen
  refine ⟨φ, hφ, hφe, fun i k p hp => ?_⟩
  obtain ⟨ψ, -, hψ, hψk⟩ := hf.paramDbar_mem_expansions hc hφe hp
  obtain ⟨D, -, hpD, r, hr, hdisc⟩ := hc.isSmoothFamily.exists_punctured_discs p
  have h0 : ψ i = 0 := LaurentSeries.IsExpansionAtZero.eq_zero_series <| by
    refine (hψ i).of_eventuallyEq ?_
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hr), self_mem_nhdsWithin]
      with s hs (hs0 : s ≠ 0)
    exact (wirtinger_of_differentiableAt (hfh p hp _ ((hdisc p hpD i s hs).2.2 hs0))).2
  refine (differentiableAt_of_wirtingerBar_eq_zero
    ((((hφ i).1 k).contDiffAt (hc.isOpen.mem_nhds hp)).differentiableAt (by simp)) ?_
    ).differentiableWithinAt
  rw [← hψk, h0, HahnSeries.coeff_zero]

/-- **Analytic motions along the real line.**  The extension of functions to families holomorphic
in the parameter is a hypothesis. -/
theorem IsHolomorphicFamily.exists_isMotionSeries [DecidableEq (PointIndex S m)]
    (hc : IsHolomorphicFamily c C₀ U) {t₀ : ℝ} (ht₀ : (t₀ : ℂ) ∈ U)
    (hext : ∃ (d : ℕ) (V : Set ℂ), IsOpen V ∧ (t₀ : ℂ) ∈ V ∧
      ∀ (N : PointIndex S m → ℕ), (∀ i, d ≤ N i) → ∀ f : S.surface.carrier → ℂ,
        (c t₀).complexStructure.IsHolomorphicOn f (range (c t₀).point)ᶜ →
        (∀ i, ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧
          ∀ᶠ s in 𝓝[≠] (0 : ℂ), f ((c t₀).coordInv i s) = G s / s ^ N i) →
        ∃ F, IsFunctionFamily c V N F ∧ IsHolomorphicInParameter c V F ∧
          EqOn (F t₀) f (range (c t₀).point)ᶜ) :
    ∃ (I : Set ℝ) (ℓ : ℝ → PointIndex S m → LaurentSeries ℂ), IsOpen I ∧ t₀ ∈ I ∧
      (∀ t ∈ I, ∃ X, IsMotion (fun τ : ℝ => c τ) t X (ℓ t)) ∧
      ∀ I' ⊆ I, IsOpen I' →
        IsMotionSeries ω I' 1 (fun t : ℝ => (c t).insertion.expansions) ℓ := by
  classical
  obtain ⟨d, V, hV, htV, hd⟩ := hext
  obtain ⟨κ, _, J, N, M, g, x, e, F, htJ, -, h, hgV, hFV⟩ :=
    hc.isSmoothFamily.exists_isCriticalFrame_of (t₀ : ℂ) (IsHolomorphicInParameter c V)
      ⟨d, V, hV, htV, hd⟩ 0
  set W : Set ℂ := J ∩ V ∩ U
  have hW : IsOpen W := (h.isOpen.inter hV).inter hc.isOpen
  have hWJ : W ⊆ J := fun p hp => hp.1.1
  have hcW := hc.mono hW fun p hp => hp.2
  obtain ⟨φ, hφ, hφe, hφd⟩ := (h.isFunctionFamily.mono hWJ).exists_holomorphic_seriesFamily hcW
    fun p hp => hgV p hp.1.2
  choose Φ hΦ hΦe hΦd using fun z =>
    ((h.isFunctionFamily_interpolation z).mono hWJ).exists_holomorphic_seriesFamily hcW
      fun p hp => hFV z p hp.1.2
  obtain ⟨a, ha, hsolve, -, hread⟩ := h.exists_motion_reading hc.isSmoothFamily
  choose δ Q hδ hQ hQd hQe using hread 1
  choose L hL hLe using fun i =>
    exists_seriesFamily_div_pow h.isOpen (hδ i) (hQ i) (hQd i) (M i)
  have hexp : ∀ p ∈ J, ∀ i, (L i p).IsExpansionAtZero
      (motionQuotient c g p 1 (fun y => ∑ z, a p 1 z * F z p y) i) := fun p hp i => by
    refine (hLe i p hp).of_eventuallyEq ?_
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) (hδ i)), self_mem_nhdsWithin]
      with s hs (hs0 : s ≠ 0)
    exact (hQe i p hp s hs hs0).symm
  -- the coefficients are holomorphic
  have had : ∀ z, DifferentiableOn ℂ (fun p => a p 1 z) W := fun z p hp => by
    have hA : ∀ y w, DifferentiableAt ℂ (fun q => F w q (x y q)) p := fun y w =>
      h.differentiableAt_comp_critical hc.isSmoothFamily hV hgV
        (h.isFunctionFamily_interpolation w) (hFV w) hp.1.1 hp.1.2 y
    have had' : ∀ w, DifferentiableAt ℝ (fun q => a q 1 w) p := fun w =>
      ((ha 1 w).contDiffAt (h.isOpen.mem_nhds hp.1.1)).differentiableAt (by simp)
    have hb : ∀ y, DifferentiableAt ℂ (deriv fun q => g q (x y q)) p := fun y =>
      (DifferentiableOn.deriv (f := fun q => g q (x y q))
        (fun q hq => (h.hasDerivAt_criticalValue hc.isSmoothFamily hV hgV hq.1.1 hq.1.2
          y).differentiableAt.differentiableWithinAt) hW).differentiableAt (hW.mem_nhds hp)
    have hzero : (Matrix.of fun y w => F w p (x y p)).mulVec (fun w =>
        fderiv ℝ (fun q => a q 1 w) p Complex.I - Complex.I * fderiv ℝ (fun q => a q 1 w) p 1) =
          0 := funext fun y => by
      refine (Finset.sum_congr rfl fun w _ => mul_comm _ _).trans
        (sum_fderiv_sub_mul_eq_zero _ (fun w _ => had' w) (fun w _ => hA y w) (hb y) ?_)
      filter_upwards [hW.mem_nhds hp] with q hq
      rw [hsolve q hq.1.1 1 y,
        (h.hasDerivAt_criticalValue hc.isSmoothFamily hV hgV hq.1.1 hq.1.2 y).deriv]
    exact (differentiableAt_complex_iff_differentiableAt_real.2 ⟨had' z, sub_eq_zero.1
      (congrFun (h.injective p hp.1.1 (hzero.trans (Matrix.mulVec_zero _).symm)) z)⟩
        ).differentiableWithinAt
  -- the series are holomorphic
  have hLd : ∀ i k, DifferentiableOn ℂ (fun p => (L i p).coeff k) W := fun i => by
    obtain ⟨r, H, K, hr, hH, hHd, -, -, hK0, hHe⟩ := h.exists_reading i
    obtain ⟨dg, -, hdge⟩ := exists_seriesFamily_div_pow (Q := fun q => fderiv ℝ H q (1, 0))
      h.isOpen hr ((hH.fderiv_of_isOpen (h.isOpen.prod isOpen_ball) (m := ∞) le_rfl).clm_apply
        contDiffOn_const)
      (fun q hq => differentiableOn_fderiv_param h.isOpen isOpen_ball hH hHd 1 hq) (N i)
    have hφH : ∀ p ∈ W, (φ p i).IsExpansionAtZero fun s => H (p, s) / s ^ N i := fun p hp => by
      refine (hφe p hp i).of_eventuallyEq ?_
      filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hr), self_mem_nhdsWithin]
        with s hs (hs0 : s ≠ 0)
      exact (hHe p (hWJ hp) s hs hs0).1
    have hdgd : ∀ k, DifferentiableOn ℂ (fun p => (dg p).coeff k) W := fun k =>
      ((hφd i k).deriv hW).congr fun p hp => by
        have h1 := hasLineDerivAt_coeff_div_pow hW hr (hH.mono (prod_mono hWJ subset_rfl))
          (fun q hq => hHd q (hWJ hq)) hφH hp 1 (hdge p (hWJ hp)) k
        have h2 := ((hφd i k).differentiableAt (hW.mem_nhds hp)
          ).hasDerivAt.complexToReal_fderiv.hasLineDerivAt (1 : ℂ)
        exact (h1.unique h2).trans (mul_one _)
    let b : ℂ → LaurentSeries ℂ := fun p =>
      single (-1) 1 * LaurentSeries.eulerDerivation ℂ (φ p i)
    have hbk : ∀ p k, (b p).coeff k = ((k + 1 : ℤ) : ℂ) * (φ p i).coeff (k + 1) := fun p k => by
      conv_lhs => rw [show k = (k + 1) + (-1) by ring]
      simp only [b, HahnSeries.coeff_single_mul_add, one_mul, LaurentSeries.coeff_eulerDerivation]
    have hbe : ∀ p ∈ W, (b p).IsExpansionAtZero
        (deriv fun u => g p ((c p).coordInv i u)) := fun p hp => by
      obtain ⟨d', hd', hdk⟩ := (hφe p hp i).deriv_series
      rwa [show b p = d' from HahnSeries.ext (funext fun k => (hbk p k).trans (hdk k).symm)]
    have hne : ∀ p ∈ J, ∀ᶠ s in 𝓝[≠] (0 : ℂ),
        deriv (fun u => g p ((c p).coordInv i u)) s ≠ 0 := fun p hp => by
      filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hr), self_mem_nhdsWithin]
        with s hs (hs0 : s ≠ 0)
      have hsl : (fun u => g p ((c p).coordInv i u)) =ᶠ[𝓝 s] fun u => H (p, u) / u ^ N i := by
        filter_upwards [isOpen_ball.mem_nhds hs, isOpen_ne.mem_nhds hs0] with u hu hu0
        exact (hHe p hp u hu hu0).1
      rw [hsl.deriv_eq, (hHe p hp s hs hs0).2.1]
      exact div_ne_zero (hK0 _ ⟨hp, hs⟩) (pow_ne_zero _ hs0)
    refine IsSeriesFamily.differentiableOn_coeff_of_mul hW ((hL i).mono hWJ)
      (b := b) (r := fun p => (∑ z, a p 1 z • Φ z p i) - dg p)
      ((IsSeriesFamily.const _).mul (hφ i).euler) (fun k => ?_) (fun k => ?_) (fun p hp => ?_)
      fun p hp hb0 => ?_
    · simp only [hbk]
      exact (hφd i _).const_mul _
    · simp only [coeff_sub, coeff_sum, coeff_smul, smul_eq_mul]
      exact (DifferentiableOn.fun_sum fun z _ => (had z).mul (hΦd z i k)).sub (hdgd k)
    · refine ((hexp p (hWJ hp) i).mul_series (hbe p hp)).eq_series ?_
      have hS := (LaurentSeries.isExpansionAtZero_sum_smul Finset.univ (fun z => a p 1 z)
        (fun z => Φ z p i) (fun z s => F z p ((c p).coordInv i s)) fun z _ => hΦe z p hp i
        ).add_series ((hdge p (hWJ hp)).smul_series (-1))
      rw [sub_eq_add_neg, ← neg_one_smul ℂ (dg p)]
      refine hS.of_eventuallyEq ?_
      filter_upwards [hne p (hWJ hp), nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hr),
        self_mem_nhdsWithin] with s hsn hs (hs0 : s ≠ 0)
      have hev : (fun q => g q ((c q).coordInv i s)) =ᶠ[𝓝 p] fun q => H (q, s) / s ^ N i :=
        eventually_of_mem (h.isOpen.mem_nhds (hWJ hp)) fun q hq => (hHe q hq s hs hs0).1
      have h4 : fderiv ℝ (fun q => g q ((c q).coordInv i s)) p 1 =
          fderiv ℝ H (p, s) (1, 0) / s ^ N i := by
        have := (((hH.contDiffAt ((h.isOpen.prod isOpen_ball).mem_nhds ⟨hWJ hp, hs⟩)
          ).differentiableAt (by simp)).hasFDerivAt.comp p
            (hasFDerivAt_prodMk_left (𝕜 := ℝ) p s)).mul_const (s ^ N i)⁻¹
        rw [hev.fderiv_eq]
        simp only [div_eq_mul_inv]
        rw [HasFDerivAt.fderiv (f := fun q => H (q, s) * (s ^ N i)⁻¹) this]
        simp [mul_comm]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, motionQuotient,
        div_mul_cancel₀ _ hsn, h4]
      ring
    · have hb := hbe p hp
      rw [hb0] at hb
      obtain ⟨s, hs, hsn⟩ := (hb.and (hne p (hWJ hp))).exists
      exact hsn (hs.unique (by simp [hasSum_zero]))
  -- along the real line
  have hreal : ContDiff ℝ ∞ ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  obtain ⟨J', hJ', htJ', hJ'm⟩ :=
    ((hc.isSmoothFamily.comp hreal).exists_hasFunctionFamilies t₀)
  set I : Set ℝ := ((↑) : ℝ → ℂ) ⁻¹' W ∩ J'
  have hI : IsOpen I := (hW.preimage Complex.continuous_ofReal).inter hJ'
  have hω : ∀ i, IsSeriesFamily ω I fun t : ℝ => L i t := fun i =>
    ⟨fun k => ((((hLd i k).contDiffOn hW).restrict_scalars ℝ).comp
      Complex.ofRealCLM.contDiff.contDiffOn fun t ht => ht.1),
      (hL i).2.imp fun b hb t => hb (t : ℂ)⟩
  have htop : ∀ {I' : Set ℝ} {f : ℝ → LaurentSeries ℂ}, IsSeriesFamily ω I' f →
      IsSeriesFamily ∞ I' f :=
    fun hf => ⟨fun k => (hf.1 k).of_le le_top, hf.2⟩
  have hder : ∀ t : ℝ, HasDerivAt ((↑) : ℝ → ℂ) 1 t := fun t => by
    simpa using (hasDerivAt_id t).ofReal_comp
  refine ⟨I, fun t i => L i t, hI, ⟨⟨⟨htJ, htV⟩, ht₀⟩, htJ'⟩, fun t ht => ?_,
    fun I' hI'I hI' => ⟨fun i => (hω i).mono hI'I, fun ψ hψ ψ' hd' t ht => ?_⟩⟩
  · exact h.exists_isMotion hc.isSmoothFamily (hWJ ht.1) hreal rfl (hder t) (hsolve _ (hWJ ht.1) 1)
      (hexp _ (hWJ ht.1))
  · refine ((hJ'm I' (fun s hs => (hI'I hs).2) hI').2 1 (fun t i => L i t)
      (fun i => htop ((hω i).mono hI'I)) fun s hs => ?_).derivative_mem ψ
      ⟨fun i => htop (hψ.1 i), hψ.2⟩ ψ' hd' t ht
    refine h.exists_isMotion hc.isSmoothFamily (hWJ (hI'I hs).1)
      (γ := fun τ : ℝ => ((s + τ • (1 : ℝ) : ℝ) : ℂ))
      (hreal.comp (contDiff_const.add (contDiff_id.smul contDiff_const))) (by simp)
      ?_ (hsolve _ (hWJ (hI'I hs).1) 1) (hexp _ (hWJ (hI'I hs).1))
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add s).ofReal_comp

end PointedCurve

end FarTopology.ConformalBlocks

end
