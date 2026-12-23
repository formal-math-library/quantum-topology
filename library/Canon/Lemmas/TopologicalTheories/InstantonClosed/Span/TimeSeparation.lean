/-
Forms along a path of connections which all functions of based transports annihilate.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Span.Slice
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Span.TimeTransport
import Canon.Lemmas.TopologicalTheories.InstantonFloer.EnergyIdentity
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.TietzeExtension

/-!
# Separation in time

Let the gauge class of an irreducible connection `A t₀` of a path differ from those of all other
times and of the two ends, and let its velocity not be tangent to the gauge orbit.  A decaying
path of forms which, in space and time, is annihilated by the derivatives of all invariant
functions of based transports is at the time `t₀` a multiple of the velocity plus a tangent to the
orbit.  Test functions are a cut-off in the squared distance of finitely many real parts times
`r - ψ (s)` for two of them, `ψ` a smooth approximation of `r` as a function of `s` near `t₀`.

## Main results

* `FarTopology.InstantonClosed.covDeriv_of_integral_loopVariation`: the statement.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed MeasureTheory

noncomputable section

namespace FarTopology.InstantonClosed

/-- A continuous function on a compact interval is a continuous function of any continuous
function which is injective there. -/
theorem exists_continuous_quotient {m q : ℝ → ℝ} {a b : ℝ} (hm : ContinuousOn m (Icc a b))
    (hinj : InjOn m (Icc a b)) (hq : ContinuousOn q (Icc a b)) :
    ∃ g : ℝ → ℝ, Continuous g ∧ ∀ t ∈ Icc a b, g (m t) = q t := by
  have he : Topology.IsClosedEmbedding ((Icc a b).domRestrict m) :=
    hm.domRestrict.isClosedEmbedding (injOn_iff_injective.1 hinj)
  obtain ⟨g, hg⟩ := ContinuousMap.exists_extension he ⟨(Icc a b).domRestrict q, hq.domRestrict⟩
  exact ⟨g, g.continuous, fun t ht => DFunLike.congr_fun hg ⟨t, ht⟩⟩

/-- A smooth function with a prescribed value and a derivative near a continuous one on
`[-1, 1]`. -/
theorem exists_smooth_approx {g : ℝ → ℝ} (hg : Continuous g) {c : ℝ} (hc : |c| ≤ 1) (v : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ ∀ u, |u| ≤ 1 →
      |ψ u - (v + ∫ s in c..u, g s)| ≤ 2 * ε ∧ |deriv ψ u - g u| ≤ ε := by
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 g hg.continuousOn ε hε
  have hd : ∀ u, HasDerivAt (fun u => v + ∫ s in c..u, p.eval s) (p.eval u) u := fun u =>
    ((intervalIntegral.integral_hasDerivAt_right (p.continuous.intervalIntegrable _ _)
      p.continuous.stronglyMeasurable.stronglyMeasurableAtFilter p.continuous.continuousAt)
      ).const_add v
  refine ⟨fun u => v + ∫ s in c..u, p.eval s, ?_, fun u hu => ⟨?_, ?_⟩⟩
  · refine contDiff_infty_iff_deriv.2 ⟨fun u => (hd u).differentiableAt, ?_⟩
    rw [show deriv (fun u => v + ∫ s in c..u, p.eval s) = fun u => p.eval u from
      funext fun u => (hd u).deriv]
    simpa using p.contDiff_aeval (𝕜 := ℝ) ∞
  · rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
      (p.continuous.intervalIntegrable _ _) (hg.intervalIntegrable _ _), ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε) fun s hs => ?_).trans ?_
    · have h₁ := abs_le.1 hc
      have h₂ := abs_le.1 hu
      rcases mem_uIoc.1 hs with h | h <;>
        exact (hp s ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩).le
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by linarith)) hε.le
  · rw [(hd u).deriv]
    exact (hp u (abs_le.1 hu)).le

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o) {A w : ℝ → Form M}

/-- The real part of a transport has as derivative along a form the real part of minus the
transport times the variation. -/
theorem hasDerivAt_re_curveTransport_line {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c)
    {B b : Form M} (hB : IsConnection B) (hb : IsConnection b) :
    HasDerivAt (fun s : ℝ => (curveTransport e (B + s • b) c 1).re)
      (-(curveTransport e B c 1 * curveVariation e B b c 1).re) 0 := by
  obtain ⟨re, hre⟩ : ∃ re : ℍ[ℝ] →L[ℝ] ℝ, ∀ q, re q = q.re :=
    ⟨LinearMap.toContinuousLinearMap
      { toFun := fun q : ℍ[ℝ] => q.re, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl },
      fun _ => rfl⟩
  have hs : ∀ a, IsSmoothFamily fun (s : ℝ) => (B + s • b) a := fun a =>
    ((hB a).1.comp contMDiff_snd).add ((contDiff_fst.smul contDiff_snd).comp_contMDiff
      (contMDiff_fst.prodMk_space ((hb a).1.comp contMDiff_snd)))
  have h := re.hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_curveTransport_time e hc (fun s => hB.add (hb.smul s)) hs 0)
  have hv : (fun a x => deriv (fun s : ℝ => (B + s • b) a x) 0) = b :=
    funext fun a => funext fun x => by
      simp only [Pi.add_apply, Pi.smul_apply]
      exact (((hasDerivAt_id (0 : ℝ)).smul_const (b a x)).const_add (B a x)).deriv.trans
        (one_smul _ _)
  simp only [hv] at h
  simpa [Function.comp_def, hre] using h

/-- **Separation in time.** -/
theorem covDeriv_of_integral_loopVariation [PreconnectedSpace M]
    (hA : IsSmoothPath A) (hA' : ∀ t, IsConnection (A t)) (hw : IsSmoothPath w)
    (hw' : ∀ t, IsConnection (w t)) {C δ : ℝ} (hδ : 0 < δ)
    (hbound : ∀ t a x, ‖w t a x‖ ≤ C * Real.exp (-δ * |t|)) {α β : Form M} (hα : IsConnection α)
    (hβ : IsConnection β) (hlα : ∀ a, TendstoUniformly (fun t => A t a) (α a) atBot)
    (hlβ : ∀ a, TendstoUniformly (fun t => A t a) (β a) atTop) {t₀ : ℝ}
    (hirr : IsIrreducible e (A t₀))
    (hvel : ∀ ξ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ → (∀ x, (ξ x).re = 0) →
      covDeriv e (A t₀) ξ ≠ formVelocity A t₀)
    (hne : ∀ t ≠ t₀, ∀ g ∈ gaugeGroup M, gaugeTransform e g (A t₀) ≠ A t)
    (hneα : ∀ g ∈ gaugeGroup M, gaugeTransform e g (A t₀) ≠ α)
    (hneβ : ∀ g ∈ gaugeGroup M, gaugeTransform e g (A t₀) ≠ β)
    (h0 : ∀ (l : ℕ) (x₀ : M) (c : Fin l → ℝ → M) (h : (Fin l → ℍ[ℝ]) → ℝ),
      (∀ j, IsFlatPath x₀ x₀ (c j)) → ContDiff ℝ ∞ h →
      (∀ (g : ℍ[ℝ]) (q : Fin l → ℍ[ℝ]), ‖g‖ = 1 → h (fun j => g * q j * star g) = h q) →
      ∫ t, loopVariation e h c (A t) (w t) = 0) :
    ∃ (r : ℝ) (ξ : M → ℍ[ℝ]), ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ ∧ (∀ x, (ξ x).re = 0) ∧
      w t₀ = r • formVelocity A t₀ + covDeriv e (A t₀) ξ := by
  set f : (ℝ → M) → ℝ → ℝ := fun c t => (curveTransport e (A t) c 1).re
  set D : (ℝ → M) → ℝ → ℝ := fun c t =>
    -(curveTransport e (A t) c 1 * curveVariation e (A t) (w t) c 1).re
  set V : (ℝ → M) → ℝ → ℝ := fun c t =>
    -(curveTransport e (A t) c 1 * curveVariation e (A t) (formVelocity A t) c 1).re
  have hv' : ∀ t, IsConnection (formVelocity A t) := isConnection_formVelocity hA hA'
  -- the derivative at the time `t₀` of a loop where the velocity is seen
  obtain ⟨x₀, c₁, hc₁, hV₁⟩ : ∃ x₀ c₁, IsFlatPath x₀ x₀ c₁ ∧ V c₁ t₀ ≠ 0 := by
    by_contra! hcon
    obtain ⟨ξ, hξ, hξre, hξv⟩ := exists_covDeriv_eq_of_re_mul_eq_zero e (hA' t₀) hirr (hv' t₀)
      fun x₀ c hc => neg_eq_zero.1 (hcon x₀ c hc)
    exact hvel ξ hξ hξre hξv
  have hf : ∀ c, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c → ∀ t, HasDerivAt (f c) (V c t) t := fun c hc t => by
    obtain ⟨re, hre⟩ : ∃ re : ℍ[ℝ] →L[ℝ] ℝ, ∀ q, re q = q.re :=
      ⟨LinearMap.toContinuousLinearMap
        { toFun := fun q : ℍ[ℝ] => q.re, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl },
        fun _ => rfl⟩
    have h := re.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_curveTransport_time e hc hA' hA t)
    rw [hre, Quaternion.re_neg] at h
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun r => (hre _).symm)
  have hprod : ∀ {u : ℝ → Form M} {c : ℝ → M}, IsSmoothPath u → ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c →
      Continuous fun t => -(curveTransport e (A t) c 1 * curveVariation e (A t) (u t) c 1).re := by
    intro u c hu hc
    have hT : Continuous fun t => curveTransport e (A t) c 1 :=
      ((contDiff_curveTransport_time e hc hA' hA).comp (f := fun t : ℝ => ((1 : ℝ), t))
        (by fun_prop)).continuous
    exact (Quaternion.continuous_re.comp
      (hT.mul (continuous_curveVariation_time e hc hA' hA hu))).neg
  have hfc : ∀ {c}, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c → Continuous (f c) := fun hc =>
    continuous_iff_continuousAt.2 fun t => (hf _ hc t).continuousAt
  have hVc : ∀ {c}, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c → Continuous (V c) := fun hc =>
    hprod (isSmoothPath_formVelocity hA) hc
  have hDc : ∀ {c}, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c → Continuous (D c) := fun hc => hprod hw hc
  have hre_le : ∀ q : ℍ[ℝ], |q.re| ≤ ‖q‖ := fun q => abs_le_of_sq_le_sq (by
    rw [sq ‖q‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]) (norm_nonneg q)
  have hf1 : ∀ {c}, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c → ∀ t, |f c t| ≤ 1 := fun {c} hc t =>
    (hre_le _).trans (norm_curveTransport e hc (hA' t) 1).le
  -- the key identity
  have key : ∀ c, IsFlatPath x₀ x₀ c → D c t₀ * V c₁ t₀ = V c t₀ * D c₁ t₀ := by
    intro c₀ hc₀
    by_contra hne'
    set Q : ℝ → ℝ := fun t => D c₀ t * V c₁ t - V c₀ t * D c₁ t
    have hQc : Continuous Q :=
      ((hDc hc₀.1).mul (hVc hc₁.1)).sub ((hVc hc₀.1).mul (hDc hc₁.1))
    have hQ0 : Q t₀ ≠ 0 := sub_ne_zero.2 hne'
    obtain ⟨ρ, hρ, hρs⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem
      (((hVc hc₁.1).mul continuous_const).continuousAt.preimage_mem_nhds
        (Ioi_mem_nhds (mul_self_pos.2 hV₁)))
      ((hQc.mul continuous_const).continuousAt.preimage_mem_nhds
        (Ioi_mem_nhds (mul_self_pos.2 hQ0))))
    obtain ⟨a, ha⟩ : ∃ a, a = t₀ - ρ / 2 := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, b = t₀ + ρ / 2 := ⟨_, rfl⟩
    have hab : t₀ ∈ Icc a b := ⟨by linarith, by linarith⟩
    have hin : ∀ t ∈ Icc a b, 0 < V c₁ t * V c₁ t₀ ∧ 0 < Q t * Q t₀ := fun t ht => hρs (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2])
    have hV0 : ∀ t ∈ Icc a b, V c₁ t ≠ 0 := fun t ht h => by
      simpa [h] using (hin t ht).1
    have hinj : InjOn (f c₁) (Icc a b) := by
      have hne0 : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y → f c₁ x ≠ f c₁ y := by
        intro x hx y hy hxy heq
        obtain ⟨z, hz, hz0⟩ := exists_hasDerivAt_eq_zero hxy
          (hfc hc₁.1).continuousOn heq fun z _ => hf _ hc₁.1 z
        exact hV0 z ⟨hx.1.trans hz.1.le, hz.2.le.trans hy.2⟩ hz0
      intro x hx y hy heq
      by_contra hxy
      rcases lt_or_gt_of_ne hxy with h | h
      · exact hne0 x hx y hy h heq
      · exact hne0 y hy x hx h heq.symm
    obtain ⟨g, hg, hgm⟩ := exists_continuous_quotient (hfc hc₁.1).continuousOn hinj
      (q := fun t => V c₀ t / V c₁ t) ((hVc hc₀.1).continuousOn.div (hVc hc₁.1).continuousOn hV0)
    set ψ₀ : ℝ → ℝ := fun u => f c₀ t₀ + ∫ s in f c₁ t₀..u, g s
    have hψd : ∀ u, HasDerivAt ψ₀ (g u) u := fun u =>
      (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
        hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).const_add _
    have hψm : ∀ t ∈ Icc a b, ψ₀ (f c₁ t) = f c₀ t := by
      have h1 : ∀ t ∈ Icc a b, HasDerivWithinAt (fun t => f c₀ t - ψ₀ (f c₁ t)) 0 (Icc a b) t :=
        fun t ht => by
          refine (((hf _ hc₀.1 t).sub ((hψd _).comp t (hf _ hc₁.1 t))).congr_deriv
            ?_).hasDerivWithinAt
          rw [hgm t ht, div_mul_cancel₀ _ (hV0 t ht), sub_self]
      intro t ht
      have h2 := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le h1
        (fun _ _ => norm_zero.le) hab ht
      simp only [zero_mul, norm_le_zero_iff, ψ₀, intervalIntegral.integral_same, add_zero,
        sub_self, sub_zero] at h2
      exact (sub_eq_zero.1 h2).symm
    -- the loops of the cut-off
    obtain ⟨n, cs, hcs, η, hη, hsep⟩ := exists_separating_loops e hA' hA hα hβ hlα hlβ hirr hne
      hneα hneβ x₀ (half_pos hρ)
    set χ : ℝ → ℝ := fun r => Real.smoothTransition (1 - 2 * r / η)
    have hχ : ContDiff ℝ ∞ χ :=
      Real.smoothTransition.contDiff.comp
        (contDiff_const.sub ((contDiff_const.mul contDiff_id).div_const _))
    have hχ0 : ∀ r, η / 2 ≤ r → χ r = 0 := fun r hr =>
      Real.smoothTransition.zero_of_nonpos (by
        rw [sub_nonpos, le_div_iff₀ hη]; linarith)
    have hχd0 : ∀ r, η / 2 < r → deriv χ r = 0 := fun r hr => by
      have h : χ =ᶠ[𝓝 r] fun _ => 0 := by
        filter_upwards [Ioi_mem_nhds hr] with s hs using hχ0 s hs.le
      rw [h.deriv_eq, deriv_const]
    obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 η)
      (f := deriv χ) (hχ.continuous_deriv (by simp)).continuousOn
    set R : ℝ → ℝ := fun t => ∑ j, (f (cs j) t - f (cs j) t₀) ^ 2
    set R' : ℝ → ℝ := fun t => ∑ j, 2 * (f (cs j) t - f (cs j) t₀) * D (cs j) t
    have hRc : Continuous R := continuous_finsetSum _ fun j _ =>
      ((hfc (hcs j).1).sub continuous_const).pow 2
    have hR'c : Continuous R' := continuous_finsetSum _ fun j _ =>
      (continuous_const.mul ((hfc (hcs j).1).sub continuous_const)).mul (hDc (hcs j).1)
    have hR0 : ∀ t, 0 ≤ R t := fun t => Finset.sum_nonneg fun j _ => sq_nonneg _
    have hout : ∀ t, t ∉ Ioo a b → η ≤ R t := fun t ht => hsep t (by
      by_contra hlt
      obtain ⟨h1, h2⟩ := abs_lt.1 (not_le.1 hlt)
      exact ht ⟨by linarith, by linarith⟩)
    -- the integrand of a test function
    set I : (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ := fun ψ ψ' t =>
      deriv χ (R t) * R' t * (f c₀ t - ψ (f c₁ t)) + χ (R t) * (D c₀ t - ψ' (f c₁ t) * D c₁ t)
    have hcons : ∀ j, IsFlatPath x₀ x₀
        ((Fin.cons c₀ (Fin.cons c₁ cs) : Fin (n + 2) → ℝ → M) j) :=
      Fin.cases hc₀ (Fin.cases hc₁ hcs)
    have hzero : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → ∫ t, I ψ (deriv ψ) t = 0 := by
      intro ψ hψ
      have hrec : ∀ j : Fin (n + 2), ContDiff ℝ ∞ fun v : Fin (n + 2) → ℍ[ℝ] => (v j).re :=
        fun j => by
          obtain ⟨re, hre⟩ : ∃ re : ℍ[ℝ] →L[ℝ] ℝ, ∀ q, re q = q.re :=
            ⟨LinearMap.toContinuousLinearMap
              { toFun := fun q : ℍ[ℝ] => q.re, map_add' := fun _ _ => rfl,
                map_smul' := fun _ _ => rfl }, fun _ => rfl⟩
          simp only [← hre]
          exact re.contDiff.comp (contDiff_apply ℝ ℍ[ℝ] j)
      set h : (Fin (n + 2) → ℍ[ℝ]) → ℝ := fun v =>
        χ (∑ j, ((v (Fin.succ (Fin.succ j))).re - f (cs j) t₀) ^ 2) *
          ((v 0).re - ψ (v 1).re) with hhdef
      have hh : ContDiff ℝ ∞ h :=
        (hχ.comp (ContDiff.sum fun j _ => ((hrec _).sub contDiff_const).pow 2)).mul
          ((hrec 0).sub (hψ.comp (hrec 1)))
      have hinv : ∀ (g : ℍ[ℝ]) (q : Fin (n + 2) → ℍ[ℝ]), ‖g‖ = 1 →
          h (fun j => g * q j * star g) = h q := fun g q hg => by
        have hn : Quaternion.normSq g = 1 := by
          rw [Quaternion.normSq_eq_norm_mul_self, hg, one_mul]
        rw [Quaternion.normSq_def'] at hn
        have hre : ∀ z : ℍ[ℝ], (g * z * star g).re = z.re := fun z => by
          simp [Quaternion.re_mul]
          linear_combination z.re * hn
        simp only [hhdef, hre]
      refine Eq.trans (integral_congr_ae (ae_of_all _ fun t => ?_))
        (h0 _ x₀ (Fin.cons c₀ (Fin.cons c₁ cs)) h hcons hh hinv)
      set v : Fin (n + 2) → ℍ[ℝ] := fun j => curveTransport e (A t)
        ((Fin.cons c₀ (Fin.cons c₁ cs) : Fin (n + 2) → ℝ → M) j) 1 with hvdef
      set u : Fin (n + 2) → ℍ[ℝ] := fun j => -(curveTransport e (A t)
        ((Fin.cons c₀ (Fin.cons c₁ cs) : Fin (n + 2) → ℝ → M) j) 1 * curveVariation e (A t) (w t)
        ((Fin.cons c₀ (Fin.cons c₁ cs) : Fin (n + 2) → ℝ → M) j) 1) with hudef
      show I ψ (deriv ψ) t = fderiv ℝ h v u
      have hj : ∀ j, HasDerivAt (fun s : ℝ => (v j + s • u j).re) (u j).re 0 := fun j => by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u j).re).const_add (v j).re
      have hline : HasDerivAt (fun s : ℝ => h (v + s • u)) (I ψ (deriv ψ) t) 0 := by
        have h1 : HasDerivAt (fun s : ℝ => ∑ j : Fin n,
            ((v (Fin.succ (Fin.succ j)) + s • u (Fin.succ (Fin.succ j))).re - f (cs j) t₀) ^ 2)
            (R' t) 0 := by
          refine (HasDerivAt.fun_sum fun j _ =>
            ((hj (Fin.succ (Fin.succ j))).sub_const (f (cs j) t₀)).fun_pow 2).congr_deriv ?_
          exact Finset.sum_congr rfl fun j _ => by simp [v, u, f, D]
        have h2 := ((hχ.differentiable (by simp) (R t)).hasDerivAt.comp_of_eq (0 : ℝ) h1
          (by simp [v, R, f])).fun_mul ((hj 0).fun_sub
            ((hψ.differentiable (by simp) (f c₁ t)).hasDerivAt.comp_of_eq (0 : ℝ) (hj 1)
              (by simp [v, f])))
        refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_
        · simp [hhdef]
        · simp [I, v, u, f, D, R]
      have hfd := (hh.differentiable (by simp) v).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
        (((hasDerivAt_id (0 : ℝ)).smul_const u).const_add v) (by simp)
      simp only [Function.comp_def, id, one_smul] at hfd
      exact hline.unique hfd
    -- bounds
    obtain ⟨E, hE0, hE⟩ : ∃ E : (ℝ → M) → ℝ, (∀ c, 0 ≤ E c) ∧ ∀ c, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c →
        ∀ t, |D c t| ≤ E c * Real.exp (-δ * |t|) := by
      have : ∀ c, ∃ E, 0 ≤ E ∧ (ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c →
          ∀ t, |D c t| ≤ E * Real.exp (-δ * |t|)) := fun c => by
        by_cases hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c
        · obtain ⟨K, hK0, hK⟩ := exists_norm_curveVariation_le e hc
          refine ⟨K * |C|, by positivity, fun _ t => ?_⟩
          rw [abs_neg]
          refine (hre_le _).trans ?_
          rw [norm_mul, norm_curveTransport e hc (hA' t), one_mul, mul_assoc]
          exact hK _ _ _ (hA' t) fun a x => (hbound t a x).trans
            (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
        · exact ⟨0, le_rfl, fun h => absurd h hc⟩
      choose E hE using this
      exact ⟨E, fun c => (hE c).1, fun c hc => (hE c).2 hc⟩
    have hexp : Integrable fun t : ℝ => Real.exp (-δ * |t|) := by
      have h1 : IntegrableOn (fun t : ℝ => Real.exp (-δ * |t|)) (Ioi 0) :=
        (integrableOn_exp_mul_Ioi (neg_neg_iff_pos.2 hδ) 0).congr_fun
          (fun t ht => by simp only [abs_of_pos (mem_Ioi.1 ht)]) measurableSet_Ioi
      have h2 : IntegrableOn (fun t : ℝ => Real.exp (-δ * |t|)) (Iic 0) :=
        (integrableOn_exp_mul_Iic hδ 0).congr_fun
          (fun t ht => by simp only [abs_of_nonpos (mem_Iic.1 ht), neg_mul_neg]) measurableSet_Iic
      simpa using h2.union h1
    have hLχ : ∀ t, |deriv χ (R t)| ≤ max L 0 := fun t => by
      rcases le_or_gt (R t) η with h | h
      · exact ((Real.norm_eq_abs _).symm.le.trans (hL _ ⟨hR0 t, h⟩)).trans (le_max_left _ _)
      · rw [hχd0 _ (by linarith), abs_zero]
        exact le_max_right _ _
    set K₀ := ∑ j, 4 * E (cs j)
    have hR'b : ∀ t, |R' t| ≤ K₀ * Real.exp (-δ * |t|) := fun t => by
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul, abs_mul, abs_two, mul_assoc]
      have h₁ := hf1 (hcs j).1 t
      have h₂ := hf1 (hcs j).1 t₀
      have h₃ := abs_sub (f (cs j) t) (f (cs j) t₀)
      refine (mul_le_mul_of_nonneg_left (mul_le_mul (by linarith : _ ≤ (2 : ℝ))
        (hE _ (hcs j).1 t) (abs_nonneg _) two_pos.le) two_pos.le).trans (le_of_eq ?_)
      ring
    have hIc : ∀ {ψ ψ' : ℝ → ℝ}, Continuous ψ → Continuous ψ' → Continuous (I ψ ψ') :=
      fun hψ hψ' => ((((hχ.continuous_deriv (by simp)).comp hRc).mul hR'c).mul
        ((hfc hc₀.1).sub (hψ.comp (hfc hc₁.1)))).add ((hχ.continuous.comp hRc).mul
          ((hDc hc₀.1).sub ((hψ'.comp (hfc hc₁.1)).mul (hDc hc₁.1))))
    -- the limit integrand
    set J := I ψ₀ g
    have hJ : ∀ t, J t = χ (R t) * (D c₀ t - g (f c₁ t) * D c₁ t) := fun t => by
      show I ψ₀ g t = _
      simp only [I]
      rcases em (t ∈ Ioo a b) with ht | ht
      · rw [hψm t (Ioo_subset_Icc_self ht), sub_self, mul_zero, zero_add]
      · rw [hχd0 _ (by linarith [hout t ht]), zero_mul, zero_mul, zero_add]
    have hJc : Continuous J := hIc (continuous_iff_continuousAt.2 fun u => (hψd u).continuousAt) hg
    have hJ0 : ∀ t, t ∉ Ioo a b → J t = 0 := fun t ht => by
      rw [hJ, hχ0 _ (by linarith [hout t ht]), zero_mul]
    have hJi : Integrable J := hJc.integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_Icc (a := a) (b := b)) fun t ht =>
        hJ0 t fun h => ht (Ioo_subset_Icc_self h))
    -- the integral of the limit vanishes
    have hint : ∫ t, J t = 0 := by
      refine abs_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (abs_nonneg _))
      rw [zero_add]
      set B := max L 0 * K₀ * 2 + E c₁
      set N := ∫ t, Real.exp (-δ * |t|)
      have hN : 0 ≤ N := integral_nonneg fun t => (Real.exp_pos _).le
      have hK₀ : 0 ≤ K₀ := Finset.sum_nonneg fun j _ => by linarith [hE0 (cs j)]
      have hB : 0 ≤ B := by have := hE0 c₁; positivity
      set ε' := ε / (B * N + 1)
      have hε' : 0 < ε' := by positivity
      obtain ⟨ψ, hψ, hψb⟩ := exists_smooth_approx hg (hf1 hc₁.1 t₀) (f c₀ t₀) hε'
      have hdiff : ∀ t, |J t - I ψ (deriv ψ) t| ≤ ε' * B * Real.exp (-δ * |t|) := fun t => by
        obtain ⟨h1, h2⟩ := hψb _ (hf1 hc₁.1 t)
        have heq : J t - I ψ (deriv ψ) t = deriv χ (R t) * R' t * (ψ (f c₁ t) - ψ₀ (f c₁ t)) +
            χ (R t) * ((deriv ψ (f c₁ t) - g (f c₁ t)) * D c₁ t) := by
          show I ψ₀ g t - _ = _
          simp only [I]
          ring
        have hχ1 : |χ (R t)| ≤ 1 := by
          rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
          exact Real.smoothTransition.le_one _
        rw [heq]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_mul, abs_mul]
        have hp := mul_le_mul (mul_le_mul (hLχ t) (hR'b t) (abs_nonneg _) (le_max_right _ _)) h1
          (abs_nonneg _) (by positivity)
        have hq := mul_le_mul hχ1 (mul_le_mul h2 (hE _ hc₁.1 t) (abs_nonneg _) hε'.le)
          (by positivity) zero_le_one
        simp only [B]
        linarith
      have hIi : Integrable (I ψ (deriv ψ)) := by
        have h := hJi.sub ((hexp.const_mul (ε' * B)).mono'
          ((hJc.sub (hIc hψ.continuous (hψ.continuous_deriv (by simp)))).aestronglyMeasurable)
          (ae_of_all _ fun t => hdiff t))
        simpa using h
      have h := norm_integral_le_of_norm_le (f := fun t => J t - I ψ (deriv ψ) t)
        (hexp.const_mul (ε' * B)) (ae_of_all _ hdiff)
      rw [integral_sub hJi hIi, hzero ψ hψ, sub_zero, integral_const_mul, Real.norm_eq_abs] at h
      refine h.trans ?_
      rw [mul_assoc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    -- its sign
    set s := Q t₀ * V c₁ t₀
    have hsgn : ∀ t ∈ Icc a b, 0 < s * (D c₀ t - g (f c₁ t) * D c₁ t) := fun t ht => by
      obtain ⟨h1, h2⟩ := hin t ht
      rw [hgm t ht]
      have hV := hV0 t ht
      have : s * (D c₀ t - V c₀ t / V c₁ t * D c₁ t) =
          Q t * Q t₀ * (V c₁ t * V c₁ t₀) / V c₁ t ^ 2 := by
        simp only [s, Q]
        field_simp
      rw [this]
      exact div_pos (mul_pos h2 h1) (sq_pos_of_ne_zero hV)
    have hpos : 0 < ∫ t, s * J t := by
      refine integral_pos_of_integrable_nonneg_nonzero (x := t₀) (continuous_const.mul hJc)
        (hJi.const_mul s) (fun t => ?_) ?_
      · show 0 ≤ s * J t
        rcases em (t ∈ Ioo a b) with ht | ht
        · rw [hJ, mul_left_comm]
          exact mul_nonneg (Real.smoothTransition.nonneg _) (hsgn t (Ioo_subset_Icc_self ht)).le
        · rw [hJ0 t ht, mul_zero]
      · show s * J t₀ ≠ 0
        rw [hJ, mul_left_comm, show χ (R t₀) = 1 by
          simp [χ, R, Real.smoothTransition.one_of_one_le]]
        rw [one_mul]
        exact (hsgn t₀ hab).ne'
    rw [integral_const_mul, hint, mul_zero] at hpos
    exact lt_irrefl _ hpos
  -- conclusion
  set r := D c₁ t₀ / V c₁ t₀
  have hb : IsConnection (w t₀ - r • formVelocity A t₀) := fun a =>
    ⟨(hw' t₀ a).1.sub ((contDiff_const_smul r).comp_contMDiff (hv' t₀ a).1), fun x => by
      simp [(hw' t₀ a).2 x, (hv' t₀ a).2 x]⟩
  have hloop : ∀ c, IsFlatPath x₀ x₀ c →
      (curveTransport e (A t₀) c 1 *
        curveVariation e (A t₀) (w t₀ - r • formVelocity A t₀) c 1).re = 0 := fun c hc => by
    rw [curveVariation_sub_smul e hc.1 (hA' t₀) (hw' t₀) (hv' t₀), mul_sub, mul_smul_comm]
    have h := key c hc
    simp only [D, V, r, Quaternion.re_sub, Quaternion.re_smul, smul_eq_mul, neg_div_neg_eq,
      neg_mul_neg] at h hV₁ ⊢
    rw [sub_eq_zero, div_mul_eq_mul_div, eq_div_iff (neg_ne_zero.1 hV₁), h, mul_comm]
  -- loops at other base points have the real parts of loops at `x₀`
  have hall : ∀ y c, IsFlatPath y y c → (curveTransport e (A t₀) c 1 *
      curveVariation e (A t₀) (w t₀ - r • formVelocity A t₀) c 1).re = 0 := fun y c hc => by
    obtain ⟨p, hp⟩ := exists_isFlatPath e x₀ y
    obtain ⟨u, hu, huT⟩ := IsFlatPath.exists_trans e hp hc
    obtain ⟨v, hv, hvT⟩ := IsFlatPath.exists_trans e hu hp.symm
    have heq : ∀ B : Form M, IsConnection B →
        (curveTransport e B v 1).re = (curveTransport e B c 1).re := fun B hB => by
      rw [(hvT B B hB hB).1, (huT B B hB hB).1, (IsFlatPath.symm_transport e hp hB hB).1]
      have hn : Quaternion.normSq (curveTransport e B p 1) = 1 := by
        rw [Quaternion.normSq_eq_norm_mul_self, norm_curveTransport e hp.1 hB, one_mul]
      rw [Quaternion.normSq_def'] at hn
      simp [Quaternion.re_mul]
      linear_combination (curveTransport e B c 1).re * hn
    set b := w t₀ - r • formVelocity A t₀
    have h1 := hasDerivAt_re_curveTransport_line e hc.1 (hA' t₀) hb
    have h2 := hasDerivAt_re_curveTransport_line e hv.1 (hA' t₀) hb
    have h3 := h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun s =>
      (heq _ ((hA' t₀).add (hb.smul s))).symm))
    rw [hloop v hv, neg_zero, neg_eq_zero] at h3
    exact h3
  obtain ⟨ξ, hξ, hξre, hξb⟩ := exists_covDeriv_eq_of_re_mul_eq_zero e (hA' t₀) hirr hb hall
  exact ⟨r, ξ, hξ, hξre, by rw [hξb, add_sub_cancel]⟩

end FarTopology.InstantonClosed
