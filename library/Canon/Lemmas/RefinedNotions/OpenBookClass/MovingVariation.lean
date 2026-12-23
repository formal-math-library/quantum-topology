/-
Lemmas only: the variations of a disc that moves one point.
-/
import Canon.Lemmas.FloerAnalysis.NICE.RegularModelInterior
import Canon.Lemmas.FloerAnalysis.NICE.RegularModelEnds
import Canon.Lemmas.FloerAnalysis.TR.NearbySections
import Canon.Lemmas.Links2.HalfStrip
import Canon.Lemmas.RefinedNotions.OpenBookClass.SlotVariation
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Analytic
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.InjectiveDeriv

/-!
# Variations of a disc with one moving point

A holomorphic disc in the symmetric product moves one point along an immersed disc of the surface
and keeps the others, on their curves.  The moving point is varied by translations along the time of
the strip, the time being a complex number, and the others in their charts.

## Main results

* `RefinedNotions.OpenBookClass.exists_isSlotVariation_const`: the variations of a constant point.
* `RefinedNotions.OpenBookClass.isSlotVariation_translates`: those of the moving point.
* `RefinedNotions.OpenBookClass.exists_isVariationFamily_moving`: those of the disc.
-/

open Set Metric Filter Complex
open HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.NICE
open SymmetricProductSpace (mk_eq_mk_iff)
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {ca cb : Fin d → Circle → S}

/-- **The variations of a constant point** on two curves. -/
theorem exists_isSlotVariation_const (hca : IsCurveFamily ca) (hcb : IsCurveFamily cb)
    {k l : Fin d} {c : S} (ha : c ∈ range (ca k)) (hb : c ∈ range (cb l)) :
    ∃ w, IsSlotVariation (range (ca k)) (range (cb l)) c c (fun _ => c) w := by
  obtain ⟨sa, hsa⟩ := ha
  obtain ⟨sb, hsb⟩ := hb
  obtain ⟨τ, hτ, hb⟩ := exists_tangent_curve (hcb.contMDiff l)
    (hcb.velocity_ne_zero _ sb) (IsManifold.chart_mem_maximalAtlas c)
    (by rw [hsb]; exact mem_chart_source ℂ c)
  obtain ⟨α, hα, ha⟩ := exists_tangent_curve (hca.contMDiff k) (hca.velocity_ne_zero _ sa)
    (IsManifold.chart_mem_maximalAtlas c) (by rw [hsa]; exact mem_chart_source ℂ c)
  obtain ⟨θ, hθ, ρ, hρ⟩ := exists_angle hα hτ
  set ν : ℂ → ℂ := fun ζ => cexp (I * θ * ζ) * τ with hν
  have hν0 : ∀ ζ, ν ζ ≠ 0 := fun ζ => mul_ne_zero (Complex.exp_ne_zero _) hτ
  set w : ℂ → ℂ → S := fun ζ s =>
    variationSlot (fun _ : Fin 1 => c) (fun _ => θ) (fun _ => τ) ζ 0 s with hw
  have hder : ∀ ζ, HasDerivAt (fun s => chartAt ℂ c (w ζ s)) (ν ζ) 0 := fun ζ => by
    have h1 : HasDerivAt (fun s : ℂ => chartAt ℂ c c + s * ν ζ) (ν ζ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (ν ζ)).const_add (chartAt ℂ c c)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [h1.continuousAt.preimage_mem_nhds ((chartAt ℂ c).open_target.mem_nhds
      (by simp))] with s hs
    exact (chartAt ℂ c).right_inv hs
  have hend : ∀ l, IsSlotEnd (fun _ => c) w c l := fun l =>
    ⟨tendsto_const_nhds, ‖τ‖, Eventually.of_forall fun q => by
      have h1 := norm_exp_angle_le hθ.1 hθ.2 (planePoint q)
      rw [show (planePoint q).im = q.2 by simp [planePoint]] at h1
      rw [((hder (planePoint q)).hasFDerivAt.restrictScalars ℝ).fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun s => ?_
      have h2 : ‖ν (planePoint q)‖ ≤ ‖τ‖ * (1 + Real.exp (-(π * q.2))) := by
        rw [hν]
        simp only [norm_mul]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      simpa [mul_comm] using mul_le_mul_of_nonneg_right h2 (norm_nonneg s)⟩
  refine ⟨w,
    { holomorphic := fun ζ _ => contMDiffAt_variationSlot (fun _ : Fin 1 => c) (fun _ => θ)
        (fun _ => τ) 0 analyticAt_fst analyticAt_snd rfl
      value := fun ζ _ => variationSlot_zero _ _ _ _ _
      deriv_ne_zero := fun ζ _ => (hder ζ).deriv ▸ hν0 ζ
      edge := fun q hq hq' => ⟨univ, univ_mem, fun q' => ν (planePoint q'), ?_, fun _ _ =>
        mem_chart_source ℂ c, contDiffOn_const, fun q' _ => hder _, fun s => ?_⟩
      top := hend _
      bottom := hend _ }⟩
  · have h1 : ContDiff ℝ ∞ planePoint :=
      (Complex.ofRealCLM.contDiff.comp contDiff_fst).add
        ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)
    have h2 : ContDiff ℂ ∞ ν := (contDiff_const.mul contDiff_id).cexp.mul contDiff_const
    exact ((h2.restrict_scalars ℝ).comp h1).contDiffOn
  · have hre : q.1 = 0 ∨ q.1 = 1 := by
      by_contra hne
      push Not at hne
      exact hq' ⟨⟨lt_of_le_of_ne hq.1.1 (Ne.symm hne.1), lt_of_le_of_ne hq.1.2 hne.2⟩, trivial⟩
    rcases hre with h0 | h0
    · obtain ⟨γ, h1, h2, h3, h4⟩ := hb (s * Real.exp (-(θ * q.2)))
      refine ⟨γ, h1.trans hsb, h3, h4.congr_deriv ?_, Eventually.of_forall fun ε =>
        ⟨fun _ => h2 ε, fun h => absurd (h0.symm.trans h) zero_ne_one⟩⟩
      have hpt : I * θ * planePoint q = ((-(θ * q.2) : ℝ) : ℂ) := by
        simp [planePoint, h0]
        linear_combination (θ : ℂ) * q.2 * I_sq
      rw [hν]
      simp only [hpt, ← Complex.ofReal_exp]
      push_cast
      ring
    · obtain ⟨γ, h1, h2, h3, h4⟩ := ha (s * Real.exp (-(θ * q.2)) * ρ)
      refine ⟨γ, h1.trans hsa, h3, h4.congr_deriv ?_, Eventually.of_forall fun ε =>
        ⟨fun h => absurd (h.symm.trans h0) zero_ne_one, fun _ => h2 ε⟩⟩
      have hpt : I * θ * planePoint q = ((-(θ * q.2) : ℝ) : ℂ) + I * θ := by
        simp [planePoint, h0]
        linear_combination (θ : ℂ) * q.2 * I_sq
      rw [hν]
      simp only [hpt, Complex.exp_add, ← Complex.ofReal_exp, mul_assoc, hρ]
      push_cast
      ring

/-- The point of the plane with given coordinates is an affine function of them. -/
theorem hasFDerivAt_planePoint (q : ℝ × ℝ) :
    HasFDerivAt planePoint (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ) q :=
  Complex.equivRealProdCLM.symm.hasFDerivAt.congr_of_eventuallyEq
    (Eventually.of_forall fun a => (Complex.equivRealProdCLM_symm_apply a).symm)

/-- **The variations of the moving point**: the translates of an immersed disc. -/
theorem isSlotVariation_translates {A B : Set S} {x y : S} {v : ℂ → S}
    (hol : ∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) v z)
    (himm : ∀ z ∈ ball (0 : ℂ) 1, ∃ U ∈ 𝓝 z, InjOn v U)
    (hright : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → v z ∈ A)
    (hleft : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → v z ∈ B)
    (hsm : ∀ q ∈ strip, ∃ N ∈ 𝓝[strip] q,
      (∀ q' ∈ N, v (stripMap (planePoint q')) ∈ (chartAt ℂ (v (stripMap (planePoint q)))).source) ∧
      ContDiffOn ℝ ∞ (fun q' => chartAt ℂ (v (stripMap (planePoint q)))
        (v (stripMap (planePoint q')))) N)
    (htop : Tendsto (fun q => v (stripMap (planePoint q)))
      (comap Prod.snd atTop ⊓ 𝓟 openStrip) (𝓝 y))
    (htop' : ∃ b : ℝ, ∀ᶠ q in comap Prod.snd atTop ⊓ 𝓟 openStrip,
      ‖fderiv ℝ (fun q' => chartAt ℂ y (v (stripMap (planePoint q')))) q‖ ≤ b)
    (hbot : Tendsto (fun q => v (stripMap (planePoint q)))
      (comap Prod.snd atBot ⊓ 𝓟 openStrip) (𝓝 x))
    (hbot' : ∃ b : ℝ, ∀ᶠ q in comap Prod.snd atBot ⊓ 𝓟 openStrip,
      ‖fderiv ℝ (fun q' => chartAt ℂ x (v (stripMap (planePoint q')))) q‖ ≤ b) :
    IsSlotVariation A B x y (fun ζ => v (stripMap ζ)) fun ζ s => v (stripMap (ζ + s * I)) := by
  set U : ℂ → S := fun ζ => v (stripMap ζ) with hU
  set O := re ⁻¹' Ioo (0 : ℝ) 1
  have hO : IsOpen O := isOpen_Ioo.preimage Complex.continuous_re
  have hball : ∀ ζ ∈ O, stripMap ζ ∈ ball (0 : ℂ) 1 := fun ζ hζ =>
    mem_ball_zero_iff.2 (norm_stripMap_lt hζ.1 hζ.2)
  have hsd : ∀ ζ ∈ O, DifferentiableAt ℂ stripMap ζ := fun ζ hζ =>
    (hasDerivAt_stripMap (exp_pi_I_mul_add_I_ne_zero hζ.1.le hζ.2.le)).differentiableAt
  have hUo : ∀ ζ ∈ O, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω U ζ := fun ζ hζ =>
    (StableMappingClass.Moduli.contMDiffOn_omega_of_mdifferentiableOn hO fun ζ hζ =>
      ((hol _ (hball ζ hζ)).comp ζ (hsd ζ hζ).mdifferentiableAt).mdifferentiableWithinAt)
        |>.contMDiffAt (hO.mem_nhds hζ)
  -- the disc read in a chart
  have hchart : ∀ (p : S) ζ, ζ ∈ O → U ζ ∈ (chartAt ℂ p).source →
      DifferentiableAt ℂ (fun η => chartAt ℂ p (U η)) ζ := fun p ζ hζ hp =>
    mdifferentiableAt_iff_differentiableAt.1 (((contMDiffAt_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (n := ω) p) hp).mdifferentiableAt (by simp)).comp ζ
        ((hUo ζ hζ).mdifferentiableAt (by simp)))
  have htrans : ∀ (p : S) ζ, ζ ∈ O → U ζ ∈ (chartAt ℂ p).source →
      HasDerivAt (fun s => chartAt ℂ p (U (ζ + s * I)))
        (deriv (fun η => chartAt ℂ p (U η)) ζ * I) 0 := fun p ζ hζ hp => by
    have h1 : HasDerivAt (fun s : ℂ => ζ + s * I) I 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).mul_const I).const_add ζ
    exact HasDerivAt.comp_of_eq (h₂ := fun η => chartAt ℂ p (U η)) (0 : ℂ)
      (hchart p ζ hζ hp).hasDerivAt h1 (by simp)
  have hne : ∀ ζ ∈ O, deriv (fun η => chartAt ℂ (U ζ) (U η)) ζ ≠ 0 := by
    intro ζ hζ
    obtain ⟨V, hV, hi⟩ := himm _ (hball ζ hζ)
    obtain ⟨P, hP, hPo, hζP⟩ := _root_.eventually_nhds_iff.1 ((hO.eventually_mem hζ).and
      (((hsd ζ hζ).continuousAt.eventually_mem hV).and ((hUo ζ hζ).continuousAt.eventually_mem
        ((chartAt ℂ (U ζ)).open_source.mem_nhds (mem_chart_source ℂ _)))))
    exact StableMappingClass.Moduli.deriv_ne_zero_of_injOn hPo
      (fun η hη => (hchart _ η (hP η hη).1 (hP η hη).2.2).differentiableWithinAt)
      (fun η hη η' hη' h => Published2.Links.HalfStrip.injOn_stripMap (S := O)
        (fun _ h => Ioo_subset_Icc_self h) (hP η hη).1 (hP η' hη').1
          (hi (hP η hη).2.1 (hP η' hη').2.1
            ((chartAt ℂ (U ζ)).injOn (hP η hη).2.2 (hP η' hη').2.2 h))) hζP
  -- the velocity near an end
  have hend : ∀ {p : S} {l : Filter (ℝ × ℝ)}, l ≤ 𝓟 openStrip →
      Tendsto (fun q => U (planePoint q)) l (𝓝 p) →
      (∃ b : ℝ, ∀ᶠ q in l, ‖fderiv ℝ (fun q' => chartAt ℂ p (U (planePoint q'))) q‖ ≤ b) →
      IsSlotEnd U (fun ζ s => U (ζ + s * I)) p l := by
    rintro p l hl ht ⟨b, hb⟩
    refine ⟨ht, |b|, ?_⟩
    filter_upwards [hl (mem_principal_self _), hb,
      ht ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p))] with q hq hqb hqs
    have hζ : planePoint q ∈ O := by simpa [O, planePoint] using hq.1
    have h1 := (hchart p _ hζ hqs).hasDerivAt
    have h2 : HasFDerivAt (fun q' => chartAt ℂ p (U (planePoint q'))) _ q :=
      HasFDerivAt.comp (g := fun η => chartAt ℂ p (U η)) q
        (h1.hasFDerivAt.restrictScalars ℝ) (hasFDerivAt_planePoint q)
    have h3 : ‖deriv (fun η => chartAt ℂ p (U η)) (planePoint q)‖ ≤ |b| := by
      have h4 := (ContinuousLinearMap.le_opNorm (fderiv ℝ (fun q' => chartAt ℂ p
        (U (planePoint q'))) q) (1, 0)).trans (mul_le_mul_of_nonneg_right hqb (norm_nonneg _))
      rw [h2.fderiv] at h4
      refine le_trans ?_ ((h4.trans_eq ?_).trans (le_abs_self b))
      · simp [Complex.equivRealProdCLM_symm_apply]
      · simp [Prod.norm_def]
    rw [((htrans p _ hζ hqs).hasFDerivAt.restrictScalars ℝ).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun s => ?_
    have h5 : 1 ≤ 1 + Real.exp (-(π * q.2)) := le_add_of_nonneg_right (Real.exp_pos _).le
    have h6 : |b| ≤ |b| * (1 + Real.exp (-(π * q.2))) := le_mul_of_one_le_right (abs_nonneg b) h5
    simpa [mul_comm] using mul_le_mul_of_nonneg_right (h3.trans h6) (norm_nonneg s)
  refine
    { holomorphic := fun ζ hζ => ?_
      value := fun ζ hζ => ?_
      deriv_ne_zero := fun ζ hζ => ?_
      edge := fun q hq hq' => ?_
      top := hend inf_le_right htop htop'
      bottom := hend inf_le_right hbot hbot' }
  · refine ContMDiffAt.comp (g := U) (f := fun a : ℂ × ℂ => a.1 + a.2 * I) (ζ, (0 : ℂ)) ?_
      (contMDiffAt_iff_contDiffAt.2 (by fun_prop))
    simpa using hUo ζ hζ
  · show U (ζ + 0 * I) = U ζ
    rw [zero_mul, add_zero]
  · rw [(htrans (U ζ) ζ hζ (mem_chart_source ℂ _)).deriv]
    exact mul_ne_zero (hne ζ hζ) I_ne_zero
  · obtain ⟨N, hN, hNs, hNd⟩ := hsm q hq
    obtain ⟨O', hO', hqO, hON⟩ := mem_nhdsWithin.1 hN
    set φ := chartAt ℂ (U (planePoint q))
    set P := strip ∩ O'
    have hqP : q ∈ P := ⟨hq, hqO⟩
    have hPN : P ⊆ N := fun q' h => hON ⟨h.2, h.1⟩
    set G : ℝ × ℝ → ℂ := fun q' => φ (U (planePoint q'))
    have hG : ContDiffOn ℝ ∞ G P := hNd.mono hPN
    have hPu : UniqueDiffOn ℝ P :=
      ((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ).inter hO'
    refine ⟨P, inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hO'.mem_nhds hqO)),
      fun q' => fderivWithin ℝ G P q' (0, 1), (hG.fderivWithin hPu (by simp)).clm_apply
        contDiffOn_const, fun q' h => hNs q' (hPN h), hG, fun q' h => ?_, fun s => ?_⟩
    · have hζ : planePoint q' ∈ O := by simpa [O, planePoint] using h.2.1
      have h1 := (hchart _ _ hζ (hNs q' (hPN h.1))).hasDerivAt
      have h2 : HasFDerivAt G _ q' := HasFDerivAt.comp (g := fun η => φ (U η)) q'
        (h1.hasFDerivAt.restrictScalars ℝ) (hasFDerivAt_planePoint q')
      have h3 : P ∈ 𝓝 q' := inter_mem (mem_of_superset
        ((isOpen_Ioo.prod isOpen_univ).mem_nhds h.2)
        fun a ha => ⟨Ioo_subset_Icc_self ha.1, trivial⟩) (hO'.mem_nhds h.1.2)
      refine (htrans _ _ hζ (hNs q' (hPN h.1))).congr_deriv ?_
      beta_reduce
      rw [fderivWithin_of_mem_nhds h3, h2.fderiv]
      simp [Complex.equivRealProdCLM_symm_apply, mul_comm]
    · -- the disc moves along the edge
      set c : ℝ → ℝ × ℝ := fun ε => (q.1, q.2 + ε * s) with hc
      have hc0 : c 0 = q := by simp [hc]
      have hcd : HasDerivAt c (0, s) 0 := (hasDerivAt_const _ _).prodMk
        (by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const s).const_add q.2)
      have hcP : c ⁻¹' P ∈ 𝓝 (0 : ℝ) := by
        filter_upwards [hcd.continuousAt.preimage_mem_nhds (hO'.mem_nhds (hc0 ▸ hqO))] with ε hε
        exact ⟨⟨hq.1, trivial⟩, hε⟩
      have hfd : HasDerivAt (fun ε => G (c ε)) (s * fderivWithin ℝ G P q (0, 1)) 0 := by
        have h1 := (hG.differentiableOn (by simp) q hqP).hasFDerivWithinAt
        rw [← hc0] at h1
        have h2 := (h1.comp_hasDerivWithinAt (0 : ℝ) (hcd.hasDerivWithinAt (s := c ⁻¹' P))
          fun _ h => h).hasDerivAt hcP
        refine h2.congr_deriv ?_
        rw [hc0, show ((0 : ℝ), s) = s • ((0 : ℝ), (1 : ℝ)) by simp, map_smul]
        exact Complex.real_smul
      have hγ : (fun ε => U (planePoint (c ε))) =ᶠ[𝓝 0] fun ε => φ.symm (G (c ε)) := by
        filter_upwards [hcP] with ε hε using (φ.left_inv (hNs _ (hPN hε))).symm
      have hγd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun ε => φ.symm (G (c ε))) 0 :=
        (((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (n := ∞)).contMDiffAt
          (φ.open_target.mem_nhds (by
            rw [hc0]
            exact φ.map_source (hNs q (hPN hqP))))).mdifferentiableAt (by simp)).comp (0 : ℝ)
          hfd.differentiableAt.mdifferentiableAt
      refine ⟨fun ε => U (planePoint (c ε)), congrArg (fun q => U (planePoint q)) hc0,
        hγd.congr_of_eventuallyEq hγ, hfd, Eventually.of_forall fun ε => ⟨fun h => ?_, fun h => ?_⟩⟩
      · have h1 : (planePoint (c ε)).re = 0 := by simpa [planePoint, hc] using h
        exact hleft _ (norm_stripMap_of_re_eq_zero h1) (re_stripMap_neg_of_re_eq_zero h1).le
      · have h1 : (planePoint (c ε)).re = 1 := by simpa [planePoint, hc] using h
        exact hright _ (norm_stripMap_of_re_eq_one h1) (re_stripMap_pos_of_re_eq_one h1).le

variable [Nonempty S] {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
  {g : ℝ × ℝ → Fin d → S}

/-- Near a tuple of distinct points each of them is a holomorphic function of the unordered
tuple. -/
theorem exists_slot_function {p : Fin d → S} (hp : Function.Injective p) (k : Fin d) :
    ∃ F : (Fin d → ℂ) → ℂ, AnalyticAt ℂ F (extChartAt 𝓘(ℝ, Fin d → ℂ)
        (SymmetricProductSpace.mk p) (SymmetricProductSpace.mk p)) ∧
      ∀ᶠ p' in 𝓝 p, chartAt ℂ (p k) (p' k) = F (extChartAt 𝓘(ℝ, Fin d → ℂ)
        (SymmetricProductSpace.mk p) (SymmetricProductSpace.mk p')) := by
  obtain ⟨F, U, W, hU, hpU, hW, hpW, hF, hFe⟩ :=
    MultiplicityPositive.exists_analyticAt_entry (p₀ := p) (k₀ := k) rfl fun j hj => hp hj
  refine ⟨F, hF, ?_⟩
  filter_upwards [SymmetricProductSpace.mk.continuous.continuousAt.preimage_mem_nhds
    (hW.mem_nhds hpW), (continuous_apply k).continuousAt.preimage_mem_nhds (hU.mem_nhds hpU)]
    with p' h1 h2
  exact (hFe p' h1 k h2).symm

/-- The points of a smooth strip of unordered tuples are smooth where they are distinct. -/
theorem exists_contDiffOn_slot
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ (stripForm u) strip)
    (hg : ContinuousOn g strip) (hug : ∀ q ∈ strip, stripForm u q = SymmetricProductSpace.mk (g q))
    {q : ℝ × ℝ} (hq : q ∈ strip) (hinj : Function.Injective (g q)) (k : Fin d) :
    ∃ N ∈ 𝓝[strip] q, (∀ q' ∈ N, g q' k ∈ (chartAt ℂ (g q k)).source) ∧
      ContDiffOn ℝ ∞ (fun q' => chartAt ℂ (g q k) (g q' k)) N := by
  obtain ⟨F, hF, hFe⟩ := exists_slot_function hinj k
  set X := SymmetricProductSpace.mk (g q)
  set E := extChartAt 𝓘(ℝ, Fin d → ℂ) X
  have huc : ContinuousWithinAt (stripForm u) strip q := hu.continuousOn q hq
  have hX : stripForm u q = X := hug q hq
  have hev : ∀ᶠ q' in 𝓝[strip] q, q' ∈ strip ∧ g q' k ∈ (chartAt ℂ (g q k)).source ∧
      chartAt ℂ (g q k) (g q' k) = F (E (stripForm u q')) ∧ stripForm u q' ∈ E.source ∧
      AnalyticAt ℂ F (E (stripForm u q')) := by
    refine eventually_mem_nhdsWithin.and (((continuous_apply k).continuousAt.comp_continuousWithinAt
      (hg q hq) |>.eventually_mem ((chartAt ℂ (g q k)).open_source.mem_nhds
        (mem_chart_source ℂ _))).and (Eventually.and ?_ (Eventually.and ?_ ?_)))
    · filter_upwards [(hg q hq).eventually hFe, self_mem_nhdsWithin] with q' h1 h2
      rw [h1, hug q' h2]
    · exact huc.eventually_mem (hX ▸ extChartAt_source_mem_nhds X)
    · have h1 : ContinuousWithinAt (fun q' => E (stripForm u q')) strip q :=
        ContinuousAt.comp_continuousWithinAt (hX ▸ continuousAt_extChartAt X) huc
      exact h1.eventually (by beta_reduce; rw [hX]; exact hF.eventually_analyticAt)
  refine ⟨_, hev, fun q' h => h.2.1, fun q' h => ?_⟩
  have h1 : ContDiffWithinAt ℝ ∞ (fun q' => E (stripForm u q')) strip q' :=
    contMDiffWithinAt_iff_contDiffWithinAt.1 ((contMDiffAt_extChartAt' (n := ∞) (by
      simpa [E] using h.2.2.2.1)).comp_contMDiffWithinAt q' (hu q' h.1))
  exact ((((h.2.2.2.2.contDiffAt (n := ∞)).restrict_scalars ℝ).comp_contDiffWithinAt q' h1).mono
    fun q'' h => h.1).congr (fun q'' h => h.2.2.1) h.2.2.1

/-- Near an end at which the points are distinct their velocities are bounded when that of the
unordered tuple is. -/
theorem exists_slot_bound
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ (stripForm u) strip)
    (hg : ContinuousOn g strip) (hug : ∀ q ∈ strip, stripForm u q = SymmetricProductSpace.mk (g q))
    {p : Fin d → S} (hp : Function.Injective p) {l : Filter (ℝ × ℝ)} (hl : l ≤ 𝓟 openStrip)
    (ht : Tendsto g l (𝓝 p)) (hB : ∃ B : ℝ, ∀ᶠ q in l, ‖fderiv ℝ (fun q' =>
      extChartAt 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace.mk p) (stripForm u q')) q‖ ≤ B)
    (k : Fin d) :
    ∃ B : ℝ, ∀ᶠ q in l, ‖fderiv ℝ (fun q' => chartAt ℂ (p k) (g q' k)) q‖ ≤ B := by
  obtain ⟨F, hF, hFe⟩ := exists_slot_function hp k
  obtain ⟨B, hB⟩ := hB
  set X := SymmetricProductSpace.mk p
  set E := extChartAt 𝓘(ℝ, Fin d → ℂ) X
  have hmk : Tendsto (fun q => SymmetricProductSpace.mk (g q)) l (𝓝 X) :=
    (SymmetricProductSpace.mk.continuous.tendsto p).comp ht
  have hFd : ∀ᶠ e in 𝓝 (E X), DifferentiableAt ℝ F e ∧ ‖fderiv ℝ F e‖ ≤ ‖fderiv ℝ F (E X)‖ + 1 := by
    have h1 : ContDiffAt ℝ 2 F (E X) := hF.contDiffAt.restrict_scalars ℝ
    filter_upwards [h1.eventually (by simp), (h1.fderiv_right (m := 1) (by norm_num)
      |>.continuousAt).norm.eventually_le_const (lt_add_one _)] with e h2 h3
    exact ⟨h2.differentiableAt (by simp), h3⟩
  refine ⟨(‖fderiv ℝ F (E X)‖ + 1) * |B|, ?_⟩
  filter_upwards [hl (mem_principal_self _), hB, ht.eventually hFe.eventually_nhds,
    hmk.eventually ((continuousAt_extChartAt X).eventually hFd),
    hmk.eventually (extChartAt_source_mem_nhds (I := 𝓘(ℝ, Fin d → ℂ)) X)] with q hq h1 h2 h3 h4
  have hn : strip ∈ 𝓝 q := mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hq)
    fun a ha => ⟨Ioo_subset_Icc_self ha.1, trivial⟩
  rw [← hug q (mem_of_mem_nhds hn)] at h3 h4
  have h4 : stripForm u q ∈ E.source := h4
  have h5 : DifferentiableAt ℝ (fun q' => E (stripForm u q')) q :=
    mdifferentiableAt_iff_differentiableAt.1 (((contMDiffAt_extChartAt' (n := ∞) (by
      simpa [E] using h4)).mdifferentiableAt (by simp)).comp q
        ((hu.contMDiffAt hn).mdifferentiableAt (by simp)))
  have h6 : (fun q' => chartAt ℂ (p k) (g q' k)) =ᶠ[𝓝 q] F ∘ fun q' => E (stripForm u q') := by
    filter_upwards [hn, ((hg q (mem_of_mem_nhds hn)).continuousAt hn).eventually h2] with q' h7 h8
    rw [h8, Function.comp_apply, hug q' h7]
  rw [h6.fderiv_eq, fderiv_comp q h3.1 h5]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul h3.2 (h1.trans (le_abs_self B)) (norm_nonneg _) (by positivity))

/-- **The variations of a disc with one moving point.** -/
theorem exists_isVariationFamily_moving (hca : IsCurveFamily ca) (hcb : IsCurveFamily cb)
    {i : Fin d} {c : Fin d → S} {v : ℂ → S} {σ : Equiv.Perm (Fin d)}
    (hc : ∀ k, k ≠ i → c k ∈ range (ca k) ∧ c k ∈ range (cb (σ k)))
    (hvc : ContinuousOn v (closedBall 0 1))
    (hol : ∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) v z)
    (himm : ∀ z ∈ ball (0 : ℂ) 1, ∃ U ∈ 𝓝 z, InjOn v U)
    (hright : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → v z ∈ range (ca i))
    (hleft : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → v z ∈ range (cb (σ i)))
    (hinj : ∀ z ∈ closedBall (0 : ℂ) 1, Function.Injective (Function.update c i (v z)))
    (hu : ∀ z : closedBall (0 : ℂ) 1,
      u z = SymmetricProductSpace.mk (Function.update c i (v z)))
    {x y : SymmetricProductSpace S d}
    (hx : SymmetricProductSpace.mk (Function.update c i (v (-I))) = x)
    (hy : SymmetricProductSpace.mk (Function.update c i (v I)) = y)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u x y) :
    ∃ W : ℂ → (Fin d → ℂ) → SymmetricProductSpace S d,
      IsVariationFamily (torus (range ∘ ca)) (torus (range ∘ cb)) x y u W := by
  subst hx hy
  have hu' := TR.contMDiffOn_stripForm_of_smooth hsm
  set g : ℝ × ℝ → Fin d → S := fun q => Function.update c i (v (stripMap (planePoint q))) with hg
  have hre : ∀ q : ℝ × ℝ, (planePoint q).re = q.1 := fun q => by simp [planePoint]
  have hmem : ∀ q ∈ strip, stripMap (planePoint q) ∈ closedBall (0 : ℂ) 1 := fun q hq =>
    mem_closedBall_zero_iff.2 (norm_stripMap_le ((hre q).symm ▸ hq.1.1) ((hre q).symm ▸ hq.1.2))
  have hup : Continuous fun s : S => Function.update c i s :=
    continuous_const.update i continuous_id
  have hsc : ContinuousOn (fun q => stripMap (planePoint q)) strip := fun q hq =>
    ((hasDerivAt_stripMap (exp_pi_I_mul_add_I_ne_zero ((hre q).symm ▸ hq.1.1)
      ((hre q).symm ▸ hq.1.2))).continuousAt.comp
        (hasFDerivAt_planePoint q).continuousAt).continuousWithinAt
  have hgc : ContinuousOn g strip := hup.comp_continuousOn (hvc.comp hsc hmem)
  have hug : ∀ q ∈ strip, stripForm u q = SymmetricProductSpace.mk (g q) := fun q hq =>
    (dif_pos (hmem q hq)).trans (hu ⟨_, hmem q hq⟩)
  -- the two ends
  have hlim : ∀ {l : Filter (ℝ × ℝ)} {z₀ : ℂ}, z₀ ∈ closedBall (0 : ℂ) 1 → l ≤ 𝓟 openStrip →
      Tendsto (fun q => stripMap (planePoint q)) l (𝓝 z₀) →
      Tendsto g l (𝓝 (Function.update c i (v z₀))) := fun {l z₀} hz₀ hl ht =>
    (hup.tendsto (v z₀)).comp ((hvc z₀ hz₀).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨ht, by
      filter_upwards [hl (mem_principal_self _)] with q hq
      exact hmem q ⟨Ioo_subset_Icc_self hq.1, trivial⟩⟩))
  have him : ∀ a : Filter ℝ, Tendsto planePoint (comap Prod.snd a ⊓ 𝓟 openStrip) (comap im a) :=
    fun a => tendsto_comap_iff.2 ((tendsto_comap.mono_left inf_le_left).congr fun q => by
      simp [planePoint])
  have htop := hlim (by simp) inf_le_right
    (Published2.Links.HalfStrip.tendsto_stripMap.comp (him atTop))
  have hbot := hlim (z₀ := -I) (by simp) inf_le_right (l := comap Prod.snd atBot ⊓ 𝓟 openStrip) (by
    have h1 : Tendsto (fun q => 1 - planePoint q) (comap Prod.snd atBot ⊓ 𝓟 openStrip)
        (comap im atTop) := tendsto_comap_iff.2 ((tendsto_neg_atBot_atTop.comp
      (tendsto_comap.mono_left inf_le_left)).congr fun q => by simp [planePoint])
    refine (Published2.Links.HalfStrip.tendsto_stripMap.comp h1).neg.congr fun q => ?_
    simp [Published2.Links.HalfStrip.stripMap_one_sub])
  have hIm : I ∈ closedBall (0 : ℂ) 1 := by simp
  have hnI : -I ∈ closedBall (0 : ℂ) 1 := by simp
  have hgi : ∀ q, g q i = v (stripMap (planePoint q)) := fun q => Function.update_self _ _ _
  have hslot : ∀ k, ∃ w, IsSlotVariation (range (ca k)) (range (cb (σ k)))
      (Function.update c i (v (-I)) k) (Function.update c i (v I) k)
      (fun ζ => Function.update c i (v (stripMap ζ)) k) w := by
    intro k
    rcases eq_or_ne k i with rfl | hk
    · have h1 := exists_slot_bound hu' hgc hug (hinj _ hIm) inf_le_right htop
        (exists_bound_top hends).2 k
      have h2 := exists_slot_bound hu' hgc hug (hinj _ hnI) inf_le_right hbot
        (exists_bound_bottom hends).2 k
      simp only [Function.update_self, hgi] at h1 h2 ⊢
      refine ⟨_, isSlotVariation_translates hol himm hright hleft (fun q hq => ?_) ?_ h1 ?_ h2⟩
      · simpa only [hgi] using exists_contDiffOn_slot hu' hgc hug hq (hinj _ (hmem q hq)) k
      · simpa [hg] using (tendsto_pi_nhds.1 htop) k
      · simpa [hg] using (tendsto_pi_nhds.1 hbot) k
    · simp only [Function.update_of_ne hk]
      exact exists_isSlotVariation_const hca hcb (hc k hk).1 (hc k hk).2
  choose w hw using hslot
  exact ⟨_, isVariationFamily_mk (A := range ∘ ca) (B := range ∘ cb) hw hug fun ζ hζ =>
    hinj _ (mem_closedBall_zero_iff.2 (norm_stripMap_lt hζ.1 hζ.2).le)⟩

end RefinedNotions.OpenBookClass

end
