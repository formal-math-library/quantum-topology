/-
Standard flows and their straightenings, with parameters.
-/
import Canon.Lemmas.StableMappingClass.DiscDiffeo.Straightening
import Canon.Lemmas.Analysis.BoundedFlow

/-!
# Families of standard flows

A smooth family of fields of the plane that are `1` outside the square and have continuous
logarithms has a smooth family of flows, and their straightenings form a smooth family.
-/

open Set Filter Topology Function LipschitzFlow
open scoped ContDiff NNReal

namespace StableMappingClass.DiscDiffeo

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]

/-- A smooth field of a finite-dimensional space that differs from a constant by a compactly
supported one is bounded and Lipschitz. -/
theorem exists_lipschitzWith_bound_of_hasCompactSupport {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {v : F → F} (e : F) (hv : ContDiff ℝ ∞ v)
    (hs : HasCompactSupport fun x => v x - e) :
    ∃ K C : ℝ≥0, LipschitzWith K v ∧ ∀ x, ‖v x‖ ≤ C := by
  obtain ⟨K, C, hK, hC⟩ := SmoothFlow.exists_lipschitzWith_bound
    ((hv.sub contDiff_const).of_le (by simp)) hs
  refine ⟨K, C + ‖e‖₊, LipschitzWith.of_dist_le_mul fun x y => ?_, fun x => ?_⟩
  · simpa [dist_eq_norm] using hK.dist_le_mul x y
  · calc ‖v x‖ = ‖(v x - e) + e‖ := by rw [sub_add_cancel]
      _ ≤ ‖v x - e‖ + ‖e‖ := norm_add_le _ _
      _ ≤ C + ‖e‖ := by gcongr; exact hC x
      _ = ((C + ‖e‖₊ : ℝ≥0) : ℝ) := by simp

/-- A smooth family of fields that are horizontal outside the square and have continuous
logarithms has a smooth family of standard flows. -/
theorem exists_family_flow {X : Q × ℂ → ℂ} (hX : ContDiff ℝ ∞ X)
    (hstd : ∀ q, ∀ z : ℂ, 1 ≤ |z.re| ∨ 1 ≤ |z.im| → X (q, z) = 1)
    (hlog : ∀ q, ∃ L : ℂ → ℂ, Continuous L ∧ ∀ z, X (q, z) = Complex.exp (L z)) :
    ∃ Θ : Q → ℝ → ℂ → ℂ, ContDiff ℝ ∞ (fun a : Q × ℝ × ℂ => Θ a.1 a.2.1 a.2.2) ∧
      ∀ q, IsStandardFlow (fun z => X (q, z)) (Θ q) := by
  have hsq : IsCompact (Icc (-1 : ℝ) 1 ×ℂ Icc (-1 : ℝ) 1) := isCompact_Icc.reProdIm isCompact_Icc
  have hout : ∀ q (z : ℂ), z ∉ Icc (-1 : ℝ) 1 ×ℂ Icc (-1 : ℝ) 1 → X (q, z) = 1 := by
    intro q z hz
    apply hstd
    by_contra hc
    push Not at hc
    exact hz ⟨abs_le.1 hc.1.le, abs_le.1 hc.2.le⟩
  have hXq : ∀ q, ContDiff ℝ ∞ fun z => X (q, z) := fun q =>
    hX.comp (contDiff_const.prodMk contDiff_id)
  have hbd : ∀ q, ∃ K C : ℝ≥0, LipschitzWith K (fun z => X (q, z)) ∧ ∀ z, ‖X (q, z)‖ ≤ C := fun q =>
    exists_lipschitzWith_bound_of_hasCompactSupport 1 (hXq q)
      (HasCompactSupport.intro hsq fun z hz => by simp [hout q z hz])
  choose K C hK hC using hbd
  choose Θ hΘ h0 hd hadd using fun q =>
    SmoothFlow.exists_contDiff_flow_of_bounded (hXq q) (hK q) (hC q)
  refine ⟨Θ, ?_, fun q => ⟨hlog q, hstd q, hΘ q, h0 q, hd q, hadd q⟩⟩
  rw [contDiff_iff_contDiffAt]
  rintro ⟨q₀, t₀, z₀⟩
  let ψ : ContDiffBump q₀ := ⟨1, 2, one_pos, one_lt_two⟩
  set v : Q × ℂ → Q × ℂ := fun a => (0, 1 + ψ a.1 • (X a - 1)) with hv
  have hvs : ContDiff ℝ ∞ v := contDiff_const.prodMk
    (contDiff_const.add ((ψ.contDiff.comp contDiff_fst).smul (hX.sub contDiff_const)))
  have hvc : HasCompactSupport fun a => v a - (0, 1) := by
    refine HasCompactSupport.intro (ψ.hasCompactSupport.prod hsq) ?_
    rintro ⟨q, z⟩ ha
    rw [mem_prod, not_and_or] at ha
    rcases ha with h | h
    · simp [hv, image_eq_zero_of_notMem_tsupport h]
    · simp [hv, hout q z h]
  obtain ⟨K', C', hK', hC'⟩ := exists_lipschitzWith_bound_of_hasCompactSupport _ hvs hvc
  obtain ⟨Ψ, hΨ, hΨ0, hΨd, -⟩ := SmoothFlow.exists_contDiff_flow_of_bounded hvs hK' hC'
  have key : ∀ q ∈ Metric.closedBall q₀ 1, ∀ t z, Θ q t z = (Ψ t (q, z)).2 := by
    intro q hq t z
    have hfst : ∀ s, (Ψ s (q, z)).1 = q := by
      intro s
      have := is_const_of_deriv_eq_zero (f := fun s => (Ψ s (q, z)).1)
        (fun r => ((ContinuousLinearMap.fst ℝ Q ℂ).hasFDerivAt.comp_hasDerivAt r
          (hΨd r (q, z))).differentiableAt)
        (fun r => ((ContinuousLinearMap.fst ℝ Q ℂ).hasFDerivAt.comp_hasDerivAt r
          (hΨd r (q, z))).deriv) s 0
      simpa [hΨ0] using this
    have hsol : IsSol (fun _ => fun z => X (q, z)) fun s => (Ψ s (q, z)).2 := fun s => by
      have h1 := (ContinuousLinearMap.snd ℝ Q ℂ).hasFDerivAt.comp_hasDerivAt s (hΨd s (q, z))
      refine h1.congr_deriv ?_
      change (v (Ψ s (q, z))).2 = X (q, (Ψ s (q, z)).2)
      simp only [hv, hfst, ψ.one_of_mem_closedBall hq, one_smul, add_sub_cancel]
      rw [show Ψ s (q, z) = (q, (Ψ s (q, z)).2) from Prod.ext (hfst s) rfl]
    have hsolΘ : IsSol (fun _ => fun z => X (q, z)) fun s => Θ q s z := fun s => hd q s z
    exact congrFun (hsolΘ.eq_of_eq (fun _ => hK q) hsol (s := 0) (by simp [h0, hΨ0])) t
  refine ContDiffAt.congr_of_eventuallyEq (f₁ := fun a : Q × ℝ × ℂ => Θ a.1 a.2.1 a.2.2)
    (f := fun a : Q × ℝ × ℂ => (Ψ a.2.1 (a.1, a.2.2)).2) ?_ ?_
  · exact (contDiff_snd.comp (hΨ.comp
      (contDiff_snd.fst.prodMk (contDiff_fst.prodMk contDiff_snd.snd)))).contDiffAt
  · filter_upwards [continuous_fst.continuousAt.eventually
      (Metric.closedBall_mem_nhds q₀ one_pos)] with a ha
    exact key a.1 ha a.2.1 a.2.2

/-- The straightenings of a smooth family of standard flows form a smooth family. -/
theorem contDiff_straighten {X : Q → ℂ → ℂ} {Θ : Q → ℝ → ℂ → ℂ}
    (hΘ : ContDiff ℝ ∞ fun a : Q × ℝ × ℂ => Θ a.1 a.2.1 a.2.2)
    (h : ∀ q, IsStandardFlow (X q) (Θ q)) :
    ContDiff ℝ ∞ fun a : Q × ℂ => straighten (Θ a.1) a.2 := by
  have hline : ContDiff ℝ ∞ fun y : ℝ => (y : ℂ) * Complex.I :=
    Complex.ofRealCLM.contDiff.mul contDiff_const
  have hchart : ContDiff ℝ ∞ fun a : Q × ℂ => flowChart (Θ a.1) a.2 :=
    hΘ.comp (f := fun a : Q × ℂ => (a.1, a.2.re, -2 + (a.2.im : ℂ) * Complex.I))
      (contDiff_fst.prodMk ((Complex.reCLM.contDiff.comp contDiff_snd).prodMk
        (contDiff_const.add (hline.comp (Complex.imCLM.contDiff.comp contDiff_snd)))))
  obtain ⟨g, hg, hgl, -⟩ := ContDiff.exists_family_inverse hchart
    (fun q => (h q).bijective_flowChart) fun q y => (h q).injective_fderiv_flowChart y
  have hexit : ContDiff ℝ ∞ fun a : Q × ℂ =>
      invFun (flowChart (Θ a.1)) (2 + (a.2.im : ℂ) * Complex.I) := by
    have e : (fun a : Q × ℂ => invFun (flowChart (Θ a.1)) (2 + (a.2.im : ℂ) * Complex.I)) =
        fun a => g (a.1, 2 + (a.2.im : ℂ) * Complex.I) := funext fun a => by
      have := hgl a.1 (invFun (flowChart (Θ a.1)) (2 + (a.2.im : ℂ) * Complex.I))
      simp only [(h a.1).flowChart_invFun] at this
      exact this.symm
    rw [e]
    exact hg.comp (contDiff_fst.prodMk
      (contDiff_const.add (hline.comp (Complex.imCLM.contDiff.comp contDiff_snd))))
  have hre : ContDiff ℝ ∞ fun a : Q × ℂ => a.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have him : ContDiff ℝ ∞ fun a : Q × ℂ => a.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  have hretime : ContDiff ℝ ∞ fun a : Q × ℂ => retime (Θ a.1) a.2 :=
    (Complex.ofRealCLM.contDiff.comp ((hre.add contDiff_const).add
      (((Complex.reCLM.contDiff.comp hexit).sub contDiff_const).mul
        (Real.smoothTransition.contDiff.comp ((hre.add contDiff_const).div_const 4))))).add
      (hline.comp him)
  have hs : ContDiff ℝ ∞ fun a : Q × ℂ => Real.smoothTransition (a.2.re - 1) :=
    Real.smoothTransition.contDiff.comp (hre.sub contDiff_const)
  have hreheight : ContDiff ℝ ∞ fun a : Q × ℂ => reheight (Θ a.1) a.2 :=
    (Complex.ofRealCLM.contDiff.comp hre).add (hline.comp (((contDiff_const.sub hs).mul him).add
      (hs.mul (Complex.imCLM.contDiff.comp hexit))))
  exact hchart.comp (contDiff_fst.prodMk (hreheight.comp (contDiff_fst.prodMk hretime)))

end StableMappingClass.DiscDiffeo
