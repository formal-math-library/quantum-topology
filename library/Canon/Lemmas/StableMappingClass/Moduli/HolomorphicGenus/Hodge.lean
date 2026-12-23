/-
Every closed real form is, up to an exact one, the real part of a unique holomorphic form.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.HolomorphicForms
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.RealForms
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Holomorphic and closed real forms

A holomorphic form is locally `∂` of twice the real part of a primitive, so it is a closed real
form.  It is exact only if it is zero, by Stokes.  When `∂̄ u = σ` can be solved for every `σ`
orthogonal to the holomorphic forms, every closed real form differs from a holomorphic one by an
exact one: subtract the orthogonal projection, solve, and note that the imaginary part of the
solution has a holomorphic, hence vanishing, differential.

## Main results

* `StableMappingClass.Moduli.holomorphicOneForms_le_realClosedForms`
* `StableMappingClass.Moduli.eq_zero_of_del_mem_holomorphicOneForms`
* `StableMappingClass.Moduli.exists_eq_holomorphic_add_del`
-/

open Complex Filter Module RiemannSurface Set Topology
open scoped ComplexConjugate Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- A smooth real function is a smooth function in every chart. -/
theorem isSmoothFunction_ofReal {H : X → ℝ} (hH : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ H) :
    IsSmoothFunction fun x => (H x : ℂ) := fun e z hz =>
  (ofRealCLM.contDiff.contDiffAt.comp z
    (contDiffAt_chartReading isOpen_univ hH.contMDiffOn e.2 hz (mem_univ _)).1).contDiffWithinAt

/-- A function smooth in every chart is smooth. -/
theorem contMDiff_of_isSmoothFunction {u : X → ℂ} (hu : IsSmoothFunction u) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ u := fun x => by
  let e : atlas ℂ X := ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩
  have h : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ((u ∘ e.1.symm) ∘ e.1) x :=
    (((hu e).contDiffAt (e.1.open_target.mem_nhds (e.1.map_source (mem_chart_source ℂ x))))
      |>.contMDiffAt).comp x (contMDiffOn_chart.contMDiffAt
        ((chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x)))
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x)] with y hy
  show u y = u (e.1.symm (e.1 y))
  rw [show e.1.symm (e.1 y) = y from e.1.left_inv hy]

/-- Holomorphic forms are closed real forms. -/
theorem holomorphicOneForms_le_realClosedForms {θ : atlas ℂ X → ℂ → ℂ}
    (hθ : θ ∈ holomorphicOneForms X) : θ ∈ realClosedForms X := by
  refine ⟨fun e => (hθ e e).2.1, fun x => ?_⟩
  let e : atlas ℂ X := ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩
  have hxe : x ∈ e.1.source := mem_chart_source ℂ x
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 e.1.open_target _ (e.1.map_source hxe)
  obtain ⟨G, hG⟩ := ((hθ e e).1.mono hball).isExactOn_ball
  let W : Set X := e.1.source ∩ e.1 ⁻¹' Metric.ball (e.1 x) r
  let F : X → ℝ := fun y => 2 * (G (e.1 y)).re
  have hW : IsOpen W := e.1.isOpen_inter_preimage Metric.isOpen_ball
  have hGd : DifferentiableOn ℂ G (Metric.ball (e.1 x) r) := fun w hw =>
    (hG w hw).differentiableAt.differentiableWithinAt
  have hF : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ F W := fun y hy => by
    have h : ContDiffAt ℝ ∞ (fun w => 2 * (G w).re) (e.1 y) := contDiffAt_const.mul
      (reCLM.contDiff.contDiffAt.comp (e.1 y) (((hGd.contDiffOn Metric.isOpen_ball (n := ∞))
        |>.contDiffAt (Metric.isOpen_ball.mem_nhds hy.2)).restrict_scalars ℝ))
    exact (h.contMDiffAt.comp y (contMDiffOn_chart.contMDiffAt
      (e.1.open_source.mem_nhds hy.1))).contMDiffWithinAt
  refine ⟨W, F, ⟨hxe, Metric.mem_ball_self hr⟩, hW, hF, fun e' z hz hzW => ?_⟩
  have hz' : z ∈ (e'.1.symm ≫ₕ e.1).source := by
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      mem_inter_iff, mem_preimage]
    exact ⟨hz, hzW.1⟩
  rw [wirtinger_chartReading_change hW hF e.2 e'.2 hz' hzW, (hθ e e').2.2 z hz']
  congr 1
  set w := (e'.1.symm ≫ₕ e.1) z with hw
  have hwball : w ∈ Metric.ball (e.1 x) r := hzW.2
  have hev : chartReading F e.1 =ᶠ[𝓝 w] fun v => G v + conj (G v) := by
    filter_upwards [e.1.open_target.mem_nhds (hball hwball)] with v hv
    show ((2 * (G (e.1 (e.1.symm v))).re : ℝ) : ℂ) = _
    rw [e.1.right_inv hv, add_conj]
  have hd : DifferentiableAt ℝ G w := (hG w hwball).differentiableAt.restrictScalars ℝ
  have hdc : DifferentiableAt ℝ (fun v => conj (G v)) w := conjCLE.differentiableAt.comp w hd
  rw [(wirtinger_congr hev).1, (wirtinger_add hd hdc).1,
    (wirtinger_conj hd).1, (wirtinger_of_differentiableAt (hG w hwball).differentiableAt).1,
    (wirtinger_of_differentiableAt (hG w hwball).differentiableAt).2, map_zero, add_zero,
    (hG w hwball).deriv]

/-- The conjugate of a closed real form is a smooth form of type `(0, 1)`. -/
theorem conj_mem_zeroOneForms {a : atlas ℂ X → ℂ → ℂ} (ha : a ∈ realClosedForms X) :
    (fun e z => conj (a e z)) ∈ zeroOneForms X := fun e e' => by
  refine ⟨fun z hz => ?_, fun z hz => by simp [ha.1 e hz], fun z hz => by
    simp [realClosedForms_change ha e e' hz]⟩
  obtain ⟨W, F, hxW, hF⟩ := ha.2 (e.1.symm z)
  have hS : IsOpen (e.1.target ∩ e.1.symm ⁻¹' W) := e.1.isOpen_inter_preimage_symm hF.isOpen
  have hsm : ContDiffOn ℝ ∞ (chartReading F e.1) (e.1.target ∩ e.1.symm ⁻¹' W) := fun w hw =>
    (ofRealCLM.contDiff.contDiffAt.comp w
      (contDiffAt_chartReading hF.isOpen hF.contMDiffOn e.2 hw.1 hw.2).1).contDiffWithinAt
  have h : ContDiffAt ℝ ∞ (a e) z := by
    refine ((contDiffOn_wirtinger hS hsm).1.contDiffAt (hS.mem_nhds ⟨hz, hxW⟩))
      |>.congr_of_eventuallyEq ?_
    filter_upwards [hS.mem_nhds ⟨hz, hxW⟩] with w hw
    exact hF.eq_wirtinger e w hw.1 hw.2
  exact (conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp z h).contDiffWithinAt

/-- For a real function the conjugate of `∂` is `∂̄`. -/
theorem dbar_ofReal {H : X → ℝ} (hH : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ H) :
    dbar (fun x => (H x : ℂ)) = fun e z => conj (del (fun x => (H x : ℂ)) e z) := by
  funext e z
  by_cases hz : z ∈ e.1.target
  · have h := (wirtinger_conj ((isSmoothFunction_ofReal hH).differentiableAt e hz)).2
    simp only [Function.comp_def, conj_ofReal] at h
    simp only [dbar, del, indicator_of_mem hz, Function.comp_def]
    exact h
  · simp [dbar, del, indicator_of_notMem hz]

/-- If `i ∂K` is a closed real form then `∂K` is holomorphic. -/
theorem del_mem_holomorphicOneForms_of_I_smul_mem {K : X → ℝ}
    (hK : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ K) {d : atlas ℂ X → ℂ → ℂ} (hd : d ∈ realClosedForms X)
    (hdK : d = Complex.I • del fun x => (K x : ℂ)) :
    (del fun x => (K x : ℂ)) ∈ holomorphicOneForms X := fun e e' => by
  refine ⟨fun z hz => ?_, fun z hz => indicator_of_notMem hz _, fun z hz =>
    (dbar_transition (isSmoothFunction_ofReal hK) e e' hz).1⟩
  obtain ⟨W, L, hxW, hL⟩ := hd.2 (e.1.symm z)
  set S := e.1.target ∩ e.1.symm ⁻¹' W
  have hS : IsOpen S := e.1.isOpen_inter_preimage_symm hL.isOpen
  set g : ℂ → ℂ := fun w => chartReading L e.1 w + Complex.I * chartReading K e.1 w
  have hgd : ∀ w ∈ S, DifferentiableAt ℂ g w ∧
      del (fun x => (K x : ℂ)) e w = deriv g w / (2 * Complex.I) := fun w hw => by
    have hL' := (contDiffAt_chartReading hL.isOpen hL.contMDiffOn e.2 hw.1 hw.2).2
    have hK' := (contDiffAt_chartReading isOpen_univ hK.contMDiffOn e.2 hw.1 (mem_univ _)).2
    have hLK : wirtinger (chartReading L e.1) w =
        Complex.I * wirtinger (chartReading K e.1) w := by
      rw [← hL.eq_wirtinger e w hw.1 hw.2, hdK]
      simp only [Pi.smul_apply, smul_eq_mul, del, indicator_of_mem hw.1]
      rfl
    have hbL : wirtingerBar (chartReading L e.1) w = conj (wirtinger (chartReading L e.1) w) := by
      simpa only [conj_ofReal] using (wirtinger_conj hL').2
    have hbK : wirtingerBar (chartReading K e.1) w = conj (wirtinger (chartReading K e.1) w) := by
      simpa only [conj_ofReal] using (wirtinger_conj hK').2
    have h0 : wirtingerBar g w = 0 := by
      rw [(wirtinger_add hL' (hK'.const_mul _)).2, (wirtinger_const_mul _ hK').2, hbL, hbK, hLK,
        map_mul, conj_I]
      ring
    have hgw : DifferentiableAt ℂ g w :=
      differentiableAt_of_wirtingerBar_eq_zero (hL'.add (hK'.const_mul _)) h0
    refine ⟨hgw, ?_⟩
    rw [← (wirtinger_of_differentiableAt hgw).1,
      show wirtinger g w = wirtinger
        (fun v => chartReading L e.1 v + Complex.I * chartReading K e.1 v) w from rfl,
      (wirtinger_add hL' (hK'.const_mul _)).1,
      (wirtinger_const_mul _ hK').1, hLK, ← two_mul, ← mul_assoc,
      mul_div_cancel_left₀ _ (by simp [Complex.I_ne_zero])]
    exact indicator_of_mem hw.1 _
  have hderiv : DifferentiableOn ℂ (deriv g) S :=
    DifferentiableOn.deriv (fun w hw => (hgd w hw).1.differentiableWithinAt) hS
  refine (((hderiv.div_const (2 * Complex.I)).differentiableAt
    (hS.mem_nhds ⟨hz, hxW⟩)).congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [hS.mem_nhds ⟨hz, hxW⟩] with w hw
  exact (hgd w hw).2

variable [CompactSpace X]

/-- **An exact holomorphic form is zero.** -/
theorem eq_zero_of_del_mem_holomorphicOneForms {H : X → ℝ}
    (hH : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ H)
    (h : (del fun x => (H x : ℂ)) ∈ holomorphicOneForms X) : (del fun x => (H x : ℂ)) = 0 := by
  refine eq_zero_of_formPairing_conj_eq_zero h ?_
  rw [← dbar_ofReal hH]
  exact formPairing_dbar_eq_zero (isSmoothFunction_ofReal hH) h

/-- The pairing of `conj a` with holomorphic forms, as a linear functional. -/
def conjPairing {a : atlas ℂ X → ℂ → ℂ} (ha : a ∈ realClosedForms X) :
    holomorphicOneForms X →ₗ[ℂ] ℂ where
  toFun θ₀ := formPairing (fun e z => conj (a e z)) θ₀.1
  map_add' θ₀ θ₀' := by
    rw [formPairing, formPairing, formPairing, ← integralForm_add
      (isDensity_zeroOne_mul (conj_mem_zeroOneForms ha) θ₀.2)
      (isDensity_zeroOne_mul (conj_mem_zeroOneForms ha) θ₀'.2)]
    congr 1
    funext e z
    simp only [Submodule.coe_add, Pi.add_apply, mul_add]
  map_smul' c θ₀ := by
    rw [formPairing, formPairing, RingHom.id_apply, smul_eq_mul, ← integralForm_smul]
    congr 1
    funext e z
    simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
    ring

/-- The pairing is additive in the closed real form. -/
theorem conjPairing_add {a b : atlas ℂ X → ℂ → ℂ} (ha : a ∈ realClosedForms X)
    (hb : b ∈ realClosedForms X) :
    conjPairing ((realClosedForms X).add_mem ha hb) = conjPairing ha + conjPairing hb := by
  ext θ₀
  simp only [LinearMap.add_apply, conjPairing, LinearMap.coe_mk, AddHom.coe_mk]
  rw [formPairing, formPairing, formPairing, ← integralForm_add
    (isDensity_zeroOne_mul (conj_mem_zeroOneForms ha) θ₀.2)
    (isDensity_zeroOne_mul (conj_mem_zeroOneForms hb) θ₀.2)]
  congr 1
  funext e z
  simp only [Pi.add_apply, map_add, add_mul]

variable (X) in
/-- The holomorphic form whose conjugate pairs as a functional, as a real linear map. -/
def formToDual : holomorphicOneForms X →ₗ[ℝ] holomorphicOneForms X →ₗ[ℂ] ℂ where
  toFun η := conjPairing (holomorphicOneForms_le_realClosedForms η.2)
  map_add' η η' := conjPairing_add (holomorphicOneForms_le_realClosedForms η.2)
    (holomorphicOneForms_le_realClosedForms η'.2)
  map_smul' r η := by
    ext θ₀
    simp only [LinearMap.smul_apply, RingHom.id_apply, conjPairing, LinearMap.coe_mk,
      AddHom.coe_mk, Complex.real_smul, formPairing]
    rw [← integralForm_smul]
    congr 1
    funext e z
    simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, Complex.real_smul, map_mul,
      conj_ofReal, mul_assoc, smul_eq_mul]

/-- Every functional on the holomorphic forms is the pairing with a conjugate. -/
theorem formToDual_surjective : Function.Surjective (formToDual X) := by
  have hfin : Module.Finite ℝ (holomorphicOneForms X) := Module.Finite.trans ℂ _
  have hfin' : Module.Finite ℝ (holomorphicOneForms X →ₗ[ℂ] ℂ) := Module.Finite.trans ℂ _
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 ?_
  · rw [finrank_real_of_complex, finrank_real_of_complex, Subspace.dual_finrank_eq]
  · refine (injective_iff_map_eq_zero _).2 fun η hη => Subtype.ext ?_
    exact eq_zero_of_formPairing_conj_eq_zero η.2 (LinearMap.congr_fun hη η)

/-- **A closed real form is a holomorphic form plus an exact form**, given solvability of `∂̄`
against the holomorphic forms. -/
theorem exists_eq_holomorphic_add_del
    (hsolve : ∀ σ ∈ zeroOneForms X, (∀ θ₀ ∈ holomorphicOneForms X, formPairing σ θ₀ = 0) →
      ∃ v, IsSmoothFunction v ∧ dbar v = σ)
    {a : atlas ℂ X → ℂ → ℂ} (ha : a ∈ realClosedForms X) :
    ∃ η ∈ holomorphicOneForms X, ∃ H : X → ℝ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ H ∧
      a = η + del fun x => (H x : ℂ) := by
  obtain ⟨η, hη⟩ := formToDual_surjective (conjPairing ha)
  have hηc := holomorphicOneForms_le_realClosedForms η.2
  have hd : a - η.1 ∈ realClosedForms X := sub_mem ha hηc
  obtain ⟨v, hv, hdv⟩ := hsolve _ (conj_mem_zeroOneForms hd) fun θ₀ hθ₀ => by
    have h := LinearMap.congr_fun (conjPairing_add hd hηc) ⟨θ₀, hθ₀⟩
    have h2 := LinearMap.congr_fun hη ⟨θ₀, hθ₀⟩
    simp only [LinearMap.add_apply, formToDual, LinearMap.coe_mk, AddHom.coe_mk, conjPairing,
      sub_add_cancel] at h h2
    linear_combination -h + -h2
  have hvR := contMDiff_of_isSmoothFunction hv
  let H : X → ℝ := fun x => (v x).re
  let K : X → ℝ := fun x => -(v x).im
  have hH : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ H := fun x =>
    (reCLM.contDiff.contDiffAt.contMDiffAt).comp x (hvR x)
  have hK : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ K := fun x =>
    ((imCLM.contDiff.neg).contDiffAt.contMDiffAt).comp x (hvR x)
  have hHs := isSmoothFunction_ofReal hH
  have hKs := isSmoothFunction_ofReal hK
  have hIK : IsSmoothFunction fun x => Complex.I * (K x : ℂ) :=
    (isSmoothFunction_const Complex.I).mul hKs
  have hsplit : (fun x => conj (v x)) =
      (fun x => (H x : ℂ)) + fun x => Complex.I * (K x : ℂ) := by
    funext x
    apply Complex.ext <;> simp [H, K]
  have hkey : a - η.1 =
      (del fun x => (H x : ℂ)) + Complex.I • del fun x => (K x : ℂ) := by
    rw [← (dbar_const_mul Complex.I hKs).2, ← (dbar_add hHs hIK).2, ← hsplit]
    funext e z
    by_cases hz : z ∈ e.1.target
    · have h1 := (wirtinger_conj (hv.differentiableAt e hz)).1
      have h2 := congrFun (congrFun hdv e) z
      simp only [dbar, indicator_of_mem hz] at h2
      simp only [del, indicator_of_mem hz, Function.comp_def] at h1 ⊢
      rw [h1, show wirtingerBar (fun w => v (e.1.symm w)) z = _ from h2, conj_conj]
    · simp [del, indicator_of_notMem hz, hd.1 e hz]
  have hd' : a - η.1 - (del fun x => (H x : ℂ)) ∈ realClosedForms X :=
    sub_mem hd (del_mem_realClosedForms hH)
  have hK0 := eq_zero_of_del_mem_holomorphicOneForms hK
    (del_mem_holomorphicOneForms_of_I_smul_mem hK hd' (by rw [hkey, add_sub_cancel_left]))
  refine ⟨η, η.2, H, hH, ?_⟩
  rw [hK0, smul_zero, add_zero] at hkey
  rw [← hkey, add_sub_cancel]

end StableMappingClass.Moduli
