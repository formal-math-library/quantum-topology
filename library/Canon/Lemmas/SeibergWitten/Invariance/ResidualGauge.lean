/-
The gauge transformations which keep the one-forms co-closed.
-/
import Canon.Lemmas.Manifold.FrameHodge.Betti
import Canon.Lemmas.Manifold.WeakFrameBilinear
import Mathlib.Analysis.Complex.Circle

/-!
# The residual gauge group

A smooth map `γ` to the circle changes a one-form by twice `Im (conj γ dγ)`.  Those for which
this form is harmonic are a group: the constants, extended by a lattice which is found by the
harmonic coordinates of the forms.

## Main definitions and results

* `SeibergWitten.gaugeForm`: the form `Im (conj γ dγ)` in a frame.
* `SeibergWitten.residualGauge`: the group.
* `SeibergWitten.residualShift`: the translations of the harmonic coordinates.
* `SeibergWitten.finite_range_residualShift_inter_closedBall`: they are locally finite.
* `SeibergWitten.exists_eq_exp_of_residualShift_eq_zero`: only the constants do not translate.
-/

open Set Filter MeasureTheory Module Manifold
open Manifold.FrameHodge
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The components `Im (conj γ (e i γ))` of the form `-i γ⁻¹ dγ` of a map to the circle. -/
def gaugeForm (e : Fin 3 → (x : M) → TangentSpace I x) (γ : M → ℂ) (x : M) (i : Fin 3) : ℝ :=
  (conj (γ x) * frameDeriv e i γ x).im

theorem gaugeForm_one : gaugeForm e (fun _ : M => (1 : ℂ)) = 0 := by
  funext x i
  simp [gaugeForm, Manifold.frameDeriv_fun_const]

/-- The forms of products are sums. -/
theorem gaugeForm_mul {γ δ : M → ℂ} (hγ : MDifferentiable I 𝓘(ℝ, ℂ) γ)
    (hδ : MDifferentiable I 𝓘(ℝ, ℂ) δ) (hγ1 : ∀ x, ‖γ x‖ = 1) (hδ1 : ∀ x, ‖δ x‖ = 1) :
    gaugeForm e (fun x => γ x * δ x) = gaugeForm e γ + gaugeForm e δ := by
  funext x i
  have hc : ∀ z : ℂ, ‖z‖ = 1 → conj z * z = 1 := fun z hz => by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hz]
    norm_num
  simp only [gaugeForm, Manifold.frameDeriv_fun_mul e i (hγ x) (hδ x), Pi.add_apply,
    ← Complex.add_im, map_mul]
  congr 1
  calc conj (γ x) * conj (δ x) * (γ x * frameDeriv e i δ x + frameDeriv e i γ x * δ x)
      = (conj (γ x) * γ x) * (conj (δ x) * frameDeriv e i δ x)
          + (conj (δ x) * δ x) * (conj (γ x) * frameDeriv e i γ x) := by ring
    _ = _ := by rw [hc _ (hγ1 x), hc _ (hδ1 x)]; ring

/-- The form of the conjugate is the opposite one. -/
theorem gaugeForm_conj {γ : M → ℂ} (hγ : MDifferentiable I 𝓘(ℝ, ℂ) γ) :
    gaugeForm e (fun x => conj (γ x)) = -gaugeForm e γ := by
  funext x i
  have h : frameDeriv e i (fun y => conj (γ y)) x = conj (frameDeriv e i γ x) :=
    Manifold.frameDeriv_clm_apply e i (Complex.conjCLE : ℂ →L[ℝ] ℂ) (hγ x)
  simp only [gaugeForm, h, Pi.neg_apply, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- A map to the circle differentiates to `i` times its form times itself. -/
theorem frameDeriv_eq_gaugeForm {γ : M → ℂ} (hγ : MDifferentiable I 𝓘(ℝ, ℂ) γ)
    (h1 : ∀ x, ‖γ x‖ = 1) (x : M) (i : Fin 3) :
    frameDeriv e i γ x = Complex.I * gaugeForm e γ x i * γ x := by
  have hc : ∀ y, conj (γ y) * γ y = 1 := fun y => by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, h1]
    norm_num
  have hd : frameDeriv e i (fun y => conj (γ y)) x = conj (frameDeriv e i γ x) :=
    Manifold.frameDeriv_clm_apply e i (Complex.conjCLE : ℂ →L[ℝ] ℂ) (hγ x)
  have h := Manifold.frameDeriv_fun_mul e i (p := fun y => conj (γ y)) (q := γ)
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).mdifferentiableAt.comp x (hγ x)) (hγ x)
  rw [show (fun y => conj (γ y) * γ y) = fun _ => (1 : ℂ) from funext hc,
    Manifold.frameDeriv_fun_const, hd] at h
  have hre : (conj (γ x) * frameDeriv e i γ x).re = 0 := by
    have := congrArg Complex.re h
    simp [Complex.mul_re] at this ⊢
    linarith
  have hI : conj (γ x) * frameDeriv e i γ x = Complex.I * gaugeForm e γ x i :=
    Complex.ext (by simp [hre]) (by simp [gaugeForm])
  rw [← hI, mul_comm, ← mul_assoc, mul_comm (γ x), hc, one_mul]

/-- The form is `2 π` times the angular form. -/
theorem angularForm_eq_gaugeForm (γ : M → ℂ) (x : M) (i : Fin 3) :
    angularForm I γ x (fun _ => e i x) = (2 * Real.pi)⁻¹ * gaugeForm e γ x i :=
  angularForm_apply_frame γ i x

variable [IsManifold I ∞ M]

/-- **The residual gauge group**: smooth maps to the circle with harmonic form. -/
def residualGauge (he : IsLocalFrameOn I E ∞ e univ) : Subgroup (M → Circle) where
  carrier := {g | ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun x => (g x : ℂ)) ∧
    gaugeForm e (fun x => (g x : ℂ)) ∈ harmonicForms he}
  one_mem' := ⟨by simpa using contMDiff_const, by simp [gaugeForm_one]⟩
  mul_mem' {g g'} hg hg' := by
    have e1 : (fun x => ((g * g') x : ℂ)) = fun x => (g x : ℂ) * g' x := by simp
    refine ⟨e1 ▸ contMDiff_bilin (ContinuousLinearMap.mul ℝ ℂ) hg.1 hg'.1, ?_⟩
    rw [e1, gaugeForm_mul (hg.1.mdifferentiable (by simp)) (hg'.1.mdifferentiable (by simp))
      (fun x => Circle.norm_coe _) (fun x => Circle.norm_coe _)]
    exact add_mem hg.2 hg'.2
  inv_mem' {g} hg := by
    have e1 : (fun x => ((g⁻¹) x : ℂ)) = fun x => conj (g x : ℂ) := by
      funext x
      rw [Pi.inv_apply, Circle.coe_inv_eq_conj]
    refine ⟨e1 ▸ Complex.conjCLE.contDiff.comp_contMDiff hg.1, ?_⟩
    rw [e1, gaugeForm_conj (hg.1.mdifferentiable (by simp))]
    exact neg_mem hg.2

/-- The translation of the coordinates along `h` by an element of the residual group. -/
def residualShift [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [MeasurableSpace M]
    [BorelSpace M] {n : ℕ} (e : Fin 3 → (x : M) → TangentSpace I x) (h : Fin n → M → Fin 3 → ℝ)
    (γ : M → ℂ) (k : Fin n) : ℝ :=
  2 * ∫ x, ∑ i, gaugeForm e γ x i * h k x i ∂frameVolume e

/-- A constant of modulus one is in the group. -/
theorem const_mem_residualGauge (he : IsLocalFrameOn I E ∞ e univ) (c : Circle) :
    (fun _ : M => c) ∈ residualGauge he :=
  ⟨contMDiff_const, by
    have : gaugeForm e (fun _ : M => (c : ℂ)) = 0 := by
      funext x i
      simp [gaugeForm, Manifold.frameDeriv_fun_const]
    rw [this]
    exact zero_mem _⟩

section Closed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {n : ℕ} {h : Fin n → M → Fin 3 → ℝ}
  (hexp : ∀ b ∈ harmonicForms he,
    b = ∑ k, (∫ x, ∑ i, b x i * h k x i ∂frameVolume e) • h k)

include hexp

omit [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
/-- The form of an element is given by its translation. -/
theorem gaugeForm_eq_sum_residualShift {g : M → Circle} (hg : g ∈ residualGauge he) (x : M)
    (i : Fin 3) :
    gaugeForm e (fun x => (g x : ℂ)) x i =
      ∑ k, 2⁻¹ * residualShift e h (fun x => (g x : ℂ)) k * h k x i := by
  have := congrFun (congrFun (hexp _ hg.2) x) i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
  refine this.trans (Finset.sum_congr rfl fun k _ => ?_)
  simp [residualShift]

/-- **The translations are locally finite.** -/
theorem finite_range_residualShift_inter_closedBall (hh : ∀ k, h k ∈ harmonicForms he)
    (horth : ∀ k l, ∫ x, ∑ i, h k x i * h l x i ∂frameVolume e = if k = l then (1 : ℝ) else 0)
    (R : ℝ) :
    (range (fun g : residualGauge he => residualShift e h fun x => ((g : M → Circle) x : ℂ)) ∩
      Metric.closedBall 0 R).Finite := by
  have hpos : (0 : ℝ) < 4 * Real.pi := by positivity
  refine ((finite_angular_inter_closedBall he hh horth hexp (R / (4 * Real.pi))).image
    fun l => (4 * Real.pi) • l).subset ?_
  rintro _ ⟨⟨g, rfl⟩, hR⟩
  set v := residualShift e h fun x => ((g : M → Circle) x : ℂ) with hv
  refine ⟨(4 * Real.pi)⁻¹ • v, ⟨⟨_, g.2.1, fun x => Circle.norm_coe _, fun x i => ?_⟩, ?_⟩, ?_⟩
  · rw [angularForm_eq_gaugeForm, gaugeForm_eq_sum_residualShift hexp g.2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, hv]
    field_simp
    ring
  · rw [Metric.mem_closedBall, dist_zero_right] at hR ⊢
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hpos.le, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hR (inv_nonneg.2 hpos.le)
  · exact smul_inv_smul₀ hpos.ne' v

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [CompactSpace M] in
omit hexp in
/-- A map to the circle without form is constant on a connected manifold. -/
theorem exists_eq_exp_of_gaugeForm_eq_zero [ConnectedSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) {g : M → Circle}
    (hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => (g x : ℂ))
    (h0 : gaugeForm e (fun x => (g x : ℂ)) = 0) :
    ∃ θ : ℝ, ∀ x, g x = Circle.exp θ := by
  have hF : angularForm I (fun x => (g x : ℂ)) = 0 := by
    funext x
    refine form_ext_frame he fun v => ?_
    have hv : (fun i => e (v i) x) = fun _ => e (v 0) x := by
      funext i
      rw [Subsingleton.elim i 0]
    rw [hv, angularForm_eq_gaugeForm, h0]
    simp
  obtain ⟨x₀⟩ : Nonempty M := inferInstance
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective (g x₀)
  refine ⟨θ, fun x => ?_⟩
  rw [hθ]
  exact Subtype.ext ((isLocallyConstant_of_angularForm_eq_zero hg (fun x => Circle.norm_coe _)
    hF).apply_eq_of_isPreconnected isPreconnected_univ (mem_univ x) (mem_univ x₀))

omit [T2Space M] [CompactSpace M] in
/-- **Only the constants do not translate.** -/
theorem exists_eq_exp_of_residualShift_eq_zero [ConnectedSpace M] {g : residualGauge he}
    (h0 : residualShift e h (fun x => ((g : M → Circle) x : ℂ)) = 0) :
    ∃ θ : ℝ, ∀ x, (g : M → Circle) x = Circle.exp θ :=
  exists_eq_exp_of_gaugeForm_eq_zero he g.2.1 <| funext fun x => funext fun i => by
    rw [gaugeForm_eq_sum_residualShift hexp g.2, h0]
    simp

end Closed

end SeibergWitten
