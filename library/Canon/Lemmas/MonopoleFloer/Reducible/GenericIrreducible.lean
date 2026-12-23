/-
For generic perturbations the irreducible critical points are non-degenerate.
-/
import Canon.Lemmas.MonopoleFloer.Reducible.FixedEquation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Classes
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Gauge
import Canon.Lemmas.SeibergWitten.Invariance.WeakSlice
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.Manifold.FrameHodge.Coclosed
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.Admissible
import Canon.Lemmas.SpectralFlow.RegularScale.Separable

/-!
# Generic irreducible critical points

Let the perturbations of a family fill all directions across the gauge orbits at the irreducible
pairs of a closed three-manifold.  Then for generic parameters all irreducible critical points are
non-degenerate.  Every irreducible pair has a transform in the global gauge of one of countably many
spinors, and in each of these gauges the theorem of Sard and Smale applies.

## Main result

* `MonopoleFloer.exists_isGδ_isNondegenerate_irreducible`: generic perturbations.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open SeibergWitten (direction spinorSMul contMDiff_direction direction_sq_add_sq_add_sq)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}

section Kernel

omit [ConnectedSpace Y]

variable (he u q) in
/-- The kernel of the derivative of the gradient at `x` is tangent to the gauge orbit. -/
def HasGaugeKernel (x : Field Y) : Prop :=
  ∀ h, IsSmoothField h → fieldDerivative (gradient he u q) ![h] x = 0 →
    ∃ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ h = orbitDirection he u x f

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
  (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
include hu hu0 hq

/-- The property does not depend on the gauge. -/
theorem hasGaugeKernel_of_gaugeField {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) {x : Field Y}
    (hx : IsSmoothField x) (h : HasGaugeKernel he u q (gaugeField he u g x)) :
    HasGaugeKernel he u q x := fun k hk hk0 => by
  have hn := contMDiff_direction he u hu hu0
  have h0 : turnField he u g (0 : Field Y) = 0 :=
    Prod.ext rfl (funext fun y => by simp [turnField, spinorSMul])
  obtain ⟨f, hf, hkf⟩ := h (turnField he u g k) (isSmoothField_turnField hn hg hk)
    (by rw [fieldDerivative_gradient_gaugeField hu0 hn hq hg hx hk, hk0, h0])
  refine ⟨f, hf, ?_⟩
  have h1 := congrArg (turnField he u fun y => (g y)⁻¹)
    (hkf.trans (orbitDirection_gaugeField hu0 f))
  have h2 := turnField_inv (he := he) hu0 (inv_mem_gaugeGroup hg)
  simp only [inv_inv] at h2
  rwa [h2, h2] at h1

/-- Irreducible critical points with this property below them are non-degenerate. -/
theorem isNondegenerate_of_hasGaugeKernel {c : BlownUp Y} (hc : IsCriticalPoint he u q c)
    (hr : c.radius ≠ 0) (h : HasGaugeKernel he u q c.blowDown) : IsNondegenerate he u q c := by
  have hn := contMDiff_direction he u hu hu0
  have hx := (isCriticalPoint_iff hc.1 hr).1 hc
  refine (isNondegenerate_iff hn hq.smooth hc hr).2 fun k hk ⟨f, hf, hkf⟩ => h k hk ?_
  have h1 := hx.fieldInner_fieldDerivative_orbitDirection hu hu0 hq hk hf
  rw [← hkf] at h1
  exact eq_zero_of_fieldInner_self he
    (isSmoothField_fieldDerivative (isSmoothMap_gradient hn hq.smooth) hx.smooth hk) h1

end Kernel

section Fixing

omit [ConnectedSpace Y]

variable {χ : Y → ℍ[ℝ]} {x : Field Y}

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y] in
/-- The gauge fixing of the zero pair is the divergence of the one-form. -/
theorem orbitAdjoint_zero (h : Field Y) (y : Y) : orbitAdjoint he u 0 h y =
    1 / 2 * ∑ i, (frameDeriv e i (fun z => h.1 z i) y + frameDivergence he i y * h.1 y i) := by
  simp [orbitAdjoint, spinorSMul]

/-- Every pair has a gauge transform with a co-closed one-form. -/
theorem exists_gaugeField_coclosed (hx : IsSmoothField x) :
    ∃ g ∈ gaugeGroup Y, orbitAdjoint he u 0 (gaugeField he u g x) = 0 := by
  obtain ⟨f, c, hf, -, hfc, hdiv⟩ := SeibergWitten.exists_coclosed_add_gradient he hx.1
  refine ⟨_, exp_mem_gaugeGroup hf (1 / 2), funext fun y => ?_⟩
  have h1 : (orbitPath he u x f (1 / 2)).1 = c := funext fun y => funext fun k => by
    simp [orbitPath, hfc]
  rw [gaugeField_exp hf, orbitAdjoint_zero, h1, hdiv, mul_zero]
  rfl

omit [T2Space Y] in
/-- A constant gauge transformation makes the product with a spinor real. -/
theorem exists_phase (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ χ) (hx : IsSmoothField x)
    (h0 : ∫ y, ⟪χ y, x.2 y⟫ ∂frameVolume e ≠ 0) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ (gaugeField he u (fun _ => z) x).1 = x.1 ∧
      ∫ y, ⟪spinorSMul (direction he u y) Complex.I (χ y), (gaugeField he u (fun _ => z) x).2 y⟫
        ∂frameVolume e = 0 ∧
      ∫ y, ⟪χ y, (gaugeField he u (fun _ => z) x).2 y⟫ ∂frameVolume e ≠ 0 := by
  have hn := contMDiff_direction he u hu hu0
  set a := ∫ y, ⟪χ y, x.2 y⟫ ∂frameVolume e
  set b := ∫ y, ⟪spinorSMul (direction he u y) Complex.I (χ y), x.2 y⟫ ∂frameVolume e
  have hr : (⟨a, -b⟩ : ℂ) ≠ 0 := fun h => h0 (congrArg Complex.re h)
  have i1 : Integrable (fun y => ⟪χ y, x.2 y⟫) (frameVolume e) :=
    integrable_frameVolume he (hχ.continuous.inner hx.2.continuous)
  have i2 : Integrable (fun y => ⟪spinorSMul (direction he u y) Complex.I (χ y), x.2 y⟫)
      (frameVolume e) := integrable_frameVolume he
    ((contMDiff_spinorSMul hn contMDiff_const hχ).continuous.inner hx.2.continuous)
  -- the products with a multiple of the spinor
  have hz (z : ℂ) (y : Y) : (gaugeField he u (fun _ => z) x).2 y =
      z.re • x.2 y + z.im • spinorSMul (direction he u y) Complex.I (x.2 y) := by
    simp [gaugeField, spinorSMul, mul_add, Quaternion.mul_coe_eq_smul, sub_eq_add_neg]
  have h1 (y : Y) : ⟪χ y, spinorSMul (direction he u y) Complex.I (x.2 y)⟫ =
      -⟪spinorSMul (direction he u y) Complex.I (χ y), x.2 y⟫ := by
    rw [← inner_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 y)) Complex.norm_I,
      SeibergWitten.spinorSMul_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 y)),
      Complex.I_mul_I]
    simp [spinorSMul]
  have h2 (z : ℂ) : ∫ y, ⟪χ y, (gaugeField he u (fun _ => z) x).2 y⟫ ∂frameVolume e =
      z.re * a - z.im * b := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub (i1.const_mul _) (i2.const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [hz, inner_add_right, real_inner_smul_right, h1]
    ring
  have h3 (z : ℂ) : ∫ y, ⟪spinorSMul (direction he u y) Complex.I (χ y),
      (gaugeField he u (fun _ => z) x).2 y⟫ ∂frameVolume e = z.re * b + z.im * a := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (i2.const_mul _) (i1.const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [hz, inner_add_right, real_inner_smul_right,
      inner_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 y)) Complex.norm_I]
  set r := ‖(⟨a, -b⟩ : ℂ)‖
  have hr0 : r ≠ 0 := norm_ne_zero_iff.2 hr
  have hr2 : a * a + b * b = r ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_mk, neg_mul_neg]
  refine ⟨(r⁻¹ : ℝ) • ⟨a, -b⟩, ?_, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr0]
  · have h4 (z : ℂ) (k : Fin 3) (y : Y) : frameDeriv e k (fun _ => z) y = 0 :=
      DFunLike.congr_fun mfderiv_const _
    simp [gaugeField, h4]
  · rw [h3]
    simp
    ring
  · rw [h2]
    have h5 : r⁻¹ * (a * a + b * b) ≠ 0 := by
      rw [hr2]
      positivity
    refine fun h => h5 (.trans ?_ h)
    simp
    ring

include he in
/-- There are countably many smooth spinors such that no other one is orthogonal to all of them. -/
theorem exists_seq_spinor (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) :
    ∃ χ : ℕ → Y → ℍ[ℝ], (∀ n, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (χ n)) ∧
      ∀ φ, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ → φ ≠ 0 → ∃ n, ∫ y, ⟪χ n y, φ y⟫ ∂frameVolume e ≠ 0 := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  have hT := solvableOperator_freeOperator (e := e) hu hu0 (contMDiff_direction e.isFrame u hu hu0)
  have := hT.separableSpace_completion
  have := UniformSpace.secondCountable_of_separable (Completion (FrameFields e.isFrame SpinorPair))
  have := (Completion.isUniformInducing_coe
    (FrameFields e.isFrame SpinorPair)).isInducing.secondCountableTopology
  let d := TopologicalSpace.denseSeq (FrameFields e.isFrame SpinorPair)
  refine ⟨fun n => (extendedSection.symm ⇑(d n)).2.2, fun n =>
    (isSmoothExtended_symm (d n).contMDiff).2.2, fun φ hφ h0 => ?_⟩
  by_contra! h
  let w : FrameFields e.isFrame SpinorPair := .mk e.isFrame (extendedSection (0, 0, φ))
    (contMDiff_extendedSection ⟨contMDiff_const, contMDiff_const, hφ⟩)
  have hw : w = 0 := (TopologicalSpace.denseRange_denseSeq _).eq_zero_of_inner_left ℝ fun n => by
    rw [FrameFields.inner_def]
    refine (integral_congr_ae (ae_of_all _ fun y => ?_)).trans (h n)
    have h1 := inner_extendedSection (0, 0, φ) (extendedSection.symm ⇑(d n)) y
    rw [LinearEquiv.apply_symm_apply] at h1
    refine h1.trans ?_
    simp [real_inner_comm]
  exact h0 (congrArg (fun z : Extended Y => z.2.2)
    ((map_eq_zero_iff _ extendedSection.injective).1 (congrArg DFunLike.coe hw)))

/-- Every variation is one that preserves the gauge plus a gauge direction. -/
theorem exists_fixingAdjoint_sub
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ χ) (hx : IsSmoothField x)
    (h0 : ∫ y, ⟪χ y, x.2 y⟫ ∂frameVolume e ≠ 0) {h : Field Y} (hh : IsSmoothField h) :
    ∃ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧
      fixingAdjoint he u χ (h - orbitDirection he u x f) = 0 := by
  have hn := contMDiff_direction he u hu hu0
  obtain ⟨g, c, hg, -, hgc, hdiv⟩ := SeibergWitten.exists_coclosed_add_gradient he hh.1
  set a := ∫ y, ⟪χ y, x.2 y⟫ ∂frameVolume e
  let f (t : ℝ) (y : Y) : ℝ := t + -(1 / 2) * g y
  have hf (t : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (f t) := contMDiff_const.add (contMDiff_const.mul hg)
  have h1 (t : ℝ) : (h - orbitDirection he u x (f t)).1 = c := funext fun y => funext fun k => by
    have h2 : frameDeriv e k (f t) y = -(1 / 2) * frameDeriv e k g y :=
      (frameDeriv_fun_add e k mdifferentiableAt_const
        ((contMDiff_const.mul hg).mdifferentiableAt (by simp))).trans (by
          rw [FrameHodge.frameDeriv_constant, zero_add]
          exact frameDeriv_clm_apply e k (-(1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
            (hg.mdifferentiableAt (by simp)))
    simp only [orbitDirection, Prod.fst_sub, Pi.sub_apply, h2, hgc]
    ring
  set b := ∫ y, ⟪spinorSMul (direction he u y) Complex.I (χ y),
    (h - orbitDirection he u x (f 0)).2 y⟫ ∂frameVolume e
  refine ⟨f (b / a), hf _, funext fun y => ?_⟩
  rw [fixingAdjoint, orbitAdjoint_zero, h1, hdiv, mul_zero, zero_add]
  have i1 : Integrable (fun y => ⟪χ y, x.2 y⟫) (frameVolume e) :=
    integrable_frameVolume he (hχ.continuous.inner hx.2.continuous)
  have i2 : Integrable (fun y => ⟪spinorSMul (direction he u y) Complex.I (χ y),
      (h - orbitDirection he u x (f 0)).2 y⟫) (frameVolume e) := integrable_frameVolume he
    ((contMDiff_spinorSMul hn contMDiff_const hχ).continuous.inner
      (hh.2.sub (isSmoothField_orbitDirection (hf 0) hn hx).2).continuous)
  refine (integral_congr_ae (ae_of_all _ fun y => ?_)).trans
    ((integral_sub i2 (i1.const_mul (b / a))).trans ?_)
  · simp only [orbitDirection, Prod.snd_sub, Pi.sub_apply, f, zero_add, inner_sub_right,
      real_inner_smul_right, inner_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 y))
        Complex.norm_I]
    ring
  · rw [integral_const_mul, div_mul_cancel₀ _ h0, sub_self]
    rfl

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y] in
/-- Functions without derivative are constant. -/
private theorem exists_eq_const [ConnectedSpace Y] {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (h : orbitDirection he u 0 f = 0) : ∃ t, f = fun _ => t :=
  ⟨f (Classical.arbitrary Y), funext fun y => eq_of_frameDeriv_eq_zero he
    (hf.mdifferentiable (by simp)) (fun k y => by
      have h1 := congrFun (congrFun (congrArg Prod.fst h) y) k
      simpa [orbitDirection] using h1) y _⟩

omit [T2Space Y] in
/-- A manifold on which some integral is not zero has a volume. -/
private theorem real_univ_ne_zero_of_integral
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {f : Y → ℝ}
    (h0 : ∫ y, f y ∂frameVolume e ≠ 0) : (frameVolume e).real univ ≠ 0 := fun h => h0 (by
  have := isLocallyFiniteMeasure_frameVolume he
  rw [measureReal_eq_zero_iff, Measure.measure_univ_eq_zero] at h
  rw [h, integral_zero_measure])

omit [T2Space Y] in
/-- The formal adjoint of the gauge fixing is injective. -/
theorem eq_zero_of_fixingDirection [ConnectedSpace Y] (hu0 : ∀ x, u x ≠ 0)
    (h0 : ∫ y, ⟪χ y, x.2 y⟫ ∂frameVolume e ≠ 0) {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (h : fixingDirection he u χ f = 0) : f = 0 := by
  have hμ := real_univ_ne_zero_of_integral he h0
  have hI : ∫ y, f y ∂frameVolume e = 0 := by
    by_contra hI
    refine h0 (integral_eq_zero_of_ae (ae_of_all _ fun y => ?_))
    have h1 : f y • spinorSMul (direction he u y) Complex.I 0 + (∫ y, f y ∂frameVolume e) •
      spinorSMul (direction he u y) Complex.I (χ y) = 0 := congrFun (congrArg Prod.snd h) y
    have h2 : spinorSMul (direction he u y) Complex.I (χ y) = 0 :=
      (smul_eq_zero.1 (by simpa [spinorSMul] using h1)).resolve_left hI
    have h3 := inner_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 y)) Complex.norm_I
      (χ y) (x.2 y)
    rw [h2, inner_zero_left] at h3
    exact h3.symm
  obtain ⟨t, rfl⟩ := exists_eq_const (he := he) (u := u) hf (by
    rwa [fixingDirection, hI, zero_smul, add_zero] at h)
  rw [integral_const, smul_eq_mul] at hI
  rw [(mul_eq_zero.1 hI).resolve_left hμ]
  rfl

/-- At a pair with a spinor that is not orthogonal to the given one no gauge direction preserves
the gauge. -/
theorem eq_zero_of_fixingAdjoint [ConnectedSpace Y]
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hx : IsSmoothField x)
    (h0 : ∫ y, ⟪χ y, x.2 y⟫ ∂frameVolume e ≠ 0) {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (h : fixingAdjoint he u χ (orbitDirection he u x f) = 0) : f = 0 := by
  have hn := contMDiff_direction he u hu hu0
  have h00 : IsSmoothField (0 : Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  have hμ := real_univ_ne_zero_of_integral he h0
  have hk := isSmoothField_orbitDirection hf hn hx
  set c := ∫ z, ⟪spinorSMul (direction he u z) Complex.I (χ z), (orbitDirection he u x f).2 z⟫
    ∂frameVolume e
  have h1 (y : Y) : orbitAdjoint he u 0 (orbitDirection he u x f) y = -c :=
    eq_neg_of_add_eq_zero_left (congrFun h y)
  have h2 {f' : Y → ℝ} (hf' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f') :
      fieldInner e (orbitDirection he u 0 f') (orbitDirection he u x f) =
        (∫ y, f' y ∂frameVolume e) * -c := by
    simp only [fieldInner_orbitDirection hn h00 hk hf', h1, integral_mul_const]
  have hc : c = 0 := by
    have h3 := h2 (f' := fun _ => 1) contMDiff_const
    have h4 : orbitDirection he u 0 (fun _ => 1) = 0 := Prod.ext (funext fun y => funext fun k => by
      simp [orbitDirection, FrameHodge.frameDeriv_constant]) (funext fun y => by
        simp [orbitDirection, spinorSMul])
    rw [h4, integral_const, smul_eq_mul, mul_one] at h3
    refine neg_eq_zero.1 ((mul_eq_zero.1 (h3.symm.trans ?_)).resolve_left hμ)
    simp [fieldInner]
  obtain ⟨t, rfl⟩ := exists_eq_const (he := he) (u := u) hf
    (eq_zero_of_fieldInner_self he (isSmoothField_orbitDirection hf hn h00) (by
      have h3 := h2 hf
      rw [hc, neg_zero, mul_zero] at h3
      refine .trans (integral_congr_ae (ae_of_all _ fun y => ?_)) h3
      simp [orbitDirection, spinorSMul]))
  have h3 : c = t * ∫ y, ⟪χ y, x.2 y⟫ ∂frameVolume e := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [orbitDirection, real_inner_smul_right,
      inner_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 y)) Complex.norm_I]
  rw [(mul_eq_zero.1 (h3.symm.trans hc)).resolve_right h0]
  rfl

end Fixing

/-- **Generic perturbations**: if the family fills all directions across the gauge orbits at the
irreducible pairs, then for generic parameters the irreducible critical points are
non-degenerate. -/
theorem exists_isGδ_isNondegenerate_irreducible
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] {Q : TameFamily he u E}
    (hQ : ∀ x k : Field Y, IsSmoothField x → IsSmoothField k → x.2 ≠ 0 →
      (∀ ε, fieldInner e (Q.map ε x) k = 0) →
        ∃ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧
          k = orbitDirection he u x f) :
    ∃ G : Set E, IsGδ G ∧ Dense G ∧ ∀ ε ∈ G, ∀ c, IsCriticalPoint he u (q + Q.map ε) c →
      c.radius ≠ 0 → IsNondegenerate he u (q + Q.map ε) c := by
  have hn := contMDiff_direction he u hu hu0
  have hq' (ε : E) := isTame_add hu hu0 hq (Q.isTame ε)
  obtain ⟨χ, hχ, hχd⟩ := exists_seq_spinor (he := he) hu hu0
  have key (n : ℕ) := exists_isGδ_of_fixed (Q := Q) hu hu0 hq (hχ n)
    (C := {s | IsMonopole he u (q + Q.map s.1) s.2 ∧ fixingAdjoint he u (χ n) s.2 = 0 ∧
      ∫ y, ⟪χ n y, s.2.2 y⟫ ∂frameVolume e ≠ 0 ∧ ¬ HasGaugeKernel he u (q + Q.map s.1) s.2})
    (fun s hs => ⟨hs.1.smooth, hs.1.gradient_eq_zero, hs.2.1⟩)
    (fun s ⟨hx, _, h0, hN⟩ => by
      simp only [HasGaugeKernel] at hN
      push Not at hN
      obtain ⟨h, hh, hD, hne⟩ := hN
      obtain ⟨f, hf, hfix⟩ := exists_fixingAdjoint_sub hu hu0 (hχ n) hx.smooth h0 hh
      have hS := isSmoothField_orbitDirection hf hn hx.smooth
      have h1 := (isSmoothMap_gradient hn (hq' s.1).smooth).fieldDerivative_add hx.smooth
        (isSmoothField_sub hh hS) hS
      rw [sub_add_cancel, hD, hx.fieldDerivative_orbitDirection hu hu0 (hq' s.1) hf, add_zero] at h1
      refine ⟨(0, h - orbitDirection he u s.2 f), ⟨contMDiff_const, isSmoothField_sub hh hS⟩,
        fun h0 => hne f hf (sub_eq_zero.1 (congrArg Prod.snd h0)), Prod.ext hfix ?_⟩
      rw [fixedHessian, fixingDirection_zero, add_zero, ← h1]
      rfl)
    (fun s ⟨hx, _, h0, _⟩ w hw hfix hQw => by
      obtain ⟨f, hf, hwf⟩ := hQ s.2 w.2 hx.smooth hw.2 hx.spinor_ne_zero hQw
      have h1 := congrArg Prod.snd hfix
      have h2 := congrArg Prod.fst hfix
      simp only [fixedHessian, hwf, hx.fieldDerivative_orbitDirection hu hu0 (hq' s.1) hf,
        zero_add] at h1 h2
      rw [eq_zero_of_fixingAdjoint hu hu0 hx.smooth h0 hf h2, orbitDirection_zero] at hwf
      exact Prod.ext (eq_zero_of_fixingDirection hu0 h0 hw.1 h1) hwf)
  choose G hG hGd hGC using key
  refine ⟨⋂ n, G n, .iInter hG, dense_iInter_of_Gδ hG hGd, fun ε hε c hc hr =>
    isNondegenerate_of_hasGaugeKernel hu hu0 (hq' ε) hc hr ?_⟩
  by_contra hN
  have hx := (isCriticalPoint_iff hc.1 hr).1 hc
  obtain ⟨g, hg, hgx⟩ := exists_gaugeField_coclosed (he := he) (u := u) hx.smooth
  have hx' := IsMonopole.gaugeField (hq' ε) hu0 hn hg hx
  obtain ⟨n, h0⟩ := hχd _ hx'.smooth.2 hx'.spinor_ne_zero
  obtain ⟨z, hz, hz1, hz2, hz3⟩ := exists_phase hu hu0 (hχ n) hx'.smooth h0
  have hg' := const_mem_gaugeGroup (Y := Y) hz
  refine hGC n (ε, gaugeField he u (fun _ => z) (gaugeField he u g c.blowDown))
    ⟨IsMonopole.gaugeField (hq' ε) hu0 hn hg' hx', funext fun y => ?_, hz3, fun h => hN
      (hasGaugeKernel_of_gaugeField hu hu0 (hq' ε) hg hx.smooth
        (hasGaugeKernel_of_gaugeField hu hu0 (hq' ε) hg' hx'.smooth h))⟩ (mem_iInter.1 hε n)
  have h1 := congrFun hgx y
  rw [orbitAdjoint_zero] at h1
  rw [fixingAdjoint, hz2, add_zero, orbitAdjoint_zero, hz1, h1]

end MonopoleFloer
