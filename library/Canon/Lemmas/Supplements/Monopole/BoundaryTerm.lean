/-
The terms of critical points on the boundary for perturbations with the same first variation of the
Dirac operator.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.RelativeIndex
import Canon.Lemmas.MonopoleFloer.Degrees.ReducibleTerm
import Canon.Lemmas.MonopoleFloer.Reducible.Nondegenerate

/-!
# Radial changes at the boundary of the blow-up

Let a perturbation be changed by one whose derivative at a reducible pair is a multiple of the spinor,
and let the multiple not change to first order when the connection is moved.  Then the extended
Hessian at a critical point over this pair changes in the direction normal to the boundary only, and
so does the term of order zero in the operator that orients the point.

## Main results

* `Supplements.Monopole.rate_add`: the rate.
* `Supplements.Monopole.extendedHessian_add`: the extended Hessian.
* `Supplements.Monopole.isPointTerm_add`: the term of the point.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory MonopoleFloer UniformSpace SemilinearFlow
open FurtherProofs.MonopoleKnot
open FarTopology.InstantonClosed (FrameFields)
open SeibergWitten (direction contMDiff_direction)

noncomputable section

set_option maxSynthPendingDepth 3

namespace Supplements.Monopole

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q p : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {k : ℝ}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  (hp : IsSmoothMap p) (hqp : IsTame he u (q + p))

include hu hu0 hq hp hqp

section Reducible

variable {a b : Y → Fin 3 → ℝ} {φ η : Y → ℍ[ℝ]} (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a)
  (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ)

include ha

/-- The derivative of the gradient at a reducible pair. -/
private theorem fieldDerivative_gradient_add {h : MonopoleFloer.Field Y} (hh : IsSmoothField h) :
    fieldDerivative (gradient he u (q + p)) ![h] (a, 0) =
      fieldDerivative (gradient he u q) ![h] (a, 0) + fieldDerivative p ![h] (a, 0) := by
  have hn := contMDiff_direction he u hu hu0
  have hx : IsSmoothField ((a, 0) : MonopoleFloer.Field Y) := ⟨ha, contMDiff_const⟩
  have h1 : fieldDerivative (q + p) ![h] (a, 0) = fieldDerivative q ![h] (a, 0) +
      fieldDerivative p ![h] (a, 0) := fieldDerivative_fun_add hq.isSmoothMap hp hx hh
  rw [fieldDerivative_gradient_eq_add hn hqp.isSmoothMap hx hh, h1,
    fieldDerivative_gradient_eq_add hn hq.isSmoothMap hx hh, add_assoc]

include hφ

/-- The Dirac operator at a reducible pair. -/
private theorem reducibleDirac_add_eq : reducibleDirac he u (q + p) a φ =
    reducibleDirac he u q a φ + (fieldDerivative p ![(0, φ)] (a, 0)).2 := by
  have h1 := fieldDerivative_gradient_add hu hu0 hq hp hqp ha (h := (0, φ)) ⟨contMDiff_const, hφ⟩
  rw [fieldDerivative_reducible_spinor hu hu0 hq ha hφ,
    fieldDerivative_reducible_spinor hu hu0 hqp ha hφ] at h1
  exact congrArg Prod.snd h1

include hb

/-- The derivative of the Dirac operator when the connection is moved. -/
private theorem diracVariation_add_eq (y : Y) : diracVariation he u (q + p) a b φ y =
    diracVariation he u q a b φ y + (fieldDerivative p ![(b, 0), (0, φ)] (a, 0)).2 y := by
  have h0 {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y} (hq : IsTame he u q) :
      DifferentiableAt ℝ (fun s : ℝ => reducibleDirac he u q (a + s • b) φ y) 0 := by
    have h := hasDerivAt_reducibleDirac hu hu0 hq ha hb hφ (η := 0) contMDiff_const y
    simp only [smul_zero, add_zero] at h
    exact h.differentiableAt
  rw [← sub_eq_iff_eq_add', diracVariation, diracVariation, ← deriv_fun_sub (h0 hqp) (h0 hq)]
  refine congrArg (fun f : ℝ → ℍ[ℝ] => deriv f 0) (funext fun s => ?_)
  have has : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (a + s • b) :=
    ha.add ((s • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp hb)
  rw [reducibleDirac_add_eq hu hu0 hq hp hqp has hφ]
  simp

end Reducible

variable {c : BlownUp Y} (hc : IsCriticalPoint he u q c) (hc' : IsCriticalPoint he u (q + p) c)
  (hr : c.radius = 0)
  (h1 : ∀ h, IsSmoothField h → fieldDerivative p ![h] c.blowDown = (0, k • h.2))
include hc hc' hr h1

/-- The rate at a critical point on the boundary. -/
theorem rate_add : rate he u (q + p) c = rate he u q c + k := by
  obtain ⟨a, r, φ⟩ := c
  obtain rfl : r = 0 := hr
  have hx : BlownUp.blowDown ⟨a, 0, φ⟩ = (a, 0) := Prod.ext rfl (zero_smul ℝ φ)
  have hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ := hc.1.1.2
  have h := reducibleDirac_add_eq hu hu0 hq hp hqp hc.1.1.1 hφ
  rw [← hx, h1 _ ⟨contMDiff_const, hφ⟩, hc.reducibleDirac_eq, hc'.reducibleDirac_eq,
    ← add_smul] at h
  exact smul_left_injective ℝ (spinor_ne_zero hc.1) h

variable (h2 : ∀ b, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b →
    (fieldDerivative p ![(b, 0), (0, c.spinor)] c.blowDown).2 = 0)

include h2

/-- **The extended Hessian** at a critical point on the boundary changes in the direction of its
spinor only. -/
theorem extendedHessian_add {w : Extended Y} (hw : IsSmoothExtended w) :
    extendedHessian he u (q + p) c w = extendedHessian he u q c w +
      (0, 0, (k * ∫ y, ⟪c.spinor y, w.2.2 y⟫ ∂frameVolume e) • c.spinor) := by
  have hv := isTangent_toTangent he hc.1 hw.2
  obtain ⟨a, r, φ⟩ := c
  obtain rfl : r = 0 := hr
  have hx : BlownUp.blowDown ⟨a, 0, φ⟩ = (a, 0) := Prod.ext rfl (zero_smul ℝ φ)
  rw [hx] at h1 h2
  have ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a := hc.1.1.1
  have hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ := hc.1.1.2
  have h3 {η : Y → ℍ[ℝ]} (hη : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ η) :
      reducibleDirac he u (q + p) a η = reducibleDirac he u q a η + k • η := by
    rw [reducibleDirac_add_eq hu hu0 hq hp hqp ha hη, h1 _ ⟨contMDiff_const, hη⟩]
  have h4 := rate_add hu hu0 hq hp hqp hc hc' rfl (hx.symm ▸ h1)
  set v := toTangent e ⟨a, 0, φ⟩ w.2 with hv'
  have hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v.1 := hv.1.1
  have hη : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ v.2.2 := hv.1.2
  have hb0 : IsSmoothField ((v.1, 0) : MonopoleFloer.Field Y) := ⟨hb, contMDiff_const⟩
  have h5 : hessian he u (q + p) ⟨a, 0, φ⟩ v = hessian he u q ⟨a, 0, φ⟩ v + (0, k * v.2.1, 0) := by
    refine (hessian_reducible hu hu0 hqp ha hb hφ hη hc'.reducibleDirac_eq hv.2 v.2.1).trans
      (Eq.trans ?_ (congrArg (· + _)
        (hessian_reducible hu hu0 hq ha hb hφ hη hc.reducibleDirac_eq hv.2 v.2.1).symm))
    have h6 (y : Y) := diracVariation_add_eq hu hu0 hq hp hqp ha hb hφ y
    simp only [h2 _ hb, Pi.zero_apply, add_zero] at h6
    refine Prod.ext ?_ (Prod.ext ?_ (funext fun y => ?_))
    · rw [fieldDerivative_gradient_add hu hu0 hq hp hqp ha hb0, h1 _ hb0]
      simp
    · simp [h4, add_mul]
    · simp only [h6, h3 hη, h4, Prod.snd_add, Pi.add_apply, Pi.zero_apply, add_zero, Pi.smul_apply]
      module
  refine Prod.ext (add_zero _).symm (Prod.ext ?_ (funext fun y => ?_))
  · simp only [extendedHessian, ← hv', h5, Prod.fst_add, Prod.snd_add, add_zero]
  · simp only [extendedHessian, ← hv', h5, hc.2, hc'.2, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      Pi.smul_apply, Prod.snd_zero, Pi.zero_apply, smul_zero, add_zero]
    have h6 : v.2.1 = ∫ y, ⟪φ y, w.2.2 y⟫ ∂frameVolume e := rfl
    rw [← h6]
    module

variable {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)}
  {B : Completion (FrameFields he SpinorPair) →L[ℝ] Completion (FrameFields he SpinorPair)}

/-- **The term of a critical point on the boundary** changes in the direction of its spinor only. -/
theorem isPointTerm_add (hB : IsPointTerm hn q c B) {φ : FrameFields he SpinorPair}
    (hφ : ⇑φ = extendedSection (0, 0, c.spinor)) : IsPointTerm hn (q + p) c (lineTerm B φ k) := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  obtain ⟨Q, Q', hQ, hQ', hv⟩ := hB
  have hx : IsSmoothExtended ((0, 0, c.spinor) : Extended Y) :=
    ⟨contMDiff_const, contMDiff_const, hc.1.1.2⟩
  obtain rfl : φ = tripleField e hx := FrameFields.ext' hφ
  set φ := tripleField e hx
  have h3 (R : Module.End ℝ (FrameFields e.isFrame SpinorPair))
      (v : FrameFields e.isFrame SpinorPair) :
      ((R + k • (innerₛₗ ℝ φ).smulRight φ) v : Completion (FrameFields e.isFrame SpinorPair)) =
        R v + (k * ⟪(φ : Completion (FrameFields e.isFrame SpinorPair)), v⟫) •
          (φ : Completion (FrameFields e.isFrame SpinorPair)) := by
    rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smulRight_apply, innerₛₗ_apply_apply,
      smul_smul, Completion.coe_add, Completion.coe_smul, Completion.inner_coe]
  refine ⟨Q + k • (innerₛₗ ℝ φ).smulRight φ, Q' + k • (innerₛₗ ℝ φ).smulRight φ,
    fun v => ((lineTerm_apply _).trans (by rw [hQ])).trans (h3 Q v).symm,
    fun v => ext_inner_left ℝ fun x => ?_, fun v => ?_⟩
  · rw [ContinuousLinearMap.adjoint_inner_right, lineTerm_apply, inner_add_left, h3,
      inner_add_right, ← ContinuousLinearMap.adjoint_inner_right, hQ', real_inner_smul_left,
      real_inner_smul_right, real_inner_comm x]
    ring
  · rw [extendedHessian_add hu hu0 hq hp hqp hc hc' hr h1 h2 (isSmoothExtended_symm v.contMDiff),
      map_add, hv, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
      innerₛₗ_apply_apply, inner_tripleField, smul_smul]
    have h4 : ((0, 0, (k * ∫ y, ⟪c.spinor y, (extendedSection.symm ⇑v).2.2 y⟫
        ∂frameVolume e.toFun) • c.spinor) : Extended Y) =
        (k * ∫ y, ⟪c.spinor y, (extendedSection.symm ⇑v).2.2 y⟫ ∂frameVolume e.toFun) •
          (0, 0, c.spinor) := by simp
    rw [h4, map_smul, ← hφ, ← FrameFields.coe_smul, ← FrameFields.coe_add]
    refine congrArg _ ?_
    abel

end Supplements.Monopole
