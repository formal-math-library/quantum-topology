/-
Forms of the base on a projective bundle.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.FormBasic
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Tower.Step

/-!
# Forms of the base on a projective bundle

The pullback along the base coordinates carries global forms of the base to global forms of the
projective bundle and is a map of algebras.

* `HodgeRiemann.ChartAtlas.ProjectiveFrame.pullbackBase`: the pullback.
* `HodgeRiemann.ChartAtlas.ProjectiveFrame.isGlobal_pullbackBase`: it is global.
-/

open scoped ContDiff Topology

noncomputable section

namespace HodgeRiemann.ChartAtlas.ProjectiveFrame

variable {ι : Type} [Fintype ι] {d : ℕ} {X : ChartAtlas ι d} {m : Type} [Fintype m] {r : ℕ}
  (F : ProjectiveFrame X m r)

/-- The base coordinates as a real linear map. -/
def baseProjReal (d r : ℕ) : (Fin (d + r) → ℂ) →ₗ[ℝ] (Fin d → ℂ) :=
  (baseProj d r).toLinearMap.restrictScalars ℝ

/-- The pullback of families of fields of forms along the base coordinates. -/
def pullbackBase (d r : ℕ) :
    (ι → (Fin d → ℂ) → Form d) →ₐ[ℝ] (ι × Fin (r + 1) → (Fin (d + r) → ℂ) → Form (d + r)) where
  toFun f p w := Form.pullback (baseProjReal d r) (f p.1 (baseProj d r w))
  map_one' := funext fun _ => funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => funext fun _ => map_mul _ _ _
  map_zero' := funext fun _ => funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => funext fun _ => map_add _ _ _
  commutes' c := funext fun _ => funext fun _ => AlgHom.commutes _ c

omit [Fintype ι] in
theorem pullbackBase_apply (f : ι → (Fin d → ℂ) → Form d) (p : ι × Fin (r + 1))
    (w : Fin (d + r) → ℂ) :
    pullbackBase d r f p w = Form.pullback (baseProjReal d r) (f p.1 (baseProj d r w)) :=
  rfl

omit [Fintype ι] in
theorem contDiff_pullbackBase {f : ι → (Fin d → ℂ) → Form d} (hf : ∀ σ, ContDiff ℝ ∞ (f σ))
    (p : ι × Fin (r + 1)) : ContDiff ℝ ∞ (pullbackBase d r f p) :=
  (LinearMap.toContinuousLinearMap (Form.pullback (baseProjReal d r)).toLinearMap).contDiff.comp
    ((hf p.1).comp ((baseProj d r).contDiff.restrict_scalars ℝ))

/-- The derivative of a transition covers that of the base. -/
theorem fderiv_stepTrans {p q : ι × Fin (r + 1)} {w : Fin (d + r) → ℂ}
    (hw : w ∈ F.stepDom p q) :
    baseProjReal d r ∘ₗ (fderiv ℝ (F.stepTrans p q) w).toLinearMap =
      (fderiv ℝ (X.trans p.1 q.1) (baseProj d r w)).toLinearMap ∘ₗ baseProjReal d r := by
  let π : (Fin (d + r) → ℂ) →L[ℝ] (Fin d → ℂ) := (baseProj d r).restrictScalars ℝ
  have h1 : DifferentiableAt ℝ (F.stepTrans p q) w :=
    (((F.contDiffOn_stepTrans p q).contDiffAt ((F.isOpen_stepDom p q).mem_nhds hw)).restrict_scalars
      ℝ).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (X.trans p.1 q.1) (baseProj d r w) :=
    (((X.holomorphic p.1 q.1).contDiffAt
      ((X.isOpen_dom p.1 q.1).mem_nhds hw.1)).restrict_scalars ℝ).differentiableAt (by simp)
  have h3 : HasFDerivAt (fun y => π (F.stepTrans p q y))
      (π.comp (fderiv ℝ (F.stepTrans p q) w)) w := π.hasFDerivAt.comp w h1.hasFDerivAt
  have h4 : HasFDerivAt (fun y => π (F.stepTrans p q y))
      ((fderiv ℝ (X.trans p.1 q.1) (baseProj d r w)).comp π) w :=
    (h2.hasFDerivAt.comp w π.hasFDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => F.baseProj_stepTrans p q y)
  exact congrArg ContinuousLinearMap.toLinearMap (h3.unique h4)

/-- Global forms of the base give global forms of the bundle. -/
theorem isGlobal_pullbackBase {f : ι → (Fin d → ℂ) → Form d} (hf : X.IsGlobal f) :
    F.step.IsGlobal (pullbackBase d r f) := by
  refine ⟨contDiff_pullbackBase hf.1, fun p q w hw => ?_⟩
  rw [pullbackBase_apply, pullbackBase_apply, ← AlgHom.comp_apply, ← Form.pullback_comp]
  show Form.pullback (baseProjReal d r ∘ₗ (fderiv ℝ (F.stepTrans p q) w).toLinearMap) _ = _
  rw [F.fderiv_stepTrans hw, Form.pullback_comp, AlgHom.comp_apply]
  congr 1
  rw [show baseProj d r (F.step.trans p q w) = X.trans p.1 q.1 (baseProj d r w) from
    F.baseProj_stepTrans p q w]
  exact hf.2 p.1 q.1 _ hw.1

omit [Fintype ι] in
theorem pullbackBase_mem_gr {k : ℕ} {f : ι → (Fin d → ℂ) → Form d} (hf : f ∈ gr k) :
    pullbackBase d r f ∈ gr k := fun p _ => Form.pullback_mem_gr _ (hf p.1 _)

end HodgeRiemann.ChartAtlas.ProjectiveFrame
