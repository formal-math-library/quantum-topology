/-
The class of the tautological line of a projective step.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Calculus
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.FubiniStudy.Basic
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Tower.Pullback

/-!
# The class of the line of a projective step

The Fubini–Study form of the spanning vector is a closed global form of degree two.  Together
with the pullback of a positive form of the base it is positive.

* `HodgeRiemann.ChartAtlas.ProjectiveFrame.lineClass`: the class.
* `HodgeRiemann.ChartAtlas.ProjectiveFrame.isKahler_step`: positive forms on the step.
-/

open scoped ContDiff Topology

noncomputable section

namespace HodgeRiemann.ChartAtlas.ProjectiveFrame

variable {ι : Type} [Fintype ι] {d : ℕ} {X : ChartAtlas ι d} {m : Type} [Fintype m] {r : ℕ}
  (F : ProjectiveFrame X m r)

/-- The spanning vector in numbered coordinates. -/
def lineVec (p : ι × Fin (r + 1)) (w : Fin (d + r) → ℂ) : Fin (Fintype.card m) → ℂ :=
  fun i => F.line p w ((Fintype.equivFin m).symm i)

/-- The class of the tautological line: the Fubini–Study form of its spanning vector. -/
def lineClass : ι × Fin (r + 1) → (Fin (d + r) → ℂ) → Form (d + r) :=
  fun p => fsForm (F.lineVec p)

theorem contDiff_lineVec (p : ι × Fin (r + 1)) : ContDiff ℂ ∞ (F.lineVec p) :=
  contDiff_pi.2 fun _ => (contDiff_pi.1 (F.contDiff_line p)) _

theorem lineVec_ne_zero (p : ι × Fin (r + 1)) (w : Fin (d + r) → ℂ) : F.lineVec p w ≠ 0 :=
  fun h => F.line_ne_zero p w <| funext fun k => by
    have hk := congrFun h (Fintype.equivFin m k)
    rwa [lineVec, Equiv.symm_apply_apply] at hk

theorem two_le_infty : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top

theorem isGlobal_lineClass : F.step.IsGlobal F.lineClass := by
  refine ⟨fun p => contDiff_fsForm (F.contDiff_lineVec p) (F.lineVec_ne_zero p),
    fun p q w (hw : w ∈ F.stepDom p q) => ?_⟩
  show Form.pullback (fderiv ℝ (F.stepTrans p q) w).toLinearMap
    (fsForm (F.lineVec q) (F.stepTrans p q w)) = fsForm (F.lineVec p) w
  have hS := F.isOpen_stepDom p q
  rw [← fsForm_comp ((F.contDiff_lineVec q).of_le two_le_infty).contDiffAt
    (F.lineVec_ne_zero q _)
    (((F.contDiffOn_stepTrans p q).contDiffAt (hS.mem_nhds hw)).of_le two_le_infty)]
  have hcong : F.lineVec q ∘ F.stepTrans p q =ᶠ[𝓝 w]
      fun y => (F.lineCoeff p q.1 y q.2)⁻¹ • F.lineVec p y := by
    filter_upwards [hS.mem_nhds hw] with y hy
    funext i
    simp only [Function.comp_apply, lineVec, F.line_stepTrans hy, Pi.smul_apply]
  rw [fsForm_congr hcong]
  exact fsForm_smul ((F.contDiff_lineVec p).of_le two_le_infty).contDiffAt
    (F.lineVec_ne_zero p w)
    (((contDiffAt_pi.1 (F.contDiffAt_lineCoeff hw.1) q.2).inv hw.2).of_le two_le_infty)
    (inv_ne_zero hw.2)

theorem lineClass_mem_gr : F.lineClass ∈ gr 2 := fun p w =>
  fsForm_mem_gr (((F.contDiff_lineVec p).of_le two_le_infty).contDiffAt.restrict_scalars ℝ)
    (F.lineVec_ne_zero p w)

theorem extD_lineClass : ChartAtlas.extD F.lineClass = 0 := funext fun p => funext fun w =>
  Form.extD_extD ((contDiffAt_dcForm (n := 2) (contDiffAt_potential
    ((F.contDiff_lineVec p).restrict_scalars ℝ).contDiffAt (F.lineVec_ne_zero p w) |>.of_le
      (WithTop.coe_le_coe.2 le_top))))

omit [Fintype ι] in
theorem extD_pullbackBase {f : ι → (Fin d → ℂ) → Form d} (hf : ∀ σ, ContDiff ℝ ∞ (f σ)) :
    ChartAtlas.extD (pullbackBase d r f) = pullbackBase d r (ChartAtlas.extD f) := by
  funext p w
  set π : (Fin (d + r) → ℂ) →L[ℝ] (Fin d → ℂ) := (baseProj d r).restrictScalars ℝ with hπ
  have h : pullbackBase d r f p = Form.pullField (fun y => π y) (f p.1) := funext fun y => by
    rw [Form.pullField, π.hasFDerivAt.fderiv]
    rfl
  show Form.extD (pullbackBase d r f p) w = _
  rw [h, Form.extD_pullField π.contDiff.contDiffAt ((hf p.1).differentiable (by simp) _),
    π.hasFDerivAt.fderiv]
  rfl

/-- The line of a vector, for the positivity of forms of degree two. -/
def spanLine (v : Fin d → ℂ) : (Fin 1 → ℂ) →ₗ[ℝ] (Fin d → ℂ) :=
  (LinearMap.toSpanSingleton ℂ (Fin d → ℂ) v ∘ₗ
    LinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).restrictScalars ℝ

theorem baseProjReal_comp_spanLine (v : Fin (d + r) → ℂ) :
    baseProjReal d r ∘ₗ spanLine v = spanLine (baseProj d r v) :=
  LinearMap.ext fun c => by simp [spanLine, baseProjReal]

/-- A form of degree two pulls back to zero along the zero vector. -/
theorem pullback_spanLine_zero {f : Form d} (hf : f ∈ Form.gr d 2) :
    Form.pullback (spanLine (0 : Fin d → ℂ)) f = 0 := by
  have h : spanLine (0 : Fin d → ℂ) =
      (0 : (Fin 0 → ℂ) →ₗ[ℝ] (Fin d → ℂ)) ∘ₗ (0 : (Fin 1 → ℂ) →ₗ[ℝ] (Fin 0 → ℂ)) :=
    LinearMap.ext fun c => by simp [spanLine]
  have h0 : Form.pullback (0 : (Fin 0 → ℂ) →ₗ[ℝ] (Fin d → ℂ)) f = 0 := by
    ext s
    rw [Form.zero_apply]
    refine Form.pullback_mem_gr _ hf s ?_
    have : IsEmpty (Coord 0) := ⟨fun a => (ofLex a).1.elim0⟩
    simp [Finset.eq_empty_of_isEmpty s]
  rw [h, Form.pullback_comp, AlgHom.comp_apply, h0, map_zero]

/-- A positive form of the base and a positive multiple of the class of the line give a positive
form. -/
theorem isKahler_step {η : ι → (Fin d → ℂ) → Form d} (hη : X.IsKahler η) {a : ℝ} (ha : 0 < a) :
    F.step.IsKahler (pullbackBase d r η + a • F.lineClass) where
  isGlobal := (F.step.globalForms).add_mem (F.isGlobal_pullbackBase hη.isGlobal)
    ((F.step.globalForms).smul_mem F.isGlobal_lineClass a)
  mem_gr := add_mem (pullbackBase_mem_gr hη.mem_gr) (Submodule.smul_mem _ a F.lineClass_mem_gr)
  closed := by
    rw [F.step.extD_add (F.isGlobal_pullbackBase hη.isGlobal)
        ((F.step.globalForms).smul_mem F.isGlobal_lineClass a),
      F.step.extD_smul a F.isGlobal_lineClass, F.extD_lineClass, smul_zero, add_zero,
      extD_pullbackBase hη.isGlobal.1, hη.closed, map_zero]
  invariant p w := by
    show Form.J (d + r) (pullbackBase d r η p w + a • F.lineClass p w) = _
    rw [map_add, map_smul, lineClass, J_fsForm
      (((F.contDiff_lineVec p).of_le two_le_infty).contDiffAt.restrict_scalars ℝ)
      (F.lineVec_ne_zero p w), pullbackBase_apply, baseProjReal, Form.J_pullback, hη.invariant]
    rfl
  positive p w v hv := by
    show 0 < Form.top 1 (Form.pullback (spanLine v)
      (pullbackBase d r η p w + a • F.lineClass p w))
    rw [map_add, map_smul, map_add, map_smul, smul_eq_mul, pullbackBase_apply, ← AlgHom.comp_apply,
      ← Form.pullback_comp, baseProjReal_comp_spanLine]
    have hv2 : ContDiffAt ℂ 2 (F.lineVec p) w :=
      ((F.contDiff_lineVec p).of_le two_le_infty).contDiffAt
    by_cases hb : baseProj d r v = 0
    · rw [hb, pullback_spanLine_zero (hη.mem_gr _ _), map_zero, zero_add]
      refine mul_pos ha (top_pullback_fsForm_pos hv2 (F.lineVec_ne_zero p w) fun c hc => hv ?_)
      refine F.eq_zero_of_fderiv_line p w v hb (a := c) ?_
      have hd := (F.contDiff_line p).differentiable (by simp) w
      have hvec : fderiv ℝ (F.lineVec p) w v =
          fun i => fderiv ℂ (F.line p) w v ((Fintype.equivFin m).symm i) := by
        refine congrArg (fun A => A v) (HasFDerivAt.fderiv (f' :=
          (ContinuousLinearMap.pi fun i => (ContinuousLinearMap.proj (R := ℂ)
            ((Fintype.equivFin m).symm i)).comp (fderiv ℂ (F.line p) w)).restrictScalars ℝ) ?_)
        exact (hasFDerivAt_pi.2 fun i =>
          (ContinuousLinearMap.proj (R := ℂ) ((Fintype.equivFin m).symm i)).hasFDerivAt.comp w
            hd.hasFDerivAt).restrictScalars ℝ
      funext k
      have hk := congrFun (hvec.symm.trans hc) (Fintype.equivFin m k)
      simpa [lineVec] using hk
    · exact add_pos_of_pos_of_nonneg (hη.positive _ _ _ hb)
        (mul_nonneg ha.le (top_pullback_fsForm_nonneg hv2 (F.lineVec_ne_zero p w) v))

end HodgeRiemann.ChartAtlas.ProjectiveFrame
