/-
The area form of a Heegaard surface on the boundary of the disc about the basepoint.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.Spread
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ChartForms

/-!
# The area form on the boundary of the disc

Outside the disc about the basepoint the one-form on the surface is half the imaginary part of
`q̄ dq`, for the inverse `q` of the coordinate.  By continuity this is so on the boundary, too.

## Main definition

* `SeibergWitten.HeegaardPlug.discForm`: the one-form on the plane.

## Main results

* `SeibergWitten.HeegaardPlug.IsAreaPrimitive.pullback_inv`: the one-form near the disc.
* `SeibergWitten.HeegaardPlug.IsAreaPrimitive.extDeriv_pos_of_notMem_ball`: its differential is an
  area form on the boundary of the disc.
-/

open Complex Filter Manifold Metric Set Topology
open scoped ComplexConjugate ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- Half the imaginary part of `q̄ dq`. -/
def discForm (q : ℂ) : ℂ [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1)
    ((1 / 2 : ℝ) • (imCLM ∘L ContinuousLinearMap.mul ℝ ℂ (conj q)))

theorem discForm_apply (q : ℂ) (v : Fin 1 → ℂ) : discForm q v = (conj q * v 0).im / 2 := by
  rw [div_eq_inv_mul, ← one_div]
  rfl

theorem contDiff_discForm : ContDiff ℝ ∞ discForm := by
  have h1 : ContDiff ℝ ∞ fun q : ℂ => (1 / 2 : ℝ) •
      (imCLM ∘L ContinuousLinearMap.mul ℝ ℂ (conj q)) :=
    (contDiff_const.clm_comp ((ContinuousLinearMap.mul ℝ ℂ).contDiff.comp
      conjCLE.contDiff)).const_smul _
  exact (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℂ) (F := ℝ)
    (0 : Fin 1)).contDiff.comp h1

theorem isSmoothForm_discForm : IsSmoothForm 𝓘(ℝ, ℂ) (M := ℂ) discForm :=
  (isSmoothForm_modelSpace_iff (I := 𝓘(ℝ, ℂ)) discForm).2 contDiff_discForm.contDiffOn

theorem extDeriv_discForm (q u v : ℂ) :
    extDeriv 𝓘(ℝ, ℂ) (M := ℂ) discForm q ![u, v] = (conj u * v).im := by
  have h1 (u v : ℂ) : fderiv ℝ (fun q => discForm q ![v]) q u = (conj u * v).im / 2 := by
    let B : ℂ →L[ℝ] ℝ := (1 / 2 : ℝ) • (imCLM ∘L ((ContinuousLinearMap.mul ℝ ℂ).flip v ∘L
      (conjCLE : ℂ →L[ℝ] ℂ)))
    have h2 : (fun q => discForm q ![v]) = B := rfl
    rw [h2, B.fderiv, div_eq_inv_mul, ← one_div]
    rfl
  refine (extDeriv_oneForm_apply (contDiff_discForm.differentiable (by simp) q) u v).trans ?_
  rw [h1, h1]
  simp
  ring

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {g : ℕ}
  {c : OpenPartialHomeomorph S ℂ}

omit [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- The coordinate `q` is smooth. -/
theorem contMDiffAt_inv (hc : IsSmoothChart 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c) (hct : closedBall 0 2 ⊆ c.target)
    {q : ℂ} (hq : 1 / 2 < ‖q‖) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun q : ℂ => c.symm q⁻¹) q := by
  have h0 : q ≠ 0 := norm_pos_iff.1 (one_half_pos.trans hq)
  have h1 : q⁻¹ ∈ c.target := by
    refine hct (mem_closedBall_zero_iff.2 ?_)
    rw [norm_inv]
    exact (inv_anti₀ one_half_pos hq.le).trans_eq (by norm_num)
  exact (hc.contMDiffOn_symm.contMDiffAt (c.open_target.mem_nhds h1)).comp q
    (contDiffAt_inv ℝ h0).contMDiffAt

/-- Forms that agree inside the unit circle agree on it. -/
theorem pullback_inv_eq (hc : IsSmoothChart 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c) (hct : closedBall 0 2 ⊆ c.target)
    {k : ℕ} {θ : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p [⋀^Fin k]→L[ℝ] ℝ}
    (hθ : IsSmoothForm 𝓘(ℝ, ℂ) θ) {τ : ℂ → ℂ [⋀^Fin k]→L[ℝ] ℝ} (hτ : Continuous τ)
    (h : ∀ q : ℂ, 1 / 2 < ‖q‖ → ‖q‖ < 1 →
      pullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun q : ℂ => c.symm q⁻¹) θ q = τ q) {q : ℂ} (hq : 1 / 2 < ‖q‖)
    (hq1 : ‖q‖ ≤ 1) : pullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun q : ℂ => c.symm q⁻¹) θ q = τ q := by
  have ho : IsOpen {q : ℂ | 1 / 2 < ‖q‖} := isOpen_lt continuous_const continuous_norm
  have h1 : ContinuousOn (fun q => (show ℂ [⋀^Fin k]→L[ℝ] ℝ from
      pullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun q : ℂ => c.symm q⁻¹) θ q)) {q | 1 / 2 < ‖q‖} := by
    intro q hq
    have h := contDiffWithinAt_formInChart_pullback (eventually_of_mem (ho.mem_nhds hq)
      fun q hq => contMDiffAt_inv hc hct hq) (hθ.contDiffWithinAt (c.symm q⁻¹))
    rw [formInChart_modelSpace, modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ,
      extChartAt_model_space_eq_id] at h
    exact h.continuousAt.continuousWithinAt
  have h2 : EqOn (fun q => (show ℂ [⋀^Fin k]→L[ℝ] ℝ from
      pullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun q : ℂ => c.symm q⁻¹) θ q)) τ
        ({q | 1 / 2 < ‖q‖} ∩ ball 0 1) := fun q hq => h q hq.1 (mem_ball_zero_iff.1 hq.2)
  refine h2.of_subset_closure (t := {q | 1 / 2 < ‖q‖} ∩ closedBall 0 1) (h1.mono inter_subset_left)
    hτ.continuousOn (inter_subset_inter_right _ ball_subset_closedBall) ?_
    ⟨hq, mem_closedBall_zero_iff.2 hq1⟩
  rw [← closure_ball _ one_ne_zero]
  exact ho.inter_closure

variable {a b : Fin g → Circle → S} {μ : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p [⋀^Fin 1]→L[ℝ] ℝ}

/-- **The one-form near the disc.** -/
theorem IsAreaPrimitive.pullback_inv (hμ : IsAreaPrimitive a b c μ)
    (hc : IsSmoothChart 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c) (hct : closedBall 0 2 ⊆ c.target) {q : ℂ}
    (hq : 1 / 2 < ‖q‖) (hq1 : ‖q‖ ≤ 1) :
    pullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun q : ℂ => c.symm q⁻¹) μ q = discForm q := by
  refine pullback_inv_eq hc hct hμ.isSmoothForm contDiff_discForm.continuous (fun q hq hq1 => ?_)
    hq hq1
  have h0 : q ≠ 0 := norm_pos_iff.1 (one_half_pos.trans hq)
  have h1 : q⁻¹ ∈ c.target := by
    refine hct (mem_closedBall_zero_iff.2 ?_)
    rw [norm_inv]
    exact (inv_anti₀ one_half_pos hq.le).trans_eq (by norm_num)
  refine ContinuousAlternatingMap.ext fun v : Fin 1 → ℂ => ?_
  have h2 (u : ℂ) : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun q : ℂ => c.symm q⁻¹) q u =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm q⁻¹ (-(u / q ^ 2)) := by
    have h2 : HasFDerivAt (fun q : ℂ => q⁻¹) _ q :=
      (hasDerivAt_inv h0).hasFDerivAt.restrictScalars ℝ
    rw [show (fun q : ℂ => c.symm q⁻¹) = c.symm ∘ fun q => q⁻¹ from rfl, mfderiv_comp q
      ((hc.contMDiffOn_symm.contMDiffAt (c.open_target.mem_nhds h1)).mdifferentiableAt (by simp))
      h2.differentiableAt.mdifferentiableAt]
    refine congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm q⁻¹)
      ((congrArg (fun A : ℂ →L[ℝ] ℂ => A u) h2.hasMFDerivAt.mfderiv).trans ?_)
    change u * -(q ^ 2)⁻¹ = _
    ring
  have h3 := hμ.form_apply q⁻¹ (by rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.2 h0)).2 hq1)
    (by rw [norm_inv]; exact (inv_strictAnti₀ one_half_pos hq).trans_eq (by norm_num))
      (-(v 0 / q ^ 2))
  refine (pullback_apply (fun q : ℂ => c.symm q⁻¹) μ q v).trans
    ((congrArg (μ (c.symm q⁻¹)) (funext fun i => ?_)).trans (h3.trans ?_))
  · rw [Subsingleton.elim i 0]
    exact h2 (v 0)
  · refine Eq.trans ?_ (discForm_apply q v).symm
    rw [norm_inv]
    have h4 : -(v 0 / q ^ 2) / q⁻¹ = -(v 0 / q) := by field_simp
    have h5 : conj q * v 0 = ((‖q‖ ^ 2 : ℝ) : ℂ) * (v 0 / q) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
      field_simp
    rw [h4, h5, im_ofReal_mul, neg_im]
    field_simp

/-- The differential of the one-form near the disc. -/
theorem IsAreaPrimitive.pullback_extDeriv_inv (hμ : IsAreaPrimitive a b c μ)
    (hc : IsSmoothChart 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c) (hct : closedBall 0 2 ⊆ c.target) {q : ℂ}
    (hq : 1 / 2 < ‖q‖) (hq1 : ‖q‖ ≤ 1) :
    pullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun q : ℂ => c.symm q⁻¹) (extDeriv 𝓘(ℝ, ℂ) μ) q =
      extDeriv 𝓘(ℝ, ℂ) (M := ℂ) discForm q := by
  have h1 : Continuous (extDeriv 𝓘(ℝ, ℂ) (M := ℂ) discForm) :=
    continuousOn_univ.1 (by
      have h := ((isSmoothForm_modelSpace_iff (I := 𝓘(ℝ, ℂ)) _).1
        isSmoothForm_discForm.extDeriv).continuousOn
      rwa [modelWithCornersSelf_coe, range_id] at h)
  refine pullback_inv_eq hc hct hμ.isSmoothForm.extDeriv h1 (fun q hq hq1 => ?_) hq hq1
  have h2 : IsOpen {q : ℂ | 1 / 2 < ‖q‖ ∧ ‖q‖ < 1} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  rw [← extDeriv_pullback_apply]
  · exact extDeriv_congr_of_eqOn h2 (fun q hq => hμ.pullback_inv hc hct hq.1 hq.2.le) ⟨hq, hq1⟩
  · filter_upwards [h2.mem_nhds ⟨hq, hq1⟩] with q hq using contMDiffAt_inv hc hct hq.1
  · exact hμ.isSmoothForm.differentiableWithinAt _

/-- **The area form on the boundary of the disc.** -/
theorem IsAreaPrimitive.extDeriv_pos_of_notMem_ball [IsManifold 𝓘(ℂ) ω S]
    (hμ : IsAreaPrimitive a b c μ) (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hct : closedBall 0 2 ⊆ c.target) {p : S} (hp : p ∉ c.symm '' ball 0 1) {v : ℂ} (hv : v ≠ 0) :
    0 < extDeriv 𝓘(ℝ, ℂ) μ p ![v, I * v] := by
  by_cases hp1 : p ∈ c.symm '' closedBall 0 1
  swap
  · exact hμ.extDeriv_pos p hp1 v hv
  obtain ⟨w, hw, rfl⟩ := hp1
  obtain ⟨q, rfl⟩ : ∃ q, q⁻¹ = w := ⟨w⁻¹, inv_inv w⟩
  have hq1 : ‖q‖ = 1 := by
    rw [← inv_eq_one, ← norm_inv]
    exact le_antisymm (mem_closedBall_zero_iff.1 hw)
      (not_lt.1 fun h => hp ⟨q⁻¹, mem_ball_zero_iff.2 h, rfl⟩)
  have hq0 : q ≠ 0 := norm_ne_zero_iff.1 (hq1.trans_ne one_ne_zero)
  have hqt : q⁻¹ ∈ c.target := hct (closedBall_subset_closedBall one_le_two hw)
  have hcr := FurtherProofs.ContactClass.Stein.mem_maximalAtlas_real hc
  have hcs : IsSmoothChart 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c :=
    ⟨contMDiffOn_of_mem_maximalAtlas hcr, contMDiffOn_symm_of_mem_maximalAtlas hcr⟩
  have hq2 : 1 / 2 < ‖q‖ := one_half_lt_one.trans_eq hq1.symm
  obtain ⟨A, hA⟩ : ∃ A : ℂ →L[ℂ] ℂ,
      HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun p => (c p)⁻¹) (c.symm q⁻¹) (A.restrictScalars ℝ) := by
    have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun p => (c p)⁻¹) (c.symm q⁻¹) := by
      refine MDifferentiableAt.comp (I' := 𝓘(ℂ)) (g := fun q : ℂ => q⁻¹) _ ?_
        (((contMDiffOn_of_mem_maximalAtlas hc).contMDiffAt
          (c.open_source.mem_nhds (c.map_target hqt))).mdifferentiableAt (by simp))
      rw [c.right_inv hqt]
      exact (differentiableAt_inv (inv_ne_zero hq0)).mdifferentiableAt
    exact ⟨_, h1.hasMFDerivAt.1, HasFDerivWithinAt.restrictScalars ℝ h1.hasMFDerivAt.2⟩
  have h1 (u : ℂ) : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun q : ℂ => c.symm q⁻¹) q (A u) = u := by
    have h1 : (fun q : ℂ => c.symm q⁻¹) ∘ (fun p => (c p)⁻¹) =ᶠ[𝓝 (c.symm q⁻¹)] id := by
      filter_upwards [c.open_source.mem_nhds (c.map_target hqt)] with p hp
      rw [Function.comp_apply, inv_inv, c.left_inv hp, id]
    have h2 := (contMDiffAt_inv hcs hct hq2).mdifferentiableAt (by simp)
    have h3 : (c (c.symm q⁻¹))⁻¹ = q := by rw [c.right_inv hqt, inv_inv]
    have h4 := mfderiv_comp_of_eq h2 hA.mdifferentiableAt h3
    rw [h1.mfderiv_eq, mfderiv_id, hA.mfderiv, h3] at h4
    exact (congrArg (fun B => B u) h4).symm
  have h2 := (congrArg (fun B => B ![A v, A (I * v)])
    (hμ.pullback_extDeriv_inv hcs hct hq2 hq1.le)).trans (extDeriv_discForm _ _ _)
  have h3 : A v ≠ 0 := fun h => hv ((h1 v).symm.trans ((congrArg _ h).trans (map_zero _)))
  have h4 : (conj (A v) * A (I * v)).im = ‖A v‖ ^ 2 := by
    have h5 : A (I * v) = I * A v := A.map_smul I v
    rw [h5, mul_left_comm, ← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_norm_sq]
    simp
  refine (sq_pos_of_pos (norm_pos_iff.2 h3)).trans_eq (h4.symm.trans (h2.symm.trans ?_))
  refine (pullback_apply (fun q : ℂ => c.symm q⁻¹) _ q _).trans
    (congrArg (extDeriv 𝓘(ℝ, ℂ) μ (c.symm q⁻¹)) (funext fun i => ?_))
  fin_cases i
  exacts [h1 v, h1 (I * v)]

end SeibergWitten.HeegaardPlug
