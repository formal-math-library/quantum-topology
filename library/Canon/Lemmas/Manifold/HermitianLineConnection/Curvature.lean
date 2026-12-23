/-
The curvature form of a Hermitian line bundle with unitary connection.
-/
import Canon.Geometry.Manifold.HermitianLineConnection
import Canon.Lemmas.Manifold.DifferentialForm.LocalSmooth
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The curvature form of a connection on a line bundle

Two connection forms differ, near each point where both frames are defined, by the derivative of
the argument of the transition function, so their exterior derivatives agree.  Hence there is
exactly one form `w` with `dθ_i = -2π w` on every domain, and it is smooth and closed.

## Main results

* `Manifold.HermitianLineConnection.exists_form_sub_eq_mfderiv`: the difference of two connection
  forms is locally exact.
* `Manifold.HermitianLineConnection.extDeriv_form_eq`: `dθ_i = dθ_j` where both are defined.
* `Manifold.HermitianLineConnection.exists_hasCurvature`: the curvature form exists.
* `Manifold.HermitianLineConnection.HasCurvature.eq`: it is unique.
* `Manifold.HermitianLineConnection.HasCurvature.isSmoothForm`,
  `Manifold.HermitianLineConnection.HasCurvature.extDeriv_eq_zero`: it is smooth and closed.
-/

open Set Filter
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace Manifold.HermitianLineConnection

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] (B : HermitianLineConnection I M)

/-- Transition functions have no zeros. -/
theorem inner_frame_ne_zero {i j : B.Index} {x : M} (hi : x ∈ B.domain i) (hj : x ∈ B.domain j) :
    inner ℂ (B.frame i x) (B.frame j x) ≠ 0 := by
  have h0 : B.frame i x ≠ 0 := fun h => by simpa [h] using B.norm_frame i x hi
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' (B.frame i x) h0).1 (B.finrank_line x)
    (B.frame j x)
  have ha0 : a ≠ 0 := fun h => by simpa [h, ← ha] using B.norm_frame j x hj
  rw [← ha, inner_smul_right, inner_self_eq_norm_sq_to_K, B.norm_frame i x hi]
  simpa using ha0

/-- A connection form is smooth at each point of its domain, read in the chart at the point. -/
theorem contDiffWithinAt_form {i : B.Index} {x : M} (hx : x ∈ B.domain i) :
    ContDiffWithinAt ℝ ∞ (formInChartB I x (B.form i)) (range I) (extChartAt I x x) := by
  refine (B.contDiffOn_form i x _ ⟨mem_extChartAt_target x, ?_⟩).mono_of_mem_nhdsWithin
    (inter_mem (extChartAt_target_mem_nhdsWithin x) ?_)
  · simpa [mem_preimage, extChartAt_to_inv] using hx
  · refine ((continuousOn_extChartAt_symm x _ (mem_extChartAt_target x)).mono_of_mem_nhdsWithin
      (extChartAt_target_mem_nhdsWithin x)).preimage_mem_nhdsWithin ?_
    rw [extChartAt_to_inv]
    exact (B.isOpen_domain i).mem_nhds hx

/-- Near a point of two domains the difference of the connection forms is the derivative of a
smooth function, namely the argument of the transition function. -/
theorem exists_form_sub_eq_mfderiv (i j : B.Index) {x : M}
    (hx : x ∈ B.domain i ∩ B.domain j) :
    ∃ (V : Set M) (φ : M → ℝ), IsOpen V ∧ x ∈ V ∧ V ⊆ B.domain i ∩ B.domain j ∧
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ φ V ∧
      ∀ y ∈ V, ∀ v : TangentSpace I y,
        (mfderiv I 𝓘(ℝ, ℝ) φ y v : ℝ) = B.form j y ![v] - B.form i y ![v] := by
  set c : M → ℂ := fun y => inner ℂ (B.frame i y) (B.frame j y) with hc
  set k : ℂ := conj (c x) with hk
  set U : Set M := B.domain i ∩ B.domain j
  have hUo : IsOpen U := (B.isOpen_domain i).inter (B.isOpen_domain j)
  have hcs : ContMDiffOn I 𝓘(ℝ, ℂ) ∞ c U := B.contMDiffOn_transition i j
  refine ⟨U ∩ (fun y => k * c y) ⁻¹' Complex.slitPlane, fun y => (Complex.log (k * c y)).im,
    (continuousOn_const.mul hcs.continuousOn).isOpen_inter_preimage hUo Complex.isOpen_slitPlane,
    ⟨hx, ?_⟩, inter_subset_left, ?_, ?_⟩
  · have h0 : c x ≠ 0 := B.inner_frame_ne_zero hx.1 hx.2
    refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
    simp only [hk]
    rw [← Complex.normSq_eq_conj_mul_self]
    simpa using Complex.normSq_pos.2 h0
  · intro y hy
    have hg : ContDiffAt ℝ ∞ (fun z : ℂ => (Complex.log (k * z)).im) (c y) :=
      Complex.imCLM.contDiff.contDiffAt.comp (c y)
        (((Complex.contDiffAt_log hy.2).restrict_scalars ℝ).comp (c y)
          (contDiff_const.mul contDiff_id).contDiffAt)
    exact hg.contMDiffAt.comp_contMDiffWithinAt y ((hcs y hy.1).mono inter_subset_left)
  · intro y hy v
    have hcd : MDifferentiableAt I 𝓘(ℝ, ℂ) c y :=
      ((hcs y hy.1).contMDiffAt (hUo.mem_nhds hy.1)).mdifferentiableAt (by simp)
    have hlin : HasDerivAt (fun z : ℂ => k * z) k (c y) := by
      simpa using (hasDerivAt_id (c y)).const_mul k
    have hlog : HasDerivAt (fun z : ℂ => Complex.log (k * z)) ((k * c y)⁻¹ * k) (c y) :=
      (Complex.hasDerivAt_log hy.2).comp (c y) hlin
    set L : ℂ →L[ℝ] ℝ := Complex.imCLM ∘L
      (ContinuousLinearMap.toSpanSingleton ℂ ((k * c y)⁻¹ * k)).restrictScalars ℝ with hL
    have hg : HasFDerivAt (fun z : ℂ => (Complex.log (k * z)).im) L (c y) :=
      Complex.imCLM.hasFDerivAt.comp (c y) (hlog.hasFDerivAt.restrictScalars ℝ)
    have hcomp : mfderiv I 𝓘(ℝ, ℝ) (fun y => (Complex.log (k * c y)).im) y =
        L.comp (mfderiv I 𝓘(ℝ, ℂ) c y) :=
      (hg.hasMFDerivAt.comp y hcd.hasMFDerivAt).mfderiv
    rw [hcomp]
    show L (mfderiv I 𝓘(ℝ, ℂ) c y v) = _
    rw [B.mfderiv_transition i j y hy.1 v]
    have h0 : k * c y ≠ 0 := Complex.slitPlane_ne_zero hy.2
    have e : Complex.I * ((B.form j y ![v] - B.form i y ![v] : ℝ) : ℂ) * c y *
        ((k * c y)⁻¹ * k) = Complex.I * ((B.form j y ![v] - B.form i y ![v] : ℝ) : ℂ) := by
      field_simp [left_ne_zero_of_mul h0, right_ne_zero_of_mul h0]
    simp only [hL, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul, Complex.imCLM_apply]
    rw [e]
    simp

/-- Where two frames are defined their connection forms have the same exterior derivative. -/
theorem extDeriv_form_eq (i j : B.Index) {x : M} (hi : x ∈ B.domain i) (hj : x ∈ B.domain j) :
    extDeriv I (B.form i) x = extDeriv I (B.form j) x := by
  obtain ⟨V, φ, hVo, hxV, hVsub, hφ, hdφ⟩ := B.exists_form_sub_eq_mfderiv i j ⟨hi, hj⟩
  set ψ : (y : M) → TangentSpace I y [⋀^Fin 0]→L[ℝ] ℝ :=
    fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I y) (Fin 0) (φ y) with hψ
  have hψs : ∀ y ∈ V, ContDiffWithinAt ℝ ∞ (formInChartB I y ψ) (range I) (extChartAt I y y) := by
    intro y hy
    rw [hψ, formInChart_constOfIsEmpty]
    exact (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℝ (Fin 0)).contDiff.comp_contDiffWithinAt
      (contMDiffAt_iff.1 ((hφ y hy).contMDiffAt (hVo.mem_nhds hy))).2
  have heq : ∀ y ∈ V, B.form j y = (B.form i + extDeriv I ψ) y := by
    intro y hy
    refine ContinuousAlternatingMap.ext fun w => ?_
    have hw : w = ![w 0] := funext fun a => by fin_cases a; rfl
    rw [hw]
    show B.form j y ![w 0] = B.form i y ![w 0] + extDeriv I ψ y ![w 0]
    rw [hψ, extDeriv_constOfIsEmpty_apply φ y
      (((hφ y hy).contMDiffAt (hVo.mem_nhds hy)).mdifferentiableAt (by simp)), hdφ y hy]
    ring
  rw [extDeriv_congr_of_eqOn hVo heq hxV,
    extDeriv_add_apply ((B.contDiffWithinAt_form hi).differentiableWithinAt (by simp))
      ((contDiffWithinAt_formInChart_extDeriv hVo hψs hxV).differentiableWithinAt (by simp)),
    extDeriv_extDeriv_apply hVo hψs hxV, add_zero]

/-- The connection has a curvature form. -/
theorem exists_hasCurvature : ∃ w, B.HasCurvature w := by
  choose ι hι using B.exists_mem_domain
  refine ⟨fun x => -((2 * Real.pi)⁻¹ • extDeriv I (B.form (ι x)) x), fun i x hx => ?_⟩
  rw [B.extDeriv_form_eq i (ι x) hx (hι x), smul_neg, neg_neg, smul_smul,
    mul_inv_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero), one_smul]

namespace HasCurvature

variable {B} {w w' : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}

/-- The curvature form is `-1/2π` times the derivative of any connection form. -/
theorem apply_eq (h : B.HasCurvature w) {i : B.Index} {x : M} (hx : x ∈ B.domain i) :
    w x = -((2 * Real.pi)⁻¹ • extDeriv I (B.form i) x) := by
  rw [h i x hx, smul_neg, neg_neg, smul_smul,
    inv_mul_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero), one_smul]

/-- The curvature form is unique. -/
theorem eq (h : B.HasCurvature w) (h' : B.HasCurvature w') : w = w' := by
  funext x
  obtain ⟨i, hi⟩ := B.exists_mem_domain x
  rw [h.apply_eq hi, h'.apply_eq hi]

/-- On each domain the curvature form agrees with a multiple of an exterior derivative. -/
theorem eqOn (h : B.HasCurvature w) (i : B.Index) :
    ∀ y ∈ B.domain i, w y = ((-(2 * Real.pi)⁻¹) • extDeriv I (B.form i)) y := fun y hy => by
  rw [h.apply_eq hy]
  exact (neg_smul (2 * Real.pi)⁻¹ (extDeriv I (B.form i) y)).symm

/-- The curvature form is smooth. -/
theorem isSmoothForm (h : B.HasCurvature w) : IsSmoothForm I w := by
  intro x₀ z hz
  refine (contDiffWithinAt_formInChart x₀ hz ?_).mono (extChartAt_target_subset_range x₀)
  set y : M := (extChartAt I x₀).symm z
  obtain ⟨i, hi⟩ := B.exists_mem_domain y
  have hev := formInChart_eventuallyEq_of_eventuallyEq y (mem_extChartAt_target (I := I) y)
    (η := w) (η' := (-(2 * Real.pi)⁻¹) • extDeriv I (B.form i))
    (by rw [extChartAt_to_inv]; exact eventually_of_mem ((B.isOpen_domain i).mem_nhds hi) (h.eqOn i))
  refine ContDiffWithinAt.congr_of_eventuallyEq ?_ hev (hev.self_of_nhdsWithin (mem_range_self _))
  rw [formInChart_smul]
  exact (contDiffWithinAt_formInChart_extDeriv (B.isOpen_domain i)
    (fun a ha => B.contDiffWithinAt_form ha) hi).const_smul (-(2 * Real.pi)⁻¹)

/-- The curvature form is closed. -/
theorem extDeriv_eq_zero (h : B.HasCurvature w) : extDeriv I w = 0 := by
  funext x
  obtain ⟨i, hi⟩ := B.exists_mem_domain x
  rw [extDeriv_congr_of_eqOn (B.isOpen_domain i) (h.eqOn i) hi, extDeriv_smul]
  show (-(2 * Real.pi)⁻¹) • extDeriv I (extDeriv I (B.form i)) x = 0
  rw [extDeriv_extDeriv_apply (B.isOpen_domain i) (fun a ha => B.contDiffWithinAt_form ha) hi,
    smul_zero]

end HasCurvature

end Manifold.HermitianLineConnection
