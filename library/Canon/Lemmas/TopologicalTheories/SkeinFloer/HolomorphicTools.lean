/-
Tools for holomorphic normal forms: parametrised integrals, local biholomorphisms, square roots.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Matrix.Normed

/-!
# Tools for holomorphic normal forms

## Main results

* `FarTopology.SkeinFloer.analyticOnNhd_intervalIntegral`: an integral over `[0, 1]` of an
  analytic function of several variables is analytic in the parameter.
* `FarTopology.SkeinFloer.exists_biholomorphism`: the inverse function theorem with an inverse
  analytic on the whole target.
* `FarTopology.SkeinFloer.exists_matrix_sqrt`: near the identity a symmetric matrix is the square
  of a symmetric matrix depending analytically on it.
-/

open Set Filter Topology Metric MeasureTheory
open scoped Matrix Interval

noncomputable section

namespace FarTopology.SkeinFloer

universe u

/-- An integral over `[0, 1]` of an analytic function of a parameter and of a complex variable is
analytic in the parameter. -/
theorem analyticOnNhd_intervalIntegral {P G : Type u} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [FiniteDimensional ℂ P] [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
    {ψ : P × ℂ → G} {U : Set P} (hU : IsOpen U)
    (hψ : ∀ p ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ ψ (p, (t : ℂ))) :
    AnalyticOnNhd ℂ (fun p => ∫ t in (0 : ℝ)..1, ψ (p, (t : ℂ))) U := by
  have := FiniteDimensional.complete ℂ G
  have := FiniteDimensional.proper ℂ P
  refine StableMappingClass.Moduli.analyticOnNhd_of_differentiableOn hU fun p₀ hp₀ => ?_
  obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hp₀)
  let F' : P → ℝ → P →L[ℂ] G := fun p t =>
    (fderiv ℂ ψ (p, (t : ℂ))).comp (ContinuousLinearMap.inl ℂ P ℂ)
  have hF' : ∀ p ∈ U, ∀ t ∈ Icc (0 : ℝ) 1,
      ContinuousAt (fun q : P × ℝ => F' q.1 q.2) (p, t) := fun p hp t ht => by
    have h1 : ContinuousAt (fderiv ℂ ψ) (p, (t : ℂ)) := (hψ p hp t ht).fderiv.continuousAt
    exact ((h1.comp_of_eq (f := fun q : P × ℝ => (q.1, (q.2 : ℂ))) (by fun_prop) rfl).clm_comp
      continuousAt_const)
  have hcont : ∀ p ∈ U, ∀ t ∈ Icc (0 : ℝ) 1,
      ContinuousAt (fun s : ℝ => ψ (p, (s : ℂ))) t := fun p hp t ht =>
    (hψ p hp t ht).continuousAt.comp_of_eq (by fun_prop) rfl
  obtain ⟨C, hC⟩ := ((isCompact_closedBall p₀ r).prod (isCompact_Icc (a := (0 : ℝ))
    (b := 1))).exists_bound_of_continuousOn (f := fun q : P × ℝ => F' q.1 q.2)
      fun q hq => (hF' q.1 (hrU hq.1) q.2 hq.2).continuousWithinAt
  have hI : Ι (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 := by
    rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self
  have key := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℂ)
    (μ := volume) (a := (0 : ℝ)) (b := 1) (F := fun p t => ψ (p, (t : ℂ))) (F' := F')
    (bound := fun _ => C) (ball_mem_nhds p₀ hr)
    (by
      filter_upwards [hU.mem_nhds hp₀] with p hp
      exact ((continuousOn_of_forall_continuousAt (hcont p hp)).aestronglyMeasurable
        measurableSet_Icc).mono_set hI)
    ((continuousOn_of_forall_continuousAt (hcont p₀ hp₀)).intervalIntegrable_of_Icc zero_le_one)
    (((continuousOn_of_forall_continuousAt fun t ht =>
      (hF' p₀ hp₀ t ht).comp_of_eq (f := fun s : ℝ => (p₀, s)) (by fun_prop) rfl
        ).aestronglyMeasurable measurableSet_Icc).mono_set hI)
    (ae_of_all _ fun t ht p hp => hC (p, t) ⟨ball_subset_closedBall hp, hI ht⟩)
    intervalIntegrable_const
    (ae_of_all _ fun t ht p hp => by
      have h := (hψ p (hrU (ball_subset_closedBall hp)) t (hI ht)).differentiableAt.hasFDerivAt
      exact h.comp p (hasFDerivAt_prodMk_left p (t : ℂ)))
  exact key.differentiableAt.differentiableWithinAt

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- A map analytic at a point with invertible derivative there is near it an open partial
homeomorphism, analytic with analytic inverse, with invertible derivative everywhere, and with
source in a prescribed neighbourhood. -/
theorem exists_biholomorphism {f : E → F} {a : E} (hf : AnalyticAt ℂ f a) {i : E ≃L[ℂ] F}
    (hi : HasFDerivAt f (i : E →L[ℂ] F) a) {s : Set E} (hs : s ∈ 𝓝 a) :
    ∃ e : OpenPartialHomeomorph E F, a ∈ e.source ∧ e.source ⊆ s ∧ (e : E → F) = f ∧
      AnalyticOnNhd ℂ e e.source ∧ AnalyticOnNhd ℂ e.symm e.target ∧
      ∀ x ∈ e.source, ∃ j : E ≃L[ℂ] F, HasFDerivAt e (j : E →L[ℂ] F) x := by
  have hstrict : HasStrictFDerivAt f (i : E →L[ℂ] F) a := by
    simpa [hi.fderiv] using hf.hasStrictFDerivAt
  have hev : ∀ᶠ x in 𝓝 a, AnalyticAt ℂ f x ∧ fderiv ℂ f x ∈
      range ((↑) : (E ≃L[ℂ] F) → E →L[ℂ] F) := by
    refine hf.eventually_analyticAt.and (hf.fderiv.continuousAt.preimage_mem_nhds ?_)
    exact (ContinuousLinearEquiv.isOpen (𝕜 := ℂ) (E := E) (F := F)).mem_nhds
      ⟨i, hi.fderiv.symm⟩
  obtain ⟨W, hW, hWo, haW⟩ := _root_.mem_nhds_iff.1 (inter_mem hev hs)
  refine ⟨(hstrict.toOpenPartialHomeomorph f).restrOpen W hWo, ?_, fun x hx => (hW hx.2).2, ?_,
    fun x hx => ?_, fun y hy => ?_, fun x hx => ?_⟩
  · exact ⟨hstrict.mem_toOpenPartialHomeomorph_source, haW⟩
  · simp
  · simpa using (hW hx.2).1.1
  · set e := (hstrict.toOpenPartialHomeomorph f).restrOpen W hWo with he
    have hx : e.symm y ∈ W := (e.map_target hy).2
    obtain ⟨j, hj⟩ := (hW hx).1.2
    refine e.analyticAt_symm (i := j) hy ?_ ?_
    · simpa [he] using (hW hx).1.1
    · simpa [he] using hj.symm
  · obtain ⟨j, hj⟩ := (hW hx.2).1.2
    exact ⟨j, by simpa [hj] using (hW hx.2).1.1.differentiableAt.hasFDerivAt⟩

open scoped Matrix.Norms.Operator in
/-- Near the identity a symmetric matrix is the square of a symmetric matrix which depends
analytically on it. -/
theorem exists_matrix_sqrt (m : ℕ) :
    ∃ R : Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ,
      R 1 = 1 ∧ AnalyticAt ℂ R 1 ∧
        ∀ᶠ M in 𝓝 1, R M * R M = M ∧ (M.IsSymm → (R M).IsSymm) := by
  have := FiniteDimensional.complete ℂ (Matrix (Fin m) (Fin m) ℂ)
  let sq : Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ := fun A => A * A
  have hsq : AnalyticAt ℂ sq 1 := analyticAt_id.mul analyticAt_id
  let i : Matrix (Fin m) (Fin m) ℂ ≃L[ℂ] Matrix (Fin m) (Fin m) ℂ :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℂ) two_ne_zero)
  have hi : HasFDerivAt sq (i : Matrix (Fin m) (Fin m) ℂ →L[ℂ] _) 1 := by
    refine ((hasFDerivAt_id (1 : Matrix (Fin m) (Fin m) ℂ)).mul'
      (hasFDerivAt_id 1)).congr_fderiv ?_
    ext A : 1
    change 1 * A + A * 1 = (2 : ℂ) • A
    rw [one_mul, mul_one, two_smul]
  obtain ⟨e, h1, -, he, -, hsymm, -⟩ := exists_biholomorphism hsq hi (univ_mem (α := _))
  have h1t : (1 : Matrix (Fin m) (Fin m) ℂ) ∈ e.target := by
    simpa [he, sq] using e.map_source h1
  have hR1 : e.symm 1 = 1 := by
    conv_lhs => rw [show (1 : Matrix (Fin m) (Fin m) ℂ) = e 1 by simp [he, sq], e.left_inv h1]
  refine ⟨e.symm, hR1, hsymm 1 h1t, ?_⟩
  have htr : Tendsto (fun M => (e.symm M)ᵀ) (𝓝 1) (𝓝 (1 : Matrix (Fin m) (Fin m) ℂ)) := by
    have hc : Continuous fun A : Matrix (Fin m) (Fin m) ℂ => Aᵀ :=
      Continuous.matrix_transpose continuous_id
    have := hc.continuousAt.tendsto.comp (hsymm 1 h1t).continuousAt.tendsto
    rw [hR1, Matrix.transpose_one] at this
    exact this
  filter_upwards [e.open_target.mem_nhds h1t, htr.eventually (e.open_source.mem_nhds h1)]
    with M hM hMt
  have hsqR : e.symm M * e.symm M = M := by
    simpa [he, sq] using e.right_inv hM
  refine ⟨hsqR, fun hs => ?_⟩
  have h := e.left_inv hMt
  rw [he] at h
  simp only [sq] at h
  rw [← Matrix.transpose_mul, hsqR, hs.eq] at h
  exact h.symm

end FarTopology.SkeinFloer
