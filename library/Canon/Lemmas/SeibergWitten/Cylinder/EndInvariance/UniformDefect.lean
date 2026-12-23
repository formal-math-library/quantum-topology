/-
The defect of a turn converges uniformly when its coefficients do.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndInvariance.UniformCoefficients
import Canon.Lemmas.SeibergWitten.Cylinder.GluedSign.TurnedFactor

/-!
# Uniform convergence of defects

The defect of the turn by a field of directions is a continuous function of the structure
functions of the frame and of the field with its derivatives along the frame.  So on a manifold
which need not be compact it converges uniformly when these do and the limits are bounded.

## Main results

* `SeibergWitten.Cylinder.eventually_norm_defectTerm_sub_le`: the defects.
-/

open scoped Manifold ContDiff Topology
open Set Quaternion Manifold Filter Module Metric

set_option maxSynthPendingDepth 3

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ

/-- The coefficients: structure functions, derivatives of the field, the field. -/
private abbrev Coeff : Type :=
  (Fin 3 → Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) × (Fin 3 → ℝ)

private def baseValue (c : Fin 3 → Fin 3 → Fin 3 → ℝ) (v : V₈) : V₈ :=
  (0, fun k => ∑ m, c (k + 1) (k + 2) m * v.2.1 m, -∑ i, (∑ j, c j i j) * v.2.1 i)

private def defectValue (p : Coeff) (v : V₈) : V₈ :=
  (-(1 / 2) : ℝ) • (∑ i, formTurn p.2.2 (tripleClifford i (formTurn (p.2.1 i) v)) +
    formTurn p.2.2 (baseValue p.1 (formTurn p.2.2 v)) + baseValue p.1 v)

private def termValue (w : TripleSpace) (p : Coeff) : TripleSpace :=
  tripleEquiv (scaleFunction 2 (defectValue p (scaleFunction 2 (tripleEquiv.symm w))))

private theorem continuous_baseValue :
    Continuous fun p : (Fin 3 → Fin 3 → Fin 3 → ℝ) × V₈ => baseValue p.1 p.2 := by
  unfold baseValue
  fun_prop

private theorem continuous_termValue (w : TripleSpace) : Continuous (termValue w) := by
  have ht : ∀ {f : Coeff → Fin 3 → ℝ} {g : Coeff → V₈}, Continuous f → Continuous g →
      Continuous fun p => formTurn (f p) (g p) := fun hf hg =>
    (formTurn.continuous.comp hf).clm_apply hg
  have hq : Continuous fun p : Coeff => p.2.2 := continuous_snd.comp continuous_snd
  set v := scaleFunction 2 (tripleEquiv.symm w)
  refine tripleEquiv.continuous.comp ((scaleFunction 2).continuous.comp ?_)
  show Continuous fun p : Coeff => defectValue p v
  refine ((((continuous_finsetSum _ fun i _ => ht hq
    ((tripleClifford i).continuous_of_finiteDimensional.comp
      (ht ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
        continuous_const))).add
    (ht hq (continuous_baseValue.comp (continuous_fst.prodMk (ht hq continuous_const))))).add
    (continuous_baseValue.comp (continuous_fst.prodMk continuous_const))).const_smul (-(1 / 2) : ℝ))

variable {α : Type*} {l : Filter α}

/-- Maps of a space of finite dimension converge uniformly in norm when their values do. -/
private theorem eventually_forall_norm_sub_le_of_apply {X V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {u : α → X → V →L[ℝ] W} {u₀ : X → V →L[ℝ] W}
    (h : ∀ v, ∀ ε > 0, ∀ᶠ n in l, ∀ x, ‖u n x v - u₀ x v‖ ≤ ε) :
    ∀ ε > 0, ∀ᶠ n in l, ∀ x, ‖u n x - u₀ x‖ ≤ ε := by
  intro ε hε
  set b := Module.finBasis ℝ V
  obtain ⟨C, hC0, hC⟩ := b.exists_opNorm_le (F := W)
  filter_upwards [eventually_all.2 fun i => h (b i) (ε / C) (div_pos hε hC0)] with n hn x
  refine (hC (div_nonneg hε.le hC0.le) fun i => ?_).trans (mul_div_cancel₀ ε hC0.ne').le
  rw [sub_apply]
  exact hn i x

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {e' : α → Fin 3 → (x : M) → TangentSpace I x}
  {he' : ∀ n, IsLocalFrameOn I E ∞ (e' n) univ}

/-- The value of a defect in terms of its coefficients. -/
private theorem defectTerm_apply (he : IsLocalFrameOn I E ∞ e univ) (q : M → Fin 3 → ℝ) (x : M)
    (w : TripleSpace) : defectTerm he q x w = termValue w
      (fun i j k => structureFunction he i j k x, fun i => frameDeriv e i q x, q x) := by
  unfold defectTerm termValue
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  simp only [ContinuousLinearEquiv.coe_coe, turnDefect_apply, defectValue, baseValue,
    formBase_apply, frameDivergence]

/-- **The defects converge uniformly** when the structure functions and the fields with their
derivatives do, towards bounded limits. -/
theorem eventually_norm_defectTerm_sub_le {q' : α → M → Fin 3 → ℝ} {q : M → Fin 3 → ℝ} {R : ℝ}
    (hR : ∀ x, (∀ i j k, |structureFunction he i j k x| ≤ R) ∧
      (∀ i, ‖frameDeriv e i q x‖ ≤ R) ∧ ‖q x‖ ≤ R)
    (hs : ∀ ε > 0, ∀ᶠ n in l, ∀ x i j k,
      |structureFunction (he' n) i j k x - structureFunction he i j k x| ≤ ε)
    (hq : ∀ ε > 0, ∀ᶠ n in l, ∀ x, ‖q' n x - q x‖ ≤ ε ∧
      ∀ i, ‖frameDeriv (e' n) i (q' n) x - frameDeriv e i q x‖ ≤ ε) :
    ∀ ε > 0, ∀ᶠ n in l, ∀ x, ‖defectTerm (he' n) (q' n) x - defectTerm he q x‖ ≤ ε := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact fun ε _ => Eventually.of_forall fun n x => hM.elim x
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR x₀).2.2
  let J : α → M → Coeff := fun n x =>
    (fun i j k => structureFunction (he' n) i j k x, fun i => frameDeriv (e' n) i (q' n) x, q' n x)
  let J₀ : M → Coeff := fun x =>
    (fun i j k => structureFunction he i j k x, fun i => frameDeriv e i q x, q x)
  have hJ₀ : ∀ x, ‖J₀ x‖ ≤ R := fun x => max_le
    ((pi_norm_le_iff_of_nonneg hR0).2 fun i => (pi_norm_le_iff_of_nonneg hR0).2 fun j =>
      (pi_norm_le_iff_of_nonneg hR0).2 fun k => (hR x).1 i j k)
    (max_le ((pi_norm_le_iff_of_nonneg hR0).2 (hR x).2.1) (hR x).2.2)
  have hJ : ∀ ε > 0, ∀ᶠ n in l, ∀ x, ‖J n x - J₀ x‖ ≤ ε := fun ε hε => by
    filter_upwards [hs ε hε, hq ε hε] with n h1 h2 x
    exact max_le
      ((pi_norm_le_iff_of_nonneg hε.le).2 fun i => (pi_norm_le_iff_of_nonneg hε.le).2 fun j =>
        (pi_norm_le_iff_of_nonneg hε.le).2 fun k => h1 x i j k)
      (max_le ((pi_norm_le_iff_of_nonneg hε.le).2 (h2 x).2) (h2 x).1)
  refine eventually_forall_norm_sub_le_of_apply (V := TripleSpace) (W := TripleSpace)
    fun w ε hε => ?_
  filter_upwards [eventually_forall_norm_comp_sub_le (F := termValue w)
    (isCompact_closedBall (0 : Coeff) R) (fun y _ => (continuous_termValue w).continuousAt)
    (fun x => mem_closedBall_zero_iff.2 (hJ₀ x)) hJ ε hε] with n h x
  rw [defectTerm_apply, defectTerm_apply]
  exact h x

end SeibergWitten.Cylinder

end
