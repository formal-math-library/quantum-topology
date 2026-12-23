/-
The linearised monopole operator on cut-off jets carried along an identification.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.CutOff.Direction
import Canon.Lemmas.SeibergWitten.LinearizationFredholm.Triple
import Canon.Lemmas.SeibergWitten.MonopoleMap.Operator
import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# The linearised operator and cut-off functions

Let `j` identify open sets of two framed three-manifolds and carry the directions of the fields
`u'`, `u` into each other.  On the source the linearised operators are then given by the same
formula.  So on a jet cut off by `χ` and carried along `j` the operator is `χ` times the operator,
up to a constant times `|dχ|` and the difference of the configurations, with one constant for all
manifolds.

## Main definitions

* `SeibergWitten.Cylinder.cutConstant`: the constant.

## Main results

* `SeibergWitten.Cylinder.linearizationSymbol_of_identification`: the formulas agree.
* `SeibergWitten.Cylinder.norm_symbol_cut_le`: the operator on a cut-off jet.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter Manifold Quaternion Manifold.SobolevEmbedding

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

/-- The components of the direction are at most one in absolute value. -/
theorem norm_direction_le_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {e : Fin 3 → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x) (x : M) :
    ‖direction he u x‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  rw [direction, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  refine inv_mul_le_one_of_le₀ ?_ (Real.sqrt_nonneg _)
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun k _ => sq_nonneg (he.coeff k x (u x)))
    (Finset.mem_univ i))

/-- **One bound for the term linear in the configuration.** -/
theorem exists_norm_potentialAt_le :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : Fin 3 → ℝ), ‖n‖ ≤ 1 → ∀ (c : C₇) (v : V₈),
      ‖potentialAt n c v‖ ≤ K * ‖c‖ * ‖v‖ := by
  have hcont : Continuous fun p : (Fin 3 → ℝ) × C₇ × V₈ => ‖potentialAt p.1 p.2.1 p.2.2‖ := by
    simp only [potentialAt_apply, linearizationCross_apply, linearizationCrossFun,
      quadraticPolar_im, spinorInner]
    have hq : Continuous fun n : Fin 3 → ℝ => imQ n := continuous_imQ
    have hre : Continuous fun w : ℍ[ℝ] => w.re := Quaternion.continuous_re
    simp only [spinorSMul, clifford]
    fun_prop
  obtain ⟨K, hK⟩ := ((isCompact_closedBall (0 : Fin 3 → ℝ) 1).prod
    ((isCompact_closedBall (0 : C₇) 1).prod (isCompact_closedBall (0 : V₈) 1))
      ).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨K, (norm_nonneg _).trans (hK (0, 0, 0) (by simp)), fun n hn c v => ?_⟩
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have h := hK (n, ‖c‖⁻¹ • c, ‖v‖⁻¹ • v) (by simp [norm_smul, hn, hc, hv])
  simp only [map_smul, smul_apply, norm_smul, norm_inv, norm_norm] at h
  field_simp at h
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),
    div_le_iff₀ (mul_pos (norm_pos_iff.2 hv) (norm_pos_iff.2 hc))] at h
  linarith [h]

/-- The constant of the commutator of the operator with cut-off functions, the same for all
framed manifolds. -/
def cutConstant : ℝ :=
  (∑ i, ‖doubleFunction ∘L frameClifford i ∘L doubleFunction‖) +
    exists_norm_potentialAt_le.choose * ‖(tripleEquiv.symm : TripleSpace →L[ℝ] V₈)‖

/-- It is not negative. -/
theorem cutConstant_nonneg : 0 ≤ cutConstant :=
  add_nonneg (Finset.sum_nonneg fun _ _ => ContinuousLinearMap.opNorm_nonneg _)
    (mul_nonneg exists_norm_potentialAt_le.choose_spec.1
      (ContinuousLinearMap.opNorm_nonneg _))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {e : Fin 3 → (x : M) → TangentSpace I x} {e' : Fin 3 → (x : N) → TangentSpace I' x}
  {j : OpenPartialHomeomorph N M}

variable {he : IsLocalFrameOn I E ∞ e univ} {he' : IsLocalFrameOn I' E ∞ e' univ}
  {u : (x : M) → TangentSpace I x} {u' : (x : N) → TangentSpace I' x}

/-- **The operators agree** where the frames and the directions do. -/
theorem linearizationSymbol_of_identification (hj : IsFrameIdentification e' e j)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hdir : ∀ x ∈ j.source, direction he' u' x = direction he u (j x)) {x : N}
    (hx : x ∈ j.source) (ψ : ℍ[ℝ]) (a : Fin 3 → ℝ) (J : V₈ × (Fin 3 → V₈)) :
    linearizationSymbol he' u' x ψ a J = linearizationSymbol he u (j x) ψ a J := by
  have hS : ∀ i k l, structureFunction he' i k l x = structureFunction he i k l (j x) :=
    fun i k l => hj.structureFunction_eq (he := he) (he' := he') hx i k l
  have hdiv : ∀ i, frameDivergence he' i x = frameDivergence he i (j x) :=
    fun i => hj.frameDivergence_eq (he := he) (he' := he') hx i
  have hspin : ∀ i, spinCoeff he' i x = spinCoeff he i (j x) := fun i => by
    simp only [spinCoeff, frameLeviCivitaCoeff, hS]
    rfl
  have hd : ∀ i, frameDeriv e' i (fun y => imQ (direction he' u' y)) x =
      frameDeriv e i (fun y => imQ (direction he u y)) (j x) := fun i => by
    have hev : (fun y => imQ (direction he' u' y)) =ᶠ[𝓝 x]
        (fun y => imQ (direction he u y)) ∘ j := by
      filter_upwards [j.open_source.mem_nhds hx] with y hy
      rw [Function.comp_apply, hdir y hy]
    have hdiff : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => imQ (direction he u y)) (j x) :=
      (imQCLM.contMDiff.comp (contMDiff_direction he u hu.1 hu.2)).mdifferentiableAt
        (by simp)
    exact (congrArg (fun L : TangentSpace I' x →L[ℝ] ℍ[ℝ] => L (e' i x))
      (hev.mfderiv_eq (I := I') (I' := 𝓘(ℝ, ℍ[ℝ])))).trans (hj.frameDeriv_comp hx i hdiff)
  refine Prod.ext ?_ (Prod.ext (funext fun k => ?_) ?_) <;>
    simp only [linearizationSymbol, linearizationSpinor, linearizationForm,
      linearizationFunction, dirac, spinorDeriv, hS, hdiv, hspin, hd, hdir x hx]

/-- **The operator on a cut-off jet** carried along the identification is the cut-off times the
operator, up to the derivative of the cut-off and the change of the configuration. -/
theorem norm_symbol_cut_le (hj : IsFrameIdentification e' e j)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hdir : ∀ x ∈ j.source, direction he' u' x = direction he u (j x)) {x : N} (hx : x ∈ j.source)
    (c' c : C₇) (χ : ℝ) (dχ : Fin 3 → ℝ) (J : V₈ × (Fin 3 → V₈)) :
    ‖tripleEquiv (linearizationSymbol he' u' x c'.1 c'.2
          (χ • J.1, fun i => χ • J.2 i + dχ i • J.1)) -
        χ • tripleEquiv (linearizationSymbol he u (j x) c.1 c.2 J)‖ ≤
      cutConstant * (‖dχ‖ + |χ| * ‖c' - c‖) * ‖tripleEquiv J.1‖ := by
  set P : Fin 3 → TripleSpace →L[ℝ] TripleSpace := fun i =>
    doubleFunction ∘L frameClifford i ∘L doubleFunction
  set K := exists_norm_potentialAt_le.choose
  obtain ⟨hK0, hK⟩ : 0 ≤ K ∧ ∀ (n : Fin 3 → ℝ), ‖n‖ ≤ 1 → ∀ (c : C₇) (v : V₈),
      ‖potentialAt n c v‖ ≤ K * ‖c‖ * ‖v‖ := exists_norm_potentialAt_le.choose_spec
  set K₁ := ∑ i, ‖P i‖
  set K₂ := K * ‖(tripleEquiv.symm : TripleSpace →L[ℝ] V₈)‖
  show _ ≤ (K₁ + K₂) * _ * _
  set v := tripleEquiv J.1
  have h : tripleEquiv (linearizationSymbol he' u' x c'.1 c'.2
        (χ • J.1, fun i => χ • J.2 i + dχ i • J.1)) -
      χ • tripleEquiv (linearizationSymbol he u (j x) c.1 c.2 J) =
      (∑ i, dχ i • P i v) + χ • potentialAt (direction he u (j x)) (c' - c) J.1 := by
    rw [linearizationSymbol_of_identification hj hu hdir hx]
    rw [linearizationSymbol_eq_add he u (j x) c', linearizationSymbol_eq_add he u (j x) c J]
    have h0 : linearizationSymbol he u (j x) 0 0 (χ • J.1, 0) =
        χ • linearizationSymbol he u (j x) 0 0 (J.1, 0) := by
      rw [← linearizationSymbol_smul]
      simp
    simp only [h0, map_smul, map_add, smul_add, Finset.smul_sum, Finset.sum_add_distrib, map_sub,
      sub_apply, smul_sub]
    simp only [P, ContinuousLinearMap.comp_apply, v]
    abel
  have hJ : ‖J.1‖ ≤ ‖(tripleEquiv.symm : TripleSpace →L[ℝ] V₈)‖ * ‖v‖ := by
    simpa [v] using (tripleEquiv.symm : TripleSpace →L[ℝ] V₈).le_opNorm (tripleEquiv J.1)
  rw [h]
  calc ‖(∑ i, dχ i • P i v) + χ • potentialAt (direction he u (j x)) (c' - c) J.1‖
      ≤ K₁ * (‖dχ‖ * ‖v‖) + |χ| * (K * ‖c' - c‖ * ‖J.1‖) := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [Finset.sum_mul]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [norm_smul, ← mul_assoc, mul_comm ‖P i‖, mul_assoc]
          exact mul_le_mul (norm_le_pi_norm dχ i) ((P i).le_opNorm v) (norm_nonneg _)
            (norm_nonneg _)
        · rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hK _ (norm_direction_le_one he u _) _ _) (abs_nonneg χ)
    _ ≤ K₁ * (‖dχ‖ * ‖v‖) + K₂ * (|χ| * ‖c' - c‖ * ‖v‖) := by
        refine add_le_add le_rfl ?_
        calc |χ| * (K * ‖c' - c‖ * ‖J.1‖) ≤ |χ| * (K * ‖c' - c‖ *
              (‖(tripleEquiv.symm : TripleSpace →L[ℝ] V₈)‖ * ‖v‖)) := by gcongr
          _ = _ := by simp only [K₂]; ring
    _ ≤ _ := by
        have h1 : 0 ≤ K₁ := by positivity
        have h2 : 0 ≤ K₂ := by positivity
        nlinarith [mul_nonneg h2 (mul_nonneg (norm_nonneg dχ) (norm_nonneg v)),
          mul_nonneg h1 (mul_nonneg (mul_nonneg (abs_nonneg χ) (norm_nonneg (c' - c)))
            (norm_nonneg v))]

end SeibergWitten.Cylinder
