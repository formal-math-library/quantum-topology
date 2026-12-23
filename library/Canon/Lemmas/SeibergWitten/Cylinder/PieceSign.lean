/-
The linearised monopole operators along a path on a piece with a cylindrical end have a gap.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndIndex
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli
import Canon.Lemmas.SpectralFlow.SpectralGap.Fredholm

/-!
# Operators on a piece have a gap

On a manifold with a cylindrical end the linearised operator at a configuration tending to a
constant spinor `s ≠ 0`, plus a bounded symmetric field of order zero which vanishes far out, is
self-adjoint and bounded below up to a compact map.  So a compact family of them has one gap
`(-g, g)` free of essential spectrum, and along a path of them the flow is defined: its parity is
the sign of a piece.

## Main results

* `SeibergWitten.Cylinder.inner_fieldMulL_of_symm`: symmetric fields give symmetric maps.
* `SeibergWitten.Cylinder.isCompactOperator_fieldMulL_comp_tripleIncl`: fields vanishing far out
  give compact maps on the jets.
* `SeibergWitten.Cylinder.exists_forall_gapResolvent_perturbed`: the gap of a compact family.
-/

open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace
open Set Quaternion Manifold MeasureTheory Filter

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

/-- An estimate by an operator and a compact map gives one for a compact change of the operator. -/
private theorem exists_norm_le_add {X Z W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {T Q : X →L[ℝ] W} {K : X →L[ℝ] Z} (hK : IsCompactOperator K) (hQ : IsCompactOperator Q)
    {C : ℝ} (hC : ∀ a, ‖a‖ ≤ C * (‖T a‖ + ‖K a‖)) :
    ∃ (K' : X →L[ℝ] Z × W) (C' : ℝ),
      IsCompactOperator K' ∧ ∀ a, ‖a‖ ≤ C' * (‖(T + Q) a‖ + ‖K' a‖) := by
  refine ⟨K.prod Q, 2 * |C|, ?_, fun a => ?_⟩
  · obtain ⟨S₁, hS₁, m₁⟩ := hK
    obtain ⟨S₂, hS₂, m₂⟩ := hQ
    exact ⟨S₁ ×ˢ S₂, hS₁.prod hS₂,
      Filter.mem_of_superset (Filter.inter_mem m₁ m₂) fun a ha => ha⟩
  · have h1 : ‖T a‖ ≤ ‖(T + Q) a‖ + ‖Q a‖ := by
      simpa using norm_sub_le (T a + Q a) (Q a)
    have h2 : ‖K a‖ ≤ ‖K.prod Q a‖ := norm_fst_le (K a, Q a)
    have h3 : ‖Q a‖ ≤ ‖K.prod Q a‖ := norm_snd_le (K a, Q a)
    refine (hC a).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans ?_)
    rw [mul_comm 2 |C|, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg C)
    linarith [norm_nonneg ((T + Q) a)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {τ : M → ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [TopologicalSpace M] [BorelSpace M] [BoundarylessManifold I M] in
/-- A pointwise symmetric field gives a symmetric map. -/
theorem inner_fieldMulL_of_symm {μ : Measure M} {A : M → TripleSpace →L[ℝ] TripleSpace}
    (hA : MemLp A ∞ μ) (h : ∀ x p q, ⟪A x p, q⟫ = ⟪p, A x q⟫) (f g : Lp TripleSpace 2 μ) :
    ⟪fieldMulL μ A hA f, g⟫ = ⟪f, fieldMulL μ A hA g⟫ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_fieldMulL hA f, coeFn_fieldMulL hA g] with x h1 h2
  rw [h1, h2, h]

variable [T2Space M] [SigmaCompactSpace M]

/-- **A field vanishing far out gives a compact map** from the jets to the functions. -/
theorem isCompactOperator_fieldMulL_comp_tripleIncl (h : IsCylindricalEnd he u τ)
    {A : M → TripleSpace →L[ℝ] TripleSpace} (hA : MemLp A ∞ (frameVolume e)) {R : ℝ}
    (hR : ∀ x, R < τ x → A x = 0) :
    IsCompactOperator (fieldMulL (frameVolume e) A hA ∘L tripleIncl he) := by
  set θ : M → ℝ := fun x => Real.smoothTransition (R + 1 - τ x) with hθ
  have hθs : ContMDiff I 𝓘(ℝ) ∞ θ :=
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).comp_contMDiff
      h.contMDiff
  have hθc : HasCompactSupport θ :=
    (h.isCompact_le (R + 1)).of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (fun x hx => le_of_lt (not_le.1 fun (hle : R + 1 ≤ τ x) => hx
        (Real.smoothTransition.zero_of_nonpos (by linarith))))
        (isClosed_le h.contMDiff.continuous continuous_const))
  have hθb : IsBoundedCutoff e θ := isBoundedCutoff_of_hasCompactSupport (he := he) hθs hθc
  have heq : fieldMulL (frameVolume e) A hA ∘L tripleIncl he =
      fieldMulL (frameVolume e) A hA ∘L (tripleIncl he ∘L jetSmul he hθb) := by
    refine ContinuousLinearMap.ext fun J => Lp.ext ?_
    simp only [ContinuousLinearMap.comp_apply]
    filter_upwards [coeFn_fieldMulL hA (tripleIncl he J),
      coeFn_fieldMulL hA (tripleIncl he (jetSmul he hθb J)), coeFn_tripleIncl he J,
      coeFn_tripleIncl he (jetSmul he hθb J), coeFn_jetSmul he hθb J] with x h1 h2 h3 h4 h5
    rw [h1, h2, h3, h4, h5]
    rcases le_or_gt (τ x) R with hx | hx
    · simp [hθ, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ R + 1 - τ x)]
    · simp [hR x hx]
  rw [heq]
  exact (isCompactOperator_tripleIncl_jetSmul (he := he) hθb hθc).clm_comp
    (fieldMulL (frameVolume e) A hA)

/-- **The gap of a compact family on a piece**: configurations tending to constant spinors which
are not zero, plus symmetric bounded fields vanishing far out. -/
theorem exists_forall_gapResolvent_perturbed (h : IsCylindricalEnd he u τ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {P : Type*} [TopologicalSpace P] {S : Set P} (hS : IsCompact S)
    {c : P → M → C₇} {σ : P → ℝ} (hc : ∀ p, MemLp (linearizationField he u (c p)) ∞ (frameVolume e))
    (hσ : ∀ p ∈ S, σ p ≠ 0)
    (hlim : ∀ p ∈ S, Tendsto (c p) (comap τ atTop) (𝓝 ((σ p : ℍ[ℝ]), 0)))
    {A : P → M → TripleSpace →L[ℝ] TripleSpace} (hA : ∀ p, MemLp (A p) ∞ (frameVolume e))
    (hsymm : ∀ p ∈ S, ∀ x v w, ⟪A p x v, w⟫ = ⟪v, A p x w⟫)
    (hsupp : ∀ p ∈ S, ∃ R, ∀ x, R < τ x → A p x = 0)
    (hcont : ContinuousOn (fun p => boundedLinearization he u (c p) (hc p) +
      fieldMulL (frameVolume e) (A p) (hA p) ∘L tripleIncl he) S) :
    ∃ g > 0, ∀ p ∈ S, SpectralFlow.GapResolvent (tripleIncl he)
      (boundedLinearization he u (c p) (hc p) +
        fieldMulL (frameVolume e) (A p) (hA p) ∘L tripleIncl he) g := by
  have := completeSpace_frameSobolevJets (V := V₈) he
  refine SpectralFlow.GapResolvent.exists_forall_of_norm_le
    (Z := Lp TripleSpace 2 (frameVolume e) × Lp TripleSpace 2 (frameVolume e)) hS hcont
    (injective_tripleIncl he) (fun p hp a b => ?_)
    (fun p hp => SpectralFlow.weakRegular_add_comp _
      (inner_fieldMulL_of_symm (hA p) (hsymm p hp))
      (exists_jet_of_weakSolution h (hσ p hp) hu (hc p) (hlim p hp)))
    fun p hp => ?_
  · simp only [add_apply, ContinuousLinearMap.comp_apply, inner_add_left, inner_add_right,
      inner_boundedLinearization h hu (hc p), inner_fieldMulL_of_symm (hA p) (hsymm p hp)]
  · obtain ⟨θ, hθ, C, hθc, hC⟩ := exists_norm_le_boundedLinearization h (hσ p hp) (hc p) (hlim p hp)
    obtain ⟨R, hR⟩ := hsupp p hp
    exact exists_norm_le_add (K := tripleIncl he ∘L jetSmul he hθ)
      (isCompactOperator_tripleIncl_jetSmul hθ hθc)
      (isCompactOperator_fieldMulL_comp_tripleIncl h (hA p) hR) hC

end SeibergWitten.Cylinder
