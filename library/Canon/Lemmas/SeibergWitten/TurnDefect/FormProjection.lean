/-
Constant projections of triples and the split of the operator at zero.
-/
import Canon.Lemmas.SeibergWitten.Invariance.Sign.FrameCongruence
import Canon.Lemmas.SeibergWitten.LinearizationFredholm.Flow

/-!
# Projections of triples

A constant linear map of triples acts on square integrable triples and on those of class `L²₁`.
The projection to forms and functions commutes with the linearised operator at zero, which on
forms and functions does not see the field of the spinor bundle.

## Main definitions

* `SeibergWitten.tripleProj`: the action of a linear map of triples.
* `SeibergWitten.formProj`, `SeibergWitten.oneFormProj`, `SeibergWitten.functionProj`: the
  projections.

## Main results

* `SeibergWitten.exists_jetProj`: the action on triples of class `L²₁`.
* `SeibergWitten.linearizationSymbol_zero_formProj`: the split of the operator at zero.
-/

open MeasureTheory Set Module Quaternion Manifold Manifold.SobolevEmbedding
open scoped Manifold ContDiff ENNReal Topology RealInnerProductSpace

noncomputable section

namespace SeibergWitten

attribute [local instance] holderTriple_four fact_one_le_four

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

/-- The projection of triples to forms and functions. -/
def formProj : V₈ →L[ℝ] V₈ :=
  (ContinuousLinearMap.inr ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ)) ∘L
    ContinuousLinearMap.snd ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ)

/-- The value of the projection to forms and functions. -/
@[simp]
theorem formProj_apply (v : V₈) : formProj v = (0, v.2) := rfl

/-- The projection of triples to forms. -/
def oneFormProj : V₈ →L[ℝ] V₈ :=
  scaleFunction 0 ∘L formProj

/-- The value of the projection to forms. -/
@[simp]
theorem oneFormProj_apply (v : V₈) : oneFormProj v = (0, v.2.1, 0) := by
  simp [oneFormProj]

/-- The projection of triples to functions. -/
def functionProj : V₈ →L[ℝ] V₈ :=
  formProj - oneFormProj

/-- The value of the projection to functions. -/
@[simp]
theorem functionProj_apply (v : V₈) : functionProj v = (0, 0, v.2.2) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [functionProj]

variable {α : Type*} [MeasurableSpace α]

/-- A linear map of triples acting on square integrable triples. -/
def tripleProj (μ : Measure α) (B : V₈ →L[ℝ] V₈) : Lp TripleSpace 2 μ →L[ℝ] Lp TripleSpace 2 μ :=
  (tripleConj B).compLpL 2 μ

/-- It acts pointwise. -/
theorem coeFn_tripleProj (μ : Measure α) (B : V₈ →L[ℝ] V₈) (v : Lp TripleSpace 2 μ) :
    tripleProj μ B v =ᵐ[μ] fun x => tripleEquiv (B (tripleEquiv.symm (v x))) :=
  (tripleConj B).coeFn_compLpL v

/-- An idempotent map acts by an idempotent map. -/
theorem tripleProj_tripleProj (μ : Measure α) {B : V₈ →L[ℝ] V₈} (hB : ∀ v, B (B v) = B v)
    (v : Lp TripleSpace 2 μ) : tripleProj μ B (tripleProj μ B v) = tripleProj μ B v := by
  refine Lp.ext ?_
  filter_upwards [coeFn_tripleProj μ B (tripleProj μ B v), coeFn_tripleProj μ B v] with x h1 h2
  rw [h1, h2, ContinuousLinearEquiv.symm_apply_apply, hB]

/-- A symmetric map acts by a symmetric map. -/
theorem inner_tripleProj (μ : Measure α) {B : V₈ →L[ℝ] V₈}
    (hB : ∀ a b, ⟪tripleEquiv (B a), tripleEquiv b⟫ = ⟪tripleEquiv a, tripleEquiv (B b)⟫)
    (v w : Lp TripleSpace 2 μ) : ⟪tripleProj μ B v, w⟫ = ⟪v, tripleProj μ B w⟫ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_tripleProj μ B v, coeFn_tripleProj μ B w] with x h1 h2
  rw [h1, h2]
  simpa using hB (tripleEquiv.symm (v x)) (tripleEquiv.symm (w x))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {u : (x : M) → TangentSpace I x}

/-- **A linear map of triples acts on triples of class `L²₁`.** -/
theorem exists_jetProj [T2Space M] [CompactSpace M] (he : IsLocalFrameOn I E ∞ e univ)
    (B : V₈ →L[ℝ] V₈) :
    ∃ BX : ↥(frameSobolevJets V₈ he) →L[ℝ] ↥(frameSobolevJets V₈ he),
      (∀ a, tripleIncl he (BX a) = tripleProj (frameVolume e) B (tripleIncl he a)) ∧
      ∀ a, ∀ᵐ x ∂frameVolume e,
        (BX a).1 x = (B (a.1 x).1, fun i => B ((a.1 x).2 i)) := by
  obtain ⟨BX, hBX⟩ := exists_jetComp he B
  refine ⟨BX, fun a => Lp.ext ?_, hBX⟩
  filter_upwards [coeFn_tripleIncl he (BX a),
    coeFn_tripleProj (frameVolume e) B (tripleIncl he a), coeFn_tripleIncl he a, hBX a]
    with x h1 h2 h3 h4
  rw [h1, h2, h3, h4, ContinuousLinearEquiv.symm_apply_apply]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] in
/-- **At zero the operator is split and its forms do not see the field.** -/
theorem linearizationSymbol_zero_formProj (he : IsLocalFrameOn I E ∞ e univ)
    (u' : (x : M) → TangentSpace I x) (x : M) (J : V₈ × (Fin 3 → V₈)) :
    linearizationSymbol he u x 0 0 (formProj J.1, fun i => formProj (J.2 i)) =
      formProj (linearizationSymbol he u' x 0 0 J) := by
  simp [linearizationSymbol, formProj, linearizationSpinor, linearizationFunction, dirac,
    spinorDeriv, spinorInner, spinorSMul, clifford]
  funext k
  simp [linearizationForm, quadraticPolar_eq, spinorInner, spinorSMul, clifford]

/-- The operator at the zero configuration is pointwise. -/
theorem coeFn_linearizationL_zero [T2Space M] [CompactSpace M] (hE : finrank ℝ E = 3)
    (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (a : ↥(frameSobolevJets V₈ he)) :
    linearizationL hE he hu 0 a =ᵐ[frameVolume e]
      fun x => tripleEquiv (linearizationSymbol he u x 0 0 (a.1 x)) := by
  filter_upwards [coeFn_linearizationL hE he hu 0 a, Lp.coeFn_zero C₇ 4 (frameVolume e)]
    with x h1 h2
  rw [h1, show ((0 : Lp C₇ 4 (frameVolume e)) : M → C₇) x = 0 from h2]
  rfl

end SeibergWitten

end
