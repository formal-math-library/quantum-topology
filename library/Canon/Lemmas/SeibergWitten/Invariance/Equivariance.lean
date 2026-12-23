/-
The family on the slice is equivariant under gauge transformations.
-/
import Canon.Lemmas.SeibergWitten.FrameTransport.Equivariant
import Canon.Lemmas.SeibergWitten.Invariance.Family
import Canon.Lemmas.SeibergWitten.Invariance.SliceRotation

/-!
# Gauge equivariance on the slice

A gauge transformation which carries a point of the slice to another multiplies the spinor row of
the equations by its conjugate.  So it acts on the projected family through the isometry of the
closure of the slice given by that multiplication, which commutes with the phases.

## Main results

* `SeibergWitten.PathData.family_gauge`: the equivariance.
* `SeibergWitten.phase_sliceIncl_gauge`: the direction of the phases is carried alike.
* `SeibergWitten.PathData.spaceDeriv_family_eq_of_phase_eq_zero`: on vectors fixed by the phases
  the derivative is the same at all points which they fix.
-/

open MeasureTheory Set Module Quaternion Manifold Filter Manifold.SobolevEmbedding
  SymmetricFamilyCount
open scoped Manifold ContDiff Topology RealInnerProductSpace ComplexConjugate

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x}

/-- A complex multiple of a spinor is its product with the multiple of `1`. -/
theorem spinorSMul_eq_mul (n : Fin 3 → ℝ) (z : ℂ) (ψ : ℍ[ℝ]) :
    spinorSMul n z ψ = ψ * spinorSMul n z 1 := by
  simp [spinorSMul]

omit [T2Space M] [CompactSpace M] in
/-- A point of the slice whose phase direction vanishes has spinor zero. -/
theorem ae_spinor_eq_zero_of_phase {J : sliceTarget he →L[ℝ] sliceTarget he} (hu : ∀ x, u x ≠ 0)
    (hJ : ∀ y, ⇑(J y : Lp TripleSpace 2 (frameVolume e)) =ᵐ[frameVolume e]
      fun x => phaseAt (direction he u x) ((y : Lp TripleSpace 2 (frameVolume e)) x))
    {w : coclosedSlice he} (hw : J (sliceIncl he w) = 0) :
    ∀ᵐ x ∂frameVolume e, (w.1.1 x).1.1 = 0 := by
  have h1 : ⇑(J (sliceIncl he w) : Lp TripleSpace 2 (frameVolume e)) =ᵐ[frameVolume e] 0 := by
    rw [hw]
    exact Lp.coeFn_zero _ _ _
  filter_upwards [h1, hJ (sliceIncl he w), coeFn_sliceValue he w] with x a1 a2 a3
  rw [a1, coe_sliceIncl, a3, phaseAt_tripleEquiv, Pi.zero_apply, eq_comm,
    EmbeddingLike.map_eq_zero_iff] at a2
  have h2 : (w.1.1 x).1.1 * imQ (direction he u x) = 0 := by
    simpa [spinorSMul_I] using congrArg Prod.fst a2
  refine (mul_eq_zero.1 h2).resolve_right fun h3 => ?_
  have h4 := sum_direction_sq he u (hu x)
  have hz : imQ (direction he u x) * imQ (direction he u x) = -1 :=
    imQ_mul_imQ_of_unit (by simpa [Fin.sum_univ_three] using h4)
  rw [h3, mul_zero] at hz
  exact one_ne_zero (neg_eq_zero.1 hz.symm)

variable {γ : M → ℂ} {U : sliceTarget he ≃ₗᵢ[ℝ] sliceTarget he}
  (hU : ∀ y, ⇑(U y : Lp TripleSpace 2 (frameVolume e)) =ᵐ[frameVolume e]
    fun x => spinorRightMul (spinorSMul (direction he u x) (conj (γ x)) 1)
      ((y : Lp TripleSpace 2 (frameVolume e)) x))

include hU in
omit [T2Space M] [CompactSpace M] in
/-- **The direction of the phases is carried by the isometry.** -/
theorem phase_sliceIncl_gauge {J : sliceTarget he →L[ℝ] sliceTarget he}
    (hJ : ∀ y, ⇑(J y : Lp TripleSpace 2 (frameVolume e)) =ᵐ[frameVolume e]
      fun x => phaseAt (direction he u x) ((y : Lp TripleSpace 2 (frameVolume e)) x))
    (hγ : IsGaugeTransformation he γ) {c d : coclosedSlice he} (h : IsGaugeImage he u γ c.1 d.1) :
    J (sliceIncl he d) = U (J (sliceIncl he c)) := by
  obtain ⟨dγ, -, him⟩ := h
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [hJ (sliceIncl he d), hU (J (sliceIncl he c)), hJ (sliceIncl he c), him, hγ.2,
    coeFn_sliceValue he c, coeFn_sliceValue he d] with x h1 h2 h3 h4 h5 h6 h7
  rw [h1, h2, h3, coe_sliceIncl, coe_sliceIncl, h6, h7, phaseAt_tripleEquiv, phaseAt_tripleEquiv,
    spinorRightMul_tripleEquiv]
  have hinv : (γ x)⁻¹ = conj (γ x) := Complex.inv_eq_conj h5
  simp only [pairToTriple_apply, h4.1, hinv, ← spinorSMul_eq_mul]
  rw [spinorSMul_comm]

namespace PathData

variable (P : PathData he u)

include hU in
/-- **The family is equivariant.** -/
theorem family_gauge (hE : finrank ℝ E = 3) (hγ : IsGaugeTransformation he γ) (t : ℝ)
    {c d : coclosedSlice he} (h : IsGaugeImage he u γ c.1 d.1) :
    P.family (t, d) = U (P.family (t, c)) := by
  have hv := coeFn_monopoleValue_gauge hE he (P.isFrame t) (P.det_pos t) (P.field_regular t)
    (P.direction_eq t) (P.const_eq t) (P.lin_eq t) (P.quad_eq t) hγ h
  refine ext_inner_right ℝ fun y => ?_
  obtain ⟨w, rfl⟩ := U.surjective y
  rw [LinearIsometryEquiv.inner_map_map, family, family, inner_sliceProj, inner_sliceProj,
    L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hU w, hv,
    ContinuousLinearMap.coeFn_compLp
      ((tripleEquiv : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ →L[ℝ] TripleSpace).comp pairToTriple)
      (P.value (t, d)),
    ContinuousLinearMap.coeFn_compLp
      ((tripleEquiv : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ →L[ℝ] TripleSpace).comp pairToTriple)
      (P.value (t, c)), hγ.2] with x h1 h2 h3 h4 h5
  have hq : normSq (spinorSMul (direction he u x) (conj (γ x)) 1) = 1 := by
    simp only [spinorSMul, one_mul]
    refine normSq_scalar_of_unit
      (by simpa [Fin.sum_univ_three] using sum_direction_sq he u (P.base_regular.2 x)) ?_
    have := Complex.sq_norm (γ x)
    rw [h5, Complex.normSq_apply] at this
    simp only [Complex.conj_re, Complex.conj_im, neg_sq]
    linarith
  refine (congrArg₂ (fun p q : TripleSpace => ⟪p, q⟫) ?_ h1).trans
    ((inner_spinorRightMul hq _ _).trans (congrArg (fun p : TripleSpace => ⟪p, _⟫) h4.symm))
  refine h3.trans ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, PathData.value,
    spinorRightMul_tripleEquiv]
  rw [h2]
  simp only [pairToTriple_apply, ← spinorSMul_eq_mul]

/-- On the vectors fixed by the phases the derivative is the same at all points they fix. -/
theorem spaceDeriv_family_eq_of_phase_eq_zero {J : sliceTarget he →L[ℝ] sliceTarget he}
    (hJ : ∀ y, ⇑(J y : Lp TripleSpace 2 (frameVolume e)) =ᵐ[frameVolume e]
      fun x => phaseAt (direction he u x) ((y : Lp TripleSpace 2 (frameVolume e)) x))
    (t : ℝ) {c w : coclosedSlice he} (hc : J (sliceIncl he c) = 0)
    (hw : J (sliceIncl he w) = 0) :
    spaceDeriv P.family (t, c) w = spaceDeriv P.family (t, 0) w := by
  have hc0 := ae_spinor_eq_zero_of_phase P.base_regular.2 hJ hc
  have hw0 := ae_spinor_eq_zero_of_phase P.base_regular.2 hJ hw
  have hzero : ∀ f g : coclosedSlice he, (∀ᵐ x ∂frameVolume e, (f.1.1 x).1.1 = 0) →
      (∀ᵐ x ∂frameVolume e, (g.1.1 x).1.1 = 0) → P.quad t f.1 g.1 = 0 := fun f g hf hg => by
    refine Lp.ext ?_
    filter_upwards [P.quad_eq t f.1 g.1, hf, hg,
      Lp.coeFn_zero (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)] with x h1 h2 h3 h4
    rw [h1, h4]
    simp [transportQuadratic, h2, h3, quadraticPolar, clifford, spinorSMul]
    rfl
  rw [P.spaceDeriv_family, P.spaceDeriv_family]
  congr 1
  simp [valueDeriv, hzero c w hc0 hw0, hzero w c hw0 hc0]

end PathData

end SeibergWitten
