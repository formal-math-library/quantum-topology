/-
Right multiplication of spinors by unit quaternions on the slice and its closure in square mean.
-/
import Canon.Lemmas.SeibergWitten.Invariance.Spaces
import Canon.Lemmas.SeibergWitten.SpinorConjugation

/-!
# Rotations of the slice

A smooth field `q` of unit quaternions acts on configurations by `(ψ, a) ↦ (ψ q, a)`.  This keeps
the slice, is an isometry for the Euclidean `L²` product, and has the conjugate field as inverse.

## Main definitions and results

* `SeibergWitten.spinorRightMul`: the action on Euclidean triples.
* `SeibergWitten.exists_sliceRotation`: the action on the slice and on its closure.
-/

open MeasureTheory Set Module Quaternion Manifold Filter Manifold.SobolevEmbedding
open scoped Manifold ContDiff ENNReal Topology RealInnerProductSpace

noncomputable section

namespace SeibergWitten

/-- Right multiplication of the spinor of a Euclidean triple. -/
def spinorRightMul (q : ℍ[ℝ]) : TripleSpace →L[ℝ] TripleSpace :=
  (tripleEquiv : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ →L[ℝ] TripleSpace).comp
    ((((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip q).prodMap
      (ContinuousLinearMap.id ℝ ((Fin 3 → ℝ) × ℝ))).comp
        (tripleEquiv.symm : TripleSpace →L[ℝ] ℍ[ℝ] × (Fin 3 → ℝ) × ℝ))

theorem spinorRightMul_tripleEquiv (q : ℍ[ℝ]) (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    spinorRightMul q (tripleEquiv v) = tripleEquiv (v.1 * q, v.2) := by
  simp [spinorRightMul, Prod.map]

theorem spinorRightMul_spinorRightMul (p q : ℍ[ℝ]) (y : TripleSpace) :
    spinorRightMul q (spinorRightMul p y) = spinorRightMul (p * q) y := by
  obtain ⟨v, rfl⟩ := tripleEquiv.surjective y
  simp [spinorRightMul_tripleEquiv, mul_assoc]

theorem spinorRightMul_one (y : TripleSpace) : spinorRightMul 1 y = y := by
  obtain ⟨v, rfl⟩ := tripleEquiv.surjective y
  simp [spinorRightMul_tripleEquiv]

/-- Right multiplication by a unit quaternion preserves the inner product. -/
theorem inner_spinorRightMul {q : ℍ[ℝ]} (hq : normSq q = 1) (y y' : TripleSpace) :
    ⟪spinorRightMul q y, spinorRightMul q y'⟫ = ⟪y, y'⟫ := by
  obtain ⟨v, rfl⟩ := tripleEquiv.surjective y
  obtain ⟨w, rfl⟩ := tripleEquiv.surjective y'
  have h : ⟪v.1 * q, w.1 * q⟫ = ⟪v.1, w.1⟫ := by
    rw [Quaternion.inner_def, Quaternion.inner_def, star_mul, mul_assoc, ← mul_assoc q,
      Quaternion.self_mul_star, hq, Quaternion.coe_one, one_mul]
  rw [spinorRightMul_tripleEquiv, spinorRightMul_tripleEquiv]
  simp [inner_tripleEquiv_eq_add, h]

theorem norm_spinorRightMul {q : ℍ[ℝ]} (hq : normSq q = 1) (y : TripleSpace) :
    ‖spinorRightMul q y‖ = ‖y‖ := by
  rw [norm_eq_sqrt_real_inner (spinorRightMul q y), norm_eq_sqrt_real_inner y,
    inner_spinorRightMul hq]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- A smooth field of quaternions multiplies the spinors in the slice. -/
theorem exists_sliceRightMul (he : IsLocalFrameOn I E ∞ e univ) {q : M → ℍ[ℝ]}
    (hq : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ q) :
    ∃ T : coclosedSlice he →L[ℝ] coclosedSlice he, ∀ f, ∀ᵐ x ∂frameVolume e,
      ((T f).1.1 x).1 = ((f.1.1 x).1.1 * q x, (f.1.1 x).1.2) := by
  have hqc := hq.continuous
  have hdq : ∀ i, Continuous (frameDeriv e i q) := fun i =>
    (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hq).continuous
  let R : ℍ[ℝ] → ℍ[ℝ] →L[ℝ] ℍ[ℝ] := (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip
  let A : M → ((ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) →L[ℝ]
      (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ)) := fun x =>
    ((R (q x) ∘L .fst ℝ _ _ ∘L .fst ℝ _ _).prod (.snd ℝ _ _ ∘L .fst ℝ _ _)).prod
      (ContinuousLinearMap.pi fun i =>
        (R (q x) ∘L .fst ℝ _ _ ∘L .proj i ∘L .snd ℝ _ _
          + R (frameDeriv e i q x) ∘L .fst ℝ _ _ ∘L .fst ℝ _ _).prod
            (.snd ℝ _ _ ∘L .proj i ∘L .snd ℝ _ _))
  have hA : Continuous A := continuous_toContinuousLinearMap fun J => by
    simp only [A, R, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_pi', _root_.add_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.mul_apply']
    fun_prop
  obtain ⟨T, hT⟩ := exists_coefficientLp (ν := frameVolume e) hA
  have hmem : ∀ c : Configuration he, T c.1 ∈ frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ)) he :=
    fun c i => by
    have hloc : LocallyIntegrable (fun x => (c.1 x).1.1) (frameVolume e) :=
      have := isLocallyFiniteMeasure_frameVolume he
      ((Lp.memLp c.1).fst.fst).locallyIntegrable one_le_two
    have hψ := ((c.2 i).clm_comp (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ))).bilin_left
      (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip hq hloc
    have ha := (c.2 i).clm_comp (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ))
    refine (hψ.prodMk ha).congr ?_ ?_
    all_goals filter_upwards [hT c.1] with x hx
    all_goals rw [hx]
    all_goals simp [A, R]
  have hco : ∀ f : coclosedSlice he,
      (⟨T f.1.1, hmem f.1⟩ : Configuration he) ∈ coclosedSlice he := fun f => by
    refine mem_coclosedSlice.2 ?_
    filter_upwards [hT f.1.1, f.2] with x hx h0
    rw [hx]
    simpa [A] using h0
  refine ⟨(((T.comp (frameSobolevJets _ he).subtypeL).codRestrict _ hmem).comp
    (coclosedSlice he).subtypeL).codRestrict _ hco, fun f => ?_⟩
  filter_upwards [hT f.1.1] with x hx
  refine (congrArg Prod.fst hx).trans ?_
  simp [A, R]

/-- Two points of the slice with one value are equal. -/
theorem sliceValue_injective (he : IsLocalFrameOn I E ∞ e univ) {f f' : coclosedSlice he}
    (h : ∀ᵐ x ∂frameVolume e, (f.1.1 x).1 = (f'.1.1 x).1) : f = f' := by
  refine injective_sliceIncl he (Subtype.ext (Lp.ext ?_))
  filter_upwards [coeFn_sliceValue he f, coeFn_sliceValue he f', h] with x h1 h2 h3
  rw [coe_sliceIncl, coe_sliceIncl, h1, h2, h3]

omit [T2Space M] in
/-- The multiplication of square integrable triples, with the slice mapped over it. -/
theorem exists_lpRightMul (he : IsLocalFrameOn I E ∞ e univ) {p : M → ℍ[ℝ]}
    (hp : Continuous p) :
    ∃ Q : Lp TripleSpace 2 (frameVolume e) →L[ℝ] Lp TripleSpace 2 (frameVolume e),
      (∀ y, ⇑(Q y) =ᵐ[frameVolume e] fun x => spinorRightMul (p x) (y x)) ∧
      ∀ S : coclosedSlice he →L[ℝ] coclosedSlice he,
        (∀ f, ∀ᵐ x ∂frameVolume e, ((S f).1.1 x).1 = ((f.1.1 x).1.1 * p x, (f.1.1 x).1.2)) →
        (∀ f, sliceValue he (S f) = Q (sliceValue he f)) ∧
          ∀ y ∈ sliceTarget he, Q y ∈ sliceTarget he := by
  obtain ⟨Q, hQ⟩ := exists_coefficientLp (ν := frameVolume e) (A := fun x => spinorRightMul (p x))
    (continuous_toContinuousLinearMap fun y => by
      obtain ⟨v, rfl⟩ := tripleEquiv.surjective y
      simp only [spinorRightMul_tripleEquiv]
      exact tripleEquiv.continuous.comp ((continuous_const.mul hp).prodMk continuous_const))
  refine ⟨Q, hQ, fun S hS => ?_⟩
  have h1 : ∀ f, sliceValue he (S f) = Q (sliceValue he f) := fun f => by
    refine Lp.ext ?_
    filter_upwards [coeFn_sliceValue he (S f), hS f, hQ (sliceValue he f),
      coeFn_sliceValue he f] with x h1 h2 h3 h4
    rw [h1, h2, h3, h4, spinorRightMul_tripleEquiv]
    rfl
  refine ⟨h1, fun y hy => map_mem_closure Q.continuous hy ?_⟩
  rintro _ ⟨f, rfl⟩
  exact ⟨S f, h1 f⟩

omit [CompactSpace M] [T2Space M] [BoundarylessManifold I M] in
/-- Multiplying by `p` and then by an inverse of `p` gives the triples back. -/
theorem lpRightMul_cancel {p p' : M → ℍ[ℝ]}
    {Q Q' : Lp TripleSpace 2 (frameVolume e) →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    (hQ : ∀ y, ⇑(Q y) =ᵐ[frameVolume e] fun x => spinorRightMul (p x) (y x))
    (hQ' : ∀ y, ⇑(Q' y) =ᵐ[frameVolume e] fun x => spinorRightMul (p' x) (y x))
    (hpp : ∀ x, p x * p' x = 1) (y : Lp TripleSpace 2 (frameVolume e)) : Q' (Q y) = y := by
  refine Lp.ext ?_
  filter_upwards [hQ' (Q y), hQ y] with x h1 h2
  rw [h1, h2, spinorRightMul_spinorRightMul, hpp, spinorRightMul_one]

omit [T2Space M] [CompactSpace M] in
/-- The isometry of the closure of the slice by a field of unit quaternions. -/
theorem exists_targetRotation (he : IsLocalFrameOn I E ∞ e univ) {p p' : M → ℍ[ℝ]}
    (hp1 : ∀ x, normSq (p x) = 1) (hpp : ∀ x, p x * p' x = 1) (hpp' : ∀ x, p' x * p x = 1)
    {Q Q' : Lp TripleSpace 2 (frameVolume e) →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    (hQ : ∀ y, ⇑(Q y) =ᵐ[frameVolume e] fun x => spinorRightMul (p x) (y x))
    (hQ' : ∀ y, ⇑(Q' y) =ᵐ[frameVolume e] fun x => spinorRightMul (p' x) (y x))
    (hm : ∀ y ∈ sliceTarget he, Q y ∈ sliceTarget he)
    (hm' : ∀ y ∈ sliceTarget he, Q' y ∈ sliceTarget he) :
    ∃ U : sliceTarget he ≃ₗᵢ[ℝ] sliceTarget he,
      ∀ y, (U y : Lp TripleSpace 2 (frameVolume e)) = Q y := by
  have hnorm : ∀ y, ‖Q y‖ = ‖y‖ := fun y => by
    rw [Lp.norm_def, Lp.norm_def]
    refine congrArg ENNReal.toReal (eLpNorm_congr_norm_ae ?_)
    filter_upwards [hQ y] with x hx
    rw [hx, norm_spinorRightMul (hp1 x)]
  let L : sliceTarget he →ₗ[ℝ] sliceTarget he :=
    (Q.toLinearMap.comp (sliceTarget he).subtype).codRestrict (sliceTarget he) fun y => hm y y.2
  let L' : sliceTarget he →ₗ[ℝ] sliceTarget he :=
    (Q'.toLinearMap.comp (sliceTarget he).subtype).codRestrict (sliceTarget he) fun y => hm' y y.2
  refine ⟨⟨LinearEquiv.ofLinearMap L L'
    (LinearMap.ext fun y => Subtype.ext (lpRightMul_cancel hQ' hQ hpp' y.1))
    (LinearMap.ext fun y => Subtype.ext (lpRightMul_cancel hQ hQ' hpp y.1)),
    fun y => hnorm y.1⟩, fun y => rfl⟩

/-- Multiplying in the slice by `p` and then by an inverse of `p` gives the point back. -/
theorem sliceRightMul_cancel (he : IsLocalFrameOn I E ∞ e univ) {p p' : M → ℍ[ℝ]}
    {S S' : coclosedSlice he →L[ℝ] coclosedSlice he}
    (hS : ∀ f, ∀ᵐ x ∂frameVolume e, ((S f).1.1 x).1 = ((f.1.1 x).1.1 * p x, (f.1.1 x).1.2))
    (hS' : ∀ f, ∀ᵐ x ∂frameVolume e, ((S' f).1.1 x).1 = ((f.1.1 x).1.1 * p' x, (f.1.1 x).1.2))
    (hpp : ∀ x, p x * p' x = 1) (f : coclosedSlice he) : S' (S f) = f := by
  refine sliceValue_injective he ?_
  filter_upwards [hS' (S f), hS f] with x h1 h2
  rw [h1, h2, mul_assoc, hpp, mul_one]

/-- Multiplication by a smooth field on the slice, with one on square integrable triples over it
which keeps the closure of the slice. -/
theorem exists_rightMulPair (he : IsLocalFrameOn I E ∞ e univ) {p : M → ℍ[ℝ]}
    (hp : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ p) :
    ∃ (T : coclosedSlice he →L[ℝ] coclosedSlice he)
      (Q : Lp TripleSpace 2 (frameVolume e) →L[ℝ] Lp TripleSpace 2 (frameVolume e)),
      (∀ f, ∀ᵐ x ∂frameVolume e, ((T f).1.1 x).1 = ((f.1.1 x).1.1 * p x, (f.1.1 x).1.2)) ∧
      (∀ y, ⇑(Q y) =ᵐ[frameVolume e] fun x => spinorRightMul (p x) (y x)) ∧
      (∀ f, sliceValue he (T f) = Q (sliceValue he f)) ∧
        ∀ y ∈ sliceTarget he, Q y ∈ sliceTarget he := by
  obtain ⟨T, hT⟩ := exists_sliceRightMul he hp
  obtain ⟨Q, hQ, hQl⟩ := exists_lpRightMul he hp.continuous
  exact ⟨T, Q, hT, hQ, (hQl T hT).1, (hQl T hT).2⟩

/-- **The rotation of the slice by a smooth field of unit quaternions**, a linear equivalence
lying over an isometry of the closure in square mean. -/
theorem exists_sliceRotation (he : IsLocalFrameOn I E ∞ e univ) {q : M → ℍ[ℝ]}
    (hq : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ q) (hq1 : ∀ x, normSq (q x) = 1) :
    ∃ (A : coclosedSlice he ≃L[ℝ] coclosedSlice he) (U : sliceTarget he ≃ₗᵢ[ℝ] sliceTarget he),
      (∀ f, sliceIncl he (A f) = U (sliceIncl he f)) ∧
      (∀ f, ∀ᵐ x ∂frameVolume e,
        ((A f).1.1 x).1 = ((f.1.1 x).1.1 * q x, (f.1.1 x).1.2)) ∧
      ∀ y, ⇑(U y : Lp TripleSpace 2 (frameVolume e)) =ᵐ[frameVolume e]
        fun x => spinorRightMul (q x) ((y : Lp TripleSpace 2 (frameVolume e)) x) := by
  have hqq : ∀ x, q x * star (q x) = 1 ∧ star (q x) * q x = 1 := fun x => by
    simp [Quaternion.self_mul_star, Quaternion.star_mul_self, hq1]
  obtain ⟨T, P, hT, hP, hl, hm⟩ := exists_rightMulPair he hq
  obtain ⟨T', P', hT', hP', -, hm'⟩ := exists_rightMulPair he (contMDiff_star_quaternion hq)
  obtain ⟨U, hU⟩ := exists_targetRotation he hq1 (fun x => (hqq x).1) (fun x => (hqq x).2) hP hP'
    hm hm'
  let A : coclosedSlice he ≃L[ℝ] coclosedSlice he := ContinuousLinearEquiv.equivOfInverse T T'
    (sliceRightMul_cancel he hT hT' fun x => (hqq x).1)
    (sliceRightMul_cancel he hT' hT fun x => (hqq x).2)
  refine ⟨A, U, fun f => ?_, fun f => hT f, fun y => ?_⟩
  · exact Subtype.ext ((coe_sliceIncl he (T f)).trans ((hl f).trans
      ((congrArg P (coe_sliceIncl he f).symm).trans (hU (sliceIncl he f)).symm)))
  · rw [hU]
    exact hP y

end SeibergWitten
