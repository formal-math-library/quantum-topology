/-
The Seiberg-Witten equations in a frame multiplied by a positive constant.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndInvariance.FrameTransport
import Canon.Lemmas.SeibergWitten.Cylinder.EndSolutions
import Canon.Lemmas.SeibergWitten.Cylinder.FrameScale.Core
import Canon.Lemmas.SeibergWitten.Cylinder.RotatedFlat.StructureFunction
import Canon.Lemmas.SeibergWitten.FrameRotation.Quaternion
import Canon.Lemmas.SeibergWitten.SpinorConjugation
import Canon.Lemmas.SeibergWitten.TorusGaugeRotation

/-!
# Homotheties of frames

Let `e` be a frame of a three-manifold and `c > 0`.  The frame `x ↦ c • e i x` is orthonormal for
the metric divided by `c ^ 2`.  A nowhere zero field has the same direction in both, derivatives
along the frame, structure functions and the spin connection are multiplied by `c`, and the
volume is divided by `c ^ 3`.  So `f ↦ c • f` carries the solutions of the equations of a field
and a two-form to those of the same field and form in the new frame, commutes with conjugations,
and carries non-degenerate monopoles to non-degenerate monopoles.

## Main definitions

* `SeibergWitten.Cylinder.endSolutionScale`, `SeibergWitten.Cylinder.endZeroScale`: the monopoles
  of the two frames, and their classes.

## Main results

* `SeibergWitten.Cylinder.seibergWittenAt_scaledFrame`: the equations.
* `SeibergWitten.Cylinder.linearizationSymbol_scaledFrame`: their linearisation.
* `SeibergWitten.Cylinder.frameVolume_scaledFrame`: the volume.
* `SeibergWitten.Cylinder.eq_zero_of_scaledFrame`: non-degeneracy.
-/

open scoped Manifold ContDiff Quaternion ENNReal Matrix
open Set Quaternion Manifold MeasureTheory

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable {c : ℝ} {e : Fin 3 → (x : M) → TangentSpace I x}

omit [IsManifold I ∞ M] in
/-- The derivative of a constant multiple of any map. -/
theorem frameDeriv_const_smul_of_ne_zero (hc : c ≠ 0) (i : Fin 3) (f : M → V) (x : M) :
    frameDeriv e i (c • f) x = c • frameDeriv e i f x := by
  by_cases hf : MDifferentiableAt I 𝓘(ℝ, V) f x
  · rw [frameDeriv, const_smul_mfderiv hf c]
    rfl
  · have hcf : ¬ MDifferentiableAt I 𝓘(ℝ, V) (c • f) x := fun h => hf (by
      have h' := h.const_smul c⁻¹
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h')
    rw [frameDeriv, frameDeriv, mfderiv_zero_of_not_mdifferentiableAt hcf,
      mfderiv_zero_of_not_mdifferentiableAt hf]
    exact (smul_zero c (A := V)).symm

omit [IsManifold I ∞ M] in
/-- Derivatives of a multiple along the multiplied frame. -/
theorem frameDeriv_scaledFrame_smul (hc : c ≠ 0) (i : Fin 3) (f : M → V) (x : M) :
    frameDeriv (scaledFrame c e) i (c • f) x = (c ^ 2) • frameDeriv e i f x := by
  rw [frameDeriv_scaledFrame, frameDeriv_const_smul_of_ne_zero hc, smul_smul, sq]

variable {he : IsLocalFrameOn I E ∞ e univ}
  {he' : IsLocalFrameOn I E ∞ (scaledFrame c e) univ} {u : (x : M) → TangentSpace I x}

/-- The divergences are multiplied by the constant. -/
theorem frameDivergence_scaledFrame [FiniteDimensional ℝ E] (hc : c ≠ 0) (i : Fin 3) (x : M) :
    frameDivergence he' i x = c * frameDivergence he i x := by
  simp only [frameDivergence, structureFunction_scaledFrame (he := he) hc, Finset.mul_sum]

/-- The spin connection is multiplied by the constant. -/
theorem spinCoeff_scaledFrame [FiniteDimensional ℝ E] (hc : c ≠ 0) (i : Fin 3) (x : M) :
    spinCoeff he' i x = c • spinCoeff he i x := by
  have h : ∀ j k, frameLeviCivitaCoeff he' i j k x = c * frameLeviCivitaCoeff he i j k x :=
    fun j k => by
      simp only [frameLeviCivitaCoeff, structureFunction_scaledFrame (he := he) hc]
      ring
  ext
  all_goals simp only [Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul,
    Quaternion.imK_smul]
  all_goals simp [spinCoeff, h]

/-- **The direction is that of the frame.** -/
theorem direction_scaledFrame (hc : 0 < c) : direction he' u = direction he u := by
  funext x
  simp only [direction, coeff_scaledFrame (he := he) hc.ne', mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_pos.2 hc).le, mul_inv, inv_inv]
  funext i
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp

/-- The turned fields are multiplied by the constant. -/
theorem flatField_scaledFrame (hc : 0 < c) (i : Fin 3) :
    flatField he' u i = c • flatField he u i := by
  funext x
  simp only [Pi.smul_apply, flatField, direction_scaledFrame (he := he) hc, scaledFrame,
    Finset.smul_sum, smul_smul, mul_comm c]

/-- A region flat up to rotation stays so. -/
theorem IsRotatedFlatRegion.scaledFrame [FiniteDimensional ℝ E] {U : Set M}
    (hU : IsRotatedFlatRegion he u U) (hc : 0 < c) :
    IsRotatedFlatRegion he' u U := by
  have hd := direction_scaledFrame (he := he) (he' := he') (u := u) hc
  refine ⟨hU.isOpen, by rw [hd]; exact hU.contMDiffOn_direction, fun x hx => ?_, fun x hx => ?_,
    fun x hx => ?_, fun x hx i j => ?_⟩
  · rw [hd]
    exact hU.direction_two x hx
  · rw [hd]
    exact hU.sum_direction_sq x hx
  · rw [hd, frameDeriv_scaledFrame, hU.frameDeriv_direction x hx, smul_zero]
  · have hF := hU.mdifferentiableAt_flatField hx
    rw [flatField_scaledFrame (he := he) hc, flatField_scaledFrame (he := he) hc,
      VectorField.mlieBracket_const_smul_left (hF i),
      VectorField.mlieBracket_const_smul_right (hF j), hU.mlieBracket_flatField x hx, smul_zero,
      smul_zero]

/-- **The equations**: the jet of `c • f` in the new frame has `c ^ 2` times the value of the jet
of `f`. -/
theorem seibergWittenAt_scaledFrame [FiniteDimensional ℝ E] (hc : 0 < c)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M)
    (J : C₇ × (Fin 3 → C₇)) :
    seibergWittenAt he' u η x (c • J.1, fun i => c ^ 2 • J.2 i) =
      c ^ 2 • seibergWittenAt he u η x J := by
  obtain ⟨⟨ψ, a⟩, dJ⟩ := J
  have hd := direction_scaledFrame (he := he) (he' := he') (u := u) hc
  have hη : ∀ p q, η x ![scaledFrame c e p x, scaledFrame c e q x] =
      c ^ 2 * η x ![e p x, e q x] := fun p q => by
    have h := (η x).toContinuousMultilinearMap.map_smul_univ (fun _ => c) ![e p x, e q x]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
    refine Eq.trans (congrArg (η x) (funext fun i => ?_)) h
    fin_cases i <;> rfl
  refine Prod.ext ?_ (funext fun k => ?_)
  · simp only [seibergWittenAt, dirac, spinorDeriv, hd, frameDeriv_scaledFrame,
      spinCoeff_scaledFrame (he := he) hc.ne', Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
      smul_eq_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← clifford_smul]
    congr 1
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, smul_sub, smul_add]
    module
  · have hq : (quadratic (direction he u x) (c • ψ) (Pi.single k 1)).im =
        c ^ 2 * (quadratic (direction he u x) ψ (Pi.single k 1)).im := by
      simp [quadratic, clifford_smul, spinorInner_smul_left, spinorInner_smul_right]
      ring
    simp only [seibergWittenAt, curvature, hd, frameDeriv_scaledFrame, Prod.smul_fst,
      Prod.smul_snd, structureFunction_scaledFrame (he := he) hc.ne', Pi.smul_apply, smul_eq_mul,
      hη, hq, map_smul, LinearMap.smul_apply, dotProduct_smul]
    simp only [Fin.sum_univ_three]
    ring

/-- **The linearised operator**: at the multiplied configuration and on the jet with multiplied
derivatives it has `c` times its value. -/
theorem linearizationSymbol_scaledFrame [FiniteDimensional ℝ E] (hc : 0 < c) (x : M) (ψ : ℍ[ℝ])
    (a : Fin 3 → ℝ)
    (J : V₈ × (Fin 3 → V₈)) :
    linearizationSymbol he' u x (c • ψ) (c • a) (J.1, fun i => c • J.2 i) =
      c • linearizationSymbol he u x ψ a J := by
  obtain ⟨⟨φ, b, f⟩, dJ⟩ := J
  have hd := direction_scaledFrame (he := he) (he' := he') (u := u) hc
  refine Prod.ext ?_ (Prod.ext (funext fun k => ?_) ?_)
  · simp only [linearizationSymbol, linearizationSpinor, dirac, spinorDeriv, hd,
      frameDeriv_scaledFrame, spinCoeff_scaledFrame (he := he) hc.ne', Prod.smul_fst,
      Prod.smul_snd, Pi.smul_apply, smul_eq_mul, clifford_smul, spinorSMul_smul, smul_sub,
      smul_add, Finset.smul_sum]
    have hs : ∀ i, c • clifford (Pi.single i 1)
          ((dJ i).1 + (1 / 2 : ℝ) • (spinCoeff he i x * φ)
            - (1 / 2 : ℝ) • (φ * frameDeriv e i (fun y => imQ (direction he u y)) x *
                imQ (direction he u x))
            - (a i / 2) • (φ * imQ (direction he u x))) =
        clifford (Pi.single i 1) (c • (dJ i).1 + (1 / 2 : ℝ) • (c • spinCoeff he i x * φ)
            - (1 / 2 : ℝ) • (φ * c • frameDeriv e i (fun y => imQ (direction he u y)) x *
                imQ (direction he u x))
            - (c * a i / 2) • (φ * imQ (direction he u x))) := fun i => by
      rw [← clifford_smul]
      congr 1
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, smul_sub, smul_add]
      module
    simp only [hs]
    module
  · simp only [linearizationSymbol, linearizationForm, quadraticPolar_eq, hd, Prod.smul_fst,
      Prod.smul_snd, structureFunction_scaledFrame (he := he) hc.ne', Pi.smul_apply, smul_eq_mul,
      clifford_smul, spinorInner_smul_left, Fin.sum_univ_three]
    simp
    ring
  · simp only [linearizationSymbol, linearizationFunction, hd, Prod.smul_fst, Prod.smul_snd,
      frameDivergence_scaledFrame (he := he) hc.ne', Pi.smul_apply, smul_eq_mul,
      spinorInner_smul_right, Fin.sum_univ_three]
    simp
    ring

/-- The form of a conjugation is multiplied by the constant. -/
theorem conjugationForm_scaledFrame (hc : 0 < c) (g : M → ℍ[ℝ]) (x : M) :
    conjugationForm he' u g x = c • conjugationForm he u g x := by
  funext i
  simp only [conjugationForm, mulFrameVec, direction_scaledFrame (he := he) hc,
    frameDeriv_scaledFrame, smul_mul_assoc, imVec_smul, smul_dotProduct, Pi.smul_apply,
    smul_eq_mul]
  ring

/-- The fields of the structures are the same. -/
theorem isEndField_scaledFrame_iff (hc : 0 < c) {u₀ : (x : M) → TangentSpace I x} :
    IsEndField he' u₀ u ↔ IsEndField he u₀ u := by
  constructor <;> intro h <;> refine ⟨h.contMDiff, h.ne_zero, ?_⟩ <;>
    simpa [direction_scaledFrame (he := he) (he' := he') hc] using h.exists_compact

/-- **Conjugations correspond.** -/
theorem isConjugate_scaledFrame_iff (hc : 0 < c)
    {p q : ((x : M) → TangentSpace I x) × (M → C₇)} :
    IsConjugate he' (p.1, c • p.2) (q.1, c • q.2) ↔ IsConjugate he p q := by
  refine exists_congr fun g => and_congr_right fun _ => and_congr_right fun _ => and_congr ?_ ?_
  · simp [direction_scaledFrame (he := he) (he' := he') hc]
  · refine forall_congr' fun x => ?_
    show (c • q.2) x = (((c • p.2) x).1 * g x,
      ((c • p.2) x).2 + conjugationForm he' p.1 g x) ↔ _
    rw [conjugationForm_scaledFrame (he := he) hc, Pi.smul_apply, Pi.smul_apply,
      Prod.smul_fst, Prod.smul_snd, smul_mul_assoc, ← smul_add, ← Prod.smul_mk]
    exact (smul_right_injective C₇ hc.ne').eq_iff

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M]

/-- **The volume is divided by the cube of the constant.** -/
theorem frameVolume_scaledFrame (he : IsLocalFrameOn I E ∞ e univ) (hc : 0 < c) :
    frameVolume (scaledFrame c e) = ENNReal.ofReal (c ^ 3)⁻¹ • frameVolume e := by
  have hm : ∀ x, frameMatrix he (scaledFrame c e) x = c • 1 := fun x => by
    ext i j
    simp only [frameMatrix, scaledFrame, Matrix.of_apply, map_smul, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    rw [show he.coeff j x (e i x) = (he.toBasisAt (mem_univ x)).repr (e i x) j from
      he.coeff_apply_of_mem (mem_univ x) (e i) j, ← he.toBasisAt_coe (mem_univ x),
      Module.Basis.repr_self, Finsupp.single_apply]
  rw [frameVolume_eq_withDensity_frameRatio he (isLocalFrameOn_scaledFrame he hc.ne'),
    ← withDensity_const]
  refine congrArg _ (funext fun x => ?_)
  rw [frameRatio, hm, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin,
    abs_of_pos (pow_pos hc 3)]

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [BorelSpace M] in
private theorem memLp_smul_iff {μ : Measure M} {k : ℝ} (hk : k ≠ 0) {b : ℝ≥0∞} (hb : b ≠ 0)
    (hb' : b ≠ ⊤) {F : M → C₇} : MemLp (k • F) 2 (b • μ) ↔ MemLp F 2 μ := by
  constructor
  · intro h
    have h' := (h.const_smul k⁻¹).smul_measure (c := b⁻¹) (ENNReal.inv_ne_top.2 hb)
    rwa [smul_smul, smul_smul, inv_mul_cancel₀ hk, one_smul, ENNReal.inv_mul_cancel hb hb',
      one_smul] at h'
  · exact fun h => (h.const_smul k).smul_measure hb'

/-- **Monopoles correspond.** -/
theorem isEndMonopole_scaledFrame_iff (hc : 0 < c)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {R f : M → C₇} :
    IsEndMonopole he' u η (c • R) (c • f) ↔ IsEndMonopole he u η R f := by
  have hb : ENNReal.ofReal (c ^ 3)⁻¹ ≠ 0 := by
    simp [pow_pos hc 3]
  have hb' : ENNReal.ofReal (c ^ 3)⁻¹ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hval : (fun x => (c • f) x - (c • R) x) = c • fun x => f x - R x := by
    funext x
    simp [smul_sub]
  have hder : ∀ i, (fun x => frameDeriv (scaledFrame c e) i (c • f) x -
      frameDeriv (scaledFrame c e) i (c • R) x) =
        c ^ 2 • fun x => frameDeriv e i f x - frameDeriv e i R x := fun i => by
    funext x
    rw [frameDeriv_scaledFrame_smul hc.ne', frameDeriv_scaledFrame_smul hc.ne', Pi.smul_apply,
      smul_sub]
  have heq : ∀ x, seibergWittenAt he' u η x
      ((c • f) x, fun i => frameDeriv (scaledFrame c e) i (c • f) x) =
        c ^ 2 • seibergWittenAt he u η x (f x, fun i => frameDeriv e i f x) := fun x => by
    simp only [frameDeriv_scaledFrame_smul hc.ne', Pi.smul_apply]
    exact seibergWittenAt_scaledFrame hc η x (f x, fun i => frameDeriv e i f x)
  have hvol := frameVolume_scaledFrame he hc
  constructor <;> intro h
  · refine ⟨?_, fun x => ?_, ?_, fun i => ?_⟩
    · have h' := (contMDiff_const (I' := 𝓘(ℝ)) (c := c⁻¹) (I := I) (n := ∞)).smul h.contMDiff
      convert h' using 1
      funext x
      simp [smul_smul, inv_mul_cancel₀ hc.ne']
    · have h' := h.equation x
      rw [heq] at h'
      exact (smul_eq_zero.1 h').resolve_left (pow_ne_zero _ hc.ne')
    · have h' := h.memLp_sub
      rw [hvol, hval] at h'
      exact (memLp_smul_iff hc.ne' hb hb').1 h'
    · have h' := h.memLp_frameDeriv_sub i
      rw [hvol, hder] at h'
      exact (memLp_smul_iff (pow_ne_zero _ hc.ne') hb hb').1 h'
  · refine ⟨(contMDiff_const (I' := 𝓘(ℝ)) (c := c)).smul h.contMDiff, fun x => ?_, ?_,
      fun i => ?_⟩
    · rw [heq, h.equation x, smul_zero]
    · rw [hvol, hval]
      exact (memLp_smul_iff hc.ne' hb hb').2 h.memLp_sub
    · rw [hvol, hder]
      exact (memLp_smul_iff (pow_ne_zero _ hc.ne') hb hb').2 (h.memLp_frameDeriv_sub i)

variable {u₀ : (x : M) → TangentSpace I x}
  {η : ((x : M) → TangentSpace I x) → (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
  {R : M → C₇}

/-- **The monopoles of all structures in the two frames.** -/
def endSolutionScale (hc : 0 < c) :
    EndSolution he u₀ η R ≃ EndSolution he' u₀ η (c • R) where
  toFun p := ⟨(p.1.1, c • p.1.2), (isEndField_scaledFrame_iff hc).2 p.2.1,
    (isEndMonopole_scaledFrame_iff hc).2 p.2.2⟩
  invFun p := ⟨(p.1.1, c⁻¹ • p.1.2), (isEndField_scaledFrame_iff hc).1 p.2.1,
    (isEndMonopole_scaledFrame_iff (he' := he') hc).1 (by
      rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
      exact p.2.2)⟩
  left_inv p := Subtype.ext (Prod.ext rfl (by simp [smul_smul, inv_mul_cancel₀ hc.ne']))
  right_inv p := Subtype.ext (Prod.ext rfl (by simp [smul_smul, mul_inv_cancel₀ hc.ne']))

/-- **The classes of monopoles in the two frames.** -/
def endZeroScale (hc : 0 < c) : EndZero he u₀ η R ≃ EndZero he' u₀ η (c • R) :=
  Quot.congr (endSolutionScale hc) fun _ _ => (isConjugate_scaledFrame_iff hc).symm

/-- The class of a monopole goes to that of its multiple. -/
theorem endZeroScale_mk (hc : 0 < c) (p : EndSolution he u₀ η R) :
    endZeroScale (he' := he') hc (Quot.mk _ p) = Quot.mk _ (endSolutionScale hc p) :=
  rfl

/-- **Non-degeneracy goes over**: if the linearised operator at `f` has no kernel among jets in
the first frame, it has none at `c • f` among jets in the second. -/
theorem eq_zero_of_scaledFrame [T2Space M] (hc : 0 < c) {f : M → C₇}
    (hinj : ∀ J : ↥(frameSobolevJets V₈ he), (∀ᵐ x ∂frameVolume e,
      linearizationSymbol he u x (f x).1 (f x).2 (J.1 x) = 0) → J = 0)
    (J : ↥(frameSobolevJets V₈ he'))
    (hJ : ∀ᵐ x ∂frameVolume (scaledFrame c e),
      linearizationSymbol he' u x ((c • f) x).1 ((c • f) x).2 (J.1 x) = 0) : J = 0 := by
  have hm : ∀ x, frameMatrix he' e x = c⁻¹ • 1 := fun x => by
    ext i j
    simp only [frameMatrix, Matrix.of_apply, coeff_scaledFrame (he := he) hc.ne',
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rw [show he.coeff j x (e i x) = (he.toBasisAt (mem_univ x)).repr (e i x) j from
      he.coeff_apply_of_mem (mem_univ x) (e i) j, ← he.toBasisAt_coe (mem_univ x),
      Module.Basis.repr_self, Finsupp.single_apply]
  obtain ⟨T, hT, -⟩ := exists_jetChange (V := V₈) he' he (R := |c⁻¹| + c ^ 3)
    (by positivity) (fun x i k => by
      rw [hm, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> simp <;> positivity)
    (fun x => by
      rw [frameRatio, hm, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin,
        abs_of_pos (pow_pos (inv_pos.2 hc) 3), inv_pow, inv_inv]
      exact le_add_of_nonneg_left (abs_nonneg _))
  have hac := frameVolume_absolutelyContinuous_of_frames he' he
  have hT0 : ∀ᵐ x ∂frameVolume e,
      linearizationSymbol he u x (f x).1 (f x).2 ((T J).1 x) = 0 := by
    filter_upwards [hT J, hac.ae_eq hJ] with x hx h0
    have hs := linearizationSymbol_scaledFrame (he' := he') (he := he) (u := u) hc x (f x).1
      (f x).2 ((T J).1 x)
    rw [hx, hm, jetMatrix_apply] at hs ⊢
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true, smul_smul,
      mul_inv_cancel₀ hc.ne', one_smul] at hs ⊢
    exact (smul_eq_zero.1 (hs.symm.trans h0)).resolve_left hc.ne'
  have h0 := hinj (T J) hT0
  refine frameSobolevJets_eq_zero_of_fst_ae_eq_zero he' J ?_
  have hac' := frameVolume_absolutelyContinuous_of_frames he he'
  have hz := Lp.coeFn_zero (V₈ × (Fin 3 → V₈)) 2 (frameVolume e)
  filter_upwards [hac' (hT J), hac' hz] with x hx hx0
  rw [h0] at hx
  have h1 := congrArg Prod.fst (hx.symm.trans hx0)
  simpa [jetMatrix_apply] using h1

end SeibergWitten.Cylinder

end
