/-
The cup pairing of the periods of two forms as an integral round the polygon.
-/
import Canon.Lemmas.LowDimensionalTopology.TwistedHodge.Periods
import Canon.Lemmas.LowDimensionalTopology.TwistedHodge.Area
import Canon.QuantumRep.SUn.HarmonicPair

/-!
# The cup pairing round the polygon

For primitives `Φ`, `Ψ` of a twisted form and of its rotation, the sum over the corners of the
relator polygon that gives the pairing of Atiyah and Bott is the real part of the integral of
`2(i tr(Φ f) - tr(Ψ f)) dz` round the cones, whose density is `8 |f|²`.

## Main results

* `LowDimensionalTopology.TwistedHodge.sum_cornerPairing_eq`
-/

open Complex Matrix Set MeasureTheory FlatConnection QuantumRep.SUn
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff MatrixGroups

noncomputable section

namespace LowDimensionalTopology.TwistedHodge

variable {g n : ℕ}

/-- The pairing of two values with two others. -/
def chordPairing (Φ Ψ : ℂ → EuclideanSpace ℂ (Fin n × Fin n)) (a z : ℂ) : ℝ :=
  (Matrix.trace (toVec.symm (Φ a) * toVec.symm (Ψ z) - toVec.symm (Ψ a) * toVec.symm (Φ z))).re

/-- The coefficient of the form whose integrals the pairing compares. -/
def pairingForm (f : ℂ → Matrix (Fin n) (Fin n) ℂ) (Φ Ψ : ℂ → EuclideanSpace ℂ (Fin n × Fin n))
    (z : ℂ) : ℂ :=
  2 * (I * Matrix.trace (toVec.symm (Φ z) * f z) - Matrix.trace (toVec.symm (Ψ z) * f z))

/-- The invariant defect of the form against chords. -/
def pairingDefect (f : ℂ → Matrix (Fin n) (Fin n) ℂ) (Φ Ψ : ℂ → EuclideanSpace ℂ (Fin n × Fin n))
    (a z v : ℂ) : ℝ :=
  (Matrix.trace (toVec.symm (Φ z - Φ a) * harmonicForm (negStarDifferential f) z v -
    toVec.symm (Ψ z - Ψ a) * harmonicForm f z v)).re

/-- The trace against a skew-Hermitian matrix of a skew part is twice the real part. -/
theorem re_trace_mul_sub_star {X : Matrix (Fin n) (Fin n) ℂ} (hX : star X = -X)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    (Matrix.trace (X * (A - star A))).re = 2 * (Matrix.trace (X * A)).re := by
  have h : Matrix.trace (X * star A) = -conj (Matrix.trace (X * A)) := by
    rw [← RCLike.star_def, ← trace_conjTranspose, ← star_eq_conjTranspose, star_mul, hX,
      mul_neg, trace_neg, neg_neg, trace_mul_comm]
  rw [mul_sub, trace_sub, h, sub_neg_eq_add, add_re, conj_re]
  ring

/-- The velocity of the pairing is the form less the defect. -/
theorem re_pairingForm_mul {f : ℂ → Matrix (Fin n) (Fin n) ℂ}
    {Φ Ψ : ℂ → EuclideanSpace ℂ (Fin n × Fin n)}
    (hΦ : ∀ w, star (toVec.symm (Φ w)) = -toVec.symm (Φ w))
    (hΨ : ∀ w, star (toVec.symm (Ψ w)) = -toVec.symm (Ψ w)) (a z v : ℂ) :
    (pairingForm f Φ Ψ z * v).re - pairingDefect f Φ Ψ a z v =
      (Matrix.trace (toVec.symm (Φ a) * harmonicForm (negStarDifferential f) z v -
        toVec.symm (Ψ a) * harmonicForm f z v)).re := by
  have h1 : (pairingForm f Φ Ψ z * v).re =
      (Matrix.trace (toVec.symm (Φ z) * harmonicForm (negStarDifferential f) z v -
        toVec.symm (Ψ z) * harmonicForm f z v)).re := by
    simp only [harmonicForm, negStarDifferential, trace_sub, sub_re,
      re_trace_mul_sub_star (hΦ z), re_trace_mul_sub_star (hΨ z), Matrix.mul_smul, trace_smul,
      smul_eq_mul, pairingForm]
    simp [mul_re, mul_im]
    ring
  rw [h1, pairingDefect]
  simp only [map_sub, sub_mul, trace_sub, sub_re]
  ring

/-- A real functional of the trace against a fixed matrix. -/
def traceAgainst (X : Matrix (Fin n) (Fin n) ℂ) : EuclideanSpace ℂ (Fin n × Fin n) →L[ℝ] ℝ :=
  reCLM.comp ((LinearMap.toContinuousLinearMap
    ((Matrix.traceLinearMap (Fin n) ℂ ℂ) ∘ₗ LinearMap.mulLeft ℂ X ∘ₗ
      toVec.symm.toLinearMap)).restrictScalars ℝ)

/-- The value of the functional. -/
theorem traceAgainst_apply (X : Matrix (Fin n) (Fin n) ℂ) (p : EuclideanSpace ℂ (Fin n × Fin n)) :
    traceAgainst X p = (Matrix.trace (X * toVec.symm p)).re :=
  rfl

/-- A primitive moves along a path by the harmonic form. -/
theorem hasDerivAt_primitive {f : ℂ → Matrix (Fin n) (Fin n) ℂ}
    {Φ : ℂ → EuclideanSpace ℂ (Fin n × Fin n)} (hΦ : ContDiffOn ℝ ∞ Φ upperHalfPlaneSet)
    (hd : ∀ w ∈ upperHalfPlaneSet, dz Φ w = toVec (f w) ∧ dzbar Φ w = -toVec (star (f w)))
    {e e' : ℝ → ℂ} (he : IsEdge e e') (t : ℝ) :
    HasDerivAt (fun t => Φ (e t)) (toVec (harmonicForm f (e t) (e' t))) t := by
  refine (((hΦ.differentiableOn (by simp)).differentiableAt
    (isOpen_upperHalfPlaneSet.mem_nhds (he.mem t))).hasFDerivAt.comp_hasDerivAt t
      (he.hasDerivAt t)).congr_deriv ?_
  rw [fderiv_apply_eq_dz, (hd _ (he.mem t)).1, (hd _ (he.mem t)).2]
  simp [harmonicForm, sub_eq_add_neg, star_smul]

/-- **Along an edge the integral of the form is the chord and the defect.** -/
theorem re_edgeIntegral_pairingForm {f : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hf : ∀ i j, ContinuousOn (fun w => f w i j) upperHalfPlaneSet)
    {Φ Ψ : ℂ → EuclideanSpace ℂ (Fin n × Fin n)}
    (hΦs : ContDiffOn ℝ ∞ Φ upperHalfPlaneSet) (hΨs : ContDiffOn ℝ ∞ Ψ upperHalfPlaneSet)
    (hΦ : ∀ w, star (toVec.symm (Φ w)) = -toVec.symm (Φ w))
    (hΨ : ∀ w, star (toVec.symm (Ψ w)) = -toVec.symm (Ψ w))
    (hΦd : ∀ w ∈ upperHalfPlaneSet, dz Φ w = toVec (f w) ∧ dzbar Φ w = -toVec (star (f w)))
    (hΨd : ∀ w ∈ upperHalfPlaneSet, dz Ψ w = toVec (negStarDifferential f w) ∧
      dzbar Ψ w = -toVec (star (negStarDifferential f w)))
    {e e' : ℝ → ℂ} (he : IsEdge e e') :
    (edgeIntegral (pairingForm f Φ Ψ) e e').re = chordPairing Φ Ψ (e 0) (e 1) +
      ∫ t in (0 : ℝ)..1, pairingDefect f Φ Ψ (e 0) (e t) (e' t) := by
  have hec : Continuous e := continuous_iff_continuousAt.2 fun t => (he.hasDerivAt t).continuousAt
  have hec' := he.continuous_deriv
  have hfc : ∀ i j, Continuous fun t => f (e t) i j := fun i j =>
    (hf i j).comp_continuous hec he.mem
  have hPc : ∀ {P : ℂ → EuclideanSpace ℂ (Fin n × Fin n)}, ContDiffOn ℝ ∞ P upperHalfPlaneSet →
      ∀ i j, Continuous fun t => toVec.symm (P (e t)) i j := fun hP i j =>
    (EuclideanSpace.proj (𝕜 := ℂ) (i, j)).continuous.comp
      (hP.continuousOn.comp_continuous hec he.mem)
  have hfM : Continuous fun t => f (e t) := continuous_matrix hfc
  have hΦM : Continuous fun t => toVec.symm (Φ (e t)) := continuous_matrix (hPc hΦs)
  have hΨM : Continuous fun t => toVec.symm (Ψ (e t)) := continuous_matrix (hPc hΨs)
  have hT : Continuous fun t => pairingForm f Φ Ψ (e t) * e' t :=
    ((continuous_const.mul (((continuous_const.mul (hΦM.matrix_mul hfM).matrix_trace)).sub
      (hΨM.matrix_mul hfM).matrix_trace)).mul hec')
  have hG : Continuous fun t => pairingDefect f Φ Ψ (e 0) (e t) (e' t) := by
    have hH : Continuous fun t => harmonicForm f (e t) (e' t) :=
      (hec'.smul hfM).sub (hec'.smul hfM).star
    have hH' : Continuous fun t => harmonicForm (negStarDifferential f) (e t) (e' t) := by
      unfold harmonicForm negStarDifferential
      exact (hec'.smul (hfM.const_smul I)).sub (hec'.smul (hfM.const_smul I)).star
    simp only [pairingDefect, map_sub]
    exact continuous_re.comp ((((hΦM.sub continuous_const).matrix_mul hH').sub
      ((hΨM.sub continuous_const).matrix_mul hH)).matrix_trace)
  have hTr : Continuous fun t => (pairingForm f Φ Ψ (e t) * e' t).re := continuous_re.comp hT
  have hd : ∀ t, HasDerivAt (fun t => chordPairing Φ Ψ (e 0) (e t))
      ((pairingForm f Φ Ψ (e t) * e' t).re - pairingDefect f Φ Ψ (e 0) (e t) (e' t)) t :=
    fun t => by
    rw [re_pairingForm_mul hΦ hΨ, trace_sub, sub_re]
    have h1 := ((traceAgainst (toVec.symm (Φ (e 0)))).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_primitive hΨs hΨd he t)).sub
      ((traceAgainst (toVec.symm (Ψ (e 0)))).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_primitive hΦs hΦd he t))
    simp only [traceAgainst_apply, LinearEquiv.symm_apply_apply] at h1
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    simp [chordPairing, traceAgainst_apply]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((hTr.sub hG).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_sub (hTr.intervalIntegrable 0 1) (hG.intervalIntegrable 0 1)] at h
  have h0 : chordPairing Φ Ψ (e 0) (e 0) = 0 := by
    simp [chordPairing, trace_mul_comm (toVec.symm (Φ (e 0)))]
  have hre : ∫ t in (0 : ℝ)..1, (pairingForm f Φ Ψ (e t) * e' t).re =
      (edgeIntegral (pairingForm f Φ Ψ) e e').re :=
    reCLM.intervalIntegral_comp_comm (hT.intervalIntegrable 0 1)
  linarith

/-- The density of a twisted form: eight times its squared norm. -/
def formDensity (f : ℂ → Matrix (Fin n) (Fin n) ℂ) (z : ℂ) : ℂ :=
  ((8 * ‖toVec (f z)‖ ^ 2 : ℝ) : ℂ)

/-- The form is smooth and its `∂̄` is the density. -/
theorem pairingForm_spec {f : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hf : ∀ i j, DifferentiableOn ℂ (fun w => f w i j) upperHalfPlaneSet)
    {Φ Ψ : ℂ → EuclideanSpace ℂ (Fin n × Fin n)}
    (hΦs : ContDiffOn ℝ ∞ Φ upperHalfPlaneSet) (hΨs : ContDiffOn ℝ ∞ Ψ upperHalfPlaneSet)
    (hΦd : ∀ w ∈ upperHalfPlaneSet, dz Φ w = toVec (f w) ∧ dzbar Φ w = -toVec (star (f w)))
    (hΨd : ∀ w ∈ upperHalfPlaneSet, dz Ψ w = toVec (negStarDifferential f w) ∧
      dzbar Ψ w = -toVec (star (negStarDifferential f w))) :
    ContDiffOn ℝ 1 (pairingForm f Φ Ψ) upperHalfPlaneSet ∧
      ∀ z ∈ upperHalfPlaneSet, 2 * I * dzbar (pairingForm f Φ Ψ) z = formDensity f z := by
  have hentry : ∀ (P : ℂ → EuclideanSpace ℂ (Fin n × Fin n)), ContDiffOn ℝ ∞ P upperHalfPlaneSet →
      ∀ i j, ContDiffOn ℝ 1 (fun w => toVec.symm (P w) i j) upperHalfPlaneSet := fun P hP i j =>
    ((EuclideanSpace.proj (𝕜 := ℂ) (i, j)).restrictScalars ℝ).contDiff.comp_contDiffOn
      (hP.of_le (by simp))
  have hfs : ∀ i j, ContDiffOn ℝ 1 (fun w => f w i j) upperHalfPlaneSet := fun i j =>
    ((hf i j).contDiffOn isOpen_upperHalfPlaneSet).restrict_scalars ℝ
  have hq : pairingForm f Φ Ψ = fun w => 2 * ∑ i, ∑ j,
      (I * toVec.symm (Φ w) i j - toVec.symm (Ψ w) i j) * f w j i := funext fun w => by
    simp only [pairingForm, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum,
      ← Finset.sum_sub_distrib, sub_mul, mul_sub, mul_assoc]
  rw [hq]
  refine ⟨contDiffOn_const.mul (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
    ((contDiffOn_const.mul (hentry Φ hΦs i j)).sub (hentry Ψ hΨs i j)).mul (hfs j i)),
    fun z hz => ?_⟩
  have hd : ∀ (P : ℂ → EuclideanSpace ℂ (Fin n × Fin n)), ContDiffOn ℝ ∞ P upperHalfPlaneSet →
      ∀ i j,
      HasFDerivAt (fun w => toVec.symm (P w) i j)
        (((EuclideanSpace.proj (𝕜 := ℂ) (i, j)).restrictScalars ℝ).comp (fderiv ℝ P z)) z :=
    fun P hP i j => ((EuclideanSpace.proj (𝕜 := ℂ) (i, j)).restrictScalars ℝ).hasFDerivAt.comp z
      ((hP.differentiableOn (by simp)).differentiableAt
        (isOpen_upperHalfPlaneSet.mem_nhds hz)).hasFDerivAt
  have hff : ∀ i j, DifferentiableAt ℂ (fun w => f w i j) z := fun i j =>
    (hf i j).differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hz)
  have hsum := (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => (((hd Φ hΦs i j).const_mul I).sub
      (hd Ψ hΨs i j)).mul ((hff j i).restrictScalars ℝ).hasFDerivAt).const_mul (2 : ℂ)
  have e := dz_eq_of_hasFDerivAt (f := fun w => 2 * ∑ i, ∑ j,
      (I * toVec.symm (Φ w) i j - toVec.symm (Ψ w) i j) * f w j i) hsum
    (a := 2 * ∑ i, ∑ j, ((I * toVec.symm (Φ z) i j - toVec.symm (Ψ z) i j) *
        deriv (fun w => f w j i) z +
      (I * toVec.symm (dz Φ z) i j - toVec.symm (dz Ψ z) i j) * f z j i))
    (b := 2 * ∑ i, ∑ j,
      (I * toVec.symm (dzbar Φ z) i j - toVec.symm (dzbar Ψ z) i j) * f z j i)
    fun v => by
      simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply,
        FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_restrictScalars', fderiv_apply_eq_dz,
        (hff _ _).fderiv_restrictScalars ℝ, fderiv_eq_smul_deriv, PiLp.proj_apply, map_add,
        map_smul, smul_eq_mul, toVec_symm_apply, Pi.sub_apply, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
  have hnorm : ((‖toVec (f z)‖ ^ 2 : ℝ) : ℂ) = ∑ i, ∑ j, conj (f z j i) * f z j i := by
    rw [norm_toVec_sq]
    simp [Matrix.trace, Matrix.mul_apply, Matrix.star_apply]
  rw [e.2, formDensity, ofReal_mul, hnorm, (hΦd z hz).2, (hΨd z hz).2]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [negStarDifferential, Matrix.star_apply]
  linear_combination (-8 * (conj (f z j i) * f z j i)) * I_mul_I

variable {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  {ι : PresentedGroup {FreeGroup.mk (surfaceWord g)} →* SL(2, ℝ)}

/-- **The corner sum is the integral over the cones.** -/
theorem sum_cornerPairing_eq (hι : ∀ x, ι (PresentedGroup.of x) = markedGenerator h x)
    {f : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hf : ∀ i j, DifferentiableOn ℂ (fun w => f w i j) upperHalfPlaneSet)
    {Φ Ψ : ℂ → EuclideanSpace ℂ (Fin n × Fin n)}
    (hΦs : ContDiffOn ℝ ∞ Φ upperHalfPlaneSet) (hΨs : ContDiffOn ℝ ∞ Ψ upperHalfPlaneSet)
    (hΦ : ∀ w, star (toVec.symm (Φ w)) = -toVec.symm (Φ w))
    (hΨ : ∀ w, star (toVec.symm (Ψ w)) = -toVec.symm (Ψ w))
    (hΦd : ∀ w ∈ upperHalfPlaneSet, dz Φ w = toVec (f w) ∧ dzbar Φ w = -toVec (star (f w)))
    (hΨd : ∀ w ∈ upperHalfPlaneSet, dz Ψ w = toVec (negStarDifferential f w) ∧
      dzbar Ψ w = -toVec (star (negStarDifferential f w)))
    (hinv : ∀ γ, ∀ a ∈ upperHalfPlaneSet, ∀ z ∈ upperHalfPlaneSet, ∀ v,
      pairingDefect f Φ Ψ (moebius (ι γ) a) (moebius (ι γ) z) (deriv (moebius (ι γ)) z * v) =
        pairingDefect f Φ Ψ a z v) :
    ∑ l : Fin (surfaceWord g).length,
      chordPairing Φ Ψ (relatorCorner ι l) (relatorCorner ι (l + 1)) =
      (∑ l, coneIntegral I (relatorEdge h ι l) (relatorEdgeDeriv h ι l) (formDensity f)).re := by
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  obtain ⟨hq, hqd⟩ := pairingForm_spec hf hΦs hΨs hΦd hΨd
  have hstokes : ∀ l, coneIntegral I (relatorEdge h ι l) (relatorEdgeDeriv h ι l) (formDensity f) =
      edgeIntegral (pairingForm f Φ Ψ) (relatorEdge h ι l) (relatorEdgeDeriv h ι l) +
        (rayIntegral I (pairingForm f Φ Ψ) (relatorCorner ι l) -
          rayIntegral I (pairingForm f Φ Ψ) (relatorCorner ι (l + 1))) := fun l => by
    rw [add_sub, ← (relatorEdge_ends hι l).1, ← (relatorEdge_ends hι l).2,
      ← (isEdge_relatorEdge h ι l).cone_stokes hI hq, ← coneIntegral_const_mul]
    exact coneIntegral_congr fun z hz =>
      (hqd z ((isEdge_relatorEdge h ι l).coneSet_subset hI hz)).symm
  simp only [hstokes, Finset.sum_add_distrib, sum_relatorCorner_sub, add_zero, re_sum]
  rw [eq_comm, ← sub_eq_zero, ← Finset.sum_sub_distrib, ← sum_letterSign_eq_zero fun x =>
    ∫ t in (0 : ℝ)..1, pairingDefect f Φ Ψ I (basePath (moebius (markedGenerator h x) I) t)
      (basePathDeriv (moebius (markedGenerator h x) I) t)]
  refine Finset.sum_congr rfl fun l _ => ?_
  obtain ⟨h0, h1⟩ := forwardEdge_ends hι l
  rw [edgeIntegral_relatorEdge]
  unfold forwardEdge forwardEdgeDeriv at *
  generalize hp : moebius (markedGenerator h ((surfaceWord g).get l).1) I = p at *
  have hb := isEdge_basePath p
  have hd : ∫ t in (0 : ℝ)..1, pairingDefect f Φ Ψ (movedPath (ι (letterShift g l)) (basePath p) 0)
      (movedPath (ι (letterShift g l)) (basePath p) t)
      (movedPathDeriv (ι (letterShift g l)) (basePath p) (basePathDeriv p) t) =
      ∫ t in (0 : ℝ)..1, pairingDefect f Φ Ψ I (basePath p t) (basePathDeriv p t) :=
    intervalIntegral.integral_congr fun t _ => by
      simp only [movedPath, movedPathDeriv, basePath_zero]
      exact hinv _ _ hI _ (hb.mem t) _
  have hf' := re_edgeIntegral_pairingForm (fun i j => (hf i j).continuousOn) hΦs hΨs hΦ hΨ hΦd hΨd
    (hb.moved (ι (letterShift g l)))
  rw [hd, h0, h1] at hf'
  unfold letterSign
  revert hf'
  cases hs : ((surfaceWord g).get l).2 <;> intro hf'
  · simp only [cond_false] at hf' ⊢
    rw [neg_re, hf', hp]
    simp only [chordPairing, trace_sub, sub_re,
      trace_mul_comm (toVec.symm (Φ (relatorCorner ι (↑l + 1)))),
      trace_mul_comm (toVec.symm (Ψ (relatorCorner ι (↑l + 1))))]
    ring
  · simp only [cond_true] at hf' ⊢
    rw [hf', hp]
    ring

end LowDimensionalTopology.TwistedHodge
