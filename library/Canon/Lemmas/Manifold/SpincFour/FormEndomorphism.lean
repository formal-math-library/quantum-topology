/-
Forms as sections of the endomorphisms of spinors.
-/
import Canon.Lemmas.Clifford.DimensionFour.FormModel
import Canon.Lemmas.Manifold.HodgeDecomposition.GradedKernel
import Canon.Lemmas.Manifold.SpincFour.TwistedSpinors

/-!
# Forms as endomorphisms of spinors

Through Clifford multiplication by a positive orthonormal frame the forms of all degrees at a point
give endomorphisms of the spinors, the same for every such frame, and so a real linear map from
families of forms to sections of `S ⊗ S*`.  The signature grading goes to the chirality of the
first factor and smooth families go to smooth sections.

## Main definitions

* `Manifold.chartedFrame`: the frame given by linear maps in the coordinates of a chart.
* `Manifold.SpincStructureFour.formEndomorphism`, `endomorphismSection`.

## Main results

* `formValue_eq_of_isPosOrthoFrame`: independence of the frame.
* `DeterminantConnection.coordIn_endomorphismSection`, `endomorphismSection_mem_sections`.
* `formEndomorphism_signatureStar`: the grading.
-/

open Bundle Matrix Module Set Filter
open scoped Manifold ContDiff Matrix Topology Kronecker

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

/-- The frame at `y` given by linear maps in the coordinates of the chart at `c`. -/
def chartedFrame (c : M)
    (F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : M) : EuclideanSpace ℝ (Fin 4) →L[ℝ] TangentSpace (𝓡 4) y :=
  (tangentCoordChange (𝓡 4) c y y).comp (F (extChartAt (𝓡 4) c y))

/-- A vector of such a frame is a smooth field. -/
theorem contMDiffAt_chartedFrame {c y : M}
    {F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hy : y ∈ (extChartAt (𝓡 4) c).source) (hF : ContDiffAt ℝ ∞ F (extChartAt (𝓡 4) c y))
    (v : EuclideanSpace ℝ (Fin 4)) :
    ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
      (fun w => (⟨w, chartedFrame c F w v⟩ : TangentBundle (𝓡 4) M)) y := by
  have hy' : y ∈ (chartAt (EuclideanSpace ℝ (Fin 4)) c).source := by rwa [← extChartAt_source (𝓡 4)]
  refine ((trivializationAt (EuclideanSpace ℝ (Fin 4))
    (TangentSpace (𝓡 4)) c).contMDiffAt_section_iff (IB := 𝓡 4) (n := ∞)
      (s := fun w => chartedFrame c F w v) hy').2 ?_
  have h : ContMDiffAt (𝓡 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      (fun w => F (extChartAt (𝓡 4) c w) v) y :=
    (hF.clm_apply contDiffAt_const).contMDiffAt.comp y (contMDiffAt_extChartAt' hy')
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt (EuclideanSpace ℝ (Fin 4)) c).open_source.mem_nhds hy'] with w hw
  have hs : w ∈ (extChartAt (𝓡 4) c).source := by rwa [extChartAt_source]
  exact (tangentCoordChange_comp ⟨⟨hs, mem_extChartAt_source w⟩, hs⟩).trans
    (tangentCoordChange_self hs)

/-- The coefficients along such a frame are the pullback of those in the coordinates. -/
theorem pointCoeff_chartedFrame {c y : M}
    {F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hy : y ∈ (extChartAt (𝓡 4) c).source) (s : ∀ x : M, FormsAt 4 x) :
    pointCoeff (chartedFrame c F y) (s y) =
      FormCoeff.pull (F (extChartAt (𝓡 4) c y)) (chartCoeff c s (extChartAt (𝓡 4) c y)) := by
  have h : chartCoeff c s (extChartAt (𝓡 4) c y) =
      pointCoeff (tangentCoordChange (𝓡 4) c y y) (s y) := by
    conv_rhs => rw [← (extChartAt (𝓡 4) c).left_inv hy]
    rfl
  rw [h]
  exact pointCoeff_comp (x := y) _ _ _

/-- The coefficients of smooth forms along a smooth frame are smooth. -/
theorem contMDiffAt_pointCoeff_chartedFrame {c y : M}
    {F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hy : y ∈ (extChartAt (𝓡 4) c).source) (hF : ContDiffAt ℝ ∞ F (extChartAt (𝓡 4) c y))
    {s : ∀ x : M, FormsAt 4 x} (hs : ∀ q, IsSmoothForm (𝓡 4) fun x => s x q) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, FormCoeff.Coeff 4) ∞
      (fun w => pointCoeff (chartedFrame c F w) (s w)) y := by
  have hc : ContDiffAt ℝ ∞ (chartCoeff c s) (extChartAt (𝓡 4) c y) :=
    (contDiffOn_euclidean.2 fun S =>
      (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin 4)) ℝ
        (FormCoeff.stdBasis 4 ∘ FormCoeff.enum S)).contDiff.comp_contDiffOn (hs S.card c)).contDiffAt
      ((isOpen_extChartAt_target c).mem_nhds ((extChartAt (𝓡 4) c).map_source hy))
  have hy' : y ∈ (chartAt (EuclideanSpace ℝ (Fin 4)) c).source := by rwa [← extChartAt_source (𝓡 4)]
  have h := (((FormCoeff.contDiff_pull.contDiffAt.comp _ hF).clm_apply hc).contMDiffAt.comp y
    (contMDiffAt_extChartAt' hy'))
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_extChartAt_source c).mem_nhds hy] with w hw
  exact pointCoeff_chartedFrame hw s

namespace SpincStructureFour

open CliffordFour

variable {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} (S : SpincStructureFour g o)

/-- Clifford multiplication by the vectors of a frame. -/
def frameMatrices (i : S.Index) {x : M}
    (L : EuclideanSpace ℝ (Fin 4) →L[ℝ] TangentSpace (𝓡 4) x) (a : Fin 4) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  S.clifford i x (L (FormCoeff.stdBasis 4 a))

/-- The Clifford matrices of a frame are those of `S⁺ ⊕ S⁻`. -/
theorem spinGamma_frameMatrices (i : S.Index) {x : M}
    (L : EuclideanSpace ℝ (Fin 4) →L[ℝ] TangentSpace (𝓡 4) x) (a : Fin 4) :
    spinGamma (S.frameMatrices i L) a =
      DeterminantConnection.spinorClifford (S := S) i x (L (FormCoeff.stdBasis 4 a)) :=
  rfl

/-- A positive frame gives a spin frame. -/
theorem isSpinFrame_frameMatrices {i : S.Index} {x : M} (hi : x ∈ S.baseSet i)
    {L : EuclideanSpace ℝ (Fin 4) →L[ℝ] TangentSpace (𝓡 4) x} (hL : IsPosOrthoFrame g o x L) :
    IsSpinFrame (S.frameMatrices i L) := by
  obtain ⟨B, hLB, hon, ho⟩ := hL
  have e : S.frameMatrices i L = fun a => S.clifford i x (B a) :=
    funext fun a => congrArg (S.clifford i x) (hLB a)
  rw [e]
  refine IsSpinFrame.of_linear (S.clifford i x) (fun v w => g.inner x v w) (fun v w => ?_)
    (S.conjTranspose_clifford_mul i x hi) hon (S.clifford_orientation i x hi B hon ho)
  simp only [map_add, _root_.add_apply]
  ring

/-- **The endomorphism of a form does not depend on the positive frame.** -/
theorem formValue_eq_of_isPosOrthoFrame {i : S.Index} {x : M} (hi : x ∈ S.baseSet i)
    {L L' : EuclideanSpace ℝ (Fin 4) →L[ℝ] TangentSpace (𝓡 4) x} (hL : IsPosOrthoFrame g o x L)
    (hL' : IsPosOrthoFrame g o x L') (w : FormsAt 4 x) :
    formValue (spinGamma (S.frameMatrices i L')) (pointCoeff L' w) =
      formValue (spinGamma (S.frameMatrices i L)) (pointCoeff L w) := by
  obtain ⟨N, hN, -⟩ := hL.exists_det_eq_one hL'
  obtain ⟨B, hLB, hon, -⟩ := hL
  obtain ⟨B', hLB', hon', -⟩ := id hL'
  have hrow : ∀ k, L' (FormCoeff.stdBasis 4 k) =
      ∑ j, N (FormCoeff.stdBasis 4 k) j • L (FormCoeff.stdBasis 4 j) := fun k => by
    rw [← hN, ContinuousLinearMap.comp_apply]
    conv_lhs => rw [← (FormCoeff.stdBasis 4).sum_repr (N (FormCoeff.stdBasis 4 k))]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]
    simp
  rw [← hN, pointCoeff_comp, hN]
  refine IsCliffordFamily.formValue_pull (S.isSpinFrame_frameMatrices hi hL').isCliffordFamily
    (fun p q => ?_) (fun k => ?_) _
  · let U : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun k j => N (FormCoeff.stdBasis 4 k) j
    have hU : U * Uᵀ = 1 := by
      ext k l
      have h := hon' k l
      rw [← hLB', ← hLB', hrow, hrow] at h
      simp only [hLB] at h
      simp [hon, map_sum, _root_.sum_apply] at h
      simp [U, Matrix.mul_apply, Matrix.one_apply, ← h, mul_comm]
    have h := congrArg (fun A => A p q) (mul_eq_one_comm.1 hU)
    simpa [U, Matrix.mul_apply, Matrix.one_apply] using h
  · simp only [spinGamma_frameMatrices, hrow, map_sum, map_smul]

/-- The endomorphism of spinors of forms at a point, in the frame chosen there. -/
def formEndomorphism (x : M) : FormsAt 4 x →ₗ[ℝ] Matrix Spinor Spinor ℂ :=
  formValue (spinGamma (S.frameMatrices (S.indexAt x) (positiveFrameMap g o x x))) ∘ₗ
    pointCoeff (positiveFrameMap g o x x)

/-- The section of `S ⊗ S*` of a family of forms. -/
def endomorphismSection : (∀ x : M, FormsAt 4 x) →ₗ[ℝ] M → Spinor × Spinor → ℂ where
  toFun s x p := S.formEndomorphism x (s x) p.1 p.2
  map_add' s t := by
    funext x p
    show S.formEndomorphism x (s x + t x) p.1 p.2 = _
    rw [map_add]
    rfl
  map_smul' r s := by
    funext x p
    show S.formEndomorphism x (r • s x) p.1 p.2 = _
    rw [map_smul]
    rfl

/-- The endomorphism in any positive frame. -/
theorem formEndomorphism_eq (x : M) {L : EuclideanSpace ℝ (Fin 4) →L[ℝ] TangentSpace (𝓡 4) x}
    (hL : IsPosOrthoFrame g o x L) (w : FormsAt 4 x) :
    S.formEndomorphism x w =
      formValue (spinGamma (S.frameMatrices (S.indexAt x) L)) (pointCoeff L w) :=
  S.formValue_eq_of_isPosOrthoFrame (S.mem_baseSet_at x) hL
    (isPosOrthoFrame_positiveFrameMap (mem_extChartAt_source x)) w

/-- The chirality of the first factor is the signature grading. -/
theorem formEndomorphism_signatureStar (s : ∀ x : M, FormsAt 4 x) (x : M) :
    S.formEndomorphism x (signatureStar g o s x) = grading * S.formEndomorphism x (s x) := by
  have hL := isPosOrthoFrame_positiveFrameMap (g := g) (o := o) (mem_extChartAt_source (I := 𝓡 4) x)
  rw [S.formEndomorphism_eq x hL, S.formEndomorphism_eq x hL, pointCoeff_signatureStar _ _ s x hL,
    (S.isSpinFrame_frameMatrices (S.mem_baseSet_at x) hL).grading_mul_formValue]

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M] in
/-- A Kronecker product acts on the entries of a matrix by multiplication on both sides. -/
theorem kronecker_mulVec_entries (P Q X : Matrix Spinor Spinor ℂ) :
    (P ⊗ₖ Q) *ᵥ (fun p : Spinor × Spinor => X p.1 p.2) = fun p => (P * X * Qᵀ) p.1 p.2 := by
  funext p
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.mul_apply,
    transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

/-- The entries of Clifford multiplication by a smooth frame are smooth. -/
theorem contMDiffAt_spinGamma_chartedFrame {i : S.Index} {c y : M}
    {F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hi : y ∈ S.baseSet i) (hy : y ∈ (extChartAt (𝓡 4) c).source)
    (hF : ContDiffAt ℝ ∞ F (extChartAt (𝓡 4) c y)) (a : Fin 4) (p q : Spinor) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞
      (fun w => spinGamma (S.frameMatrices i (chartedFrame c F w)) a p q) y :=
  have h := S.contMDiffAt_clifford_apply hi
    (contMDiffAt_chartedFrame (c := c) hy hF (FormCoeff.stdBasis 4 a))
  DeterminantConnection.contMDiffAt_fromBlocks (fun _ _ => contMDiffAt_const)
    (fun r s => (contMDiffAt_matrix_conjTranspose h r s).neg) h (fun _ _ => contMDiffAt_const) p q

/-- The entries of the words of a smooth frame are smooth. -/
theorem contMDiffAt_setWord_chartedFrame {i : S.Index} {c y : M}
    {F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hi : y ∈ S.baseSet i) (hy : y ∈ (extChartAt (𝓡 4) c).source)
    (hF : ContDiffAt ℝ ∞ F (extChartAt (𝓡 4) c y)) (T : Finset (Fin 4)) (p q : Spinor) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞
      (fun w => setWord (spinGamma (S.frameMatrices i (chartedFrame c F w))) T p q) y := by
  unfold setWord
  generalize T.sort (· ≤ ·) = l
  induction l generalizing p q with
  | nil => simpa [word] using contMDiffAt_const
  | cons a l ih =>
    simp only [word, List.map_cons, List.prod_cons]
    exact contMDiffAt_matrix_mul (S.contMDiffAt_spinGamma_chartedFrame hi hy hF a) ih p q

namespace DeterminantConnection

variable {S} (A : DeterminantConnection S)

/-- **The coordinates of the section of a family of forms.** -/
theorem coordIn_endomorphismSection {i : S.Index} {x : M} (hi : x ∈ S.baseSet i)
    {L : EuclideanSpace ℝ (Fin 4) →L[ℝ] TangentSpace (𝓡 4) x} (hL : IsPosOrthoFrame g o x L)
    (s : ∀ x : M, FormsAt 4 x) :
    A.twistedSpinorBundle.coordIn i (S.endomorphismSection s) x =
      fun p => formValue (spinGamma (S.frameMatrices i L)) (pointCoeff L (s x)) p.1 p.2 := by
  set P := A.spinorBundle.coord i (S.indexAt x) x with hP
  have hx : x ∈ S.baseSet i ∩ S.baseSet (S.indexAt x) := ⟨hi, S.mem_baseSet_at x⟩
  have hword : ∀ l : List (Fin 4), word (spinGamma (S.frameMatrices i L)) l * P =
      P * word (spinGamma (S.frameMatrices (S.indexAt x) L)) l := by
    intro l
    induction l with
    | nil => simp [word]
    | cons a l ih =>
      simp only [word, List.map_cons, List.prod_cons] at ih ⊢
      rw [Matrix.mul_assoc, ih, ← Matrix.mul_assoc, spinGamma_frameMatrices,
        spinGamma_frameMatrices]
      exact (congrArg (· * _) (A.spinorBundle.clifford_coordChange i (S.indexAt x) x hx _)).trans
        (Matrix.mul_assoc _ _ _)
  have hu : P * Pᴴ = 1 :=
    Unitary.mul_star_self_of_mem (A.spinorBundle.coord_mem_unitaryGroup i (S.indexAt x) x hx)
  show (P ⊗ₖ Pᴴᵀ) *ᵥ (fun p => S.formEndomorphism x (s x) p.1 p.2) = _
  rw [kronecker_mulVec_entries, transpose_transpose, S.formEndomorphism_eq x hL, formValue_apply,
    formValue_apply, Matrix.mul_sum, Finset.sum_mul]
  funext p
  refine congrArg (fun X : Matrix Spinor Spinor ℂ => X p.1 p.2)
    (Finset.sum_congr rfl fun T _ => ?_)
  rw [Matrix.mul_smul, Matrix.smul_mul]
  refine congrArg _ ?_
  show P * word (spinGamma (S.frameMatrices (S.indexAt x) L)) _ * Pᴴ = word _ _
  rw [← hword, Matrix.mul_assoc, hu, Matrix.mul_one]

/-- **Smooth forms give smooth sections.** -/
theorem endomorphismSection_mem_sections {s : ∀ x : M, FormsAt 4 x}
    (hs : ∀ q, IsSmoothForm (𝓡 4) fun x => s x q) :
    S.endomorphismSection s ∈ A.twistedSpinorBundle.sections := by
  intro i y hy
  set F := positiveFrameInChart g o y
  have hsrc := mem_extChartAt_source (I := 𝓡 4) y
  have hF : ContDiffAt ℝ ∞ F (extChartAt (𝓡 4) y y) :=
    (contDiffOn_positiveFrameInChart y).contDiffAt
      ((isOpen_extChartAt_target y).mem_nhds (mem_extChartAt_target y))
  have hnhds : S.baseSet i ∩ (extChartAt (𝓡 4) y).source ∈ 𝓝 y :=
    ((S.isOpen_baseSet i).inter (isOpen_extChartAt_source y)).mem_nhds ⟨hy, hsrc⟩
  refine ContMDiffAt.contMDiffWithinAt (contMDiffAt_pi_space.2 fun p => ?_)
  have key : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun w => ∑ T, (Complex.ofRealCLM
      (pointCoeff (chartedFrame y F w) (s w) T)) *
        setWord (spinGamma (S.frameMatrices i (chartedFrame y F w))) T p.1 p.2) y := by
    refine ContMDiffAt.sum fun T _ => ?_
    exact ((contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.contMDiffAt).comp y
      (((Complex.ofRealCLM.contDiff.comp (contDiff_euclidean.1 contDiff_id T)).contMDiff.contMDiffAt.comp
        y (contMDiffAt_pointCoeff_chartedFrame hsrc hF hs)).prodMk_space
          (S.contMDiffAt_setWord_chartedFrame hy hsrc hF T p.1 p.2))
  refine key.congr_of_eventuallyEq ?_
  filter_upwards [hnhds] with w hw
  have hL : IsPosOrthoFrame g o w (chartedFrame y F w) := by
    have h := isPosOrthoFrame_positiveFrameMap (g := g) (o := o) hw.2
    rwa [positiveFrameMap_eq hw.2] at h
  rw [A.coordIn_endomorphismSection hw.1 hL, formValue_apply]
  simp [Matrix.sum_apply, Complex.real_smul]

end DeterminantConnection

end SpincStructureFour

end Manifold
