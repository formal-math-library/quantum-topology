/-
The signature grading of forms on an immersed four-manifold.
-/
import Canon.Lemmas.Clifford.DimensionFour.FormModel
import Canon.Lemmas.Manifold.HodgeDecomposition.GradedKernel
import Canon.Lemmas.Manifold.SignatureFormula.FormDensity
import Canon.Lemmas.Manifold.SignatureFormula.FormReading
import Canon.Lemmas.Manifold.SignatureFormula.RealIndex

/-!
# The signature grading

On a closed oriented four-manifold the signature grading of forms of all degrees is in every chart
minus the Clifford volume element.  It is a symmetric involution that anticommutes with `d + δ`, and
the two halves of the kernel of the operator are the graded harmonic families of forms.

## Main definitions

* `Supplements.gradingEnd g o`: the grading of smooth forms.
* `Supplements.harmonicMap g o e`: graded harmonic families as eigenvectors of the grading.

## Main results

* `Supplements.IsImmersedFrame.dirac_volume`: the Dirac operator of forms anticommutes with the
  volume element.
* `Supplements.IsIsometricImmersion.isRealGrading`.
* `Supplements.mem_range_harmonicMap`.
-/

open Set MeasureTheory Module Riemannian.Weitzenbock Manifold FormCoeff CliffordFour
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace Supplements

section Volume

variable {A : Type*} [Ring A] [Algebra ℝ A] {γ : Fin 4 → A} (hγ : IsCliffordFamily γ)
include hγ

/-- The volume element commutes with the products of two generators and of two elements that
anticommute with them, so with their combinations. -/
theorem commute_volume_sum {x : Fin 4 → A} (hx : ∀ k c, x k * γ c = -(γ c * x k)) (a : ℝ)
    (r : Fin 4 → Fin 4 → ℝ) : Commute (CliffordFour.volume γ)
      (a • ∑ k, ∑ l, r k l • (x k * x l - γ k * γ l)) := by
  have h : ∀ k l c, Commute (x k * x l) (γ c) := fun k l c => by
    show x k * x l * γ c = γ c * (x k * x l)
    rw [mul_assoc, hx, mul_neg, ← mul_assoc, hx, neg_mul, neg_neg, mul_assoc]
  refine Commute.smul_right (Commute.sum_right _ _ _ fun k _ => Commute.sum_right _ _ _ fun l _ =>
    Commute.smul_right (Commute.sub_right ?_ ?_) _) _
  · exact ((h k l 0).mul_right ((h k l 1).mul_right ((h k l 2).mul_right (h k l 3)))).symm
  · show _ * (γ k * γ l) = γ k * γ l * _
    rw [← mul_assoc, RealIndex.volume_mul hγ, neg_mul, mul_assoc, RealIndex.volume_mul hγ, mul_neg,
      neg_neg, mul_assoc]

omit [Algebra ℝ A] in
/-- The volume element in the opposite order. -/
theorem volume_eq_reverse : CliffordFour.volume γ = γ 3 * (γ 2 * (γ 1 * γ 0)) := by
  have h : ∀ {a b : Fin 4}, b < a → ∀ z, γ a * (γ b * z) = -(γ b * (γ a * z)) := fun hab z => by
    rw [← mul_assoc, hγ.anticomm hab.ne', neg_mul, mul_assoc]
  have h' : ∀ {a b : Fin 4}, b < a → γ a * γ b = -(γ b * γ a) := fun hab => hγ.anticomm hab.ne'
  simp (discharger := decide) [CliffordFour.volume, h, h']

end Volume

/-- The two Clifford actions anticommute. -/
theorem dualClifford_mul_clifford {n : ℕ} (a b : Fin n) :
    dualClifford a * clifford b = -(clifford b * dualClifford a) := by
  rw [eq_neg_iff_add_eq_zero]
  refine ContinuousLinearMap.ext fun v => ?_
  have h1 := wedge_contraction_add a b v
  have h2 := wedge_contraction_add b a v
  have h3 := wedge_wedge_add a b v
  have h4 := contraction_contraction_add a b v
  have e : (dualClifford a * clifford b + clifford b * dualClifford a) v =
      (FormCoeff.wedge a (FormCoeff.wedge b v) + FormCoeff.wedge b (FormCoeff.wedge a v)) -
        (contraction a (contraction b v) + contraction b (contraction a v)) -
        (FormCoeff.wedge a (contraction b v) + contraction b (FormCoeff.wedge a v)) +
        (FormCoeff.wedge b (contraction a v) + contraction a (FormCoeff.wedge b v)) := by
    show FormCoeff.wedge a (FormCoeff.wedge b v - contraction b v) +
      contraction a (FormCoeff.wedge b v - contraction b v) +
      (FormCoeff.wedge b (FormCoeff.wedge a v + contraction a v) -
        contraction b (FormCoeff.wedge a v + contraction a v)) = _
    simp only [map_add, map_sub]
    abel
  rw [e, h1, h2, h3, h4]
  by_cases hab : a = b
  · subst hab
    simp
  · simp [hab, Ne.symm hab]

/-- The volume element commutes with skew derivations. -/
theorem commute_volume_derivation
    {A : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hA : ∀ i j, A (stdBasis 4 i) j = -A (stdBasis 4 j) i) :
    Commute (CliffordFour.volume (clifford : Fin 4 → Coeff 4 →L[ℝ] Coeff 4)) (derivation A) := by
  rw [derivation_eq hA]
  exact commute_volume_sum (isClifford_clifford (n := 4)).isCliffordFamily
    dualClifford_mul_clifford _ _

/-- The volume element is symmetric. -/
theorem inner_volume_left (u v : Coeff 4) :
    ⟪CliffordFour.volume (clifford : Fin 4 → Coeff 4 →L[ℝ] Coeff 4) u, v⟫ =
      ⟪u, CliffordFour.volume (clifford : Fin 4 → Coeff 4 →L[ℝ] Coeff 4) v⟫ := by
  conv_rhs => rw [volume_eq_reverse (isClifford_clifford (n := 4)).isCliffordFamily]
  show ⟪clifford 0 (clifford 1 (clifford 2 (clifford 3 u))), v⟫ =
    ⟪u, clifford 3 (clifford 2 (clifford 1 (clifford 0 v)))⟫
  simp only [inner_clifford_left, neg_neg]


/-- A parallel map that anticommutes with the Clifford action anticommutes with the Dirac
operator. -/
theorem dirac_comp_of_anticommute {ι E W : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup W] [InnerProductSpace ℝ W] (D : DiracFrame ι E W)
    {v : W →L[ℝ] W} {z : E} (hv : ∀ k w, v (D.cliff k z w) = -D.cliff k z (v w))
    {A : ι → W →L[ℝ] W} (hA : ∀ k, D.conn k z = -A k) (hc : ∀ k, Commute v (A k)) {ψ : E → W}
    (hψ : DifferentiableAt ℝ ψ z) : D.dirac (fun y => v (ψ y)) z = -v (D.dirac ψ z) := by
  rw [DiracFrame.dirac, DiracFrame.dirac, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : v (D.conn k z (ψ z)) = D.conn k z (v (ψ z)) := by
    rw [hA]
    exact (map_neg v _).trans (congrArg Neg.neg (DFunLike.congr_fun (hc k).eq (ψ z)))
  rw [hv, neg_neg, DiracFrame.nabla, DiracFrame.nabla, map_add v, e]
  exact congrArg (fun w => D.cliff k z (w + _))
    (DFunLike.congr_fun (v.hasFDerivAt.comp z hψ.hasFDerivAt).fderiv _)

/-- **The Dirac operator of forms anticommutes with the volume element.** -/
theorem IsImmersedFrame.dirac_volume {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {φ : EuclideanSpace ℝ (Fin 4) → F}
    {P : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)}
    {U : Set (EuclideanSpace ℝ (Fin 4))} (h : IsImmersedFrame φ P U)
    {z : EuclideanSpace ℝ (Fin 4)} (hz : z ∈ U) {ψ : EuclideanSpace ℝ (Fin 4) → Coeff 4}
    (hψ : DifferentiableAt ℝ ψ z) :
    (formFrame φ P U).dirac (fun y => CliffordFour.volume (clifford : Fin 4 → _) (ψ y)) z =
      -CliffordFour.volume (clifford : Fin 4 → Coeff 4 →L[ℝ] Coeff 4)
        ((formFrame φ P U).dirac ψ z) :=
  dirac_comp_of_anticommute _
    (fun k w => DFunLike.congr_fun
      (RealIndex.volume_mul (isClifford_clifford (n := 4)).isCliffordFamily k) w)
    (fun _ => rfl) (fun _ => commute_volume_derivation (h.frameConnection_skew hz _)) hψ

section Grading

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  (g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)) (o : Manifold.Orientation (𝓡 4) M)

/-- The signature grading of the smooth forms of all degrees. -/
def gradingEnd : End ℝ (formCharts g o).SmoothSection :=
  (signatureStar g o).restrict fun _ hs => (mem_sections_formCharts_iff g o _).2 fun q =>
    (((mem_sections_formCharts_iff g o _).1 hs (4 - q)).hodgeStar q).const_smul _

variable {g o}

/-- The grading in a chart is minus the volume element. -/
theorem readingLinear_gradingEnd (c : M) (s : (formCharts g o).SmoothSection)
    {z : EuclideanSpace ℝ (Fin 4)} (hz : z ∈ (extChartAt (𝓡 4) c).target) :
    (formCharts g o).readingLinear c (gradingEnd g o s) z =
      -CliffordFour.volume (clifford : Fin 4 → Coeff 4 →L[ℝ] Coeff 4)
        ((formCharts g o).readingLinear c s z) :=
  (pointCoeff_signatureStar g o s.1 _
    (isPosOrthoFrame_positiveFrameMap ((extChartAt (𝓡 4) c).map_target hz))).trans
      (signatureGrading_eq_clifford _)

/-- Sections with the same readings are equal. -/
theorem smoothSection_ext {s t : (formCharts g o).SmoothSection}
    (h : ∀ c, ∀ z ∈ (extChartAt (𝓡 4) c).target,
      (formCharts g o).readingLinear c s z = (formCharts g o).readingLinear c t z) : s = t :=
  Subtype.ext <| funext fun x => by
    have hx := mem_extChartAt_source (I := 𝓡 4) x
    have e := h x _ (mem_extChartAt_target (I := 𝓡 4) x)
    simp only [DiracSystem.SectionCharts.readingLinear, DiracSystem.SectionCharts.reading,
      LinearMap.coe_mk, AddHom.coe_mk] at e
    rw [extChartAt_to_inv] at e
    rw [← (formCharts g o).vector_coord x x hx (s.1 x) (s.2.1 x), e,
      (formCharts g o).vector_coord x x hx (t.1 x) (t.2.1 x)]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {f : M → F} [T2Space M] [CompactSpace M]

/-- **The operator anticommutes with the grading.** -/
theorem IsIsometricImmersion.isRealGrading (h : IsIsometricImmersion g f) :
    letI := (formCharts g o).normedAddCommGroup volume
    letI := (formCharts g o).innerProductSpace volume
    RealIndex.IsRealGrading (totalOperator g o : End ℝ (formCharts g o).SmoothSection)
      (gradingEnd g o) := by
  let _ := (formCharts g o).normedAddCommGroup volume
  let _ := (formCharts g o).innerProductSpace volume
  refine ⟨fun s => smoothSection_ext fun c z hz => ?_, fun s t => ?_,
    fun s => smoothSection_ext fun c z hz => ?_⟩
  · rw [readingLinear_gradingEnd c _ hz, readingLinear_gradingEnd c _ hz, map_neg, neg_neg]
    exact DFunLike.congr_fun (volume_mul_self (isClifford_clifford (n := 4)).isCliffordFamily) _
  · show (formCharts g o).sectionInner volume (gradingEnd g o s).1 t.1 =
      (formCharts g o).sectionInner volume s.1 (gradingEnd g o t).1
    have e : (formCharts g o).innerDensity (gradingEnd g o s).1 t.1 =
        (formCharts g o).innerDensity s.1 (gradingEnd g o t).1 := funext fun x => by
      have hp : ∀ r : (formCharts g o).SmoothSection,
          (formCharts g o).coord x x ((gradingEnd g o r).1 x) =
            -CliffordFour.volume (clifford : Fin 4 → Coeff 4 →L[ℝ] Coeff 4)
              ((formCharts g o).coord x x (r.1 x)) := fun r =>
        (pointCoeff_signatureStar g o r.1 x (isPosOrthoFrame_positiveFrameMap
          (mem_extChartAt_source (I := 𝓡 4) x))).trans (signatureGrading_eq_clifford _)
      simp only [DiracSystem.SectionCharts.innerDensity, hp, inner_neg_left, inner_neg_right,
        inner_volume_left]
    simp only [DiracSystem.SectionCharts.sectionInner, e]
  · have hT : ∀ r : (formCharts g o).SmoothSection,
        (formCharts g o).readingLinear c (totalOperator g o r) z =
          (chartFormFrame g o f c).dirac ((formCharts g o).readingLinear c r) z := fun r =>
      (reading_totalOperator c r hz).trans (h.dirac_eq o hz _).symm
    have hev : (formCharts g o).readingLinear c (gradingEnd g o s) =ᶠ[𝓝 z] fun y =>
        CliffordFour.volume (clifford : Fin 4 → _) ((formCharts g o).readingLinear c (-s) y) :=
      ((isOpen_extChartAt_target c).eventually_mem hz).mono fun y hy => by
        rw [readingLinear_gradingEnd c s hy, map_neg]
        exact (map_neg _ _).symm
    have hd : DifferentiableAt ℝ ((formCharts g o).readingLinear c (-s)) z :=
      (((-s).2.2 c).differentiableOn (by simp)).differentiableAt
        ((isOpen_extChartAt_target c).mem_nhds hz)
    rw [hT, DiracFrame.dirac_congr _ hev]
    refine ((h.isImmersedFrame o c).dirac_volume hz hd).trans ?_
    rw [← map_neg (gradingEnd g o), ← map_neg (totalOperator g o), readingLinear_gradingEnd c _ hz]
    exact congrArg (fun w => -CliffordFour.volume (clifford : Fin 4 → Coeff 4 →L[ℝ] Coeff 4) w)
      (hT (-s)).symm


variable (g o) in
/-- A graded harmonic family as an eigenvector of the grading. -/
def harmonicMap (e : ℝ) : gradedHarmonic g o e →ₗ[ℝ] (gradingEnd g o).eigenspace e where
  toFun s := ⟨⟨s.1, (mem_sections_formCharts_iff g o _).2 (isSmoothForm_of_mem_gradedHarmonic s.2)⟩,
    End.mem_eigenspace_iff.2 (Subtype.ext s.2.2)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The graded harmonic families are the eigenvectors killed by the operator. -/
theorem mem_range_harmonicMap {e : ℝ} (a : (gradingEnd g o).eigenspace e) :
    a ∈ LinearMap.range (harmonicMap g o e) ↔ totalOperator g o a.1 = 0 := by
  constructor
  · rintro ⟨s, rfl⟩
    exact ((mem_gradedHarmonic_iff_totalOperator (harmonicMap g o e s).1).1 s.2).1
  · exact fun ha => ⟨⟨a.1.1, (mem_gradedHarmonic_iff_totalOperator a.1).2
      ⟨ha, congrArg Subtype.val (End.mem_eigenspace_iff.1 a.2)⟩⟩, rfl⟩

omit [T2Space M] [CompactSpace M] in
/-- The eigenvectors killed by the operator have the dimension of the graded harmonic families. -/
theorem finrank_range_harmonicMap (e : ℝ) :
    finrank ℝ (LinearMap.range (harmonicMap g o e)) = finrank ℝ (gradedHarmonic g o e) :=
  LinearMap.finrank_range_of_inj fun _ _ h =>
    Subtype.ext (congrArg (fun a : (gradingEnd g o).eigenspace e => a.1.1) h)

end Grading

end Supplements
