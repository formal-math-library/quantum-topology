/-
The Seiberg-Witten equations on the Coulomb slice as a semilinear equation on the scale.
-/
import Canon.Lemmas.Analysis.DiracSystem.Scale.Evaluation
import Canon.Lemmas.Analysis.DiracSystem.Scale.Fibrewise
import Canon.Lemmas.Manifold.SpincFour.DiracExistence
import Canon.Lemmas.Manifold.SpincFour.Operator.Connection
import Canon.Lemmas.Manifold.SpincFour.Operator.InnerForms
import Canon.Lemmas.Manifold.SpincFour.Operator.System
import Canon.Lemmas.Manifold.SpincFour.QuadraticMap.Field
import Canon.Lemmas.SpectralFlow.RegularScale.GradedEquation

/-!
# The equations on the slice

For a base connection `A` the pairs `(φ, a)` of a positive spinor and a one-form with `d*a = 0`
solve the equations perturbed by `η` for the connection `A + a` when
`D φ + (i/2) γ(a) φ = 0` and `(da)⁺ - σ(φ, φ) + ξ = 0` with `ξ = F⁺ - η`.  This is a semilinear
equation for the symmetric operator of `A` on the sections of `(S⁺ ⊕ Λ¹) ⊕ (S⁻ ⊕ Λ⁺ ⊕ ℝ)`, the
constant functions removed from the equations.

## Main definitions

* `Manifold.SpincStructureFour.sliceSpinor`, `sliceForm`, `slicePoint`: the unknowns of a section.
* `Manifold.SpincStructureFour.DeterminantConnection.sliceOperator`: the operator.
* `Manifold.SpincStructureFour.DeterminantConnection.sliceEquation`: the equation.
-/

open Module Set Filter Matrix MeasureTheory UniformSpace
open scoped Manifold ContDiff Topology RealInnerProductSpace Matrix

noncomputable section

namespace Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]

/-- In a frame functions are orthogonal to self-dual two-forms. -/
theorem inner_selfDualCoeff_scalar {x : M}
    (L : EuclideanSpace ℝ (Fin 4) →L[ℝ] TangentSpace (𝓡 4) x)
    (β : TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ) :
    ⟪selfDualCoeff L (0, 1), selfDualCoeff L (β, 0)⟫ = 0 := by
  simp +decide [selfDualCoeff, FormCoeff.selfDualProj_apply, PiLp.inner_apply, Fin.sum_univ_four,
    pointCoeff, FormCoeff.formCoeff, zeroFormOf]
  exact Or.inl (zero_add 0)

end Manifold

namespace Manifold.SpincStructureFour

private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ E4 (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} (S : SpincStructureFour g o)

/-- The charts of `(S⁺ ⊕ Λ¹) ⊕ (S⁻ ⊕ Λ⁺ ⊕ ℝ)`. -/
abbrev sliceCharts := S.domainCharts.prod S.codomainCharts

/-- The values of the sections at a point. -/
abbrev SliceFibre (x : S.Cover) : Type :=
  ((Fin 2 → ℂ) × OneFormAt x) × ((Fin 2 → ℂ) × TwoFormScalarAt x)

/-- The positive spinor of a section. -/
def sliceSpinor : S.sliceCharts.sections →ₗ[ℝ] S.plusSections :=
  S.domainSpinor ∘ₗ S.domainCharts.fstSection S.codomainCharts

/-- The one-form of a section. -/
def sliceForm :
    S.sliceCharts.sections →ₗ[ℝ] (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ :=
  S.domainForm ∘ₗ S.domainCharts.fstSection S.codomainCharts

/-- The one-form of a section is smooth. -/
theorem isSmoothForm_sliceForm (p : S.sliceCharts.sections) :
    IsSmoothForm (𝓡 4) (S.sliceForm p) :=
  (S.mem_oneFormCharts_sections_iff _).1
    (S.plusCharts.sndSection S.oneFormCharts (S.domainCharts.fstSection S.codomainCharts p)).2

/-- A spinor and a one-form as a section of the unknowns. -/
def slicePoint (φ : S.plusSections) {a : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ}
    (ha : IsSmoothForm (𝓡 4) a) : S.sliceCharts.sections :=
  S.domainCharts.pairSection S.codomainCharts
    (S.plusCharts.pairSection S.oneFormCharts
      (⟨_, (S.mem_plusCharts_sections_iff φ.1).2 φ.2⟩,
        ⟨_, (S.mem_oneFormCharts_sections_iff a).2 ha⟩), 0)

@[simp]
theorem sliceSpinor_slicePoint (φ : S.plusSections)
    {a : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ} (ha : IsSmoothForm (𝓡 4) a) :
    S.sliceSpinor (S.slicePoint φ ha) = φ :=
  rfl

@[simp]
theorem sliceForm_slicePoint (φ : S.plusSections)
    {a : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ} (ha : IsSmoothForm (𝓡 4) a) :
    S.sliceForm (S.slicePoint φ ha) = a :=
  rfl

/-- A negative spinor and a self-dual form as a section of the equations, with function zero. -/
def sliceValue (χ : S.minusSections) {β : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hβ : IsSmoothForm (𝓡 4) β) (hsd : IsSelfDual g o β) : S.sliceCharts.sections :=
  S.domainCharts.pairSection S.codomainCharts (0,
    S.minusCharts.pairSection S.selfDualCharts
      (⟨_, (S.mem_minusCharts_sections_iff χ.1).2 χ.2⟩,
        ⟨_, (S.mem_selfDualCharts_sections_iff β fun _ => (0 : ℝ)).2
          ⟨hβ, hsd, contMDiff_const⟩⟩))

/-- The constant function one in the equations. -/
def constSection : S.sliceCharts.sections :=
  S.domainCharts.pairSection S.codomainCharts (0,
    S.minusCharts.pairSection S.selfDualCharts
      (0, ⟨_, (S.mem_selfDualCharts_sections_iff 0 fun _ => (1 : ℝ)).2
        ⟨isSmoothForm_zero, map_zero _, contMDiff_const⟩⟩))

/-- The grading kills the values of the equations. -/
theorem fstGrading_sliceValue (χ : S.minusSections)
    {β : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ} (hβ : IsSmoothForm (𝓡 4) β)
    (hsd : IsSelfDual g o β) :
    S.domainCharts.fstGrading S.codomainCharts (S.sliceValue χ hβ hsd) = 0 := by
  simp [DiracSystem.SectionCharts.fstGrading, sliceValue, Prod.mk_zero_zero]

/-- The grading kills the constant. -/
theorem fstGrading_constSection :
    S.domainCharts.fstGrading S.codomainCharts S.constSection = 0 := by
  simp [constSection, DiracSystem.SectionCharts.fstGrading, Prod.mk_zero_zero]

/-- The quadratic term at a point. -/
def quadAt (x : S.Cover) : S.SliceFibre x →ₗ[ℝ] S.SliceFibre x →ₗ[ℝ] S.SliceFibre x :=
  LinearMap.mk₂ ℝ (fun p q => ((0, 0),
    ((Complex.I / 2) • (S.oneFormAction (S.indexAt x.base) x.base p.1.2 *ᵥ q.1.1),
      -S.spinorTwoForm (S.indexAt x.base) x.base p.1.1 q.1.1, 0)))
    (fun p p' q => by simp [oneFormAction_add, add_mulVec, smul_add, Prod.ext_iff]; abel)
    (fun r p q => by
      simp [oneFormAction_smul, smul_mulVec, smul_comm r (Complex.I / 2)])
    (fun p q q' => by simp [mulVec_add, smul_add, Prod.ext_iff]; abel)
    (fun r p q => by simp [mulVec_smul, smul_comm r (Complex.I / 2)])

variable [T2Space M] [CompactSpace M]

/-- The norm of smooth sections. -/
instance sliceNormedAddCommGroup : NormedAddCommGroup S.sliceCharts.sections :=
  S.sliceCharts.normedAddCommGroup volume

/-- The inner product of smooth sections. -/
instance sliceInnerProductSpace : InnerProductSpace ℝ S.sliceCharts.sections :=
  S.sliceCharts.innerProductSpace volume

/-- The constant is orthogonal to the values of the equations with function zero. -/
theorem inner_constSection_sliceValue (χ : S.minusSections)
    {β : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ} (hβ : IsSmoothForm (𝓡 4) β)
    (hsd : IsSelfDual g o β) : ⟪S.constSection, S.sliceValue χ hβ hsd⟫ = 0 := by
  show S.sliceCharts.sectionInner volume _ _ = 0
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [Manifold.chartIntegral]
  refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
  set x := (extChartAt (𝓡 4) c).symm y
  suffices h : ⟪WithLp.toLp 2 (WithLp.toLp 2 (S.plusCharts.coord x x 0,
      S.oneFormCharts.coord x x 0), WithLp.toLp 2 (S.minusCharts.coord x x 0,
      selfDualCoeff (positiveFrameMap g o x.base x.base) (0, 1))),
    WithLp.toLp 2 (WithLp.toLp 2 (S.plusCharts.coord x x 0, S.oneFormCharts.coord x x 0),
      WithLp.toLp 2 (S.minusCharts.coord x x (χ.1 x.base),
        selfDualCoeff (positiveFrameMap g o x.base x.base) (β x.base, 0)))⟫ = 0 by
    show _ • (S.sliceCharts.density x * _) = 0
    exact (congrArg (fun r => _ • (S.sliceCharts.density x * r)) h).trans (by simp)
  simp only [WithLp.prod_inner_apply, map_zero, inner_zero_left, zero_add,
    inner_selfDualCoeff_scalar]

namespace DeterminantConnection

variable {S} (A : DeterminantConnection S)

/-- The symmetric operator of the base connection. -/
def sliceOperator : End ℝ S.sliceCharts.sections :=
  A.fullOperator A.isDiracOperator_diracPlus

/-- The operator is of Dirac type. -/
theorem isDirac_sliceOperator :
    (S.sliceCharts.readings volume).IsDirac (FormCoeff.stdBasis 4) A.sliceOperator
      (fun c => DiracSystem.SectionCharts.offDiagonalSymbol S.operatorSymbol (c : S.Cover))
      (fun c => S.domainCharts.offDiagonalZero (fun i : Fin 4 => FormCoeff.stdBasis 4 i)
        S.operatorSymbol A.operatorZero (c : S.Cover)) :=
  A.isDirac_fullOperator volume A.isDiracOperator_diracPlus

/-- The operator is solvable. -/
theorem solvable_sliceOperator : SpectralFlow.SolvableOperator A.sliceOperator :=
  A.isDirac_sliceOperator.solvableOperator

omit [T2Space M] [CompactSpace M] in
include A in
/-- Clifford multiplication of a smooth positive spinor by a smooth one-form is a smooth negative
spinor. -/
theorem oneFormAction_mulVec_mem (ψ : S.plusSections)
    {a : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ} (ha : IsSmoothForm (𝓡 4) a) :
    (fun x => (Complex.I / 2) • (S.oneFormAction (S.indexAt x) x (a x) *ᵥ ψ.1 x)) ∈
      S.minusSections := by
  obtain ⟨D, hD, -⟩ := (A.addForm a ha).existsUnique_isDiracOperator
  have h := ((A.isDiracOperator_addForm_iff A.isDiracOperator_diracPlus).1 hD) ψ
  convert (D ψ - A.diracPlus ψ).2 using 1
  funext x
  simp [h x]

/-- The quadratic term on sections. -/
def sliceQuad : S.sliceCharts.sections →ₗ[ℝ] S.sliceCharts.sections →ₗ[ℝ] S.sliceCharts.sections :=
  LinearMap.mk₂ ℝ (fun p q => ⟨fun x => S.quadAt x (p.1 x) (q.1 x),
      (S.sliceValue ⟨_, A.oneFormAction_mulVec_mem (S.sliceSpinor q) (S.isSmoothForm_sliceForm p)⟩
        (S.isSmoothForm_spinorTwoFormField (S.sliceSpinor p) (S.sliceSpinor q)).neg
        (by
          have h := isSelfDual_spinorTwoFormField (S := S) (S.sliceSpinor p).1 (S.sliceSpinor q).1
          simpa [IsSelfDual, map_neg] using h)).2⟩)
    (fun p p' q => Subtype.ext <| funext fun x => by
      simp only [Submodule.coe_add, Pi.add_apply, map_add, LinearMap.add_apply])
    (fun r p q => Subtype.ext <| funext fun x => by
      simp only [Submodule.coe_smul, Pi.smul_apply, map_smul, LinearMap.smul_apply])
    (fun p q q' => Subtype.ext <| funext fun x => by
      simp only [Submodule.coe_add, Pi.add_apply, map_add])
    (fun r p q => Subtype.ext <| funext fun x => by
      simp only [Submodule.coe_smul, Pi.smul_apply, map_smul])

omit [T2Space M] [CompactSpace M] in
/-- The quadratic term as a value of the equations. -/
theorem sliceQuad_eq (p q : S.sliceCharts.sections) :
    ∃ χ β hβ hsd, A.sliceQuad p q = S.sliceValue χ (β := β) hβ hsd :=
  ⟨⟨_, A.oneFormAction_mulVec_mem (S.sliceSpinor q) (S.isSmoothForm_sliceForm p)⟩, _,
    (S.isSmoothForm_spinorTwoFormField (S.sliceSpinor p) (S.sliceSpinor q)).neg,
    (show IsSelfDual g o (-S.spinorTwoFormField (S.sliceSpinor p).1 (S.sliceSpinor q).1) by
      have h := isSelfDual_spinorTwoFormField (S := S) (S.sliceSpinor p).1 (S.sliceSpinor q).1
      simpa [IsSelfDual, map_neg] using h),
    Subtype.ext rfl⟩

/-- The values of the operator are orthogonal to the constants. -/
theorem sectionInner_operator_const (r : S.domainCharts.sections) :
    S.codomainCharts.sectionInner volume (S.operator A.diracPlus r).1
      (S.domainCharts.sndSection S.codomainCharts S.constSection).1 = 0 := by
  set a := S.domainForm r
  have ha : IsSmoothForm (𝓡 4) a :=
    (S.mem_oneFormCharts_sections_iff a).1 (S.plusCharts.sndSection S.oneFormCharts r).2
  have hpair : ∀ {W : S.Cover → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] {F : Type}
      [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      (X : DiracSystem.SectionCharts (𝓡 4) S.Cover W F) (p : ∀ x, W x),
      X.sectionInner volume p 0 = 0 := fun X p => Finset.sum_eq_zero fun c _ => by
    refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
    show _ • (_ * ⟪_, X.coord _ _ 0⟫) = 0
    rw [map_zero, inner_zero_right, mul_zero, smul_zero]
  rw [S.minusCharts.sectionInner_prod S.selfDualCharts volume rfl]
  refine (add_eq_right.mpr ?_).trans ?_
  · exact hpair S.minusCharts _
  exact S.sectionInner_formPart_const ha ha.extDeriv.selfDualPart (isSelfDual_selfDualPart _) 1

/-- The constant function is killed by the operator. -/
theorem sliceOperator_constSection : A.sliceOperator S.constSection = 0 := by
  let _ := S.domainCharts.normedAddCommGroup volume
  let _ := S.domainCharts.innerProductSpace volume
  let _ := S.codomainCharts.normedAddCommGroup volume
  let _ := S.codomainCharts.innerProductSpace volume
  have h : S.domainCharts.formalAdjoint S.codomainCharts
      (A.isSystem_operator A.isDiracOperator_diracPlus)
      (S.domainCharts.sndSection S.codomainCharts S.constSection) = 0 := by
    refine S.domainCharts.eq_zero_of_sectionInner_self volume _ ?_
    rw [← S.domainCharts.sectionInner_formalAdjoint S.codomainCharts volume rfl
      (A.isSystem_operator A.isDiracOperator_diracPlus)]
    exact A.sectionInner_operator_const _
  show S.domainCharts.pairSection S.codomainCharts (_, _) = 0
  simp only [LinearMap.coe_comp, Function.comp_apply, h]
  simp [constSection, Prod.mk_zero_zero]

omit [T2Space M] [CompactSpace M] in
/-- The value of the quadratic term at a point. -/
theorem sliceQuad_apply (p q : S.sliceCharts.sections) (x : S.Cover) :
    (A.sliceQuad p q).1 x = S.quadAt x (p.1 x) (q.1 x) :=
  rfl

/-- The grading is bounded in every order. -/
theorem isScaleBounded_fstGrading (m : ℕ) :
    A.solvable_sliceOperator.IsScaleBounded m m (S.domainCharts.fstGrading S.codomainCharts) :=
  S.sliceCharts.isScaleBounded_of_fibrewise volume A.isDirac_sliceOperator
    (S.domainCharts.fstGrading S.codomainCharts)
    (fun x => (LinearMap.inl ℝ _ _ ∘ₗ LinearMap.fst ℝ _ _ : S.SliceFibre x →ₗ[ℝ] S.SliceFibre x))
    (fun _ _ => rfl) m

/-- The quadratic term is bounded in every order from four on. -/
theorem isScaleBounded₂_sliceQuad (m : ℕ) (hm : 4 ≤ m) :
    A.solvable_sliceOperator.IsScaleBounded₂ m m m A.sliceQuad :=
  S.sliceCharts.isScaleBounded₂_of_fibrewise volume finrank_euclideanSpace_fin
    A.isDirac_sliceOperator A.sliceQuad S.quadAt A.sliceQuad_apply m hm

/-- The operator exchanges the grading with its complement. -/
theorem fstGrading_sliceOperator (p : S.sliceCharts.sections) :
    S.domainCharts.fstGrading S.codomainCharts (A.sliceOperator p) =
      A.sliceOperator (p - S.domainCharts.fstGrading S.codomainCharts p) :=
  congrArg (fun f : End ℝ _ => f p) (S.domainCharts.fstGrading_offDiagonalOperator
    S.codomainCharts (A.isSystem_operator A.isDiracOperator_diracPlus))

/-- The values of the quadratic term lie in the equations. -/
theorem sliceQuad_mem (p q : S.sliceCharts.sections) :
    S.domainCharts.fstGrading S.codomainCharts (A.sliceQuad p q) = 0 ∧
      ⟪S.constSection, A.sliceQuad p q⟫ = 0 := by
  obtain ⟨χ, β, hβ, hq, h⟩ := A.sliceQuad_eq p q
  rw [h]
  exact ⟨S.fstGrading_sliceValue χ hβ hq, S.inner_constSection_sliceValue χ hβ hq⟩

/-- **The Seiberg-Witten equations on the slice.** -/
def sliceEquation {ξ : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hξ : IsSmoothForm (𝓡 4) ξ) (hsd : IsSelfDual g o ξ) :
    SpectralFlow.SemilinearEquation A.solvable_sliceOperator :=
  A.solvable_sliceOperator.gradedEquation (S.domainCharts.fstGrading S.codomainCharts)
    (fun _ => rfl)
    (S.domainCharts.isSymmetric_fstGrading S.codomainCharts volume rfl)
    A.fstGrading_sliceOperator
    A.isScaleBounded_fstGrading
    A.sliceOperator_constSection
    S.fstGrading_constSection
    A.sliceQuad
    A.sliceQuad_mem
    A.isScaleBounded₂_sliceQuad
    (S.sliceValue 0 hξ hsd)
    ⟨S.fstGrading_sliceValue 0 hξ hsd, S.inner_constSection_sliceValue 0 hξ hsd⟩
    fun m _ hx => A.isDirac_sliceOperator.exists_embed_eq_of_mem_range m hx

end DeterminantConnection

end Manifold.SpincStructureFour
