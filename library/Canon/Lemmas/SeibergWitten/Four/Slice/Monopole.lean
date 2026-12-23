/-
Zeros of the equation on the slice are the monopoles in Coulomb gauge.
-/
import Canon.Lemmas.SeibergWitten.Four.Slice.Equation
import Canon.SeibergWitten.Four.Equations

/-!
# Monopoles on the slice

A section in the unknowns solves the equation on the slice with constant `ξ = F⁺ - η` exactly
when its one-form `a` has `d*a = 0` and the connection `A + a` with its spinor solves the
equations perturbed by `η`.

## Main results

* `Manifold.SpincStructureFour.DeterminantConnection.sliceEquation_eq_zero_iff`.
* `Manifold.SpincStructureFour.DeterminantConnection.isMonopole_addForm_iff`.
-/

open Module Set Filter Matrix MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace Matrix

noncomputable section

namespace Manifold.SpincStructureFour

private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ E4 (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} {S : SpincStructureFour g o}

/-- The unknowns are the sections with zero second part. -/
theorem eq_slicePoint_of_fstGrading {p : S.sliceCharts.sections}
    (hp : S.domainCharts.fstGrading S.codomainCharts p = p) :
    p = S.slicePoint (S.sliceSpinor p) (S.isSmoothForm_sliceForm p) :=
  hp.symm.trans rfl

/-- A section of unknowns is fixed by the grading. -/
theorem fstGrading_slicePoint (φ : S.plusSections)
    {a : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ} (ha : IsSmoothForm (𝓡 4) a) :
    S.domainCharts.fstGrading S.codomainCharts (S.slicePoint φ ha) = S.slicePoint φ ha :=
  rfl

namespace DeterminantConnection

variable (A : DeterminantConnection S)

/-- **The monopoles near `A`**: the equations for `A + a` in the terms of `A`. -/
theorem isMonopole_addForm_iff {a : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ}
    (ha : IsSmoothForm (𝓡 4) a) (φ : S.plusSections)
    {η : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ} (hη : IsSelfDual g o η) :
    (⟨A.addForm a ha, φ⟩ : Configuration S).IsMonopole η ↔
      (∀ x, (A.diracPlus φ).1 x +
        (Complex.I / 2) • (S.oneFormAction (S.indexAt x) x (a x) *ᵥ φ.1 x) = 0) ∧
      selfDualPart g o (extDeriv (𝓡 4) a) - S.spinorTwoFormField φ.1 φ.1 +
        (selfDualPart g o A.curvature - η) = 0 := by
  obtain ⟨D, hD, hDu⟩ := (A.addForm a ha).existsUnique_isDiracOperator
  have hval := (A.isDiracOperator_addForm_iff A.isDiracOperator_diracPlus).1 hD φ
  have hF : (A.addForm a ha).curvature = A.curvature + extDeriv (𝓡 4) a :=
    funext fun x => A.curvature_addForm x
  rw [Configuration.isMonopole_iff_curvature_eq _ hη]
  refine and_congr ⟨fun ⟨D', hD', h⟩ x => ?_,
    fun h => ⟨D, hD, Subtype.ext <| funext fun x => ?_⟩⟩ ?_
  · rw [← hval, ← hDu D' hD', h]
    rfl
  · rw [hval, h x]
    rfl
  · rw [hF, map_add, ← sub_eq_zero]
    exact Eq.congr_left (by abel)

variable [T2Space M] [CompactSpace M]

/-- The operator on a section of unknowns. -/
theorem sliceOperator_slicePoint (φ : S.plusSections)
    {a : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ} (ha : IsSmoothForm (𝓡 4) a)
    (x : S.Cover) : (A.sliceOperator (S.slicePoint φ ha)).1 x =
      (((0, 0), ((A.diracPlus φ).1 x.base, (selfDualPart g o (extDeriv (𝓡 4) a) x.base,
        codifferentialOne g o a x.base))) : S.SliceFibre x) := by
  have h0 : S.domainCharts.formalAdjoint S.codomainCharts
      (A.isSystem_operator A.isDiracOperator_diracPlus)
      (S.domainCharts.sndSection S.codomainCharts (S.slicePoint φ ha)) = 0 := map_zero _
  refine Prod.ext ?_ rfl
  exact congrArg (fun r : S.domainCharts.sections => r.1 x) h0

/-- **Zeros of the equation on the slice.** -/
theorem sliceEquation_eq_zero_iff {ξ : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hξ : IsSmoothForm (𝓡 4) ξ) (hsd : IsSelfDual g o ξ) (φ : S.plusSections)
    {a : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ} (ha : IsSmoothForm (𝓡 4) a) :
    (A.sliceOperator (S.slicePoint φ ha) + A.sliceQuad (S.slicePoint φ ha) (S.slicePoint φ ha) +
        (A.sliceEquation hξ hsd).src = 0) ↔
      (∀ x, (A.diracPlus φ).1 x +
        (Complex.I / 2) • (S.oneFormAction (S.indexAt x) x (a x) *ᵥ φ.1 x) = 0) ∧
      selfDualPart g o (extDeriv (𝓡 4) a) - S.spinorTwoFormField φ.1 φ.1 + ξ = 0 ∧
      codifferentialOne g o a = 0 := by
  set p := S.slicePoint φ ha
  have key : ∀ x : S.Cover, ((A.sliceOperator p + A.sliceQuad p p +
      (A.sliceEquation hξ hsd).src).1 x = 0) ↔
      (A.diracPlus φ).1 x.base +
        (Complex.I / 2) • (S.oneFormAction (S.indexAt x.base) x.base (a x.base) *ᵥ φ.1 x.base) = 0 ∧
      (selfDualPart g o (extDeriv (𝓡 4) a) - S.spinorTwoFormField φ.1 φ.1 + ξ) x.base = 0 ∧
      codifferentialOne g o a x.base = 0 := fun x => by
    show (A.sliceOperator p).1 x + (A.sliceQuad p p).1 x + (((0, 0), (0, (ξ x.base, 0))) :
      S.SliceFibre x) = 0 ↔ _
    rw [A.sliceOperator_slicePoint, A.sliceQuad_apply,
      show S.quadAt x (p.1 x) (p.1 x) = ((0, 0),
        ((Complex.I / 2) • (S.oneFormAction (S.indexAt x.base) x.base (a x.base) *ᵥ φ.1 x.base),
          -S.spinorTwoFormField φ.1 φ.1 x.base, 0)) from rfl]
    simp [Prod.ext_iff, sub_eq_add_neg]
  constructor
  · intro h
    have h' := fun x : M => (key (Refined.toBase.symm x)).1
      (by rw [h]; rfl)
    exact ⟨fun x => (h' x).1, funext fun x => (h' x).2.1, funext fun x => (h' x).2.2⟩
  · rintro ⟨h1, h2, h3⟩
    exact Subtype.ext <| funext fun x =>
      (key x).2 ⟨h1 _, congrFun h2 _, congrFun h3 _⟩

end DeterminantConnection

end Manifold.SpincStructureFour
