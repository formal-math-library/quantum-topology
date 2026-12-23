/-
The smooth solutions of the equations on the slice as solutions of the Seiberg-Witten equations.
-/
import Canon.Lemmas.Manifold.SpincFour.CurvatureForm
import Canon.Lemmas.SeibergWitten.Four.Gauge.Topology
import Canon.Lemmas.SeibergWitten.Four.Slice.Monopole
import Canon.Lemmas.SeibergWitten.Four.Slice.Readings
import Canon.Lemmas.SeibergWitten.Four.Slice.Residual
import Canon.Lemmas.SpectralFlow.RegularScale.ZerosWith

/-!
# The solutions on the slice

With respect to a base connection `A` the smooth solutions of the equations on the slice for the
perturbation `η` are the pairs `(φ, a)` with `d*a = 0` for which `(A + a, φ)` solves the
Seiberg-Witten equations, so the irreducible zeros map continuously to the irreducible part of
the moduli space.

## Main definitions

* `Manifold.SpincStructureFour.DeterminantConnection.equationAt`: the equation of a perturbation.
* `Manifold.SpincStructureFour.DeterminantConnection.toModuli`: the class of an irreducible zero.

## Main results

* `Manifold.SpincStructureFour.DeterminantConnection.isSolution_slicePoint_iff`: the solutions.
* `Manifold.SpincStructureFour.DeterminantConnection.continuous_toModuli`.
-/

open Module Set Filter Topology
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.SpincStructureFour.DeterminantConnection

private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ E4 (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} {S : SpincStructureFour g o} (A : DeterminantConnection S)

/-- The configuration of a point of the slice. -/
@[simp]
theorem sliceConfiguration_slicePoint (φ : S.plusSections)
    {a : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ} (ha : IsSmoothForm (𝓡 4) a) :
    A.sliceConfiguration (S.slicePoint φ ha) = ⟨A.addForm a ha, φ⟩ :=
  rfl

variable [T2Space M] [CompactSpace M]
  {η : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ} (hη : IsSmoothForm (𝓡 4) η)
  (hsd : IsSelfDual g o η)

/-- The equations on the slice perturbed by `η`. -/
def equationAt : SpectralFlow.SemilinearEquation A.solvable_sliceOperator :=
  A.sliceEquation (A.isSmoothForm_selfDualPart_curvature.sub hη)
    (A.isSelfDual_selfDualPart_curvature_sub hsd)

/-- **The solutions on the slice**: the solutions of the Seiberg-Witten equations with
`d*a = 0`. -/
theorem isSolution_slicePoint_iff (φ : S.plusSections)
    {a : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ} (ha : IsSmoothForm (𝓡 4) a) :
    (A.equationAt hη hsd).IsSolution (S.slicePoint φ ha) ↔
      (⟨A.addForm a ha, φ⟩ : Configuration S).IsMonopole η ∧ codifferentialOne g o a = 0 := by
  rw [A.isMonopole_addForm_iff ha φ hsd, and_assoc]
  exact ⟨fun h => (A.sliceEquation_eq_zero_iff _ _ φ ha).1 h.2,
    fun h => ⟨S.fstGrading_slicePoint φ ha, (A.sliceEquation_eq_zero_iff _ _ φ ha).2 h⟩⟩

/-- A solution is the point of its spinor and its one-form. -/
theorem eq_slicePoint_of_isSolution {p : S.sliceCharts.sections}
    (hp : (A.equationAt hη hsd).IsSolution p) :
    p = S.slicePoint (S.sliceSpinor p) (S.isSmoothForm_sliceForm p) :=
  S.eq_slicePoint_of_fstGrading hp.1

/-- The configuration of a solution solves the equations, and its one-form is coclosed. -/
theorem isMonopole_sliceConfiguration {p : S.sliceCharts.sections}
    (hp : (A.equationAt hη hsd).IsSolution p) :
    (A.sliceConfiguration p).IsMonopole η ∧ codifferentialOne g o (S.sliceForm p) = 0 :=
  (A.isSolution_slicePoint_iff hη hsd _ _).1 (A.eq_slicePoint_of_isSolution hη hsd hp ▸ hp)

/-- The zeros in order four whose configurations are irreducible. -/
abbrev IrreducibleZero : Type :=
  (A.equationAt hη hsd).ZerosWith fun p => (A.sliceConfiguration p).IsIrreducible

/-- The solution of the Seiberg-Witten equations of an irreducible zero. -/
def toMonopole (x : A.IrreducibleZero hη hsd) :
    {c : {c : Configuration S // c.IsMonopole η} // c.1.IsIrreducible} :=
  ⟨⟨A.sliceConfiguration x.point,
    (A.isMonopole_sliceConfiguration hη hsd (p := x.point) x.isSolution_point).1⟩,
    x.property_point⟩

/-- The class of an irreducible zero in the moduli space. -/
def toModuli (x : A.IrreducibleZero hη hsd) : S.irreducibleModuliSpace η :=
  S.irreducibleMk η (A.toMonopole hη hsd x)

/-- Zeros near one have configurations near its configuration. -/
theorem continuous_toMonopole : Continuous (A.toMonopole hη hsd) := by
  refine ((continuous_iff_continuousAt.2 fun x => ?_).subtype_mk _).subtype_mk _
  refine A.tendsto_addForm_of_embed (fun y => S.isSmoothForm_sliceForm _)
    (S.isSmoothForm_sliceForm _) fun m => ?_
  have h := fun y : A.IrreducibleZero hη hsd =>
    A.eq_slicePoint_of_isSolution hη hsd (p := y.point) y.isSolution_point
  simp only [← h]
  exact x.tendsto_embed_point m

/-- The class is continuous. -/
theorem continuous_toModuli : Continuous (A.toModuli hη hsd) :=
  (S.isOpenQuotientMap_irreducibleMk η).continuous.comp (A.continuous_toMonopole hη hsd)

/-- Two irreducible zeros have the same class exactly when their configurations are gauge
equivalent. -/
theorem toModuli_eq_iff [PreconnectedSpace M] {x y : A.IrreducibleZero hη hsd} :
    A.toModuli hη hsd x = A.toModuli hη hsd y ↔
      Configuration.GaugeEquivalent (A.sliceConfiguration x.point) (A.sliceConfiguration y.point) :=
  Subtype.ext_iff.trans Configuration.quot_mk_eq_iff

end Manifold.SpincStructureFour.DeterminantConnection

end
