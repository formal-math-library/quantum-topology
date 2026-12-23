/-
The curvature form of a connection on the determinant line and the square of its Chern class.
-/
import Canon.Lemmas.Manifold.CechDeRham.IntegralForms
import Canon.Lemmas.Manifold.HermitianLineConnection.ChernSquare
import Canon.Lemmas.Manifold.HodgeDecomposition.SelfDualPairing
import Canon.Lemmas.Manifold.SpincFour.Operator.Connection

/-!
# The curvature form of a connection on the determinant line

The form `-F / 2π` is the curvature form of the determinant line with the connection `A`, so `F`
is smooth and closed.  Two connections differ by a one-form, hence their curvatures by an exact
form, and by Stokes' theorem the square `c₁²` of the determinant line is the same number
`(1 / 4π²) ∫ F ∧ F` for all of them.

## Main results

* `DeterminantConnection.hasCurvature`: `-F / 2π` is the curvature form of the line.
* `DeterminantConnection.isSmoothForm_curvature`, `DeterminantConnection.extDeriv_curvature`.
* `DeterminantConnection.isSmoothForm_selfDualPart_curvature`,
  `DeterminantConnection.isSelfDual_selfDualPart_curvature_sub`.
* `DeterminantConnection.exists_curvature_eq_add`: curvatures differ by exact forms.
* `DeterminantConnection.isChernSquare_iff`, `DeterminantConnection.isChernSquare_congr`: the
  square of the Chern class and its independence of the connection.
-/

open Bundle Module Set
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.SpincStructureFour.DeterminantConnection

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} {S : SpincStructureFour g o} (A : DeterminantConnection S)

/-- **The curvature form of the determinant line is `-F / 2π`.** -/
theorem hasCurvature :
    A.lineConnection.HasCurvature ((-(2 * Real.pi)⁻¹) • A.curvature) := fun i x hx => by
  have h : extDeriv (𝓡 4) (A.lineConnection.form i) x = A.curvature x :=
    A.lineConnection.extDeriv_form_eq i (S.indexAt x) hx (S.mem_baseSet_at x)
  rw [h, Pi.smul_apply, neg_smul, smul_neg, neg_neg, smul_smul,
    mul_inv_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero), one_smul]

/-- The curvature as a multiple of the curvature form of the line. -/
theorem neg_two_pi_smul_curvatureForm :
    (-(2 * Real.pi)) • ((-(2 * Real.pi)⁻¹) • A.curvature) = A.curvature := by
  rw [smul_smul, neg_mul_neg, mul_inv_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero), one_smul]

/-- The curvature is smooth. -/
theorem isSmoothForm_curvature : IsSmoothForm (𝓡 4) A.curvature := by
  rw [← neg_two_pi_smul_curvatureForm A]
  exact A.hasCurvature.isSmoothForm.const_smul _

/-- The curvature is closed. -/
theorem extDeriv_curvature : extDeriv (𝓡 4) A.curvature = 0 := by
  rw [← neg_two_pi_smul_curvatureForm A, extDeriv_smul, A.hasCurvature.extDeriv_eq_zero,
    smul_zero]

/-- The self-dual part of the curvature is smooth. -/
theorem isSmoothForm_selfDualPart_curvature :
    IsSmoothForm (𝓡 4) (selfDualPart g o A.curvature) :=
  A.isSmoothForm_curvature.selfDualPart

/-- The self-dual part of the curvature less a self-dual form is self-dual. -/
theorem isSelfDual_selfDualPart_curvature_sub
    {η : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ} (hsd : IsSelfDual g o η) :
    IsSelfDual g o (selfDualPart g o A.curvature - η) := by
  show hodgeStar g o 2 (selfDualPart g o A.curvature - η) = _
  rw [map_sub, show hodgeStar g o 2 (selfDualPart g o A.curvature) = _ from
    isSelfDual_selfDualPart _, show hodgeStar g o 2 η = η from hsd]

/-- **The curvatures of two connections differ by an exact form.** -/
theorem exists_curvature_eq_add (A' : DeterminantConnection S) :
    ∃ a : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ,
      IsSmoothForm (𝓡 4) a ∧ A'.curvature = A.curvature + extDeriv (𝓡 4) a := by
  obtain ⟨a, ha, h⟩ := A.exists_eq_addForm A'
  refine ⟨a, ha, funext fun x => ?_⟩
  rw [Pi.add_apply, ← A.curvature_addForm (ha := ha) x]
  exact extDeriv_congr_of_eqOn (S.isOpen_baseSet _) (h (S.indexAt x)) (S.mem_baseSet_at x)

variable [T2Space M] [CompactSpace M]

/-- **The square of the Chern class of the determinant line is `(1 / 4π²) ∫ F ∧ F`.** -/
theorem isChernSquare_iff (q : ℝ) :
    A.lineConnection.IsChernSquare o q ↔
      q = (4 * Real.pi ^ 2)⁻¹ * integral (𝓡 4) o (wedgeForms A.curvature A.curvature) := by
  rw [A.hasCurvature.isChernSquare_iff o q]
  set c : ℝ := -(2 * Real.pi)⁻¹
  have hF := A.isSmoothForm_curvature
  have key (a : EuclideanSpace ℝ (Fin 4) [⋀^Fin 2]→L[ℝ] ℝ) :
      wedgeAt (c • a) (c • a) = (c * c) • wedgeAt a a := by
    rw [WedgeAlgebra.wedgeAt_smul_left, WedgeAlgebra.wedgeAt_smul_right, smul_smul]
  have hw : wedgeForms (c • A.curvature) (c • A.curvature) =
      (c * c) • wedgeForms A.curvature A.curvature :=
    funext fun x => key (A.curvature x)
  rw [hw, CechDeRham.integral_smul o (WedgeAlgebra.isSmoothForm_wedgeForms hF hF)]
  rw [show c * c = (4 * Real.pi ^ 2)⁻¹ by simp only [c]; field_simp; ring]

/-- **The square of the Chern class does not depend on the connection.** -/
theorem isChernSquare_congr (A' : DeterminantConnection S) (q : ℝ) :
    A'.lineConnection.IsChernSquare o q ↔ A.lineConnection.IsChernSquare o q := by
  obtain ⟨a, ha, h⟩ := A.exists_curvature_eq_add A'
  rw [A'.isChernSquare_iff, A.isChernSquare_iff,
    CechDeRham.integral_wedgeForms_congr o A.isSmoothForm_curvature A.isSmoothForm_curvature
      A.extDeriv_curvature A.extDeriv_curvature ha ha h h]

end Manifold.SpincStructureFour.DeterminantConnection

end
