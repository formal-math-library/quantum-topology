/-
Homotopy invariance of de Rham cohomology along the cylinder over a manifold.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Forms on the cylinder over a manifold

* `Manifold.tangentCoordChange_cylinder`: the change of coordinates of tangent vectors on the
  cylinder is the change of coordinates on the manifold in the first component and the identity in
  the second.
* `Manifold.extChartAt_cylinder_target`: the image of a product chart of the cylinder.
* `Manifold.formInChartB_cylinder`: the value of a form on the cylinder read in a product chart.
* `Manifold.pullback_slice_apply`: the value of a slice of a form on the cylinder.
* `Manifold.contMDiff_slice`: the inclusion of a slice is smooth.
* `Manifold.extDeriv_apply_cons_time`: splitting the exterior derivative on `E × ℝ` along the time
  direction.
-/

open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

section Composition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

/-- The pull-back along a composite is the composite of the pull-backs. -/
theorem pullback_comp {f : M → N} {g : N → P} (hg : MDifferentiable I' I'' g)
    (hf : MDifferentiable I I' f) (η : (z : P) → TangentSpace I'' z [⋀^Fin k]→L[ℝ] V) :
    pullback I I'' (g ∘ f) η = pullback I I' f (pullback I' I'' g η) := by
  funext x
  ext v
  rw [pullback_apply, mfderiv_comp x (hg (f x)) (hf x)]
  rfl

/-- The pull-back along the identity is the identity. -/
theorem pullback_id (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V) :
    pullback I I id η = η := by
  funext x
  ext v
  rw [pullback_apply, mfderiv_id]
  rfl

end Composition

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section Chart

variable [I.Boundaryless] {k : ℕ}

omit [IsManifold I ∞ M] [I.Boundaryless] in
/-- A product chart of the cylinder is the chart of the manifold times the identity. -/
theorem extChartAt_cylinder (x₀ : M) (s : ℝ) :
    extChartAt (I.prod 𝓘(ℝ)) (x₀, s) = (extChartAt I x₀).prod (PartialEquiv.refl ℝ) := by
  rw [extChartAt_prod, extChartAt_model_space_eq_id]

/-- The change of coordinates of tangent vectors on the cylinder is the change of coordinates on
the manifold in the first component and the identity in the second. -/
theorem tangentCoordChange_cylinder {x₀ p : M} (hp : p ∈ (extChartAt I x₀).source) (s t : ℝ)
    (v : E × ℝ) :
    tangentCoordChange (I.prod 𝓘(ℝ)) (x₀, s) (p, t) (p, t) v =
        (tangentCoordChange I x₀ p p v.1, v.2) := by
  have hd : HasFDerivAt (extChartAt I p ∘ (extChartAt I x₀).symm) (tangentCoordChange I x₀ p p)
      (extChartAt I x₀ p) := by
    have h := hasFDerivWithinAt_tangentCoordChange (I := I) (x := x₀) (y := p) (z := p)
      ⟨hp, mem_extChartAt_source p⟩
    rwa [ModelWithCorners.Boundaryless.range_eq_univ, hasFDerivWithinAt_univ] at h
  have hprod := HasFDerivAt.prodMap ((extChartAt I x₀ p, t) : E × ℝ) hd (hasFDerivAt_id t)
  have hfun : ((extChartAt (I.prod 𝓘(ℝ)) (p, t)) ∘ (extChartAt (I.prod 𝓘(ℝ)) (x₀, s)).symm : E × ℝ →
      E × ℝ) =
      Prod.map (extChartAt I p ∘ (extChartAt I x₀).symm) id := by
    rw [extChartAt_cylinder, extChartAt_cylinder]
    rfl
  have hpt : extChartAt (I.prod 𝓘(ℝ)) (x₀, s) (p, t) = ((extChartAt I x₀ p, t) : E × ℝ) := by
    rw [extChartAt_cylinder]
    rfl
  rw [tangentCoordChange_def, ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ,
    hfun, hpt, hprod.fderiv]
  rfl

omit [IsManifold I ∞ M] [I.Boundaryless] in
/-- The image of a product chart of the cylinder. -/
theorem extChartAt_cylinder_target (x₀ : M) (s : ℝ) :
    (extChartAt (I.prod 𝓘(ℝ)) (x₀, s)).target = (extChartAt I x₀).target ×ˢ (univ : Set ℝ) := by
  rw [extChartAt_cylinder]
  rfl

/-- The value of a form on the cylinder read in a product chart. -/
theorem formInChartB_cylinder (σ : (p : M × ℝ) → TangentSpace (I.prod 𝓘(ℝ)) p [⋀^Fin k]→L[ℝ] ℝ)
    (x₀ : M)
    {z : E} (hz : z ∈ (extChartAt I x₀).target) (s t : ℝ) (v : Fin k → E × ℝ) :
    formInChartB (I.prod 𝓘(ℝ)) (x₀, s) σ (z, t) v =
      σ ((extChartAt I x₀).symm z, t) (fun i =>
        ((tangentCoordChange I x₀ ((extChartAt I x₀).symm z) ((extChartAt I x₀).symm z) (v i).1,
          (v i).2) : E × ℝ)) := by
  have hsymm : (extChartAt (I.prod 𝓘(ℝ)) (x₀, s)).symm (z, t) = ((extChartAt I x₀).symm z, t) := by
    rw [extChartAt_cylinder]
    rfl
  have hp := (extChartAt I x₀).map_target hz
  rw [formInChartB, hsymm]
  refine congrArg (σ ((extChartAt I x₀).symm z, t)) (funext fun i => ?_)
  exact tangentCoordChange_cylinder hp s t (v i)

end Chart

section Slice

variable {k : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [IsManifold I ∞ M] in
/-- The value of a slice of a form on the cylinder. -/
theorem pullback_slice_apply (σ : (p : M × ℝ) → TangentSpace (I.prod 𝓘(ℝ)) p [⋀^Fin k]→L[ℝ] V)
    (t : ℝ)
    (x : M) (v : Fin k → TangentSpace I x) :
    pullback I (I.prod 𝓘(ℝ)) (fun y : M => (y, t)) σ x v = σ (x, t) fun i => ((v i, 0) : E × ℝ) :=
        by
  rw [pullback_apply]
  congr 1
  funext i
  rw [mfderiv_prod_left]
  rfl

omit [IsManifold I ∞ M] in
/-- The inclusion of a slice is smooth. -/
theorem contMDiff_slice (t : ℝ) : ContMDiff I (I.prod 𝓘(ℝ)) ∞ (fun y : M => (y, t)) :=
  contMDiff_id.prodMk contMDiff_const

end Slice

/-! ### Slices of closed forms -/

section Homotopy

variable [I.Boundaryless] [FiniteDimensional ℝ E] {q : ℕ}

omit [FiniteDimensional ℝ E] in
/-- Splitting the exterior derivative on `E × ℝ` along the time direction. -/
theorem extDeriv_apply_cons_time {w : E × ℝ → (E × ℝ) [⋀^Fin (q + 1)]→L[ℝ] ℝ} {z : E × ℝ}
    (hw : DifferentiableAt ℝ w z) (v : Fin (q + 1) → E × ℝ) (e : E × ℝ) :
    _root_.extDeriv w z (Fin.cons e v) = fderiv ℝ (w · v) z e -
      ∑ i : Fin (q + 1), (-1 : ℤ) ^ (i : ℕ) •
        fderiv ℝ (w · (Fin.cons e (i.removeNth v))) z (v i) := by
  rw [_root_.extDeriv_apply hw, Fin.sum_univ_succ, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hrm : i.succ.removeNth (Fin.cons e v : Fin (q + 2) → E × ℝ) =
        Fin.cons e (i.removeNth v) := by
      funext j
      refine Fin.cases ?_ (fun l => ?_) j <;> simp [Fin.removeNth]
    rw [hrm, Fin.cons_succ, Fin.val_succ, pow_succ, mul_neg_one, neg_smul]

end Homotopy

end Manifold
