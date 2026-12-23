/-
The curvature of a connection with values in a topological algebra, on two tangent vectors.
-/
import Canon.Lemmas.Manifold.AlgebraConnection.Alternatization
import Canon.Lemmas.Manifold.AlgebraConnection.Smooth
import Canon.Lemmas.Manifold.DifferentialForm.Linear

/-!
# The curvature of a connection with values in a topological algebra

The form of a connection, read in the chart at a point, is differentiable at the coordinates of
the point, and the curvature on two tangent vectors is `(∂ᵤ Ω) v - (∂ᵥ Ω) u + Ω u * Ω v - Ω v * Ω u`
with `∂Ω` the `fderivWithin` of the definition.  When the space of values is not Hausdorff a
function has several Fréchet derivatives; their values cannot be told apart by the topology.
-/

open scoped Manifold ContDiff

namespace Manifold

section Inseparable

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup F] [Module ℝ F]
  [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]

/-- Two Fréchet derivatives of a function within a set, at a point where the set has unique
derivatives, take on every vector values that lie in the same open sets; the space of values
need not be Hausdorff. -/
theorem inseparable_apply_of_hasFDerivWithinAt {f : E → F} {f' f₁' : E →L[ℝ] F} {s : Set E}
    {x : E} (H : UniqueDiffWithinAt ℝ s x) (hf : HasFDerivWithinAt f f' s x)
    (hg : HasFDerivWithinAt f f₁' s x) (y : E) : Inseparable (f' y) (f₁' y) := by
  let p : Submodule ℝ E :=
    { carrier := {y | Inseparable (f' y) (f₁' y)}
      add_mem' := fun {a b} ha hb => by
        change Inseparable (f' (a + b)) (f₁' (a + b))
        rw [map_add, map_add]
        exact Inseparable.add ha hb
      zero_mem' := by
        change Inseparable (f' 0) (f₁' 0)
        rw [map_zero, map_zero]
      smul_mem' := fun c a ha => by
        change Inseparable (f' (c • a)) (f₁' (c • a))
        rw [map_smul, map_smul]
        exact Inseparable.map ha (continuous_const_smul c) }
  have hcl : IsClosed (p : Set E) :=
    isClosed_setOfPred_inseparable.preimage (f'.continuous.prodMk f₁'.continuous)
  have hcone : tangentConeAt ℝ s x ⊆ p := by
    intro y hy
    rcases exists_fun_of_mem_tangentConeAt hy with ⟨ι, l, hl, c, d, hd₀, hds, hcd⟩
    exact tendsto_nhds_unique_inseparable (hf.lim hd₀ hds hcd) (hg.lim hd₀ hds hcd)
  have hspan : (Submodule.span ℝ (tangentConeAt ℝ s x) : Set E) ⊆ p := Submodule.span_le.2 hcone
  exact (hcl.closure_subset_iff.2 hspan) (H.1 y)

end Inseparable

namespace AlgebraValuedConnection

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] {A : Type v} [Ring A] [Algebra ℝ A] [TopologicalSpace A]
  [IsTopologicalRing A] [ContinuousSMul ℝ A]

/-- The form of a connection, read in the chart at a point, is differentiable at the coordinates
of the point within the range of the model with corners. -/
theorem differentiableWithinAt_oneFormInChart (Ω : AlgebraValuedConnection I X A) (x : X) :
    DifferentiableWithinAt ℝ (oneFormInChart I Ω.toFun x) (Set.range I) (extChartAt I x x) := by
  obtain ⟨f', hf', -⟩ := Ω.smooth' x 1
  exact ((hf' _ (mem_extChartAt_target x)).mono_of_mem_nhdsWithin
    (extChartAt_target_mem_nhdsWithin x)).differentiableWithinAt

/-- The curvature of a connection on two tangent vectors, with the derivative of the
definition. -/
theorem curvature_apply_fderivWithin (Ω : AlgebraValuedConnection I X A) (x : X)
    (u v : TangentSpace I x) :
    Ω.curvature x ![u, v] =
      fderivWithin ℝ (oneFormInChart I Ω.toFun x) (Set.range I) (extChartAt I x x) u ![v] -
          fderivWithin ℝ (oneFormInChart I Ω.toFun x) (Set.range I) (extChartAt I x x) v ![u] +
        (Ω x ![u] * Ω x ![v] - Ω x ![v] * Ω x ![u]) := by
  refine (alternatization_apply_pair (E := E) (curvaturePairing
    (fderivWithin ℝ (oneFormInChart I Ω.toFun x) (Set.range I) (extChartAt I x x))
    (show E [⋀^Fin 1]→L[ℝ] A from Ω x)) u v).trans ?_
  have h : ∀ (D : E →L[ℝ] E [⋀^Fin 1]→L[ℝ] A) (a : E [⋀^Fin 1]→L[ℝ] A) (m : Fin 2 → E),
      curvaturePairing D a m = D (m 0) ![m 1] + a ![m 0] * a ![m 1] := fun _ _ _ => rfl
  rw [h, h]
  exact add_sub_add_comm _ _ _ _

end AlgebraValuedConnection

section ExtDeriv

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The exterior derivative of a one-form on a normed space, within a set, on two vectors. -/
theorem extDerivWithin_apply_two {α : E → E [⋀^Fin 1]→L[ℝ] V} {s : Set E} {z : E}
    (hdiff : DifferentiableWithinAt ℝ α s z) (huniq : UniqueDiffWithinAt ℝ s z) (u v : E) :
    extDerivWithin α s z ![u, v] = fderivWithin ℝ α s z u ![v] - fderivWithin ℝ α s z v ![u] := by
  have h0 : Fin.removeNth (0 : Fin 2) ![u, v] = ![v] := by
    funext j
    fin_cases j
    rfl
  have h1 : Fin.removeNth (1 : Fin 2) ![u, v] = ![u] := by
    funext j
    fin_cases j
    rfl
  rw [extDerivWithin_apply hdiff huniq, Fin.sum_univ_two, h0, h1,
    fderivWithin_continuousAlternatingMap_apply_const_apply huniq hdiff,
    fderivWithin_continuousAlternatingMap_apply_const_apply huniq hdiff]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
    Matrix.cons_val_zero, Matrix.cons_val_one, sub_eq_add_neg]

/-- The exterior derivative of a smooth one-form with values in a normed space, through the
derivative of the form read in the chart at the point. -/
theorem extDeriv_apply_eq_fderivWithin {η : (x : X) → TangentSpace I x [⋀^Fin 1]→L[ℝ] V}
    (hη : IsSmoothForm I η) (x : X) (u v : TangentSpace I x) :
    extDeriv I η x ![u, v] =
      fderivWithin ℝ (formInChartB I x η) (Set.range I) (extChartAt I x x) u ![v] -
        fderivWithin ℝ (formInChartB I x η) (Set.range I) (extChartAt I x x) v ![u] := by
  have huniq : UniqueDiffWithinAt ℝ (Set.range I) (extChartAt I x x) := by
    rw [extChartAt_coe]
    exact ModelWithCorners.uniqueDiffWithinAt_image I
  exact extDerivWithin_apply_two (hη.differentiableWithinAt x) huniq u v

end ExtDeriv

end Manifold
