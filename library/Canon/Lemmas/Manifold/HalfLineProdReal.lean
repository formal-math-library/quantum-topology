/-
The product of the half-line with the line, as the half-plane.
-/
import Canon.Manifold.Orientation.ModelChange

/-!
# The product `[0, ∞) × ℝ` as the half-plane

A product such as `[0, 1] × ℝ` is charted by Mathlib over the product of the model spaces
`EuclideanHalfSpace 1` and `ℝ`.  This file moves a space charted over this product to the single
model space `EuclideanHalfSpace 2`, with `Manifold.ModelChange`: surfaces with boundary are
charted over the half-plane.

* `Manifold.halfLineProdReal`: the homeomorphism of model spaces, `(t, y) ↦ (t, y)`.
* `Manifold.HalfLineProdRealOverHalfSpace P`: a space `P` charted over the product model,
  charted over the half-plane instead; it is a manifold of the same smoothness, the identity
  `Manifold.HalfLineProdRealOverHalfSpace.equiv P` carries the boundary to the boundary, and an
  orientation of `P` gives one of it
  (`Manifold.HalfLineProdRealOverHalfSpace.orientation`).

The companion case in which the second factor is `EuclideanSpace ℝ (Fin m)` is
`Manifold.ProdOverHalfSpace`.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Manifold

/-- The homeomorphism `[0, ∞) × ℝ ≃ₜ {x ∈ ℝ² | 0 ≤ x 0}` that keeps the two coordinates:
`(t, y) ↦ (t, y)`. -/
def halfLineProdReal : ModelProd (EuclideanHalfSpace 1) ℝ ≃ₜ EuclideanHalfSpace 2 where
  toFun p := ⟨WithLp.toLp 2 ![p.1.val 0, p.2], by simpa using p.1.property⟩
  invFun x := (⟨WithLp.toLp 2 fun _ => x.val 0, x.property⟩, x.val 1)
  left_inv p := Prod.ext (Subtype.ext (by ext i; simp [Subsingleton.elim i 0])) (by simp)
  right_inv x := Subtype.ext (by ext i; fin_cases i <;> simp)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The first coordinate of `halfLineProdReal (t, y)` is the half-line coordinate. -/
theorem halfLineProdReal_apply_zero (p : ModelProd (EuclideanHalfSpace 1) ℝ) :
    (halfLineProdReal p).val 0 = p.1.val 0 := by
  simp [halfLineProdReal]

/-- The second coordinate of `halfLineProdReal (t, y)` is the line coordinate. -/
theorem halfLineProdReal_apply_one (p : ModelProd (EuclideanHalfSpace 1) ℝ) :
    (halfLineProdReal p).val 1 = p.2 := by
  simp [halfLineProdReal]

/-- `halfLineProdReal` is smooth from the product model to the half-plane model. -/
theorem contMDiffOn_halfLineProdReal (k : WithTop ℕ∞)
    (s : Set (ModelProd (EuclideanHalfSpace 1) ℝ)) :
    ContMDiffOn ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) k halfLineProdReal s := by
  refine contMDiffOn_of_model_eq (U := univ)
    (Φ := fun p : EuclideanSpace ℝ (Fin 1) × ℝ =>
      (WithLp.toLp 2 ![p.1.ofLp 0, p.2] : EuclideanSpace ℝ (Fin 2)))
    halfLineProdReal.continuous.continuousOn ?_ (subset_univ _) fun x _ => rfl
  refine ContDiff.contDiffOn (contDiff_piLp' 2 fun i => ?_)
  fin_cases i
  · exact (contDiff_piLp_apply 2 (i := (0 : Fin 1))).comp contDiff_fst
  · exact contDiff_snd

/-- The inverse of `halfLineProdReal` is smooth from the half-plane model to the product
model. -/
theorem contMDiffOn_halfLineProdReal_symm (k : WithTop ℕ∞) (s : Set (EuclideanHalfSpace 2)) :
    ContMDiffOn (𝓡∂ 2) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) k halfLineProdReal.symm s := by
  refine contMDiffOn_of_model_eq (U := univ)
    (Φ := fun y : EuclideanSpace ℝ (Fin 2) =>
      ((WithLp.toLp 2 fun _ => y.ofLp 0 : EuclideanSpace ℝ (Fin 1)), y.ofLp 1))
    halfLineProdReal.symm.continuous.continuousOn ?_ (subset_univ _) fun x _ => rfl
  refine ContDiff.contDiffOn (ContDiff.prodMk ?_ ?_)
  · exact contDiff_piLp' 2 fun _ => contDiff_piLp_apply 2
  · exact contDiff_piLp_apply 2

/-- The hypothesis of `ModelChange` for `halfLineProdReal`, which is defined everywhere. -/
theorem chartAt_mem_source_halfLineProdReal (P : Type*) [TopologicalSpace P]
    [ChartedSpace (ModelProd (EuclideanHalfSpace 1) ℝ) P] (x : P) :
    chartAt (ModelProd (EuclideanHalfSpace 1) ℝ) x x ∈
      halfLineProdReal.toOpenPartialHomeomorph.source :=
  mem_univ _

/-- A space charted over `[0, ∞) × ℝ` (such as the strip `[0, 1] × ℝ`), charted instead over the
half-plane through `halfLineProdReal`. -/
abbrev HalfLineProdRealOverHalfSpace (P : Type*) [TopologicalSpace P]
    [ChartedSpace (ModelProd (EuclideanHalfSpace 1) ℝ) P] : Type _ :=
  ModelChange halfLineProdReal.toOpenPartialHomeomorph P (chartAt_mem_source_halfLineProdReal P)

namespace HalfLineProdRealOverHalfSpace

variable (P : Type*) [TopologicalSpace P] [ChartedSpace (ModelProd (EuclideanHalfSpace 1) ℝ) P]

/-- The identity of `P`, as a bijection onto `HalfLineProdRealOverHalfSpace P`. -/
abbrev equiv : P ≃ HalfLineProdRealOverHalfSpace P :=
  ModelChange.equiv halfLineProdReal.toOpenPartialHomeomorph P
    (chartAt_mem_source_halfLineProdReal P)

instance instIsManifold {k : WithTop ℕ∞} [IsManifold ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) k P] :
    IsManifold (𝓡∂ 2) k (HalfLineProdRealOverHalfSpace P) :=
  ModelChange.isManifold ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2)
    (ψ := halfLineProdReal.toOpenPartialHomeomorph)
    (contMDiffOn_halfLineProdReal k _) (contMDiffOn_halfLineProdReal_symm k _) P _

variable {P}

/-- The orientation of `HalfLineProdRealOverHalfSpace P` that corresponds to an orientation of
`P`. -/
abbrev orientation [IsManifold ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) 1 P]
    (o : Orientation ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) P) :
    Orientation (𝓡∂ 2) (HalfLineProdRealOverHalfSpace P) :=
  ModelChange.orientation (contMDiffOn_halfLineProdReal 1 _)
    (contMDiffOn_halfLineProdReal_symm 1 _) o

end HalfLineProdRealOverHalfSpace

end Manifold
