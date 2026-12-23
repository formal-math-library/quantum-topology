/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold3.Quadric.Basic
import Canon.Models.FloerAnalysis.QuaternionBall

/-!
# A complex structure on the quadric that turns once over the sphere

The tangent bundle of the thickened sphere `|b| < 1/4` in the quadric is trivial by the immersion
in `ℍ = ℝ⁴`.  Left multiplication by the unit imaginary quaternion `a / |a|` at the point `(a, b)`
is a complex structure of positive orientation; it turns once over the sphere.

## Main definition

* `FloerAnalysis.QuadricQuaternion.field`: this family of endomorphisms.
-/

open scoped Manifold ContDiff
open Module Manifold3 Filter FloerAnalysis.QuaternionModel

noncomputable section

namespace FloerAnalysis.QuadricQuaternion

/-- A tangent vector of the quadric read in the immersion depends continuously on it. -/
theorem continuous_coord :
    Continuous fun v : TangentBundle (𝓡∂ 4) Quadric.Space =>
      (v.2 : EuclideanSpace ℝ (Fin 4)) := by
  refine continuous_iff_continuousAt.2 fun v => ?_
  have h := (FiberBundle.continuousAt_totalSpace (F := EuclideanSpace ℝ (Fin 4))
    (fun w : TangentBundle (𝓡∂ 4) Quadric.Space => w) (x₀ := v)).1 continuousAt_id
  refine h.2.congr ?_
  filter_upwards [(FiberBundle.continuous_proj _ _).continuousAt.preimage_mem_nhds
    (chart_source_mem_nhds (EuclideanHalfSpace 4) v.proj)] with w hw
  exact Manifold.tangentCoordChange_of_atlas_eq (I := 𝓡∂ 4) Quadric.atlas_eq hw w.2

/-- The tangent vector with given coordinates depends continuously on the point and them. -/
theorem continuous_vector :
    Continuous fun p : Quadric.Space × EuclideanSpace ℝ (Fin 4) =>
      (⟨p.1, p.2⟩ : TangentBundle (𝓡∂ 4) Quadric.Space) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨continuousAt_fst, continuousAt_snd.congr ?_⟩
  filter_upwards [continuousAt_fst.preimage_mem_nhds
    (chart_source_mem_nhds (EuclideanHalfSpace 4) p.1)] with q hq
  exact (Manifold.tangentCoordChange_of_atlas_eq (I := 𝓡∂ 4) Quadric.atlas_eq hq q.2).symm

/-- The squared length of `a`. -/
def sqLength (x : Quadric.Space) : ℝ :=
  x.val.1 0 ^ 2 + x.val.1 1 ^ 2 + x.val.1 2 ^ 2

/-- The squared length of `a` is positive. -/
theorem sqLength_pos (x : Quadric.Space) : 0 < sqLength x := by
  obtain ⟨-, h, -⟩ := x.val_mem
  rw [sqLength, h]
  positivity

/-- The unit vector `a / |a|`. -/
def direction (x : Quadric.Space) : Fin 3 → ℝ := fun i => x.val.1 i / Real.sqrt (sqLength x)

/-- It has norm one. -/
theorem direction_norm (x : Quadric.Space) :
    direction x 0 ^ 2 + direction x 1 ^ 2 + direction x 2 ^ 2 = 1 := by
  simp only [direction, div_pow, Real.sq_sqrt (sqLength_pos x).le, ← add_div]
  exact div_self (sqLength_pos x).ne'

/-- It depends continuously on the point. -/
theorem continuous_direction : Continuous direction := by
  have h : ∀ i : Fin 3, Continuous fun x : Quadric.Space => x.val.1 i := fun i =>
    (EuclideanSpace.proj i).continuous.comp (continuous_fst.comp Quadric.Space.continuous_val)
  refine continuous_pi fun i => (h i).div ?_ fun x => (Real.sqrt_pos.2 (sqLength_pos x)).ne'
  exact Real.continuous_sqrt.comp ((((h 0).pow 2).add ((h 1).pow 2)).add ((h 2).pow 2))

/-- Left multiplication by `a / |a|` on every tangent space of the quadric. -/
def field (x : Quadric.Space) :
    TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x :=
  mulUnit (direction x)

/-- The field acts continuously on the tangent bundle. -/
theorem continuous_field :
    Continuous fun p : ℝ × TangentBundle (𝓡∂ 4) Quadric.Space =>
      (⟨p.2.1, field p.2.1 p.2.2⟩ : TangentBundle (𝓡∂ 4) Quadric.Space) := by
  have hπ : Continuous fun p : ℝ × TangentBundle (𝓡∂ 4) Quadric.Space => p.2.1 :=
    (FiberBundle.continuous_proj _ _).comp continuous_snd
  have hu : ∀ i, Continuous fun p : ℝ × TangentBundle (𝓡∂ 4) Quadric.Space =>
      direction p.2.1 i := fun i => (continuous_apply i).comp (continuous_direction.comp hπ)
  have hc := continuous_coord.comp (continuous_snd (X := ℝ))
  refine continuous_vector.comp (hπ.prodMk ?_)
  exact (((hu 0).smul (mulI.continuous.comp hc)).add ((hu 1).smul (mulJ.continuous.comp hc))).add
    ((hu 2).smul (mulK.continuous.comp hc))

/-- The field squares to `-1`. -/
theorem field_sq (x : Quadric.Space) (v : TangentSpace (𝓡∂ 4) x) :
    field x (field x v) = -v :=
  mulUnit_sq (direction_norm x) v

/-- A complex frame of the field has the orientation of the quadric. -/
theorem orientation_field (x : Quadric.Space) (b : Basis (Fin 4) ℝ (TangentSpace (𝓡∂ 4) x))
    (h1 : b 1 = field x (b 0)) (h3 : b 3 = field x (b 2)) :
    (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
      Quadric.Space.orientation.toFun x := by
  let B : Basis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)) := b
  rw [Basis.orientation_reindex]
  change _ = _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 4)) _
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation
  refine congrArg _ (?_ : B.orientation = _)
  have hne : det4 B ≠ 0 := isUnit_iff_ne_zero.1 <|
    ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.is_basis_iff_det).1
      ⟨B.linearIndependent, B.span_eq⟩
  exact ((Basis.orientation_eq_iff_det_pos _ _).2 (det4_pos _ B h1 h3 hne)).symm

end FloerAnalysis.QuadricQuaternion
