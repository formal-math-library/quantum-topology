/-
The identity of the half-plane as a map into an open subset of it.
-/
import Canon.Lemmas.Skein.PuncturedHalfPlane

/-!
# Open parts of the half-plane

An open subset `U` of the closed half-plane `{x₀ ≥ 0}` is a surface with boundary, the points of
`U` on the boundary line.

## Main definitions and statements

* `Skein.HalfPlaneOpens.toOpens U u₀`: the identity of the half-plane as a map into `U`; it is
  smooth on `U` and preserves the orientation there.
* `Skein.HalfPlaneOpens.mem_boundary_opens_iff`: the boundary of `U`.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.HalfPlaneOpens

open Skein.PuncturedHalfPlane

variable (U : TopologicalSpace.Opens (EuclideanHalfSpace 2)) (u₀ : U)

/-- The identity of the half-plane as a map to its open subset `U`.  The points outside `U`,
which have no image, are sent to the point `u₀`. -/
def toOpens (x : EuclideanHalfSpace 2) : U :=
  open Classical in if h : x ∈ U then ⟨x, h⟩ else u₀

variable {U} {u₀}

/-- On `U` the map `toOpens` is the identity. -/
theorem coe_toOpens {x : EuclideanHalfSpace 2} (h : x ∈ U) :
    (toOpens U u₀ x : EuclideanHalfSpace 2) = x := by
  simp [toOpens, h]

/-- A point of `U` is its own image. -/
theorem toOpens_coe (y : U) : toOpens U u₀ y = y := by
  have h : (y : EuclideanHalfSpace 2) ∈ U := y.2
  simp [toOpens, h]

/-- A map into the open subset `U` of the half-plane is smooth within a set at a point if it is
so as a map into the half-plane. -/
theorem contMDiffWithinAt_opens_of_coe {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*}
    [TopologicalSpace N] [ChartedSpace H' N] {f : N → U} {s : Set N} {x : N}
    (h : ContMDiffWithinAt J (𝓡∂ 2) ∞ (fun y => (f y : EuclideanHalfSpace 2)) s x) :
    ContMDiffWithinAt J (𝓡∂ 2) ∞ f s x := by
  rw [contMDiffWithinAt_iff_target] at h ⊢
  exact ⟨Topology.IsInducing.subtypeVal.continuousWithinAt_iff.2 h.1, h.2⟩

/-- On `U` the map `toOpens` is smooth. -/
theorem contMDiffOn_toOpens : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ (toOpens U u₀) U := by
  intro x hx
  refine contMDiffWithinAt_opens_of_coe ?_
  have h : ContMDiffWithinAt (𝓡∂ 2) (𝓡∂ 2) ∞ (id : EuclideanHalfSpace 2 → EuclideanHalfSpace 2)
      U x := contMDiffWithinAt_id
  exact h.congr (fun y hy => coe_toOpens hy) (coe_toOpens hx)

/-- At the points of `U` the map `toOpens` preserves orientation, for an orientation of the
half-plane and its restriction to `U`. -/
theorem preservesAt_toOpens (o : Manifold.Orientation (𝓡∂ 2) (EuclideanHalfSpace 2))
    {x : EuclideanHalfSpace 2} (h : x ∈ U) :
    o.PreservesAt (o.restrictOpens U) (toOpens U u₀) x := by
  have hj := Manifold.Orientation.restrictOpens_preserves o U (toOpens U u₀ x)
  have hid : toOpens U u₀ ∘ (Subtype.val : U → EuclideanHalfSpace 2) = id :=
    funext toOpens_coe
  have hψj : (o.restrictOpens U).PreservesAt (o.restrictOpens U)
      (toOpens U u₀ ∘ (Subtype.val : U → EuclideanHalfSpace 2)) (toOpens U u₀ x) := by
    rw [hid]
    exact Manifold.Orientation.preservesAt_id _ _
  have hd : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (toOpens U u₀)
      ((toOpens U u₀ x : U) : EuclideanHalfSpace 2) := by
    rw [coe_toOpens h]
    exact ((contMDiffOn_toOpens x h).contMDiffAt (U.isOpen.mem_nhds h)).mdifferentiableAt
      (by simp)
  have key := Manifold.Orientation.PreservesAt.of_comp_right hj hψj hd
    ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
  rwa [coe_toOpens h] at key

/-- A point of the open subset `U` of the half-plane lies on its boundary exactly when its first
coordinate vanishes. -/
theorem mem_boundary_opens_iff (y : U) :
    y ∈ (𝓡∂ 2).boundary U ↔ (y : EuclideanHalfSpace 2).val 0 = 0 := by
  rw [← Manifold.mem_boundary_euclideanHalfSpace_iff]
  change (𝓡∂ 2).IsBoundaryPoint y ↔ (𝓡∂ 2).IsBoundaryPoint (y : EuclideanHalfSpace 2)
  rw [ModelWithCorners.isBoundaryPoint_iff, ModelWithCorners.isBoundaryPoint_iff]
  rfl

end Skein.HalfPlaneOpens
