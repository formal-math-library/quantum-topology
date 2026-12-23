/-
The half-plane without the origin: the state sums of the arcs around the origin over the two
boundary edges, and the classes of these arcs.
-/
import Canon.Lemmas.Skein.EdgeStateSum
import Canon.Lemmas.Skein.PuncturedEndWeight
import Canon.Lemmas.Skein.F9

/-!
# State sums of the arcs around the origin of the half-plane without the origin

The boundary of the half-plane without the origin has two edges, the half-lines `x₀ = 0`,
`x₁ > 0` and `x₀ = 0`, `x₁ < 0`.  The arc around the origin with the states `μ`, `ν` has one end
on each: the end with the state `μ` over the point `(0, -1)` and the end with the state `ν` over
the point `(0, 1)`.

## Main statements

* `Skein.PuncturedHalfPlane.stateSum_cornerTangle`: the state sum of the arc over a set.
* `Skein.PuncturedHalfPlane.curve_zero_mem_edge_iff`, `curve_one_mem_edge_iff`: the boundary
  edges of the two end points of the arc.
* `Skein.PuncturedHalfPlane.stateSum_cornerTangle_edge`: over the boundary edge of a boundary
  point `p`, the state sum of the arc is `ν` if `p` lies on the half-line `x₁ > 0` and `μ` if
  it lies on the half-line `x₁ < 0`.
* `Skein.PuncturedHalfPlane.mk_cornerTangle_ne_zero`: over a non-zero ring with `3 = 0` and for
  a unit `r` with `r² = -1`, the class of the arc in the stated skein module is not zero, for
  all four states; `mk_cornerTangle_add_ne_zero`: nor is the sum of the classes of the arcs with
  the states `+ +` and `- +`.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

namespace PuncturedHalfPlane

/-- The half-plane is a Hausdorff space. -/
local instance t2Space_halfPlane_stateSum : T2Space (EuclideanHalfSpace 2) :=
  inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})

/-- The arc around the origin starts at the point `(0, -1)`. -/
theorem curve_zero_val_one :
    ((curve 0 : puncturedHalfPlane) : EuclideanHalfSpace 2).val 1 = -1 := by
  change (arch (fun t => 2 * t - 1) 0).val 1 = -1
  rw [arch_val_one]
  norm_num

/-- The arc around the origin finishes at the point `(0, 1)`. -/
theorem curve_one_val_one : ((curve 1 : puncturedHalfPlane) : EuclideanHalfSpace 2).val 1 = 1 := by
  change (arch (fun t => 2 * t - 1) 1).val 1 = 1
  rw [arch_val_one]
  norm_num

/-- The two end points of the arc around the origin lie on the boundary. -/
theorem curve_mem_boundary :
    curve 0 ∈ (𝓡∂ 2).boundary puncturedHalfPlane ∧
      curve 1 ∈ (𝓡∂ 2).boundary puncturedHalfPlane := by
  constructor
  · rw [mem_boundary_iff]
    change (arch (fun t => 2 * t - 1) 0).val 0 = 0
    rw [arch_val_zero]
    norm_num
  · rw [mem_boundary_iff]
    change (arch (fun t => 2 * t - 1) 1).val 0 = 0
    rw [arch_val_zero]
    norm_num

open Classical in
/-- **The state sums of the arc around the origin**: each of its two ends contributes its state
when it lies over the set. -/
theorem stateSum_cornerTangle (μ ν : ℤˣ) (C : Set puncturedHalfPlane) :
    (cornerTangle μ ν).stateSum C =
      (if curve 0 ∈ C then ((μ : ℤˣ) : ℤ) else 0) +
        (if curve 1 ∈ C then ((ν : ℤˣ) : ℤ) else 0) := by
  rw [(cornerTangle μ ν).stateSum_eq isTangleParam_cornerArc
    (σ := fun _ b => bif b then ν else μ) rfl]
  unfold paramStateSum
  rw [Fintype.sum_prod_type, Fin.sum_univ_one, Fintype.sum_bool, add_comm]
  rfl

/-- The starting point `(0, -1)` of the arc around the origin lies on the boundary edge of a
boundary point `p` exactly when `p` is not on the half-line `x₁ > 0`. -/
theorem curve_zero_mem_edge_iff (p : ↥((𝓡∂ 2).boundary puncturedHalfPlane)) :
    curve 0 ∈ Subtype.val '' (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk p}) ↔
      ¬ 0 < ((p : puncturedHalfPlane) : EuclideanHalfSpace 2).val 1 := by
  rw [mem_image_val_preimage_mk_iff p curve_mem_boundary.1,
    connectedComponentIn_eq_iff curve_mem_boundary.1 p.2, curve_zero_val_one]
  constructor
  · intro h hp
    exact absurd (h.2 hp) (by norm_num)
  · intro h
    exact ⟨fun h' => absurd h' (by norm_num), fun h' => absurd h' h⟩

/-- The final point `(0, 1)` of the arc around the origin lies on the boundary edge of a
boundary point `p` exactly when `p` is on the half-line `x₁ > 0`. -/
theorem curve_one_mem_edge_iff (p : ↥((𝓡∂ 2).boundary puncturedHalfPlane)) :
    curve 1 ∈ Subtype.val '' (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk p}) ↔
      0 < ((p : puncturedHalfPlane) : EuclideanHalfSpace 2).val 1 := by
  rw [mem_image_val_preimage_mk_iff p curve_mem_boundary.2,
    connectedComponentIn_eq_iff curve_mem_boundary.2 p.2, curve_one_val_one]
  constructor
  · intro h
    exact h.1 one_pos
  · intro h
    exact ⟨fun _ => h, fun _ => one_pos⟩

open Classical in
/-- **The state sums of the arc around the origin over the two boundary edges.**  Over the
boundary edge of a boundary point `p`, the state sum of the arc with the states `μ`, `ν` is `ν`
when `p` lies on the half-line `x₁ > 0` and `μ` when it lies on the half-line `x₁ < 0`. -/
theorem stateSum_cornerTangle_edge (μ ν : ℤˣ) (p : ↥((𝓡∂ 2).boundary puncturedHalfPlane)) :
    (cornerTangle μ ν).stateSum
        (Subtype.val '' (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk p})) =
      if 0 < ((p : puncturedHalfPlane) : EuclideanHalfSpace 2).val 1 then ((ν : ℤˣ) : ℤ)
      else ((μ : ℤˣ) : ℤ) := by
  have h0 := curve_zero_mem_edge_iff p
  have h1 := curve_one_mem_edge_iff p
  rw [stateSum_cornerTangle]
  by_cases hp : 0 < ((p : puncturedHalfPlane) : EuclideanHalfSpace 2).val 1
  · rw [if_neg (fun h => h0.1 h hp), if_pos (h1.2 hp), if_pos hp, zero_add]
  · rw [if_pos (h0.2 hp), if_neg (fun h => hp (h1.1 h)), if_neg hp, add_zero]

variable {R : Type*} [CommRing R] {r : Rˣ}

/-- **The classes of the arcs around the origin are not zero**, over a non-zero ring with
`3 = 0` and for a unit `r` with `r² = -1`, for all four states of the two ends. -/
theorem mk_cornerTangle_ne_zero [Nontrivial R] (h3 : (3 : R) = 0) (hr : (r : R) ^ 2 = -1)
    (μ ν : ℤˣ) :
    StatedSkein.mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r
      (cornerTangle μ ν) ≠ 0 := by
  have h2 : (2 : R) ≠ 0 := by
    intro h
    have h1 : (1 : R) = 0 := by linear_combination h3 - h
    exact one_ne_zero h1
  intro h0
  have hA := edgeWeight_neg_one_mk_cornerTangle (r := r) h3 hr μ ν
  have hB := edgeWeight_one_mk_cornerTangle (r := r) h3 hr μ ν
  rw [h0, map_zero] at hA hB
  rcases Int.units_eq_one_or μ with rfl | rfl <;> rcases Int.units_eq_one_or ν with rfl | rfl
  · refine h2 ?_
    simp only [Units.val_one, Int.cast_one] at hA
    linear_combination -hA
  · refine h2 ?_
    simp only [Units.val_one, Int.cast_one, Units.val_neg, Int.cast_neg] at hB
    have h5 : (r : R) * ((r⁻¹ : Rˣ) : R) = 1 := Units.mul_inv r
    linear_combination -(r : R) * hB - 2 * h5
  · refine h2 ?_
    simp only [Units.val_one, Int.cast_one, Units.val_neg, Int.cast_neg] at hB
    have h5 : (r : R) * ((r⁻¹ : Rˣ) : R) = 1 := Units.mul_inv r
    linear_combination (r : R) * hB - 2 * h5
  · refine h2 ?_
    simp only [Units.val_one, Int.cast_one, Units.val_neg, Int.cast_neg] at hA
    linear_combination hA

/-- The sum of the classes of the arcs around the origin with the states `+ +` and `- +` is
not zero, over a non-zero ring with `3 = 0` and for a unit `r` with `r² = -1`. -/
theorem mk_cornerTangle_add_ne_zero [Nontrivial R] (h3 : (3 : R) = 0) (hr : (r : R) ^ 2 = -1) :
    StatedSkein.mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r
        (cornerTangle 1 1) +
      StatedSkein.mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r
        (cornerTangle (-1) 1) ≠ 0 := by
  intro h0
  have hA := congrArg (edgeWeight (r := r) (-1) h3 hr) h0
  rw [map_add, map_zero, edgeWeight_neg_one_mk_cornerTangle,
    edgeWeight_neg_one_mk_cornerTangle] at hA
  simp only [Units.val_one, Int.cast_one, Units.val_neg, Int.cast_neg] at hA
  have h1 : (1 : R) = 0 := by linear_combination h3 - hA
  exact one_ne_zero h1

end PuncturedHalfPlane

end Skein
