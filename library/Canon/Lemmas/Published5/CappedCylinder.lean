/-
The cylinder in three-space, a neck in it and a ball that fills its hole.
-/
import Canon.Lemmas.Manifold.GluedManifold
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The cylinder in three-space

The product of the two-sphere and the line is `ℝ³` without the origin, and the middle sphere of the
cylinder is the unit sphere.

* `Published5.CappedCylinder.Cylinder`: the space `ℝ³` without the origin.
* `Published5.CappedCylinder.outer`: its part outside the unit ball.
* `Published5.CappedCylinder.neck ρ`: the inclusion of the shell `1 / ρ < |x| < ρ`.
* `Published5.CappedCylinder.cap ρ`: the inclusion of the ball `|x| < ρ`.
-/

open scoped Manifold ContDiff
open Set Metric TopologicalSpace

noncomputable section

namespace Published5.CappedCylinder

/-- Three-space without the origin, as an open subset. -/
def punctured : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨{0}ᶜ, isOpen_compl_singleton⟩

/-- Three-space without the origin, the product of the two-sphere and the line. -/
abbrev Cylinder : Type := punctured

/-- The part of the cylinder outside the unit ball. -/
def outer : Opens Cylinder := ⟨{x | 1 < ‖(x : EuclideanSpace ℝ (Fin 3))‖},
  isOpen_lt continuous_const continuous_subtype_val.norm⟩

/-- The inclusion of the outer part in three-space. -/
def outerVal (x : outer) : EuclideanSpace ℝ (Fin 3) := x

instance : Nonempty punctured := by
  obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 3))
  exact ⟨⟨v, hv⟩⟩

/-- The inclusion of the shell `1 / ρ < |x| < ρ` in three-space, as coordinates on the cylinder. -/
def neck (ρ : ℝ) : OpenPartialHomeomorph Cylinder (EuclideanSpace ℝ (Fin 3)) :=
  ((OpenPartialHomeomorph.refl _).subtypeRestr inferInstance).restr
    (Subtype.val ⁻¹' (ball 0 ρ \ closedBall 0 ρ⁻¹))

/-- The inclusion of the ball `|x| < ρ` in three-space, as coordinates. -/
def cap (ρ : ℝ) : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
  .ofSet (ball 0 ρ) isOpen_ball

variable {ρ : ℝ}

theorem isOpen_shell : IsOpen (Subtype.val ⁻¹' (ball 0 ρ \ closedBall 0 ρ⁻¹) : Set Cylinder) :=
  (isOpen_ball.sdiff isClosed_closedBall).preimage continuous_subtype_val

theorem neck_source :
    (neck ρ).source = (Subtype.val ⁻¹' (ball 0 ρ \ closedBall 0 ρ⁻¹) : Set Cylinder) := by
  rw [neck, OpenPartialHomeomorph.restr_source' _ _ isOpen_shell]
  simp

theorem neck_apply (x : Cylinder) : neck ρ x = x := rfl

theorem neck_target (hρ : 0 < ρ) : (neck ρ).target = ball 0 ρ \ closedBall 0 ρ⁻¹ := by
  rw [← (neck ρ).image_source_eq_target, neck_source]
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact hx
  · refine ⟨⟨x, ?_⟩, hx, rfl⟩
    rintro rfl
    exact hx.2 (mem_closedBall_self (inv_nonneg.2 hρ.le))

theorem neck_mem_maximalAtlas : neck ρ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ Cylinder :=
  restr_mem_maximalAtlas _ (StructureGroupoid.subtypeRestr_mem_maximalAtlas rfl _) isOpen_shell

theorem cap_mem_maximalAtlas :
    cap ρ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)) :=
  StructureGroupoid.mem_maximalAtlas_of_mem_groupoid _ (ofSet_mem_contDiffGroupoid isOpen_ball)

theorem isLocalDiffeomorph_outerVal : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ outerVal := fun x =>
  (Manifold.isLocalDiffeomorph_subtype_val outer x).comp _ _
    (Manifold.isLocalDiffeomorph_subtype_val punctured _)

theorem outerVal_injective : Function.Injective outerVal :=
  Subtype.val_injective.comp Subtype.val_injective

theorem frontier_outer (hρ : 1 < ρ) :
    frontier (outer : Set Cylinder) = (neck ρ).source ∩ neck ρ ⁻¹' sphere 0 1 := by
  have h : (outer : Set Cylinder) = Subtype.val ⁻¹' (closedBall 0 1)ᶜ := by
    ext x
    simp [outer]
  have h' : frontier (outer : Set Cylinder) = Subtype.val ⁻¹' sphere 0 1 := by
    rw [h]
    refine
      (punctured.isOpen.isOpenEmbedding_subtypeVal.isOpenMap.preimage_frontier_eq_frontier_preimage
      continuous_subtype_val _).symm.trans ?_
    rw [frontier_compl, frontier_closedBall _ one_ne_zero]
    rfl
  rw [h', neck_source]
  refine (inter_eq_right.2 fun x hx => ?_).symm
  rw [mem_preimage, mem_sphere_zero_iff_norm] at hx
  rw [mem_preimage, mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, hx, not_le]
  exact ⟨hρ, inv_lt_one_of_one_lt₀ hρ⟩

theorem compl_range_outerVal : (range outerVal)ᶜ = closedBall 0 1 := by
  ext y
  rw [mem_compl_iff, mem_closedBall_zero_iff, ← not_lt, not_iff_not]
  constructor
  · rintro ⟨x, rfl⟩
    exact x.2
  · exact fun hy => ⟨⟨⟨y, norm_pos_iff.1 (zero_lt_one.trans hy)⟩, hy⟩, rfl⟩

theorem cap_source : (cap ρ).source = ball 0 ρ := rfl

theorem cap_apply (y : EuclideanSpace ℝ (Fin 3)) : cap ρ y = y := rfl

theorem outerVal_mem_cap {x : outer} (hx : (x : Cylinder) ∈ (neck ρ).source) :
    outerVal x ∈ (cap ρ).source := by
  rw [neck_source] at hx
  exact hx.1

theorem compl_range_eq_cap (hρ : 1 < ρ) :
    (range outerVal)ᶜ = (cap ρ).source ∩ cap ρ ⁻¹' closedBall 0 1 := by
  rw [compl_range_outerVal]
  exact (inter_eq_right.2 (closedBall_subset_ball hρ)).symm

end Published5.CappedCylinder
