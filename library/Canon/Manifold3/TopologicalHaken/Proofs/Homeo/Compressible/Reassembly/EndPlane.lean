/-
The planes around the ends of a system of discs in the boundary of its core.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.DiscAppend

/-!
# The planes around the ends

An end of a band with the band of its rim beyond it is a plane in the boundary of the core.  So a
disc of an end moves in the surface like a disc of a chart.

## Main definitions and results

* `LowDimensionalTopology.DiscSystem.endPlane`, `isOpenEmbedding_endPlane`.
-/

open Set Topology Function
open Canon (manifoldBoundary IsTopologicalManifoldWithBoundary)

noncomputable section

namespace LowDimensionalTopology

open CylinderPush (Disc)

/-- A point of the plane pulled back to the unit disc along its ray. -/
def clampDisc (w : ℂ) : Disc :=
  ⟨(max 1 ‖w‖)⁻¹ • w, by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity)]
    exact inv_mul_le_one_of_le₀ (le_max_right _ _) (by positivity)⟩

theorem continuous_clampDisc : Continuous clampDisc :=
  ((continuous_const.max continuous_norm).inv₀ fun _ => by positivity).smul continuous_id
    |>.subtype_mk _

/-- The height times the clamped point is the point. -/
theorem smul_clampDisc (w : ℂ) : max 1 ‖w‖ • (clampDisc w : ℂ) = w :=
  smul_inv_smul₀ (by positivity) w

/-- Outside the unit disc the clamped point is on the rim. -/
theorem norm_clampDisc {w : ℂ} (hw : 1 ≤ ‖w‖) : ‖(clampDisc w : ℂ)‖ = 1 := by
  show ‖(max 1 ‖w‖)⁻¹ • w‖ = 1
  rw [max_eq_right hw, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith)]

namespace DiscSystem

variable {X : Type} [TopologicalSpace X] (D : DiscSystem X)

/-- The band coordinates of the plane around an end. -/
def endCoord (i : Fin D.num) (b : Bool) (w : ℂ) : Fin D.num × Disc × ℝ :=
  (i, clampDisc w, height b * max 1 ‖w‖)

theorem band_endCoord_mem_core (i : Fin D.num) (b : Bool) (w : ℂ) :
    D.band (D.endCoord i b w) ∈ D.core := by
  refine D.band_mem_core_iff.2 ?_
  show 1 ≤ |height b * max 1 ‖w‖|
  rw [abs_mul, abs_height, one_mul]
  exact (le_max_left _ _).trans (le_abs_self _)

variable (hX : IsTopologicalManifoldWithBoundary 3 X)

include hX in
theorem band_endCoord_mem_boundary (i : Fin D.num) (b : Bool) (w : ℂ) :
    (⟨D.band (D.endCoord i b w), D.band_endCoord_mem_core i b w⟩ : D.core) ∈
      manifoldBoundary 3 D.core := by
  refine (D.mem_manifoldBoundary_core_iff hX).2 ?_
  rcases le_or_gt ‖w‖ 1 with h | h
  · refine Or.inr ⟨_, ?_, rfl⟩
    show |height b * max 1 ‖w‖| = 1
    rw [max_eq_left h, mul_one, abs_height]
  · exact Or.inl ((D.band_mem_boundary _).2 (norm_clampDisc h.le))

/-- **The plane around an end**: the end, and beyond it the band of its rim. -/
def endPlane (i : Fin D.num) (b : Bool) (w : ℂ) : manifoldBoundary 3 D.core :=
  ⟨⟨D.band (D.endCoord i b w), D.band_endCoord_mem_core i b w⟩,
    D.band_endCoord_mem_boundary hX i b w⟩

theorem continuous_endPlane (i : Fin D.num) (b : Bool) : Continuous (D.endPlane hX i b) :=
  ((D.isOpenEmbedding.continuous.comp (continuous_const.prodMk (continuous_clampDisc.prodMk
    (continuous_const.mul (continuous_const.max continuous_norm))))).subtype_mk _).subtype_mk _

/-- The plane around an end is what the boundary of the core has in that half of the band. -/
theorem range_endPlane (i : Fin D.num) (b : Bool) :
    range (D.endPlane hX i b) = {x : manifoldBoundary 3 D.core | ((x : D.core) : X) ∈
      D.band '' {p | p.1 = i ∧ 0 < height b * p.2.2}} := by
  have hsq : height b * height b = 1 := by cases b <;> simp [height]
  ext x
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨D.endCoord i b w, ⟨rfl, ?_⟩, rfl⟩
    show 0 < height b * (height b * max 1 ‖w‖)
    rw [← mul_assoc, hsq, one_mul]
    positivity
  · rintro ⟨⟨j, z, t⟩, ⟨rfl : j = i, ht⟩, hp⟩
    simp only at ht hp
    have habs : |t| = height b * t := by
      rw [← abs_of_pos ht, abs_mul, abs_height, one_mul]
    have hte : t = height b * |t| := by rw [habs, ← mul_assoc, hsq, one_mul]
    have h1 : 1 ≤ |t| := D.band_mem_core_iff.1 (hp ▸ (x : D.core).2)
    have hmax : max 1 ‖|t| • (z : ℂ)‖ = |t| := by
      rw [norm_smul, Real.norm_of_nonneg (abs_nonneg t)]
      rcases (D.mem_manifoldBoundary_core_iff hX).1 x.2 with hb | ⟨q, hq, hqe⟩
      · rw [← hp] at hb
        have hn : ‖(z : ℂ)‖ = 1 := (D.band_mem_boundary _).1 hb
        rw [hn, mul_one, max_eq_right h1]
      · have hone : |t| = 1 := by rwa [D.isOpenEmbedding.injective (hqe.trans hp.symm)] at hq
        rw [hone, one_mul, max_eq_left (mem_closedBall_zero_iff.1 z.2)]
    refine ⟨|t| • (z : ℂ), Subtype.ext (Subtype.ext ?_)⟩
    show D.band (D.endCoord j b (|t| • (z : ℂ))) = _
    rw [← hp]
    refine congrArg D.band (Prod.ext rfl (Prod.ext (Subtype.ext ?_) ?_))
    · show (max 1 ‖|t| • (z : ℂ)‖)⁻¹ • |t| • (z : ℂ) = z
      rw [hmax, inv_smul_smul₀ (by linarith)]
    · show height b * max 1 ‖|t| • (z : ℂ)‖ = t
      rw [hmax, ← hte]

/-- The plane around an end is an open embedding into the boundary of the core. -/
theorem isOpenEmbedding_endPlane (i : Fin D.num) (b : Bool) :
    IsOpenEmbedding (D.endPlane hX i b) := by
  refine ⟨?_, ?_⟩
  · refine IsEmbedding.of_comp (D.continuous_endPlane hX i b)
      (continuous_subtype_val.comp continuous_subtype_val) ?_
    refine D.isOpenEmbedding.isEmbedding.comp (IsEmbedding.of_comp
      (continuous_const.prodMk (continuous_clampDisc.prodMk
        (continuous_const.mul (continuous_const.max continuous_norm))))
      (g := fun p : Fin D.num × Disc × ℝ => |p.2.2| • (p.2.1 : ℂ)) (by fun_prop) ?_)
    convert IsEmbedding.id (X := ℂ) using 1
    funext w
    show |height b * max 1 ‖w‖| • (clampDisc w : ℂ) = w
    rw [abs_mul, abs_height, one_mul, abs_of_pos (by positivity), smul_clampDisc]
  · rw [D.range_endPlane hX i b]
    exact (D.isOpenEmbedding.isOpenMap _ ((isOpen_discrete {i}).preimage continuous_fst |>.inter
      (isOpen_Ioi.preimage (f := fun p : Fin D.num × Disc × ℝ => height b * p.2.2)
        (by fun_prop)))).preimage (continuous_subtype_val.comp continuous_subtype_val)

end DiscSystem

end LowDimensionalTopology

end
