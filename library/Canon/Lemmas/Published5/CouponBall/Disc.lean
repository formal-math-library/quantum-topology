/-
Discs of the sphere around the marked points of a standard sphere.
-/
import Canon.Lemmas.CGP.PlaneChart
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.Published5.CouponBall.Graph

/-!
# Discs around the marked points

The points of the sphere over a disc of the square around the place of a leg are a disc around the
marked point over this place; its boundary is a positive loop around the point.

## Main results

* `Published5.CouponModel.isPositiveLoopAround_direction`: the loop around a marked point.
-/

open CGP CGP.DecoratedSurface BordismB Set
open scoped Manifold ContDiff

noncomputable section

namespace Published5.CouponModel

variable (n k : ℕ)

/-- The disc of the sphere around the marked point of index `k`. -/
def disc (w : EuclideanSpace ℝ (Fin 2)) : (ClosedOrientedManifold.sphere 2).carrier :=
  planeChart (IsStandardSphere.scale n / 2) (w + !₂[1 + 2 * (k : ℝ), 0])

/-- The disc lies over a disc of the square. -/
theorem disc_eq_direction (w : EuclideanSpace ℝ (Fin 2)) :
    disc n k w = direction n (1 / 2 - w 1 / 2, place n k + w 0 / 2 / (n + 3)) := by
  refine Subtype.ext ?_
  change stereoVector _ _ = stereoVector _ _
  simp only [coordA, coordB, place, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 1
  · field_simp
    ring
  · ring

/-- The centre of the disc is the marked point. -/
theorem disc_zero : disc n k 0 = IsStandardSphere.point n k := by
  rw [disc_eq_direction, ← direction_place]
  simp

/-- The disc is smooth. -/
theorem contMDiff_disc : ContMDiff (𝓡 2) (𝓡 2) ∞ (disc n k) :=
  (contMDiff_planeChart _).comp
    (contMDiff_id.add (contMDiff_const (c := (!₂[1 + 2 * (k : ℝ), 0] : EuclideanSpace ℝ (Fin 2)))))

/-- The disc preserves the orientation. -/
theorem preserves_disc : (Manifold.Orientation.euclidean 2).Preserves
    (ClosedOrientedManifold.sphere 2).orientation (disc n k) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  intro w
  refine (Manifold.preservesAt_euclidean_sphereOrientation_iff 2
    ((contMDiff_disc n k).mdifferentiableAt (by simp))).2 ?_
  have h := (Manifold.preservesAt_euclidean_sphereOrientation_iff 2
    ((contMDiff_planeChart (IsStandardSphere.scale n / 2)).mdifferentiableAt (by simp))).1
    (preserves_planeChart (half_pos (IsStandardSphere.scale_pos n)).ne'
      (w + !₂[1 + 2 * (k : ℝ), 0]))
  have h1 : fderiv ℝ (fun y => ((disc n k y).1 : EuclideanSpace ℝ (Fin 3))) w =
      fderiv ℝ (fun y => ((planeChart (IsStandardSphere.scale n / 2) y).1 :
        EuclideanSpace ℝ (Fin 3))) (w + !₂[1 + 2 * (k : ℝ), 0]) :=
    fderiv_comp_add_right (f := fun y => ((planeChart (IsStandardSphere.scale n / 2) y).1 :
        EuclideanSpace ℝ (Fin 3))) _
  rw [h1]
  exact h

/-- Distinct points of the plane give distinct points of the disc. -/
theorem injective_disc : Function.Injective (disc n k) := by
  intro w w' h
  rw [disc_eq_direction, disc_eq_direction] at h
  obtain ⟨h1, h2⟩ := Prod.mk.inj (injective_direction n h)
  have h3 : w 0 / 2 / ((n : ℝ) + 3) = w' 0 / 2 / (n + 3) := add_left_cancel h2
  have h4 : w 0 = w' 0 := by
    have h5 : ((n : ℝ) + 3) ≠ 0 := by positivity
    field_simp at h3
    exact h3
  ext i
  fin_cases i
  · exact h4
  · show w 1 = w' 1
    linarith

/-- The disc is an open embedding of the plane. -/
theorem isOpenEmbedding_disc : Topology.IsOpenEmbedding (disc n k) :=
  .of_continuous_injective_isOpenMap (contMDiff_disc n k).continuous (injective_disc n k)
    ((preserves_disc n k).isLocalDiffeomorph (contMDiff_disc n k)).isOpenMap

/-- **A loop around a marked point**: the points of the sphere over a circle of the square around
the place of a leg. -/
theorem isPositiveLoopAround_direction {P : Set (ClosedOrientedManifold.sphere 2).carrier}
    (hP : ∀ x ∈ P, ∃ j, x = IsStandardSphere.point n j) (hk : IsStandardSphere.point n k ∈ P)
    {y : ↥Pᶜ} (γ : Path y y) (hγ : ∀ t : unitInterval, (γ t).1 =
      direction n (1 / 2 - Real.sin (2 * Real.pi * t) / 2,
        place n k + Real.cos (2 * Real.pi * t) / 2 / (n + 3))) :
    IsPositiveLoopAround (ClosedOrientedManifold.sphere 2) P (IsStandardSphere.point n k) γ := by
  refine ⟨disc n k, isOpenEmbedding_disc n k, contMDiff_disc n k, preserves_disc n k,
    disc_zero n k, ?_, fun t => ?_⟩
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨w, hw, rfl⟩, hwP⟩
      obtain ⟨j, hj⟩ := hP _ hwP
      have h1 : |w 0| ≤ 1 := (PiLp.norm_apply_le w 0).trans (mem_closedBall_zero_iff.1 hw)
      have h2 := hj
      rw [disc_eq_direction, ← direction_place] at h2
      have h3 : place n k + w 0 / 2 / (n + 3) = place n j :=
        congrArg Prod.snd (injective_direction n h2)
      have h4 : (k : ℝ) + w 0 / 2 = j := by
        have h5 : ((n : ℝ) + 3) ≠ 0 := by positivity
        simp only [place] at h3
        field_simp at h3
        linarith
      have h6 : |(j : ℝ) - k| < 1 := by
        rw [← h4, add_sub_cancel_left, abs_div, abs_two]
        linarith
      have h7 : (j : ℤ) - k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h6)
      obtain rfl : j = k := by omega
      exact hj
    · rintro _ rfl
      exact ⟨⟨0, by simp, disc_zero n k⟩, hk⟩
  · rw [hγ, disc_eq_direction]
    simp

end Published5.CouponModel
