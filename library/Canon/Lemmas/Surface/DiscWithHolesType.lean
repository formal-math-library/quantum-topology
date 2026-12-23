/-
The type of the disc with holes of a handlebody.
-/
import Canon.Lemmas.Skein.DiscHolesType
import Canon.Lemmas.Surface.InteriorType
import Canon.Lemmas.Surface.PlanarSubset
import Canon.Manifold3.Handlebody

/-!
# The type of a disc with holes

The disc with `g` holes of `Manifold3.handlebody` is a compact surface of genus zero with `g + 1`
boundary circles, and its interior is a sphere less `g + 1` points.

## Main results

* `Checks.Handlebody.isOfType_discWithHoles`, `Checks.Handlebody.isOfType_interior_discWithHoles`.
-/

open Manifold3 Metric Set Surface Topology

namespace Checks.Handlebody

/-- The disc with `g` holes of `Manifold3.handlebody` is a compact surface of genus zero with
`g + 1` boundary circles. -/
theorem isOfType_discWithHoles (g : ℕ) : IsOfType (discWithHoles g) 0 (g + 1) 0 := by
  have hg : (0 : ℝ) < g + 1 := by positivity
  let φ : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) := (Homeomorph.smulOfNeZero ((g : ℝ) + 1)⁻¹
    (inv_ne_zero hg.ne')).trans Complex.orthonormalBasisOneI.repr.toHomeomorph
  have hφ : ∀ z w : ℂ, dist (φ z) (φ w) = ‖z - w‖ / (g + 1) := fun z w => by
    change dist (Complex.orthonormalBasisOneI.repr _) (Complex.orthonormalBasisOneI.repr _) = _
    rw [LinearIsometryEquiv.dist_map, dist_eq_norm]
    change ‖((g : ℝ) + 1)⁻¹ • z - ((g : ℝ) + 1)⁻¹ • w‖ = _
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_pos.2 hg).le, inv_mul_eq_div]
  have h0 : φ 0 = 0 := by
    change Complex.orthonormalBasisOneI.repr (((g : ℝ) + 1)⁻¹ • (0 : ℂ)) = 0
    rw [smul_zero, map_zero]
  have hT := isOfType_closedBall_diff_balls (fun i : Fin g => φ (i : ℕ))
    (fun _ => 1 / 4 / ((g : ℝ) + 1)) (fun _ => by positivity) (fun i x hx => ?_) fun i j hij => ?_
  · have hmem : ∀ z, z ∈ discWithHoles g ↔
        φ z ∈ closedBall 0 1 \ ⋃ i : Fin g, ball (φ (i : ℕ)) (1 / 4 / ((g : ℝ) + 1)) := fun z => by
      simp only [discWithHoles, mem_ofPred_eq, mem_sdiff, mem_closedBall, mem_iUnion, mem_ball,
        not_exists, not_lt]
      rw [← h0, hφ, sub_zero, div_le_one hg]
      refine and_congr_right fun _ => ⟨fun h i => ?_, fun h k hk => ?_⟩
      · rw [hφ]
        gcongr
        exact h i i.2
      · have h1 := h ⟨k, hk⟩
        rw [hφ] at h1
        exact (div_le_div_iff_of_pos_right hg).1 h1
    exact hT.of_homeomorph (φ.subtype hmem).symm
  · have hi : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.2
    rw [mem_closedBall] at hx
    rw [mem_ball, ← h0]
    have h1 : dist (φ (i : ℕ)) (φ 0) = (i : ℕ) / ((g : ℝ) + 1) := by
      rw [hφ, sub_zero, Complex.norm_natCast]
    calc dist x (φ 0) ≤ dist x (φ (i : ℕ)) + dist (φ (i : ℕ)) (φ 0) := dist_triangle _ _ _
      _ ≤ 1 / 4 / ((g : ℝ) + 1) + (i : ℕ) / ((g : ℝ) + 1) := by rw [h1]; gcongr
      _ < 1 := by
        rw [← add_div, div_lt_one hg]
        linarith
  · refine closedBall_disjoint_closedBall ?_
    have h1 : (1 : ℝ) ≤ ‖(((i : ℕ) : ℂ) - (j : ℕ))‖ := by
      have h2 : ((i : ℕ) : ℤ) - (j : ℕ) ≠ 0 := sub_ne_zero.2 fun h =>
        hij (Fin.ext (by exact_mod_cast h))
      have h3 : (((i : ℕ) : ℂ) - (j : ℕ)) = (((i : ℕ) : ℤ) - (j : ℕ) : ℤ) := by push_cast; rfl
      rw [h3, Complex.norm_intCast]
      exact_mod_cast Int.one_le_abs h2
    rw [hφ, ← add_div]
    gcongr
    linarith

/-- The open disc with `g` holes is a sphere less `g + 1` points. -/
theorem isOfType_interior_discWithHoles (g : ℕ) :
    IsOfType (interior (discWithHoles g)) 0 0 (g + 1) := by
  have h := (isOfType_discWithHoles g).setOf_isPlanarAt
  rw [Nat.add_zero] at h
  rw [← image_isPlanarAt_eq_interior fun z _ => isPlanarAt_complex z]
  exact h.of_homeomorph (IsEmbedding.subtypeVal.homeomorphImage _)

end Checks.Handlebody
