/-
The cone on the edges of a tetrahedron, the model of the singular vertices of foams.
-/
import Canon.Lemmas.FurtherNotions.FoamSeams.TetrahedralPoints

/-!
# The cone on the edges of a tetrahedron

The rays from an inner point of a tetrahedron through its edges form a cone.  In linear coordinates
it is the same for all tetrahedra, so a set that looks like the cone of one of them at some point
looks like the cone of each there.

## Main results

* `Supplements.FoamVertices.exists_simplex_hasLocalModel_iff`: the local model of some tetrahedron
  is that of the regular one.
-/

open Set InstantonWeb FurtherNotions.FoamSeams
open FoamBifolds (tetrahedralCone)

namespace Supplements.FoamVertices

variable {T : Affine.Simplex ℝ Space 3} {X : Set SpaceTime} {q : SpaceTime}

/-- The inner points of a tetrahedron in space are the inner points of the convex hull of its
corners. -/
theorem interior_eq (T : Affine.Simplex ℝ Space 3) :
    T.interior = interior (convexHull ℝ (range T.points)) := by
  let b : AffineBasis (Fin 4) ℝ Space := ⟨T.points, T.independent,
    T.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp)⟩
  change _ = interior (convexHull ℝ (range b))
  rw [b.interior_convexHull]
  ext x
  constructor
  · rintro ⟨w, hw, h, rfl⟩ i
    exact b.coord_apply_combination_of_mem (Finset.mem_univ i) hw ▸ (h i).1
  · intro h
    have h1 := b.sum_coord_apply_eq_one x
    refine ⟨fun i => b.coord i x, h1, fun i => ⟨h i, ?_⟩, b.affineCombination_coord_eq_self x⟩
    obtain ⟨j, hj⟩ := exists_ne i
    rw [← h1]
    exact Finset.single_lt_sum hj (Finset.mem_univ i) (Finset.mem_univ j) (h j)
      fun k _ _ => (h k).le

/-- An inner point of a tetrahedron lies on no edge. -/
theorem notMem_segment_of_mem_interior {p : Space} (hp : p ∈ T.interior) (i j : Fin 4) :
    p ∉ segment ℝ (T.points i) (T.points j) := by
  rintro ⟨a, b, -, -, hab, rfl⟩
  obtain ⟨k, hk⟩ := (by decide : ∀ i j : Fin 4, ∃ k, k ≠ i ∧ k ≠ j) i j
  have hw : ∑ l, (Pi.single i a + Pi.single j b : Fin 4 → ℝ) l = 1 := by
    simp [Finset.sum_add_distrib, hab]
  have e : a • T.points i + b • T.points j =
      Finset.univ.affineCombination ℝ T.points (Pi.single i a + Pi.single j b) := by
    rw [Finset.univ.affineCombination_eq_linear_combination _ _ hw]
    simp [add_smul, Finset.sum_add_distrib, Pi.single_apply]
  rw [e, Affine.Simplex.affineCombination_mem_interior_iff hw] at hp
  simpa [hk.1, hk.2] using (hp k).1

/-- The rays through the edges of a tetrahedron about the origin consist of the non-negative
combinations of two corners. -/
theorem exists_sameRay_iff (h0 : 0 ∈ T.interior) (y : Space) :
    (∃ i j, ∃ x ∈ segment ℝ (T.points i) (T.points j), SameRay ℝ x y) ↔
      ∃ (i j : Fin 4) (s t : ℝ), 0 ≤ s ∧ 0 ≤ t ∧ y = s • T.points i + t • T.points j := by
  constructor
  · rintro ⟨i, j, x, hx, h⟩
    have hx0 : x ≠ 0 := fun e => notMem_segment_of_mem_interior h0 i j (e ▸ hx)
    obtain ⟨r, hr, rfl⟩ := h.exists_nonneg_left hx0
    obtain ⟨a, b, ha, hb, -, rfl⟩ := hx
    exact ⟨i, j, r * a, r * b, mul_nonneg hr ha, mul_nonneg hr hb, by simp [smul_smul]⟩
  · rintro ⟨i, j, s, t, hs, ht, rfl⟩
    rcases (add_nonneg hs ht).eq_or_lt with h | h
    · obtain ⟨rfl, rfl⟩ : s = 0 ∧ t = 0 := ⟨by linarith, by linarith⟩
      exact ⟨i, i, _, left_mem_segment ℝ _ _, by simp⟩
    · refine ⟨i, j, (s + t)⁻¹ • (s • T.points i + t • T.points j), ?_,
        SameRay.sameRay_pos_smul_left _ (inv_pos.2 h)⟩
      exact ⟨(s + t)⁻¹ * s, (s + t)⁻¹ * t, by positivity, by positivity, by
        rw [← mul_add, inv_mul_cancel₀ h.ne'], by simp [smul_smul]⟩

/-- **Any tetrahedron about the origin** gives the local model of the regular one. -/
theorem hasLocalModel_simplex_iff (h0 : 0 ∈ T.interior) :
    HasLocalModel X q
        {z | z.1 = 0 ∧ ∃ i j, ∃ x ∈ segment ℝ (T.points i) (T.points j), SameRay ℝ x z.2} ↔
      HasLocalModel X q tetrahedralCone := by
  simp_rw [exists_sameRay_iff h0]
  exact (hasLocalModel_tetrahedralCone_iff T.independent (interior_eq T ▸ h0)).symm

/-- There is a tetrahedron about the origin. -/
theorem exists_simplex : ∃ T : Affine.Simplex ℝ Space 3, 0 ∈ T.interior := by
  obtain ⟨b⟩ := AffineBasis.exists_affineBasis_of_finiteDimensional (k := ℝ) (P := Space)
    (ι := Fin 4) (by simp)
  let T : Affine.Simplex ℝ Space 3 := ⟨b, b.ind⟩
  have hT : Finset.univ.centroid ℝ b ∈ T.interior :=
    interior_eq T ▸ b.centroid_mem_interior_convexHull
  let f := AffineEquiv.constVAdd ℝ Space (-Finset.univ.centroid ℝ b)
  refine ⟨T.map f.toAffineMap f.injective, ?_⟩
  rw [T.interior_map f.injective]
  exact ⟨_, hT, neg_add_cancel _⟩

/-- **The singular vertices of a foam:** at a point a set looks like the cone on the edges of some
tetrahedron if and only if it looks like that of the regular one. -/
theorem exists_simplex_hasLocalModel_iff :
    (∃ T : Affine.Simplex ℝ Space 3, 0 ∈ T.interior ∧ HasLocalModel X q
        {z | z.1 = 0 ∧ ∃ i j, ∃ x ∈ segment ℝ (T.points i) (T.points j), SameRay ℝ x z.2}) ↔
      HasLocalModel X q tetrahedralCone :=
  ⟨fun ⟨_, h0, h⟩ => (hasLocalModel_simplex_iff h0).1 h,
    fun h => exists_simplex.imp fun _ h0 => ⟨h0, (hasLocalModel_simplex_iff h0).2 h⟩⟩

end Supplements.FoamVertices
