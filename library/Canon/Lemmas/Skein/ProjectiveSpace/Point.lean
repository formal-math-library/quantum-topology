/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.ProjectiveSpace.Model

/-!
# Points of real projective three-space and of the projective plane

The calculus of the maps of `Canon/Lemmas/Skein/ProjectiveSpace/Model.lean`: the point
`Skein.RP3.point v` of projective space on the line of a vector `v` of `ℝ⁴`, the point
`Skein.RP3.planePoint v` of the projective plane on the line of a vector of `ℝ³`, the projection
`Skein.RP3.proj` and its section `Skein.RP3.sect`.

## Main results

* `Skein.RP3.coe_unitize`, `Skein.RP3.unitize_coe`, `Skein.RP3.point_coe`: the unit vector on the
  ray of a nonzero vector, and the point of a unit vector.
* `Skein.RP3.point_smul`, `Skein.RP3.point_eq_point_iff`: two nonzero vectors have the same point
  exactly if they are proportional.
* `Skein.RP3.point_lift`, `Skein.RP3.exists_point_eq`: every point of projective space is the
  point of a unit vector.
* `Skein.RP3.point_eq_basePoint_iff`: the point `[0, 0, 0, 1]`.
* `Skein.RP3.contMDiff_unitize_comp`, `Skein.RP3.contMDiff_point_comp`: the point of a smooth
  nowhere vanishing family of vectors depends smoothly on the parameter.
* `Skein.RP3.planePoint_smul`, `Skein.RP3.planePoint_eq_planePoint_iff`,
  `Skein.RP3.planePoint_planeRep`: the same for the projective plane.
* `Skein.RP3.proj_mk`: the projection of the point `[v]` is `[v₀, v₁, v₂]`;
  `Skein.RP3.proj_sect`: the section is a section.
-/

open Metric Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein.RP3

attribute [local instance] Quaternion.fact_finrank_euclideanSpace_four

/-! ### Unit vectors -/

/-- The unit vector on the ray of a nonzero vector. -/
theorem coe_unitize {v : EuclideanSpace ℝ (Fin 4)} (hv : v ≠ 0) :
    (unitize v : EuclideanSpace ℝ (Fin 4)) = ‖v‖⁻¹ • v := by
  unfold unitize
  rw [dif_neg hv]

/-- A vector of the unit sphere is not zero. -/
theorem coe_sphere_ne_zero (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (x : EuclideanSpace ℝ (Fin 4)) ≠ 0 :=
  ne_zero_of_mem_unit_sphere x

/-- The unit vector on the ray of a unit vector is the vector. -/
theorem unitize_coe (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    unitize (x : EuclideanSpace ℝ (Fin 4)) = x := by
  apply Subtype.ext
  rw [coe_unitize (coe_sphere_ne_zero x), mem_sphere_zero_iff_norm.1 x.2, inv_one, one_smul]

/-- A positive multiple of a nonzero vector lies on the same ray. -/
theorem unitize_smul_of_pos {c : ℝ} (hc : 0 < c) {v : EuclideanSpace ℝ (Fin 4)} (hv : v ≠ 0) :
    unitize (c • v) = unitize v := by
  apply Subtype.ext
  rw [coe_unitize (smul_ne_zero hc.ne' hv), coe_unitize hv, norm_smul, Real.norm_of_nonneg hc.le,
    smul_smul, mul_inv, mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

/-- The opposite of a nonzero vector lies on the opposite ray. -/
theorem unitize_neg {v : EuclideanSpace ℝ (Fin 4)} (hv : v ≠ 0) : unitize (-v) = -unitize v := by
  apply Subtype.ext
  rw [coe_neg_sphere, coe_unitize (neg_ne_zero.2 hv), coe_unitize hv, norm_neg, smul_neg]

/-! ### Points of projective space -/

/-- The point of a unit vector is its image under the projection of the sphere. -/
theorem point_coe (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    point (x : EuclideanSpace ℝ (Fin 4)) = Manifold3.projectiveCover x := by
  unfold point
  rw [unitize_coe]

/-- The opposite vector has the same point. -/
theorem point_neg (v : EuclideanSpace ℝ (Fin 4)) : point (-v) = point v := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [neg_zero]
  · unfold point
    rw [unitize_neg hv, Manifold3.projectiveCover_neg]

/-- A nonzero multiple of a vector has the same point. -/
theorem point_smul {c : ℝ} (hc : c ≠ 0) (v : EuclideanSpace ℝ (Fin 4)) :
    point (c • v) = point v := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [smul_zero]
  · rcases lt_or_gt_of_ne hc with hc' | hc'
    · have h : c • v = -((-c) • v) := by rw [neg_smul, neg_neg]
      rw [h, point_neg]
      unfold point
      rw [unitize_smul_of_pos (neg_pos.2 hc') hv]
    · unfold point
      rw [unitize_smul_of_pos hc' hv]

/-- Two nonzero vectors have the same point exactly if they are proportional. -/
theorem point_eq_point_iff {v w : EuclideanSpace ℝ (Fin 4)} (hv : v ≠ 0) (hw : w ≠ 0) :
    point v = point w ↔ ∃ c : ℝ, c ≠ 0 ∧ w = c • v := by
  constructor
  · intro h
    have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
    have hw' : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
    have hw1 : w = ‖w‖ • (‖w‖⁻¹ • w) := by
      rw [smul_smul, mul_inv_cancel₀ hw', one_smul]
    rcases Manifold3.projectiveCover_eq_iff.1 h with h1 | h1
    · have e1 : ‖w‖⁻¹ • w = ‖v‖⁻¹ • v := by
        rw [← coe_unitize hw, ← coe_unitize hv, h1]
      refine ⟨‖w‖ * ‖v‖⁻¹, mul_ne_zero hw' (inv_ne_zero hv'), ?_⟩
      rw [← smul_smul, ← e1]
      exact hw1
    · have e1 : ‖w‖⁻¹ • w = -(‖v‖⁻¹ • v) := by
        rw [← coe_unitize hw, ← coe_unitize hv, h1, coe_neg_sphere]
      refine ⟨-(‖w‖ * ‖v‖⁻¹), neg_ne_zero.2 (mul_ne_zero hw' (inv_ne_zero hv')), ?_⟩
      rw [neg_smul, ← smul_smul, ← smul_neg, ← e1]
      exact hw1
  · rintro ⟨c, hc, rfl⟩
    exact (point_smul hc v).symm

/-- Every point of projective space is the point of its chosen unit vector. -/
theorem point_lift (y : Space) : point (lift y : EuclideanSpace ℝ (Fin 4)) = y := by
  rw [point_coe]
  exact Function.surjInv_eq Manifold3.projectiveCover_surjective y

/-- Every point of projective space is the point of a unit vector. -/
theorem exists_point_eq (y : Space) :
    ∃ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, point (x : EuclideanSpace ℝ (Fin 4)) = y :=
  ⟨lift y, point_lift y⟩

/-- The point of a nonzero vector is the point `[0, 0, 0, 1]` exactly if its first three
coordinates vanish. -/
theorem point_eq_basePoint_iff {v : EuclideanSpace ℝ (Fin 4)} (hv : v ≠ 0) :
    point v = basePoint ↔ v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 := by
  have h3 : (EuclideanSpace.single 3 1 : EuclideanSpace ℝ (Fin 4)) ≠ 0 := by
    intro h0
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) h0
    simp at this
  unfold basePoint
  rw [point_eq_point_iff hv h3]
  constructor
  · rintro ⟨c, hc, h⟩
    have h0 : c * v 0 = 0 := by
      simpa using (congrArg (fun u : EuclideanSpace ℝ (Fin 4) => u 0) h).symm
    have h1 : c * v 1 = 0 := by
      simpa using (congrArg (fun u : EuclideanSpace ℝ (Fin 4) => u 1) h).symm
    have h2 : c * v 2 = 0 := by
      simpa using (congrArg (fun u : EuclideanSpace ℝ (Fin 4) => u 2) h).symm
    exact ⟨(mul_eq_zero.1 h0).resolve_left hc, (mul_eq_zero.1 h1).resolve_left hc,
      (mul_eq_zero.1 h2).resolve_left hc⟩
  · rintro ⟨h0, h1, h2⟩
    have hv3 : v 3 ≠ 0 := by
      intro h3'
      apply hv
      ext i
      fin_cases i <;> simp [h0, h1, h2, h3']
    refine ⟨(v 3)⁻¹, inv_ne_zero hv3, ?_⟩
    ext i
    fin_cases i <;> simp [h0, h1, h2, hv3]

/-! ### Smoothness -/

section Smooth

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold J ∞ N]

/-- The unit vector on the ray of a smooth nowhere vanishing family of vectors depends smoothly
on the parameter. -/
theorem contMDiff_unitize_comp {f : N → EuclideanSpace ℝ (Fin 4)}
    (hf : ContMDiff J 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ f) (h0 : ∀ x, f x ≠ 0) :
    ContMDiff J (𝓡 3) ∞ fun x => unitize (f x) := by
  have h1 : ContMDiff J 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ fun x => ‖f x‖⁻¹ • f x := by
    intro x
    have hg : ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 4) => ‖v‖⁻¹ • v) (f x) :=
      ((contDiffAt_norm ℝ (h0 x)).inv (norm_ne_zero_iff.2 (h0 x))).smul contDiffAt_id
    exact hg.contMDiffAt.comp x (hf x)
  have h2 : ∀ x, ‖f x‖⁻¹ • f x ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun x => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (h0 x))]
  have h3 := h1.codRestrict_sphere (n := 3) h2
  have h4 : (fun x => unitize (f x)) = Set.codRestrict _ _ h2 := by
    funext x
    exact Subtype.ext (coe_unitize (h0 x))
  rw [h4]
  exact h3

/-- The point of a smooth nowhere vanishing family of vectors depends smoothly on the
parameter. -/
theorem contMDiff_point_comp {f : N → EuclideanSpace ℝ (Fin 4)}
    (hf : ContMDiff J 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ f) (h0 : ∀ x, f x ≠ 0) :
    ContMDiff J (𝓡 3) ∞ fun x => point (f x) :=
  (Manifold3.contMDiff_projectiveCover.of_le le_top).comp (contMDiff_unitize_comp hf h0)

end Smooth

/-! ### Points of the projective plane -/

/-- The point of the projective plane on the line of a nonzero vector. -/
theorem planePoint_of_ne_zero {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    planePoint v = Projectivization.mk ℝ v hv := by
  unfold planePoint
  exact dif_neg hv

/-- Two nonzero vectors of `ℝ³` have the same point of the projective plane exactly if they are
proportional. -/
theorem planePoint_eq_planePoint_iff {v w : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0)
    (hw : w ≠ 0) : planePoint v = planePoint w ↔ ∃ c : ℝ, c ≠ 0 ∧ w = c • v := by
  rw [planePoint_of_ne_zero hv, planePoint_of_ne_zero hw]
  refine (Projectivization.mk_eq_mk_iff' ℝ v w hv hw).trans ⟨?_, ?_⟩
  · rintro ⟨a, rfl⟩
    have ha : a ≠ 0 := by
      rintro rfl
      exact hv (zero_smul ℝ w)
    exact ⟨a⁻¹, inv_ne_zero ha, by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c⁻¹, by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]⟩

/-- A nonzero multiple of a nonzero vector of `ℝ³` has the same point of the projective
plane. -/
theorem planePoint_smul {c : ℝ} (hc : c ≠ 0) {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    planePoint (c • v) = planePoint v :=
  ((planePoint_eq_planePoint_iff hv (smul_ne_zero hc hv)).2 ⟨c, hc, rfl⟩).symm

/-- The chosen vector on a line of the projective plane is not zero. -/
theorem planeRep_ne_zero (l : Plane) : planeRep l ≠ 0 :=
  Projectivization.rep_nonzero _

/-- A line of the projective plane is the point of its chosen vector. -/
theorem planePoint_planeRep (l : Plane) : planePoint (planeRep l) = l := by
  rw [planePoint_of_ne_zero (planeRep_ne_zero l)]
  exact Projectivization.mk_rep _

/-! ### The projection and its section -/

/-- The projection of the point `[v]` of the punctured projective space is the point
`[v₀, v₁, v₂]` of the projective plane. -/
theorem proj_mk {v : EuclideanSpace ℝ (Fin 4)} (h : point v ≠ basePoint)
    (hv : ¬(v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0)) :
    proj ⟨point v, h⟩ = planePoint !₂[v 0, v 1, v 2] := by
  have hv0 : v ≠ 0 := by
    rintro rfl
    exact hv ⟨rfl, rfl, rfl⟩
  have hu : (!₂[v 0, v 1, v 2] : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
    intro h0
    refine hv ⟨?_, ?_, ?_⟩
    · simpa using congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 0) h0
    · simpa using congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 1) h0
    · simpa using congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 2) h0
  obtain ⟨c, hc, hcv⟩ := (point_eq_point_iff hv0 (coe_sphere_ne_zero (lift (point v)))).1
    (point_lift (point v)).symm
  have hl : (!₂[(lift (point v) : EuclideanSpace ℝ (Fin 4)) 0,
      (lift (point v) : EuclideanSpace ℝ (Fin 4)) 1,
      (lift (point v) : EuclideanSpace ℝ (Fin 4)) 2] : EuclideanSpace ℝ (Fin 3)) =
      c • !₂[v 0, v 1, v 2] := by
    rw [hcv]
    ext i
    fin_cases i <;> simp
  change planePoint _ = _
  rw [hl, planePoint_smul hc hu]

/-- The section of the projection onto the projective plane is a section. -/
theorem proj_sect (l : Plane) : proj (sect l) = l := by
  have hrep := planeRep_ne_zero l
  have h3 : ¬((!₂[planeRep l 0, planeRep l 1, planeRep l 2, 0] : EuclideanSpace ℝ (Fin 4)) 0 = 0 ∧
      (!₂[planeRep l 0, planeRep l 1, planeRep l 2, 0] : EuclideanSpace ℝ (Fin 4)) 1 = 0 ∧
      (!₂[planeRep l 0, planeRep l 1, planeRep l 2, 0] : EuclideanSpace ℝ (Fin 4)) 2 = 0) := by
    rintro ⟨h0, h1, h2⟩
    apply hrep
    ext i
    fin_cases i
    · simpa using h0
    · simpa using h1
    · simpa using h2
  have h := proj_mk (v := !₂[planeRep l 0, planeRep l 1, planeRep l 2, 0])
    (point_ne_basePoint (by simp)) h3
  have hu : (!₂[(!₂[planeRep l 0, planeRep l 1, planeRep l 2, 0] : EuclideanSpace ℝ (Fin 4)) 0,
      (!₂[planeRep l 0, planeRep l 1, planeRep l 2, 0] : EuclideanSpace ℝ (Fin 4)) 1,
      (!₂[planeRep l 0, planeRep l 1, planeRep l 2, 0] : EuclideanSpace ℝ (Fin 4)) 2] :
      EuclideanSpace ℝ (Fin 3)) = planeRep l := by
    ext i
    fin_cases i <;> simp
  rw [hu, planePoint_planeRep] at h
  exact h

end Skein.RP3
