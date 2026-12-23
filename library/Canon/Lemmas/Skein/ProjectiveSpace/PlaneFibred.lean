/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.ProjectiveSpace.Point
import Canon.Lemmas.Skein.Fibred.Charts

/-!
# The punctured projective space is fibred over the projective plane

The projection `[x₀, x₁, x₂, x₃] ↦ [x₀, x₁, x₂]` of real projective three-space without the
point `[0, 0, 0, 1]` onto the projective plane is fibred in the sense of
`Skein.Fibred.IsFibred`: over the `j`-th affine chart `[u] ↦ (uₖ / uⱼ)` of the plane, the map
`(x, y, z) ↦ [u, z]`, with `u` the vector of `ℝ³` with the coordinate `1` at the place `j` and
the coordinates `x`, `y` at the other places, is a chart of the punctured projective space onto
the union of the fibres over the domain of the affine chart, in which the projection is the
vertical projection.

## Main definitions and results

* `Skein.RP3.planeChart j`: the `j`-th affine chart of the projective plane.
* `Skein.RP3.fibreVec j`, `Skein.RP3.fibreCoord j`, `Skein.RP3.fibreMap j`: the vector `(u, z)`,
  its inverse `v ↦ (vₖ / vⱼ, v₃ / vⱼ)`, and the chart `(x, y, z) ↦ [u, z]`.
* `Skein.RP3.contMDiff_fibreMap`, `Skein.RP3.injective_fibreMap`,
  `Skein.RP3.bijective_mfderiv_fibreMap`, `Skein.RP3.proj_fibreMap`,
  `Skein.RP3.mem_range_fibreMap`: the properties of the chart.
* `Skein.RP3.isFibred_proj`: the projection is fibred.
-/

open Metric Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.RP3

open FinRealProjectiveSpace

attribute [local instance] Quaternion.fact_finrank_euclideanSpace_four

/-! ### The affine charts of the projective plane -/

/-- The `j`-th affine chart `[u] ↦ (uₖ / uⱼ)` of the projective plane, a homeomorphism of the
open set `uⱼ ≠ 0` onto the plane. -/
def planeChart (j : Fin 3) : OpenPartialHomeomorph Plane (EuclideanSpace ℝ (Fin 2)) :=
  affineChart (n := 2) j

/-- The affine charts of the projective plane are onto the plane. -/
theorem planeChart_target (j : Fin 3) : (planeChart j).target = univ :=
  rfl

/-- The inverse of the `j`-th affine chart: `y ↦ [u]`, with `u` the vector with the coordinate
`1` at the place `j` and the coordinates of `y` at the other places. -/
theorem planeChart_symm_apply (j : Fin 3) (y : EuclideanSpace ℝ (Fin 2)) :
    (planeChart j).symm y = planePoint (affineLift j y) := by
  rw [planePoint_of_ne_zero (affineLift_ne_zero j y)]
  rfl

/-- The point `[u]` of the projective plane lies in the domain of the `j`-th affine chart
exactly if `uⱼ ≠ 0`. -/
theorem planePoint_mem_planeChart_source (j : Fin 3) {u : EuclideanSpace ℝ (Fin 3)}
    (hu : u ≠ 0) : planePoint u ∈ (planeChart j).source ↔ u j ≠ 0 := by
  rw [planePoint_of_ne_zero hu]
  exact mk_mem_affineDomain u hu

/-- Every point of the projective plane lies in the domain of an affine chart. -/
theorem exists_mem_planeChart_source (l : Plane) : ∃ j, l ∈ (planeChart j).source :=
  exists_mem_affineDomain (n := 2) l

/-! ### The vectors of the fibre charts -/

/-- The vector `(u, z)` of `ℝ⁴`, for the point `(x, y, z)` of `ℝ³`: `u` is the vector of `ℝ³`
with the coordinate `1` at the place `j` and the coordinates `x`, `y` at the other places. -/
def fibreVec (j : Fin 3) (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[affineLift j !₂[q 0, q 1] 0, affineLift j !₂[q 0, q 1] 1, affineLift j !₂[q 0, q 1] 2, q 2]

/-- The point `(vₖ / vⱼ, vₗ / vⱼ, v₃ / vⱼ)` of `ℝ³`, for a vector `v` of `ℝ⁴`, where `k < l`
are the two places of `{0, 1, 2}` other than `j`. -/
def fibreCoord (j : Fin 3) (v : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[v (j.succAbove 0).castSucc / v j.castSucc, v (j.succAbove 1).castSucc / v j.castSucc,
    v 3 / v j.castSucc]

/-- The first three coordinates of the vector `(u, z)` are those of `u`. -/
theorem fibreVec_castSucc (j : Fin 3) (q : EuclideanSpace ℝ (Fin 3)) (a : Fin 3) :
    fibreVec j q a.castSucc = affineLift j !₂[q 0, q 1] a := by
  fin_cases a <;> rfl

/-- The last coordinate of the vector `(u, z)` is `z`. -/
theorem fibreVec_three (j : Fin 3) (q : EuclideanSpace ℝ (Fin 3)) : fibreVec j q 3 = q 2 :=
  rfl

/-- The first three coordinates of the vector `(u, z)` do not all vanish. -/
theorem fibreVec_plane_ne_zero (j : Fin 3) (q : EuclideanSpace ℝ (Fin 3)) :
    ¬(fibreVec j q 0 = 0 ∧ fibreVec j q 1 = 0 ∧ fibreVec j q 2 = 0) := by
  rintro ⟨h0, h1, h2⟩
  apply affineLift_ne_zero j (!₂[q 0, q 1] : EuclideanSpace ℝ (Fin 2))
  ext a
  fin_cases a
  · exact h0
  · exact h1
  · exact h2

/-- The vector `(u, z)` is not zero. -/
theorem fibreVec_ne_zero (j : Fin 3) (q : EuclideanSpace ℝ (Fin 3)) : fibreVec j q ≠ 0 := by
  intro h
  refine fibreVec_plane_ne_zero j q ⟨?_, ?_, ?_⟩ <;> rw [h] <;> rfl

/-- The vector `(u, z)` depends smoothly on `(x, y, z)`. -/
theorem contDiff_fibreVec (j : Fin 3) : ContDiff ℝ ∞ (fibreVec j) := by
  refine contDiff_piLp' 2 fun k => ?_
  have hL : ∀ a : Fin 3, ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) =>
      affineLift j (!₂[q 0, q 1] : EuclideanSpace ℝ (Fin 2)) a := fun a =>
    (contDiff_affineLift_apply j a).comp planeCoordinates.contDiff
  fin_cases k
  · exact hL 0
  · exact hL 1
  · exact hL 2
  · exact contDiff_piLp_apply 2

/-- The coordinates of the vector `(u, z)` are `(x, y, z)`. -/
theorem fibreCoord_fibreVec (j : Fin 3) (q : EuclideanSpace ℝ (Fin 3)) :
    fibreCoord j (fibreVec j q) = q := by
  ext i
  fin_cases i
  · simp [fibreCoord, fibreVec_castSucc]
  · simp [fibreCoord, fibreVec_castSucc]
  · simp [fibreCoord, fibreVec_castSucc, fibreVec_three]

/-- The coordinates do not change when the vector is multiplied by a nonzero number. -/
theorem fibreCoord_smul (j : Fin 3) {c : ℝ} (hc : c ≠ 0) (v : EuclideanSpace ℝ (Fin 4)) :
    fibreCoord j (c • v) = fibreCoord j v := by
  ext i
  fin_cases i <;> simp [fibreCoord, mul_div_mul_left _ _ hc]

/-- A vector of `ℝ⁴` whose `j`-th coordinate does not vanish is proportional to the vector
`(u, z)` of its coordinates. -/
theorem fibreVec_fibreCoord (j : Fin 3) {v : EuclideanSpace ℝ (Fin 4)}
    (hv : v j.castSucc ≠ 0) : fibreVec j (fibreCoord j v) = (v j.castSucc)⁻¹ • v := by
  ext k
  induction k using Fin.lastCases with
  | last =>
    change fibreCoord j v 2 = _
    simp [fibreCoord, div_eq_inv_mul]
  | cast a =>
    rw [fibreVec_castSucc]
    rcases Fin.eq_self_or_eq_succAbove j a with rfl | ⟨i, rfl⟩
    · simp [inv_mul_cancel₀ hv]
    · fin_cases i <;> simp [fibreCoord, div_eq_inv_mul]

/-- The coordinates depend smoothly on the vector, where its `j`-th coordinate does not
vanish. -/
theorem contDiffAt_fibreCoord (j : Fin 3) {v : EuclideanSpace ℝ (Fin 4)}
    (hv : v j.castSucc ≠ 0) : ContDiffAt ℝ ∞ (fibreCoord j) v := by
  have hc : ∀ k : Fin 4, ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 4) => w k) v := fun k =>
    contDiffAt_piLp_apply 2
  refine contDiffAt_piLp' 2 fun i => ?_
  fin_cases i
  · exact (hc _).div (hc _) hv
  · exact (hc _).div (hc _) hv
  · exact (hc _).div (hc _) hv

/-! ### The fibre charts -/

/-- The chart `(x, y, z) ↦ [u, z]` of the punctured projective space over the `j`-th affine
chart of the projective plane. -/
def fibreMap (j : Fin 3) (q : EuclideanSpace ℝ (Fin 3)) : punctured :=
  ⟨point (fibreVec j q),
    fun h => fibreVec_plane_ne_zero j q ((point_eq_basePoint_iff (fibreVec_ne_zero j q)).1 h)⟩

/-- The fibre chart is smooth. -/
theorem contMDiff_fibreMap (j : Fin 3) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ (fibreMap j) :=
  (ContMDiff.subtypeVal_comp_iff punctured (fibreMap j)).1
    (contMDiff_point_comp (contDiff_fibreVec j).contMDiff (fibreVec_ne_zero j))

/-- The fibre chart is injective. -/
theorem injective_fibreMap (j : Fin 3) : Injective (fibreMap j) := by
  intro q q' h
  obtain ⟨c, hc, hcq⟩ := (point_eq_point_iff (fibreVec_ne_zero j q) (fibreVec_ne_zero j q')).1
    (congrArg Subtype.val h)
  rw [← fibreCoord_fibreVec j q, ← fibreCoord_fibreVec j q', hcq, fibreCoord_smul j hc]

/-- In the fibre chart the projection onto the projective plane is the vertical projection, read
in the `j`-th affine chart of the plane. -/
theorem proj_fibreMap (j : Fin 3) (q : EuclideanSpace ℝ (Fin 3)) :
    proj (fibreMap j q) = (planeChart j).symm !₂[q 0, q 1] := by
  have h : (!₂[fibreVec j q 0, fibreVec j q 1, fibreVec j q 2] : EuclideanSpace ℝ (Fin 3)) =
      affineLift j !₂[q 0, q 1] := by
    ext a
    fin_cases a <;> rfl
  rw [planeChart_symm_apply, ← h]
  exact proj_mk _ (fibreVec_plane_ne_zero j q)

/-- The fibre chart covers the fibres over the domain of the `j`-th affine chart of the plane. -/
theorem mem_range_fibreMap (j : Fin 3) {x : punctured} (hx : proj x ∈ (planeChart j).source) :
    x ∈ range (fibreMap j) := by
  set v : EuclideanSpace ℝ (Fin 4) := (lift x.1 : EuclideanSpace ℝ (Fin 4)) with hv
  have hv0 : v ≠ 0 := coe_sphere_ne_zero _
  have hpt : point v = x.1 := point_lift x.1
  have hbase : point v ≠ basePoint := hpt ▸ x.2
  have hpl : ¬(v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0) := fun h =>
    hbase ((point_eq_basePoint_iff hv0).2 h)
  have hu : (!₂[v 0, v 1, v 2] : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
    intro h0
    refine hpl ⟨?_, ?_, ?_⟩
    · simpa using congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 0) h0
    · simpa using congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 1) h0
    · simpa using congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 2) h0
  have hxv : x = ⟨point v, hbase⟩ := Subtype.ext hpt.symm
  rw [hxv, proj_mk hbase hpl, planePoint_mem_planeChart_source j hu] at hx
  have hj : v j.castSucc ≠ 0 := by
    fin_cases j <;> exact hx
  refine ⟨fibreCoord j v, ?_⟩
  rw [hxv]
  apply Subtype.ext
  change point (fibreVec j (fibreCoord j v)) = point v
  rw [fibreVec_fibreCoord j hj, point_smul (inv_ne_zero hj)]

/-- The differentials of the fibre chart are bijective. -/
theorem bijective_mfderiv_fibreMap (j : Fin 3) (q : EuclideanSpace ℝ (Fin 3)) :
    Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) (fibreMap j) q) := by
  -- the chart lifted to the sphere, and its left inverse
  set σ : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun q => unitize (fibreVec j q) with hσ_def
  have hσ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ σ :=
    contMDiff_unitize_comp (contDiff_fibreVec j).contMDiff (fibreVec_ne_zero j)
  have hσcoe : ∀ q, (σ q : EuclideanSpace ℝ (Fin 4)) = ‖fibreVec j q‖⁻¹ • fibreVec j q :=
    fun q => coe_unitize (fibreVec_ne_zero j q)
  have hnorm : ∀ q, ‖fibreVec j q‖⁻¹ ≠ 0 := fun q =>
    inv_ne_zero (norm_ne_zero_iff.2 (fibreVec_ne_zero j q))
  have hτσ : ∀ q, fibreCoord j (σ q : EuclideanSpace ℝ (Fin 4)) = q := fun q => by
    rw [hσcoe, fibreCoord_smul j (hnorm q), fibreCoord_fibreVec]
  have hσj : (σ q : EuclideanSpace ℝ (Fin 4)) j.castSucc ≠ 0 := by
    rw [hσcoe, PiLp.smul_apply, fibreVec_castSucc, affineLift_apply_same, smul_eq_mul, mul_one]
    exact hnorm q
  have hτ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        fibreCoord j (x : EuclideanSpace ℝ (Fin 4))) (σ q) :=
    ((contDiffAt_fibreCoord j hσj).contMDiffAt.comp (σ q)
      (contMDiff_coe_sphere (σ q))).mdifferentiableAt (by simp)
  have hσd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) σ q :=
    (hσ q).mdifferentiableAt (by simp)
  have h1 : Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) σ q) :=
    Fibred.bijective_mfderiv_of_leftInverse (I := 𝓡 3)
      (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) rfl hσd hτ hτσ
  -- the projection of the sphere
  have hpd : MDifferentiableAt (𝓡 3) (𝓡 3) Manifold3.projectiveCover (σ q) :=
    (Manifold3.contMDiff_projectiveCover (σ q)).mdifferentiableAt (by simp)
  have h2 : Bijective (mfderiv (𝓡 3) (𝓡 3) Manifold3.projectiveCover (σ q)) := by
    obtain ⟨A, hA, -⟩ := Manifold3.preserves_projectiveCover (σ q)
    have hA' : ⇑(mfderiv (𝓡 3) (𝓡 3) Manifold3.projectiveCover (σ q)) = ⇑A :=
      funext fun v => (hA v).symm
    rw [hA']
    exact A.bijective
  have h3 : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) (Manifold3.projectiveCover ∘ σ) q =
      (mfderiv (𝓡 3) (𝓡 3) Manifold3.projectiveCover (σ q)).comp
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) σ q) :=
    mfderiv_comp q hpd hσd
  -- the inclusion of the punctured projective space
  have hfd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) (fibreMap j) q :=
    (contMDiff_fibreMap j q).mdifferentiableAt (by simp)
  have hval : MDifferentiableAt (𝓡 3) (𝓡 3) (Subtype.val : punctured → Space) (fibreMap j q) :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have h4 := mfderiv_comp q hval hfd
  rw [Manifold.mfderiv_opens_subtype_val] at h4
  have h5 : (Subtype.val : punctured → Space) ∘ fibreMap j = Manifold3.projectiveCover ∘ σ :=
    rfl
  rw [h5, h3] at h4
  have h6 : ⇑(mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) (fibreMap j) q) =
      ⇑(mfderiv (𝓡 3) (𝓡 3) Manifold3.projectiveCover (σ q)) ∘
        ⇑(mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) σ q) := by
    funext v
    exact (DFunLike.congr_fun h4 v).symm
  rw [h6]
  exact h2.comp h1

/-! ### The projection is fibred -/

/-- **K-RP3, B1.**  The projection of the punctured projective space onto the projective plane
is fibred: over the domain of every affine chart of the plane there is a fibre chart. -/
theorem isFibred_proj : Fibred.IsFibred (modelOrientation.restrictOpens punctured) proj := by
  intro x _
  obtain ⟨j, hj⟩ := exists_mem_planeChart_source (proj x)
  obtain ⟨e', ψ', h, hsrc⟩ := Fibred.exists_isFibreChart
    (modelOrientation.restrictOpens punctured) finrank_euclideanSpace_fin (planeChart_target j)
    (contMDiff_fibreMap j) (bijective_mfderiv_fibreMap j) (injective_fibreMap j)
    (fun q => BoundarylessManifold.isInteriorPoint) (proj_fibreMap j)
    fun y _ hy => mem_range_fibreMap j hy
  exact ⟨e', ψ', h, hsrc ▸ hj⟩

end Skein.RP3
