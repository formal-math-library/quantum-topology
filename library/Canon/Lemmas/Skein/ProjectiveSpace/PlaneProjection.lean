/-
The projection of the punctured projective three-space onto the projective plane, and its
section, are smooth.
-/
import Canon.Lemmas.Skein.ProjectiveSpace.Cover
import Canon.Lemmas.Skein.ProjectiveSpace.Point
import Canon.Lemmas.Skein.Fibred.ZeroSection

/-!
# The projection of projective three-space onto the projective plane

The projection `Skein.RP3.proj : [x₀, x₁, x₂, x₃] ↦ [x₀, x₁, x₂]` of projective three-space
without the point `[0, 0, 0, 1]` onto the projective plane, and its section
`Skein.RP3.sect : [v] ↦ [v, 0]`, are smooth.

Near a point of the punctured space the projection is read through a local inverse of the
projection of the sphere: the first three coordinates of the local lift do not all vanish, and
in the affine chart of the projective plane at the image they are divided by one of them.  The
section is read in the affine charts of the projective plane, where it is the point of the
nowhere vanishing vector `(y₀, …, 1, …, y₁, 0)`.

## Main definitions and statements

* `Skein.RP3.planeDiffeo`: the identity of the projective plane, as a diffeomorphism from the
  plane charted over `ℝ²` onto the plane charted over the half-plane.
* `Skein.RP3.contMDiff_proj`, `Skein.RP3.contMDiff_sect`: the projection and the section are
  smooth.
* `Skein.RP3.isSectioned_proj_sect`: they form a smooth map with a smooth section.
-/

open Metric Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.RP3

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four

/-! ### Coordinates -/

/-- The first three coordinates of a vector of `ℝ⁴`. -/
private def firstThree (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[x 0, x 1, x 2]

/-- The vector `(v, 0)` of `ℝ⁴` over a vector `v` of `ℝ³`. -/
private def withZero (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[v 0, v 1, v 2, 0]

/-- The first three coordinates of the vector `(v, 0)` are those of `v`. -/
private theorem firstThree_withZero (v : EuclideanSpace ℝ (Fin 3)) :
    firstThree (withZero v) = v := by
  ext i
  fin_cases i <;> simp [firstThree, withZero]

/-- The vector over `c • v` is `c` times the vector over `v`. -/
private theorem withZero_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    withZero (c • v) = c • withZero v := by
  ext i
  fin_cases i <;> simp [withZero]

/-- The vector `(v, 0)` over a nonzero vector `v` is not zero. -/
private theorem withZero_ne_zero {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    withZero v ≠ 0 := by
  intro h
  apply hv
  rw [← firstThree_withZero v, h]
  ext i
  fin_cases i <;> simp [firstThree]

/-- The last coordinate of the vector `(v, 0)` is zero. -/
private theorem withZero_apply_three (v : EuclideanSpace ℝ (Fin 3)) : withZero v 3 = 0 := by
  simp [withZero]

/-- Taking the first three coordinates of a vector of `ℝ⁴` is smooth. -/
private theorem contDiff_firstThree : ContDiff ℝ ∞ firstThree := by
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i <;> simp [firstThree] <;> exact contDiff_piLp_apply 2

/-- The map `v ↦ (v, 0)` from `ℝ³` to `ℝ⁴` is smooth. -/
private theorem contDiff_withZero : ContDiff ℝ ∞ withZero := by
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i <;> simp [withZero] <;> first | exact contDiff_piLp_apply 2 | exact contDiff_const

/-- The affine coordinates `(v_{σ i} / vⱼ)ᵢ` of a vector of `ℝ³`, for the affine chart `j` of the
projective plane. -/
private def affineVec (j : Fin 3) (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i => v (j.succAbove i) / v j

/-- The affine coordinates are smooth where the coordinate `j` does not vanish. -/
private theorem contDiffAt_affineVec {j : Fin 3} {v : EuclideanSpace ℝ (Fin 3)} (hj : v j ≠ 0) :
    ContDiffAt ℝ ∞ (affineVec j) v :=
  (FinRealProjectiveSpace.contDiffOn_affineCoord_mk j).contDiffAt
    ((isOpen_ne_fun (PiLp.continuous_apply 2 _ j) continuous_const).mem_nhds hj)

/-! ### The projective plane over the plane and over the half-plane -/

/-- The identity of the projective plane, as a diffeomorphism of the projective plane charted
over `ℝ²` onto the projective plane charted over the half-plane. -/
def planeDiffeo : FinRealProjectiveSpace 2 ≃ₘ^∞⟮𝓡 2, 𝓡∂ 2⟯ Plane :=
  Manifold.OverHalfSpace.diffeomorph 2 (FinRealProjectiveSpace 2) ∞

/-- The diffeomorphism `planeDiffeo` is the identity. -/
theorem planeDiffeo_apply (l : FinRealProjectiveSpace 2) : planeDiffeo l = l := rfl

/-- The inverse of the diffeomorphism `planeDiffeo` is the identity. -/
theorem planeDiffeo_symm_apply (l : Plane) : planeDiffeo.symm l = l := rfl

/-- The inverse of an affine chart of the projective plane is smooth. -/
private theorem contMDiff_affineInv (j : Fin 3) :
    ContMDiff (𝓡 2) (𝓡 2) ∞ (FinRealProjectiveSpace.affineInv (n := 2) j) := by
  have hmem : FinRealProjectiveSpace.affineChart (n := 2) j ∈
      IsManifold.maximalAtlas (𝓡 2) ∞ (FinRealProjectiveSpace 2) :=
    IsManifold.subset_maximalAtlas (mem_range_self j)
  exact contMDiffOn_univ.1 (contMDiffOn_symm_of_mem_maximalAtlas hmem)

/-- The point of the projective plane on the line of a vector whose coordinate `j` does not
vanish, through the affine chart `j`. -/
private theorem planePoint_eq_affineInv {w : EuclideanSpace ℝ (Fin 3)} {j : Fin 3}
    (hj : w j ≠ 0) :
    planePoint w = planeDiffeo (FinRealProjectiveSpace.affineInv j (affineVec j w)) := by
  have hw : w ≠ 0 := fun h => hj (by rw [h]; rfl)
  rw [planePoint_of_ne_zero hw]
  have hq : (Projectivization.mk ℝ w hw : FinRealProjectiveSpace 2) ∈
      FinRealProjectiveSpace.affineDomain 2 j := hj
  exact (FinRealProjectiveSpace.affineInv_affineCoord j hq).symm

/-! ### The projection -/

/-- The projection, computed from any unit vector over the point: its first three coordinates do
not all vanish, and the projection is their point of the projective plane. -/
private theorem proj_eq {y : punctured} {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : Manifold3.projectiveCover x = y.1) :
    firstThree (x : EuclideanSpace ℝ (Fin 4)) ≠ 0 ∧
      proj y = planePoint (firstThree (x : EuclideanSpace ℝ (Fin 4))) := by
  have hp : point (x : EuclideanSpace ℝ (Fin 4)) = y.1 := by rw [point_coe, h]
  have hne : point (x : EuclideanSpace ℝ (Fin 4)) ≠ basePoint := by
    rw [hp]
    exact y.2
  have hv : ¬((x : EuclideanSpace ℝ (Fin 4)) 0 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 1 = 0 ∧
      (x : EuclideanSpace ℝ (Fin 4)) 2 = 0) := fun h0 =>
    hne ((point_eq_basePoint_iff (coe_sphere_ne_zero x)).2 h0)
  constructor
  · intro h0
    have h0' : ∀ i : Fin 3, firstThree (x : EuclideanSpace ℝ (Fin 4)) i = 0 := fun i => by
      rw [h0]
      rfl
    exact hv ⟨by simpa [firstThree] using h0' 0, by simpa [firstThree] using h0' 1,
      by simpa [firstThree] using h0' 2⟩
  · have hy : y = ⟨point (x : EuclideanSpace ℝ (Fin 4)), hne⟩ := Subtype.ext hp.symm
    rw [hy]
    exact proj_mk hne hv

/-- The projection of the punctured projective space onto the projective plane is smooth. -/
theorem contMDiff_proj : ContMDiff (𝓡 3) (𝓡∂ 2) ∞ proj := by
  intro y₀
  have hloc := isLocalDiffeomorph_projectiveCover (lift y₀.1)
  have hx₀ : Manifold3.projectiveCover (lift y₀.1) = y₀.1 :=
    surjInv_eq Manifold3.projectiveCover_surjective _
  have hσx : hloc.localInverse (y₀ : Space) = lift y₀.1 := by
    have h := hloc.localInverse_left_inv hloc.localInverse_mem_target
    rwa [hx₀] at h
  have hσ : ContMDiffAt (𝓡 3) (𝓡 3) ∞ hloc.localInverse (y₀ : Space) := by
    have h := hloc.localInverse_contMDiffAt
    rwa [hx₀] at h
  have hright : ∀ᶠ q in nhds (y₀ : Space),
      Manifold3.projectiveCover (hloc.localInverse q) = q := by
    have h := hloc.localInverse_eventuallyEq_right
    rwa [hx₀] at h
  -- the first three coordinates of the local lift
  set w : punctured → EuclideanSpace ℝ (Fin 3) := fun y =>
    firstThree (hloc.localInverse (y : Space) : EuclideanSpace ℝ (Fin 4)) with hw
  have h1 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun y : punctured => hloc.localInverse (y : Space)) y₀ :=
    ContMDiffAt.comp y₀ hσ (contMDiff_subtype_val y₀)
  have h2 : ContMDiffAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      (fun y : punctured => (hloc.localInverse (y : Space) : EuclideanSpace ℝ (Fin 4))) y₀ :=
    ContMDiffAt.comp y₀ (contMDiff_coe_sphere _) h1
  have h3 : ContMDiffAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ w y₀ :=
    ContMDiffAt.comp (g := firstThree) y₀ (contDiff_firstThree.contMDiff _) h2
  have hw₀ : w y₀ ≠ 0 := by
    rw [hw]
    simp only
    rw [hσx]
    exact (proj_eq hx₀).1
  obtain ⟨j, hj⟩ : ∃ j, w y₀ j ≠ 0 := by
    by_contra h
    push Not at h
    exact hw₀ (by ext i; exact h i)
  have hopen : IsOpen {v : EuclideanSpace ℝ (Fin 3) | v j ≠ 0} :=
    isOpen_ne_fun (PiLp.continuous_apply 2 _ j) continuous_const
  -- the projection in the affine chart `j`
  have hF1 : ContMDiffAt (𝓡 3) (𝓡 2) ∞ (fun y : punctured => affineVec j (w y)) y₀ :=
    ContMDiffAt.comp (g := affineVec j) y₀ (contDiffAt_affineVec hj).contMDiffAt h3
  have hF2 : ContMDiffAt (𝓡 3) (𝓡 2) ∞ (fun y : punctured =>
      FinRealProjectiveSpace.affineInv j (affineVec j (w y))) y₀ :=
    ContMDiffAt.comp (g := FinRealProjectiveSpace.affineInv j) y₀ (contMDiff_affineInv j _) hF1
  have hF : ContMDiffAt (𝓡 3) (𝓡∂ 2) ∞ (fun y : punctured =>
      planeDiffeo (FinRealProjectiveSpace.affineInv j (affineVec j (w y)))) y₀ :=
    ContMDiffAt.comp (g := planeDiffeo) y₀ (planeDiffeo.contMDiff _) hF2
  refine hF.congr_of_eventuallyEq ?_
  have hne : ∀ᶠ y in nhds y₀, w y ∈ {v : EuclideanSpace ℝ (Fin 3) | v j ≠ 0} :=
    h3.continuousAt (hopen.mem_nhds hj)
  filter_upwards [hne, (continuous_subtype_val.tendsto y₀).eventually hright] with y hy1 hy2
  rw [(proj_eq hy2).2]
  exact planePoint_eq_affineInv hy1

/-! ### The section -/

/-- A map into an open subset of a manifold is smooth at a point if it is so as a map into the
manifold. -/
private theorem contMDiffAt_opens_of_coe {E E' H H' M N : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    {U : TopologicalSpace.Opens M} {f : N → U} {x : N}
    (h : ContMDiffAt J I ∞ (fun y => (f y : M)) x) : ContMDiffAt J I ∞ f x := by
  rw [contMDiffAt_iff_target] at h ⊢
  exact ⟨Topology.IsInducing.subtypeVal.continuousAt_iff.2 h.1, h.2⟩

/-- The section at the line of a nonzero vector `v` is the point `[v, 0]`. -/
private theorem coe_sect_mk {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    (sect (planeDiffeo (Projectivization.mk ℝ v hv)) : Space) = point (withZero v) := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℝ v hv
  have h1 : (sect (planeDiffeo (Projectivization.mk ℝ v hv)) : Space) =
      point (withZero (planeRep (planeDiffeo (Projectivization.mk ℝ v hv)))) := rfl
  have h2 : planeRep (planeDiffeo (Projectivization.mk ℝ v hv)) = (a : ℝ) • v := ha.symm
  rw [h1, h2, withZero_smul, point_smul a.ne_zero]

/-- The section read in the affine chart `j` of the projective plane:
`y ↦ [y₀ : … : 1 : … : y₁ : 0]`. -/
private def sectAffine (j : Fin 3) (y : EuclideanSpace ℝ (Fin 2)) : punctured :=
  ⟨point (withZero (FinRealProjectiveSpace.affineLift j y)),
    point_ne_basePoint (withZero_apply_three _)⟩

/-- The section at the point of affine coordinates `y` in the affine chart `j` of the projective
plane is `sectAffine j y`. -/
private theorem sect_affineInv (j : Fin 3) (y : EuclideanSpace ℝ (Fin 2)) :
    sect (planeDiffeo (FinRealProjectiveSpace.affineInv j y)) = sectAffine j y :=
  Subtype.ext (coe_sect_mk (FinRealProjectiveSpace.affineLift_ne_zero j y))

/-- The section read in an affine chart is smooth. -/
private theorem contMDiff_sectAffine (j : Fin 3) :
    ContMDiff (𝓡 2) (𝓡 3) ∞ (sectAffine j) := fun _ =>
  contMDiffAt_opens_of_coe
    (contMDiff_point_comp
      (contDiff_withZero.comp (FinRealProjectiveSpace.contDiff_affineLift j)).contMDiff
      (fun y => withZero_ne_zero (FinRealProjectiveSpace.affineLift_ne_zero j y)) _)

/-- The section of the projection onto the projective plane is smooth. -/
theorem contMDiff_sect : ContMDiff (𝓡∂ 2) (𝓡 3) ∞ sect := by
  have h0 : ContMDiff (𝓡 2) (𝓡 3) ∞
      (fun l : FinRealProjectiveSpace 2 => sect (planeDiffeo l)) := by
    intro l₀
    obtain ⟨j, hj⟩ := FinRealProjectiveSpace.exists_mem_affineDomain l₀
    have hmem : FinRealProjectiveSpace.affineChart (n := 2) j ∈
        IsManifold.maximalAtlas (𝓡 2) ∞ (FinRealProjectiveSpace 2) :=
      IsManifold.subset_maximalAtlas (mem_range_self j)
    have hc : ContMDiffAt (𝓡 2) (𝓡 2) ∞ (FinRealProjectiveSpace.affineCoord j) l₀ :=
      (contMDiffOn_of_mem_maximalAtlas hmem).contMDiffAt
        ((FinRealProjectiveSpace.isOpen_affineDomain j).mem_nhds hj)
    have hF : ContMDiffAt (𝓡 2) (𝓡 3) ∞
        (fun l => sectAffine j (FinRealProjectiveSpace.affineCoord j l)) l₀ :=
      ContMDiffAt.comp (g := sectAffine j) l₀ (contMDiff_sectAffine j _) hc
    refine hF.congr_of_eventuallyEq ?_
    filter_upwards [(FinRealProjectiveSpace.isOpen_affineDomain j).mem_nhds hj] with l hl
    rw [← sect_affineInv, FinRealProjectiveSpace.affineInv_affineCoord j hl]
  exact h0.comp planeDiffeo.symm.contMDiff

/-! ### The pair -/

/-- **The projection onto the projective plane and its section.**  The projection
`[x₀, x₁, x₂, x₃] ↦ [x₀, x₁, x₂]` of the punctured projective space onto the projective plane and
its section `[v] ↦ [v, 0]` are smooth, and both carry interior points to interior points: neither
manifold has a boundary. -/
theorem isSectioned_proj_sect : Fibred.IsSectioned (𝓡 3) (𝓡∂ 2) proj sect where
  proj_section := proj_sect
  contMDiff_proj := contMDiff_proj
  contMDiff_section := contMDiff_sect
  isInteriorPoint_proj := fun _ => BoundarylessManifold.isInteriorPoint
  isInteriorPoint_section := fun _ => BoundarylessManifold.isInteriorPoint

end Skein.RP3
