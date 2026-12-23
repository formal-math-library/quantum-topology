/-
The projection of the sphere onto real projective space is a local diffeomorphism.
-/
import Canon.Geometry.Manifold.Instances.RealProjectiveSpace
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# The sphere covers real projective space

Real projective space `FinRealProjectiveSpace n` is the space of lines through the origin of
`ℝⁿ⁺¹`, a smooth manifold through its affine charts. The projection
`FinRealProjectiveSpace.proj n` of the unit sphere, which sends a point to the line through it, is
smooth, and over each affine chart it has two smooth local inverses, one on each of the two open
hemispheres: a point `y` of `ℝⁿ` goes to the unit vector `± (y₀, …, 1, …, yₙ₋₁) / ‖ ⋯ ‖`.

## Main statements

* `FinRealProjectiveSpace.proj_eq_proj_iff`: two points of the sphere span the same line exactly
  when they are equal or opposite.
* `FinRealProjectiveSpace.contMDiff_proj`: the projection of the sphere is smooth.
* `FinRealProjectiveSpace.isLocalDiffeomorph_proj`: it is a local diffeomorphism.
-/

open Metric Set Function
open scoped Manifold ContDiff EuclideanSpace

noncomputable section

namespace FinRealProjectiveSpace

variable {n : ℕ}

/-- Two points of the unit sphere span the same line exactly when they are equal or opposite. -/
theorem proj_eq_proj_iff {x y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1} :
    proj n x = proj n y ↔ x = y ∨ x = -y := by
  constructor
  · intro hxy
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).1 hxy
    have ha' : a • (y : EuclideanSpace ℝ (Fin (n + 1))) = (x : EuclideanSpace ℝ (Fin (n + 1))) :=
      ha
    have hn : |a| = 1 := by
      have h1 := congrArg norm ha'
      rwa [norm_smul, norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y, mul_one,
        Real.norm_eq_abs] at h1
    rcases (abs_eq zero_le_one).1 hn with rfl | rfl
    · exact Or.inl (Subtype.ext (by rw [← ha', one_smul]))
    · exact Or.inr (Subtype.ext (by rw [coe_neg_sphere, ← ha', neg_one_smul]))
  · rintro (rfl | rfl)
    · rfl
    · exact (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨-1, by rw [coe_neg_sphere, neg_one_smul]⟩

/-- The line through a point of the sphere lies in the domain of the `j`-th affine chart exactly
when the `j`-th coordinate of the point does not vanish. -/
theorem proj_mem_affineDomain {j : Fin (n + 1)}
    (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    proj n x ∈ affineDomain n j ↔ (x : EuclideanSpace ℝ (Fin (n + 1))) j ≠ 0 :=
  mk_mem_affineDomain _ _

/-- The affine charts of real projective space belong to its smooth structure. -/
theorem affineChart_mem_maximalAtlas (j : Fin (n + 1)) :
    affineChart (n := n) j ∈ IsManifold.maximalAtlas (𝓡 n) ∞ (FinRealProjectiveSpace n) :=
  IsManifold.subset_maximalAtlas (mem_range_self j)

/-- The projection of the sphere onto real projective space is smooth. -/
theorem contMDiff_proj : ContMDiff (𝓡 n) (𝓡 n) ∞ (proj n) := by
  rw [contMDiff_iff_target]
  refine ⟨continuous_proj n, fun p => ?_⟩
  obtain ⟨j, hj⟩ : ∃ j, chartAt (EuclideanSpace ℝ (Fin n)) p = affineChart j := ⟨_, rfl⟩
  have hsrc : proj n ⁻¹' (extChartAt (𝓡 n) p).source =
      {x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 |
        (x : EuclideanSpace ℝ (Fin (n + 1))) j ≠ 0} := by
    ext x
    rw [extChartAt_source, hj]
    exact proj_mem_affineDomain x
  have hfun : extChartAt (𝓡 n) p ∘ proj n =
      (fun w : EuclideanSpace ℝ (Fin (n + 1)) =>
        (WithLp.toLp 2 fun i => w (j.succAbove i) / w j : EuclideanSpace ℝ (Fin n))) ∘
        ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1))) := by
    funext x
    simp only [comp_apply, extChartAt, OpenPartialHomeomorph.extend, PartialEquiv.coe_trans,
      ModelWithCorners.toPartialEquiv_coe, OpenPartialHomeomorph.toFun_eq_coe, hj,
      modelWithCornersSelf_coe, id_eq]
    rfl
  rw [hsrc, hfun]
  have hc : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞
      ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1))) :=
    contMDiff_coe_sphere
  exact (contMDiffOn_iff_contDiffOn.2 (contDiffOn_affineCoord_mk j)).comp hc.contMDiffOn
    fun x hx => hx

/-! ### The two local inverses over an affine chart -/

/-- The vector `ε (y₀, …, 1, …, yₙ₋₁) / ‖(y₀, …, 1, …, yₙ₋₁)‖` of `ℝⁿ⁺¹`, with `1` in place `j`. -/
def unitLift (j : Fin (n + 1)) (ε : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  (ε / ‖affineLift j y‖) • affineLift j y

theorem norm_unitLift (j : Fin (n + 1)) {ε : ℝ} (hε : |ε| = 1) (y : EuclideanSpace ℝ (Fin n)) :
    ‖unitLift j ε y‖ = 1 := by
  rw [unitLift, norm_smul, norm_div, norm_norm, Real.norm_eq_abs, hε, one_div,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 (affineLift_ne_zero j y))]

theorem contDiff_unitLift (j : Fin (n + 1)) (ε : ℝ) : ContDiff ℝ ∞ (unitLift (n := n) j ε) :=
  (contDiff_const.div ((contDiff_affineLift j).norm ℝ (affineLift_ne_zero j))
    fun y => norm_ne_zero_iff.2 (affineLift_ne_zero j y)).smul (contDiff_affineLift j)

theorem unitLift_apply_same (j : Fin (n + 1)) (ε : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    unitLift j ε y j = ε / ‖affineLift j y‖ := by
  rw [unitLift, PiLp.smul_apply, affineLift_apply_same, smul_eq_mul, mul_one]

/-- The point `ε (y₀, …, 1, …, yₙ₋₁) / ‖ ⋯ ‖` of the unit sphere, for `ε = 1` or `ε = -1`: a
local inverse of the projection of the sphere, read in the `j`-th affine chart. -/
def sphereSection (j : Fin (n + 1)) {ε : ℝ} (hε : |ε| = 1) (y : EuclideanSpace ℝ (Fin n)) :
    sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  ⟨unitLift j ε y, mem_sphere_zero_iff_norm.2 (norm_unitLift j hε y)⟩

theorem contMDiff_sphereSection (j : Fin (n + 1)) {ε : ℝ} (hε : |ε| = 1) :
    ContMDiff (𝓡 n) (𝓡 n) ∞ (sphereSection (n := n) j hε) :=
  ContMDiff.codRestrict_sphere (contDiff_unitLift j ε).contMDiff
    fun y => mem_sphere_zero_iff_norm.2 (norm_unitLift j hε y)

/-- The vector `(y₀, …, 1, …, yₙ₋₁)` over the affine coordinates of the line through `x` is
`x / xⱼ`. -/
theorem affineLift_affineCoord_proj {j : Fin (n + 1)}
    (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (hx : (x : EuclideanSpace ℝ (Fin (n + 1))) j ≠ 0) :
    affineLift j (affineCoord j (proj n x)) =
      ((x : EuclideanSpace ℝ (Fin (n + 1))) j)⁻¹ • (x : EuclideanSpace ℝ (Fin (n + 1))) := by
  ext a
  rcases Fin.eq_self_or_eq_succAbove j a with rfl | ⟨i, rfl⟩
  · rw [affineLift_apply_same, PiLp.smul_apply, smul_eq_mul, inv_mul_cancel₀ hx]
  · rw [affineLift_apply_succAbove, PiLp.smul_apply, smul_eq_mul, ← div_eq_inv_mul]
    rfl

/-- On the open hemisphere `0 < ε xⱼ` the local inverse undoes the projection. -/
theorem sphereSection_affineCoord_proj {j : Fin (n + 1)} {ε : ℝ} (hε : |ε| = 1)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (hx : 0 < ε * (x : EuclideanSpace ℝ (Fin (n + 1))) j) :
    sphereSection j hε (affineCoord j (proj n x)) = x := by
  have hxj : (x : EuclideanSpace ℝ (Fin (n + 1))) j ≠ 0 := fun h => by simp [h] at hx
  apply Subtype.ext
  show unitLift j ε (affineCoord j (proj n x)) = x
  rw [unitLift, affineLift_affineCoord_proj x hxj, norm_smul, norm_eq_of_mem_sphere x, mul_one,
    norm_inv, Real.norm_eq_abs, smul_smul]
  have h1 : ε / |(x : EuclideanSpace ℝ (Fin (n + 1))) j|⁻¹ *
      ((x : EuclideanSpace ℝ (Fin (n + 1))) j)⁻¹ = 1 := by
    rcases (abs_eq zero_le_one).1 hε with rfl | rfl
    · rw [one_mul] at hx
      rw [abs_of_pos hx]
      field_simp
    · have hneg : (x : EuclideanSpace ℝ (Fin (n + 1))) j < 0 := by linarith
      rw [abs_of_neg hneg]
      field_simp
  rw [h1, one_smul]

/-- The local inverse is a section of the projection over the domain of the affine chart. -/
theorem proj_sphereSection_affineCoord {j : Fin (n + 1)} {ε : ℝ} (hε : |ε| = 1)
    {p : FinRealProjectiveSpace n} (hp : p ∈ affineDomain n j) :
    proj n (sphereSection j hε (affineCoord j p)) = p := by
  have h1 : proj n (sphereSection j hε (affineCoord j p)) = affineInv j (affineCoord j p) :=
    (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨_, rfl⟩
  rw [h1, affineInv_affineCoord j hp]

/-- The projection of the sphere, restricted to the open hemisphere `0 < ε xⱼ`, is a
diffeomorphism onto the domain of the `j`-th affine chart. -/
def hemisphereDiffeomorph (j : Fin (n + 1)) {ε : ℝ} (hε : |ε| = 1) :
    PartialDiffeomorph (𝓡 n) (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
      (FinRealProjectiveSpace n) ∞ where
  toFun := proj n
  invFun := sphereSection j hε ∘ affineCoord j
  source := {x | 0 < ε * (x : EuclideanSpace ℝ (Fin (n + 1))) j}
  target := affineDomain n j
  map_source' x hx := (proj_mem_affineDomain x).2 fun h => by
    rw [mem_ofPred_eq, h, mul_zero] at hx
    exact lt_irrefl _ hx
  map_target' p _ := by
    show 0 < ε * unitLift j ε (affineCoord j p) j
    rw [unitLift_apply_same, ← mul_div_assoc, ← sq, ← sq_abs, hε, one_pow]
    exact one_div_pos.2 (norm_pos_iff.2 (affineLift_ne_zero j _))
  left_inv' x hx := sphereSection_affineCoord_proj hε x hx
  right_inv' _ hp := proj_sphereSection_affineCoord hε hp
  open_source := isOpen_lt continuous_const
    (continuous_const.mul ((PiLp.continuous_apply 2 _ j).comp continuous_subtype_val))
  open_target := isOpen_affineDomain j
  contMDiffOn_toFun := contMDiff_proj.contMDiffOn
  contMDiffOn_invFun := (contMDiff_sphereSection j hε).comp_contMDiffOn
    (contMDiffOn_of_mem_maximalAtlas (affineChart_mem_maximalAtlas j))

/-- The projection of the sphere onto real projective space is a local diffeomorphism. -/
theorem isLocalDiffeomorph_proj : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (proj n) := by
  intro x
  obtain ⟨j, hj⟩ := exists_mem_affineDomain (proj n x)
  have hxj : (x : EuclideanSpace ℝ (Fin (n + 1))) j ≠ 0 := (proj_mem_affineDomain x).1 hj
  rcases hxj.lt_or_gt with h | h
  · exact ⟨hemisphereDiffeomorph j (ε := -1) (by simp), by
      show 0 < -1 * (x : EuclideanSpace ℝ (Fin (n + 1))) j
      linarith, fun _ _ => rfl⟩
  · exact ⟨hemisphereDiffeomorph j (ε := 1) (by simp), by
      show 0 < 1 * (x : EuclideanSpace ℝ (Fin (n + 1))) j
      linarith, fun _ _ => rfl⟩

end FinRealProjectiveSpace
