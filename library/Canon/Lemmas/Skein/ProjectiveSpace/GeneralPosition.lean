/-
General position in real projective three-space: every framed link can be rotated off the two
core circles, so the torus chart induces a surjection of skein modules.
-/
import Canon.Lemmas.Skein.ProjectiveSpace.TorusChart
import Canon.Lemmas.Skein.ProjectiveSpace.Cover
import Canon.Lemmas.Skein.Functoriality
import Canon.Lemmas.Skein.BandFamilyMap
import Canon.Lemmas.Skein.BandGerm
import Canon.Lemmas.Skein.OpensRestrict
import Canon.Lemmas.Skein.DisjointSum
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# General position in projective space

A framed link of real projective three-space can be moved off the two core circles `w = 0` and
`z = 0` by an isotopy: first a rotation of projective space carries the core curves of its bands
off the two circles, then the bands are made thin.  Hence every framed link is isotopic to the
image of a framed link under any smooth injective orientation-preserving map onto the complement
of the two circles, and such a map induces a surjection of Kauffman bracket skein modules.

The rotations used are the maps `[x] ↦ [(1 + v) x]`, left multiplication by the quaternion
`1 + v₀ i + v₁ j + v₂ k` for `v` in `ℝ³`; the path `u ↦ u v` joins each of them to the identity.
For a point `[x]` the parameters `v` for which `[(1 + v) x]` lies on one of the two circles form a
line of `ℝ³`, whose direction and position are rational functions of the products `xⱼ xₖ`.  Along
a smooth curve these lines sweep out a ruled surface, which has measure zero; so almost every `v`
carries no point of the finitely many core curves into the two circles.

## Main results

* `Skein.RP3.rot`: the rotation of projective space with parameter `v`;
  `Skein.RP3.contMDiff_rot_smul`, `Skein.RP3.rot_neg_rot`: smoothness of the family `rot (u • v)`
  and the inverse of `rot v`.
* `Skein.RP3.volume_setOf_ruled_eq_zero`: a ruled surface in `ℝ³` has measure zero.
* `Skein.RP3.exists_forall_rot_notMem`: a rotation carrying the core curves of finitely many bands
  off the two core circles.
* `Skein.IsBandFamily.exists_pos_forall_thinBand_mem`: bands with core curves in an open set lie
  in it when made thin enough.
* `Skein.IsBandFamily.exists_framedLink_image_eq`: bands in the range of an injective local
  diffeomorphism sweep out the image of a framed link.
* `Skein.RP3.surjective_map_of_range_eq`, `Skein.RP3.surjective_map_torusChart`: the surjection of
  skein modules induced by a chart of the complement of the two circles, and by the torus chart.
-/

open Metric Set Function MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace Skein.RP3

/-! ### Left multiplication by a quaternion and the rotations of the sphere -/

/-- Left multiplication by the quaternion `1 + v₀ i + v₁ j + v₂ k`, in the coordinates of `ℝ⁴`. -/
def leftMul (v : EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  !₂[x 0 - v 0 * x 1 - v 1 * x 2 - v 2 * x 3, x 1 + v 0 * x 0 + v 1 * x 3 - v 2 * x 2,
    x 2 + v 1 * x 0 + v 2 * x 1 - v 0 * x 3, x 3 + v 2 * x 0 + v 0 * x 2 - v 1 * x 1]

/-- The first coordinate of the product. -/
theorem leftMul_apply_zero (v : EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 4)) :
    leftMul v x 0 = x 0 - v 0 * x 1 - v 1 * x 2 - v 2 * x 3 := by
  simp [leftMul]

/-- The second coordinate of the product. -/
theorem leftMul_apply_one (v : EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 4)) :
    leftMul v x 1 = x 1 + v 0 * x 0 + v 1 * x 3 - v 2 * x 2 := by
  simp [leftMul]

/-- The third coordinate of the product. -/
theorem leftMul_apply_two (v : EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 4)) :
    leftMul v x 2 = x 2 + v 1 * x 0 + v 2 * x 1 - v 0 * x 3 := by
  simp [leftMul]

/-- The fourth coordinate of the product. -/
theorem leftMul_apply_three (v : EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 4)) :
    leftMul v x 3 = x 3 + v 2 * x 0 + v 0 * x 2 - v 1 * x 1 := by
  simp [leftMul]

/-- Left multiplication by `1 - v` after left multiplication by `1 + v` is the homothety of ratio
`1 + |v|²`. -/
theorem leftMul_neg_leftMul (v : EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 4)) :
    leftMul (-v) (leftMul v x) = (1 + v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) • x := by
  ext k
  fin_cases k <;>
    simp [leftMul_apply_zero, leftMul_apply_one, leftMul_apply_two, leftMul_apply_three] <;> ring

/-- Left multiplication by a quaternion commutes with the homotheties. -/
theorem leftMul_smul (v : EuclideanSpace ℝ (Fin 3)) (c : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    leftMul v (c • x) = c • leftMul v x := by
  ext k
  fin_cases k <;>
    simp [leftMul_apply_zero, leftMul_apply_one, leftMul_apply_two, leftMul_apply_three] <;> ring

/-- Left multiplication by `1 + v` multiplies the norm by the square root of `1 + |v|²`. -/
theorem norm_leftMul (v : EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 4)) :
    ‖leftMul v x‖ = Real.sqrt (1 + v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) * ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← Real.sqrt_mul (by positivity)]
  congr 1
  simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs, leftMul_apply_zero, leftMul_apply_one,
    leftMul_apply_two, leftMul_apply_three]
  ring


attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four

/-- The normalising factor: the positive number by which `leftMul v` has to be multiplied to
become an isometry. -/
def rotScale (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (Real.sqrt (1 + v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2))⁻¹

/-- The normalising factor is positive. -/
theorem rotScale_pos (v : EuclideanSpace ℝ (Fin 3)) : 0 < rotScale v :=
  inv_pos.2 (Real.sqrt_pos.2 (by positivity))

/-- The normalising factors of `v` and of `-v` agree. -/
theorem rotScale_neg (v : EuclideanSpace ℝ (Fin 3)) : rotScale (-v) = rotScale v := by
  simp [rotScale]

/-- The normalising factor is the inverse of the square root of `1 + |v|²`. -/
theorem rotScale_mul_sqrt (v : EuclideanSpace ℝ (Fin 3)) :
    rotScale v * Real.sqrt (1 + v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) = 1 :=
  inv_mul_cancel₀ (Real.sqrt_pos.2 (by positivity)).ne'

/-- The square of the normalising factor is the inverse of `1 + |v|²`. -/
theorem rotScale_mul_self (v : EuclideanSpace ℝ (Fin 3)) :
    rotScale v * rotScale v * (1 + v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) = 1 := by
  have h := rotScale_mul_sqrt v
  have h2 : Real.sqrt (1 + v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) *
      Real.sqrt (1 + v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) = 1 + v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 :=
    Real.mul_self_sqrt (by positivity)
  calc rotScale v * rotScale v * (1 + v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)
      = rotScale v * rotScale v * (Real.sqrt (1 + v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) *
        Real.sqrt (1 + v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) := by rw [h2]
    _ = (rotScale v * Real.sqrt (1 + v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) *
        (rotScale v * Real.sqrt (1 + v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) := by ring
    _ = 1 := by rw [h, mul_one]

/-- The rotation of the unit sphere of `ℝ⁴` given by left multiplication by the unit quaternion
on the ray of `1 + v₀ i + v₁ j + v₂ k`. -/
def rotSphere (v : EuclideanSpace ℝ (Fin 3)) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨rotScale v • leftMul v x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_leftMul, Real.norm_of_nonneg (rotScale_pos v).le,
      mem_sphere_zero_iff_norm.1 x.2, mul_one, rotScale_mul_sqrt]⟩

/-- The rotated unit vector, as a vector of `ℝ⁴`. -/
theorem coe_rotSphere (v : EuclideanSpace ℝ (Fin 3))
    (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (rotSphere v x : EuclideanSpace ℝ (Fin 4)) = rotScale v • leftMul v x :=
  rfl

/-- The rotations of the sphere commute with the antipodal map. -/
theorem rotSphere_neg_apply (v : EuclideanSpace ℝ (Fin 3))
    (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : rotSphere v (-x) = -rotSphere v x := by
  apply Subtype.ext
  have h : leftMul v (-(x : EuclideanSpace ℝ (Fin 4))) = -leftMul v x := by
    rw [← neg_one_smul ℝ (x : EuclideanSpace ℝ (Fin 4)), leftMul_smul, neg_one_smul]
  rw [coe_neg_sphere, coe_rotSphere, coe_rotSphere, coe_neg_sphere, h, smul_neg]

/-- The rotation with parameter `-v` is the inverse of the rotation with parameter `v`. -/
theorem rotSphere_neg_rotSphere (v : EuclideanSpace ℝ (Fin 3))
    (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : rotSphere (-v) (rotSphere v x) = x := by
  apply Subtype.ext
  rw [coe_rotSphere, coe_rotSphere, leftMul_smul, leftMul_neg_leftMul, rotScale_neg, smul_smul,
    smul_smul, rotScale_mul_self, one_smul]

/-- The rotation with parameter `0` is the identity. -/
theorem rotSphere_zero (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : rotSphere 0 x = x := by
  apply Subtype.ext
  have h2 : rotScale 0 = 1 := by simp [rotScale]
  have h3 : leftMul 0 (x : EuclideanSpace ℝ (Fin 4)) = x := by
    ext k
    fin_cases k <;>
      simp [leftMul_apply_zero, leftMul_apply_one, leftMul_apply_two, leftMul_apply_three]
  rw [coe_rotSphere, h2, h3, one_smul]

/-- The rotations of the sphere depend smoothly on the parameter along a line. -/
theorem contMDiff_rotSphere_smul (v : EuclideanSpace ℝ (Fin 3)) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => rotSphere (p.1 • v) p.2 := by
  have hs : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 4) => rotScale (p.1 • v) := by
    unfold rotScale
    simp only [PiLp.smul_apply, smul_eq_mul]
    exact ContDiff.inv (ContDiff.sqrt (by fun_prop) fun p => by positivity) fun p =>
      (Real.sqrt_pos.2 (by positivity)).ne'
  have hl : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 4) => leftMul (p.1 • v) p.2 := by
    rw [contDiff_euclidean]
    intro k
    fin_cases k <;>
      simp only [leftMul_apply_zero, leftMul_apply_one, leftMul_apply_two, leftMul_apply_three,
        PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> fun_prop
  have hF : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 4) =>
      rotScale (p.1 • v) • leftMul (p.1 • v) p.2 := hs.smul hl
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 4)) ∞
      fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        (p.1, (p.2 : EuclideanSpace ℝ (Fin 4))) :=
    contMDiff_fst.prodMk_space (contMDiff_coe_sphere.comp contMDiff_snd)
  exact (hF.contMDiff.comp h1).codRestrict_sphere fun p => (rotSphere (p.1 • v) p.2).2


/-! ### The rotations of projective space -/

/-- The unit vector chosen over a point of projective space lies over it. -/
theorem projectiveCover_lift (y : Space) : Manifold3.projectiveCover (lift y) = y :=
  surjInv_eq Manifold3.projectiveCover_surjective y

/-- The unit vector chosen over the image of `x` is `x` or `-x`. -/
theorem lift_projectiveCover (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    lift (Manifold3.projectiveCover x) = x ∨ lift (Manifold3.projectiveCover x) = -x :=
  Manifold3.projectiveCover_eq_iff.1 (projectiveCover_lift _).symm

/-- The rotation of projective space induced by left multiplication by the quaternion
`1 + v₀ i + v₁ j + v₂ k`. -/
def rot (v : EuclideanSpace ℝ (Fin 3)) (y : Space) : Space :=
  Manifold3.projectiveCover (rotSphere v (lift y))

/-- The rotation of projective space is induced by the rotation of the sphere. -/
theorem rot_projectiveCover (v : EuclideanSpace ℝ (Fin 3))
    (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    rot v (Manifold3.projectiveCover x) = Manifold3.projectiveCover (rotSphere v x) := by
  unfold rot
  rcases lift_projectiveCover x with h | h
  · rw [h]
  · rw [h, rotSphere_neg_apply, Manifold3.projectiveCover_neg]

/-- The rotation of projective space with parameter `-v` is the inverse of the rotation with
parameter `v`. -/
theorem rot_neg_rot (v : EuclideanSpace ℝ (Fin 3)) (y : Space) : rot (-v) (rot v y) = y := by
  obtain ⟨x, rfl⟩ := Manifold3.projectiveCover_surjective y
  rw [rot_projectiveCover, rot_projectiveCover, rotSphere_neg_rotSphere]

/-- The rotation of projective space with parameter `0` is the identity. -/
theorem rot_zero (y : Space) : rot 0 y = y := by
  obtain ⟨x, rfl⟩ := Manifold3.projectiveCover_surjective y
  rw [rot_projectiveCover, rotSphere_zero]

/-- The rotations of projective space depend smoothly on the parameter along a line. -/
theorem contMDiff_rot_smul (v : EuclideanSpace ℝ (Fin 3)) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × Space => rot (p.1 • v) p.2 := by
  have hq : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (Prod.map (id : ℝ → ℝ) Manifold3.projectiveCover) :=
    IsLocalDiffeomorph.prodMap (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph
      isLocalDiffeomorph_projectiveCover
  have hsurj : Surjective (Prod.map (id : ℝ → ℝ) Manifold3.projectiveCover) :=
    surjective_id.prodMap Manifold3.projectiveCover_surjective
  refine (hq.contMDiff_comp_iff hsurj).1 ?_
  have h : (fun p : ℝ × Space => rot (p.1 • v) p.2) ∘
      Prod.map (id : ℝ → ℝ) Manifold3.projectiveCover =
        fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
          Manifold3.projectiveCover (rotSphere (p.1 • v) p.2) :=
    funext fun p => rot_projectiveCover _ _
  rw [h]
  exact (Manifold3.contMDiff_projectiveCover.of_le le_top).comp (contMDiff_rotSphere_smul v)

/-- Every rotation of projective space is smooth. -/
theorem contMDiff_rot (v : EuclideanSpace ℝ (Fin 3)) : ContMDiff (𝓡 3) (𝓡 3) ∞ (rot v) := by
  have h := (contMDiff_rot_smul v).comp
    ((contMDiff_const (c := (1 : ℝ))).prodMk (contMDiff_id (M := Space)))
  have h2 : rot v =
      (fun p : ℝ × Space => rot (p.1 • v) p.2) ∘ fun y : Space => ((1 : ℝ), id y) := by
    funext y
    simp
  rw [h2]
  exact h

/-- A rotated point lies on the circle `w = 0` exactly when the last two coordinates of the
product vanish. -/
theorem rot_projectiveCover_mem_coreA_iff (v : EuclideanSpace ℝ (Fin 3))
    (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    rot v (Manifold3.projectiveCover x) ∈ coreA ↔
      leftMul v x 2 = 0 ∧ leftMul v x 3 = 0 := by
  rw [rot_projectiveCover, coreA,
    Manifold3.projectiveCover_mem_image_iff (fun z hz => by simpa using hz)]
  simp only [mem_ofPred_eq, coe_rotSphere, PiLp.smul_apply, smul_eq_mul, mul_eq_zero,
    (rotScale_pos v).ne', false_or]

/-- A rotated point lies on the circle `z = 0` exactly when the first two coordinates of the
product vanish. -/
theorem rot_projectiveCover_mem_coreB_iff (v : EuclideanSpace ℝ (Fin 3))
    (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    rot v (Manifold3.projectiveCover x) ∈ coreB ↔
      leftMul v x 0 = 0 ∧ leftMul v x 1 = 0 := by
  rw [rot_projectiveCover, coreB,
    Manifold3.projectiveCover_mem_image_iff (fun z hz => by simpa using hz)]
  simp only [mem_ofPred_eq, coe_rotSphere, PiLp.smul_apply, smul_eq_mul, mul_eq_zero,
    (rotScale_pos v).ne', false_or]

/-! ### Quadratic functions on projective space -/

/-- The product of two coordinates of a unit vector over a point of projective space; it does not
depend on the choice of the vector. -/
def quad (j k : Fin 4) (y : Space) : ℝ :=
  (lift y : EuclideanSpace ℝ (Fin 4)) j * (lift y : EuclideanSpace ℝ (Fin 4)) k

/-- The product of two coordinates, computed from any unit vector over the point. -/
theorem quad_projectiveCover (j k : Fin 4) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    quad j k (Manifold3.projectiveCover x) =
      (x : EuclideanSpace ℝ (Fin 4)) j * (x : EuclideanSpace ℝ (Fin 4)) k := by
  unfold quad
  rcases lift_projectiveCover x with h | h
  · rw [h]
  · rw [h]
    simp

/-- The products of two coordinates are smooth functions on projective space. -/
theorem contMDiff_quad (j k : Fin 4) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (quad j k) := by
  refine (isLocalDiffeomorph_projectiveCover.contMDiff_comp_iff
    Manifold3.projectiveCover_surjective).1 ?_
  have h : quad j k ∘ Manifold3.projectiveCover =
      fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        (x : EuclideanSpace ℝ (Fin 4)) j * (x : EuclideanSpace ℝ (Fin 4)) k :=
    funext (quad_projectiveCover j k)
  rw [h]
  have hf : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 4) => w j * w k := by fun_prop
  exact hf.contMDiff.comp contMDiff_coe_sphere

/-- The squares of the coordinates of a unit vector add up to `1`. -/
theorem sum_sq_coe_sphere (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 +
      (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq (x : EuclideanSpace ℝ (Fin 4))
  rw [mem_sphere_zero_iff_norm.1 x.2] at h
  simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs] at h
  linarith


/-! ### A ruled surface has measure zero -/

/-- A ruled surface in `ℝ³` has measure zero: the union over `s` of the lines
`{v | v₁ = (N₁ s + v₀ M₁ s) / D s, v₂ = (N₂ s + v₀ M₂ s) / D s}`, for differentiable functions
`D`, `N₁`, `M₁`, `N₂`, `M₂` of one real variable, is a null set. -/
theorem volume_setOf_ruled_eq_zero {D N₁ M₁ N₂ M₂ : ℝ → ℝ} (hD : Differentiable ℝ D)
    (hN₁ : Differentiable ℝ N₁) (hM₁ : Differentiable ℝ M₁) (hN₂ : Differentiable ℝ N₂)
    (hM₂ : Differentiable ℝ M₂) :
    volume {v : EuclideanSpace ℝ (Fin 3) | ∃ s, D s ≠ 0 ∧ v 1 = (N₁ s + v 0 * M₁ s) / D s ∧
      v 2 = (N₂ s + v 0 * M₂ s) / D s} = 0 := by
  set g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun p =>
    !₂[p 0, (N₁ (p 1) + p 0 * M₁ (p 1)) / D (p 1), (N₂ (p 1) + p 0 * M₂ (p 1)) / D (p 1)] with hg
  set S : Set (EuclideanSpace ℝ (Fin 3)) := {p | p 2 = 0 ∧ D (p 1) ≠ 0} with hS
  have hco : ∀ k : Fin 3, Differentiable ℝ fun p : EuclideanSpace ℝ (Fin 3) => p k := fun k =>
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiable
  have hdiff : DifferentiableOn ℝ g S := by
    intro p hp
    refine DifferentiableAt.differentiableWithinAt ?_
    rw [differentiableAt_euclidean]
    intro k
    fin_cases k
    · simpa [hg] using (hco 0).differentiableAt
    · have hquot : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin 3) =>
          (N₁ (p 1) + p 0 * M₁ (p 1)) / D (p 1)) p := by
        fun_prop (disch := exact hp.2)
      simpa [hg] using hquot
    · have hquot : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin 3) =>
          (N₂ (p 1) + p 0 * M₂ (p 1)) / D (p 1)) p := by
        fun_prop (disch := exact hp.2)
      simpa [hg] using hquot
  have hnull : volume S = 0 := by
    have hker : (LinearMap.ker (EuclideanSpace.proj (2 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap) ≠ ⊤ := by
      intro htop
      have hmem : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) ∈
          LinearMap.ker (EuclideanSpace.proj (2 : Fin 3) :
            EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap := by
        rw [htop]
        exact Submodule.mem_top
      simp at hmem
    refine measure_mono_null (fun p hp => ?_) (Measure.addHaar_submodule volume _ hker)
    simpa using hp.1
  have himage := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hdiff hnull
  refine measure_mono_null ?_ himage
  rintro v ⟨s, hs, h1, h2⟩
  refine ⟨!₂[v 0, s, 0], ⟨by simp, by simpa using hs⟩, ?_⟩
  ext k
  fin_cases k <;> simp [hg, h1, h2]

/-! ### The rotations carrying a point of a curve into a core circle -/

/-- For a smooth curve of projective space, the rotations which carry some point of the curve
into the circle `w = 0` form a null set. -/
theorem volume_setOf_rot_mem_coreA {c : ℝ → Space} (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c) :
    volume {v : EuclideanSpace ℝ (Fin 3) | ∃ s, rot v (c s) ∈ coreA} = 0 := by
  have hq : ∀ j k, Differentiable ℝ fun s => quad j k (c s) := fun j k =>
    (contMDiff_iff_contDiff.1 ((contMDiff_quad j k).comp hc)).differentiable (by simp)
  refine measure_mono_null ?_ (volume_setOf_ruled_eq_zero
    (D := fun s => quad 0 0 (c s) + quad 1 1 (c s))
    (N₁ := fun s => quad 1 3 (c s) - quad 0 2 (c s))
    (M₁ := fun s => quad 0 3 (c s) + quad 1 2 (c s))
    (N₂ := fun s => -quad 0 3 (c s) - quad 1 2 (c s))
    (M₂ := fun s => quad 1 3 (c s) - quad 0 2 (c s))
    ((hq 0 0).add (hq 1 1)) ((hq 1 3).sub (hq 0 2)) ((hq 0 3).add (hq 1 2))
    ((hq 0 3).neg.sub (hq 1 2)) ((hq 1 3).sub (hq 0 2)))
  rintro v ⟨s, hs⟩
  obtain ⟨x, hx⟩ := Manifold3.projectiveCover_surjective (c s)
  rw [← hx, rot_projectiveCover_mem_coreA_iff, leftMul_apply_two, leftMul_apply_three] at hs
  obtain ⟨e1, e2⟩ := hs
  have hn := sum_sq_coe_sphere x
  refine ⟨s, ?_⟩
  simp only [← hx, quad_projectiveCover]
  have hD : (x : EuclideanSpace ℝ (Fin 4)) 0 * (x : EuclideanSpace ℝ (Fin 4)) 0 +
      (x : EuclideanSpace ℝ (Fin 4)) 1 * (x : EuclideanSpace ℝ (Fin 4)) 1 ≠ 0 := by
    intro h0
    have h00 : (x : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
      nlinarith [mul_self_nonneg ((x : EuclideanSpace ℝ (Fin 4)) 0),
        mul_self_nonneg ((x : EuclideanSpace ℝ (Fin 4)) 1)]
    have h01 : (x : EuclideanSpace ℝ (Fin 4)) 1 = 0 := by
      nlinarith [mul_self_nonneg ((x : EuclideanSpace ℝ (Fin 4)) 0),
        mul_self_nonneg ((x : EuclideanSpace ℝ (Fin 4)) 1)]
    rw [h00, h01] at e1 e2 hn
    have h02 : (x : EuclideanSpace ℝ (Fin 4)) 2 * (1 + v 0 ^ 2) = 0 := by
      linear_combination e1 + v 0 * e2
    have h03 : (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 := by
      rcases mul_eq_zero.1 h02 with h | h
      · exact h
      · nlinarith [sq_nonneg (v 0)]
    rw [h03] at e2 hn
    have h04 : (x : EuclideanSpace ℝ (Fin 4)) 3 = 0 := by linear_combination e2
    rw [h04] at hn
    norm_num at hn
  refine ⟨hD, ?_, ?_⟩
  · rw [eq_div_iff hD]
    linear_combination (x : EuclideanSpace ℝ (Fin 4)) 0 * e1 -
      (x : EuclideanSpace ℝ (Fin 4)) 1 * e2
  · rw [eq_div_iff hD]
    linear_combination (x : EuclideanSpace ℝ (Fin 4)) 1 * e1 +
      (x : EuclideanSpace ℝ (Fin 4)) 0 * e2

/-- For a smooth curve of projective space, the rotations which carry some point of the curve
into the circle `z = 0` form a null set. -/
theorem volume_setOf_rot_mem_coreB {c : ℝ → Space} (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c) :
    volume {v : EuclideanSpace ℝ (Fin 3) | ∃ s, rot v (c s) ∈ coreB} = 0 := by
  have hq : ∀ j k, Differentiable ℝ fun s => quad j k (c s) := fun j k =>
    (contMDiff_iff_contDiff.1 ((contMDiff_quad j k).comp hc)).differentiable (by simp)
  refine measure_mono_null ?_ (volume_setOf_ruled_eq_zero
    (D := fun s => quad 2 2 (c s) + quad 3 3 (c s))
    (N₁ := fun s => quad 0 2 (c s) - quad 1 3 (c s))
    (M₁ := fun s => -quad 1 2 (c s) - quad 0 3 (c s))
    (N₂ := fun s => quad 0 3 (c s) + quad 1 2 (c s))
    (M₂ := fun s => quad 0 2 (c s) - quad 1 3 (c s))
    ((hq 2 2).add (hq 3 3)) ((hq 0 2).sub (hq 1 3)) ((hq 1 2).neg.sub (hq 0 3))
    ((hq 0 3).add (hq 1 2)) ((hq 0 2).sub (hq 1 3)))
  rintro v ⟨s, hs⟩
  obtain ⟨x, hx⟩ := Manifold3.projectiveCover_surjective (c s)
  rw [← hx, rot_projectiveCover_mem_coreB_iff, leftMul_apply_zero, leftMul_apply_one] at hs
  obtain ⟨e0, e1⟩ := hs
  have hn := sum_sq_coe_sphere x
  refine ⟨s, ?_⟩
  simp only [← hx, quad_projectiveCover]
  have hD : (x : EuclideanSpace ℝ (Fin 4)) 2 * (x : EuclideanSpace ℝ (Fin 4)) 2 +
      (x : EuclideanSpace ℝ (Fin 4)) 3 * (x : EuclideanSpace ℝ (Fin 4)) 3 ≠ 0 := by
    intro h0
    have h02 : (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 := by
      nlinarith [mul_self_nonneg ((x : EuclideanSpace ℝ (Fin 4)) 2),
        mul_self_nonneg ((x : EuclideanSpace ℝ (Fin 4)) 3)]
    have h03 : (x : EuclideanSpace ℝ (Fin 4)) 3 = 0 := by
      nlinarith [mul_self_nonneg ((x : EuclideanSpace ℝ (Fin 4)) 2),
        mul_self_nonneg ((x : EuclideanSpace ℝ (Fin 4)) 3)]
    rw [h02, h03] at e0 e1 hn
    have h00 : (x : EuclideanSpace ℝ (Fin 4)) 0 * (1 + v 0 ^ 2) = 0 := by
      linear_combination e0 + v 0 * e1
    have h01 : (x : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
      rcases mul_eq_zero.1 h00 with h | h
      · exact h
      · nlinarith [sq_nonneg (v 0)]
    rw [h01] at e1 hn
    have h04 : (x : EuclideanSpace ℝ (Fin 4)) 1 = 0 := by linear_combination e1
    rw [h04] at hn
    norm_num at hn
  refine ⟨hD, ?_, ?_⟩
  · rw [eq_div_iff hD]
    linear_combination (-(x : EuclideanSpace ℝ (Fin 4)) 2) * e0 +
      (x : EuclideanSpace ℝ (Fin 4)) 3 * e1
  · rw [eq_div_iff hD]
    linear_combination (-(x : EuclideanSpace ℝ (Fin 4)) 3) * e0 -
      (x : EuclideanSpace ℝ (Fin 4)) 2 * e1

/-- **General position.**  For finitely many smooth bands of projective space there is a rotation
carrying their core curves off the two core circles. -/
theorem exists_forall_rot_notMem {n : ℕ} {b : Fin n → ℝ × ℝ → Space}
    (hb : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (b i)) :
    ∃ v : EuclideanSpace ℝ (Fin 3), ∀ i s, rot v (b i (s, 0)) ∉ coreA ∪ coreB := by
  have hc : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun s : ℝ => b i (s, 0) := fun i =>
    (hb i).comp (contMDiff_id.prodMk_space contMDiff_const)
  have hnull : volume (⋃ i, ({v : EuclideanSpace ℝ (Fin 3) | ∃ s, rot v (b i (s, 0)) ∈ coreA} ∪
      {v : EuclideanSpace ℝ (Fin 3) | ∃ s, rot v (b i (s, 0)) ∈ coreB})) = 0 :=
    measure_iUnion_null fun i =>
      measure_union_null (volume_setOf_rot_mem_coreA (hc i)) (volume_setOf_rot_mem_coreB (hc i))
  obtain ⟨v, hv⟩ := (measure_eq_zero_iff_ae_notMem.1 hnull).exists
  refine ⟨v, fun i s h => hv (mem_iUnion.2 ⟨i, ?_⟩)⟩
  exact h.elim (fun h => Or.inl ⟨s, h⟩) fun h => Or.inr ⟨s, h⟩


end Skein.RP3

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

/-- If the core curves of a family of bands lie in an open set, so do the bands made thin
enough. -/
theorem IsBandFamily.exists_pos_forall_thinBand_mem {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b) {U : Set M} (hU : IsOpen U) (h0 : ∀ i s, b i (s, 0) ∈ U) :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 ∧ ∀ i s t, |t| ≤ 1 → Skein.thinBand w b i (s, t) ∈ U := by
  have hV : IsOpen (⋂ i, b i ⁻¹' U) :=
    isOpen_iInter_of_finite fun i => hU.preimage (hb.1 i).continuous
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ)) := isCompact_Icc.prod isCompact_singleton
  have hKV : Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ) ⊆ ⋂ i, b i ⁻¹' U := by
    rintro ⟨s, t⟩ ⟨-, ht⟩
    have ht0 : t = 0 := ht
    subst ht0
    exact mem_iInter.2 fun i => h0 i s
  obtain ⟨δ, hδ, hδV⟩ := hK.exists_thickening_subset_open hV hKV
  have hw : 0 < min (δ / 2) 1 := lt_min (half_pos hδ) one_pos
  refine ⟨min (δ / 2) 1, hw, min_le_right _ _, fun i s t ht => ?_⟩
  rw [thinBand_apply]
  have hmem : (Int.fract s, min (δ / 2) 1 * t) ∈
      Metric.thickening δ (Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ)) := by
    rw [Metric.mem_thickening_iff]
    refine ⟨(Int.fract s, 0), ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, rfl⟩, ?_⟩
    rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, max_eq_right (abs_nonneg _), abs_mul,
      abs_of_pos hw]
    calc min (δ / 2) 1 * |t| ≤ δ / 2 * 1 :=
          mul_le_mul (min_le_left _ _) ht (abs_nonneg t) (half_pos hδ).le
      _ < δ := by linarith
  have h1 := mem_iInter.1 (hδV hmem) i
  have h2 := hb.apply_add_int i (Int.fract s) (min (δ / 2) 1 * t) ⌊s⌋
  rw [Int.fract_add_floor] at h2
  rw [h2]
  exact h1

/-- A family of bands inside the range of an injective smooth map with bijective differentials,
defined on a manifold without boundary, sweeps out the image of a framed link. -/
theorem IsBandFamily.exists_framedLink_image_eq [T2Space M] [CompleteSpace E] [CompleteSpace E']
    [IsManifold I ∞ M] [IsManifold I' ∞ M'] [BoundarylessManifold I M] {j : M → M'}
    (hj : ContMDiff I I' ∞ j) (hinj : Injective j) (hbij : ∀ x, Bijective (mfderiv I I' j x))
    {n : ℕ} {c : Fin n → ℝ × ℝ → M'} (hc : IsBandFamily I' c) (hcj : bandSet c ⊆ range j) :
    ∃ K : FramedLink I M, j '' (K : Set M) = bandSet c := by
  rcases isEmpty_or_nonempty M with hM | hM
  · refine ⟨∅, ?_⟩
    rw [FramedLink.coe_empty, image_empty]
    rw [range_eq_empty] at hcj
    exact (subset_empty_iff.1 hcj).symm
  have hloc : IsLocalDiffeomorph I I' ∞ j := fun x =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun y => hj y) (hbij x)
  let U : TopologicalSpace.Opens M' := ⟨range j, hloc.isOpen_range⟩
  obtain ⟨c', hc', hcc'⟩ := hc.exists_opens (U := U) fun i s t ht => hcj ⟨i, s, t, ht, rfl⟩
  -- the inverse of `j` on its range
  let r : U → M := fun y => Function.invFun j y
  have hjr : ∀ y : U, j (r y) = y := fun y => Function.invFun_eq y.2
  have hr : ContMDiff I' I ∞ r := by
    intro y
    obtain ⟨x, hx⟩ := y.2
    have h1 : ContMDiffAt I' I ∞ (Function.invFun j) (j x) := by
      refine (hloc x).localInverse_contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(hloc x).localInverse.open_source.mem_nhds
        (hloc x).localInverse_mem_source] with z hz
      have h2 : j ((hloc x).localInverse z) = z := (hloc x).localInverse_right_inv hz
      exact hinj ((Function.invFun_eq ⟨_, h2⟩).trans h2.symm)
    rw [hx] at h1
    exact ContMDiffAt.comp y h1 contMDiff_subtype_val.contMDiffAt
  let j' : M → U := fun x => ⟨j x, mem_range_self x⟩
  have hj' : ContMDiff I I' ∞ j' := (ContMDiff.subtypeVal_comp_iff U j').1 hj
  have hband : IsBandFamily I fun a => r ∘ c' a :=
    hc'.corestrict (j := j') (e := id) hj' hr (fun x _ => BoundarylessManifold.isInteriorPoint)
      injective_id fun a p => Subtype.ext (hjr _)
  refine ⟨⟨bandSet fun a => r ∘ c' a, n, _, hband, rfl⟩, ?_⟩
  show j '' bandSet (fun a => r ∘ c' a) = bandSet c
  rw [← image_val_bandSet hcc']
  ext y
  constructor
  · rintro ⟨x, ⟨i, s, t, ht, rfl⟩, rfl⟩
    exact ⟨c' i (s, t), ⟨i, s, t, ht, rfl⟩, (hjr _).symm⟩
  · rintro ⟨z, ⟨i, s, t, ht, rfl⟩, rfl⟩
    exact ⟨r (c' i (s, t)), ⟨i, s, t, ht, rfl⟩, hjr _⟩

end Skein

namespace Skein.RP3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]

/-- **Surjectivity from general position.**  A smooth injective orientation-preserving map of a
manifold without boundary onto the complement of the two core circles of projective space induces
a surjection of skein modules: every framed link of projective space is isotopic to one that
misses the two circles. -/
theorem surjective_map_of_range_eq [T2Space M] {o : Manifold.Orientation I M} {j : M → Space}
    (hj : ContMDiff I (𝓡 3) ∞ j) (hinj : Injective j) (ho : o.Preserves modelOrientation j)
    (hrange : range j = (coreA ∪ coreB)ᶜ) (R : Type*) [CommRing R] (A : Rˣ) :
    Surjective (SkeinModule.map o modelOrientation R A j) := by
  have hbij : ∀ x, Bijective (mfderiv I (𝓡 3) j x) := fun x =>
    ⟨injective_mfderiv_of_preservesAt (ho x), surjective_mfderiv_of_preservesAt (ho x)⟩
  have hopen : IsOpen (range j) := by
    have hloc : IsLocalDiffeomorph I (𝓡 3) ∞ j := fun x =>
      Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun y => hj y) (hbij x)
    exact hloc.isOpen_range
  rw [← LinearMap.range_eq_top, eq_top_iff, ← SkeinModule.span_range_mk modelOrientation R A,
    Submodule.span_le]
  rintro _ ⟨L, rfl⟩
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  have hL : (L : Set Space) = bandSet b := hL
  -- a rotation carrying the cores of the bands off the two circles
  obtain ⟨v, hv⟩ := exists_forall_rot_notMem hb.1
  have hc : IsBandFamily (𝓡 3) fun i p => rot v (b i p) :=
    hb.comp_of_injOn (contMDiff_rot v) (LeftInverse.injective (rot_neg_rot v)).injOn
      (fun x _ => injective_mfderiv_of_leftInverse ((contMDiff_rot v).mdifferentiableAt (by simp))
        ((contMDiff_rot (-v)).mdifferentiableAt (by simp)) (rot_neg_rot v))
      fun _ _ => BoundarylessManifold.isInteriorPoint
  let L₁ : FramedLink (𝓡 3) Space := ⟨bandSet fun i p => rot v (b i p), n, _, hc, rfl⟩
  have h01 : L.BandIsotopic L₁ := by
    refine FramedLink.bandIsotopic_of_inverse_families (L := L) (fun u => rot (u • v))
      (fun u => rot (-(u • v))) (contMDiff_rot_smul v) (fun u _ => contMDiff_rot _)
      (fun u _ x => rot_neg_rot _ x) (fun u _ y => ?_) ?_ ?_
    · have h := rot_neg_rot (-(u • v)) y
      rwa [neg_neg] at h
    · rw [zero_smul, (funext rot_zero : rot 0 = id), image_id]
    · rw [one_smul, hL]
      exact bandSet_comp (rot v) b
  -- thin bands around the rotated cores miss the two circles
  obtain ⟨w, hw, hw1, hwU⟩ := hc.exists_pos_forall_thinBand_mem hopen fun i s => by
    rw [hrange]
    exact hv i s
  let L₂ : FramedLink (𝓡 3) Space :=
    ⟨bandSet (thinBand w fun i p => rot v (b i p)), n, _, hc.thinBand hw hw1, rfl⟩
  have h12 : L₁.BandIsotopic L₂ := FramedLink.bandIsotopic_thinBand hc hw hw1 rfl rfl
  -- they come from the source of `j`
  obtain ⟨K, hK⟩ := (hc.thinBand hw hw1).exists_framedLink_image_eq hj hinj hbij (by
    rintro _ ⟨i, s, t, ht, rfl⟩
    exact hwU i s t ht)
  refine ⟨SkeinModule.mk o R A K, ?_⟩
  rw [SkeinModule.map_mk_of_coe_eq hj hinj ho (L' := L₂) hK.symm]
  exact (SkeinModule.mk_eq_of_isotopic modelOrientation R A
    (Relation.EqvGen.trans _ _ _ h01.isotopic h12.isotopic)).symm

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- General position: every framed link of projective space is isotopic to one that misses the
two core circles, so the torus chart induces a surjection of skein modules. -/
theorem surjective_map_torusChart :
    Surjective (SkeinModule.map (thickenedOrientation Surface.torusOrientation) modelOrientation
      R A torusChart) :=
  surjective_map_of_range_eq contMDiff_torusChart injective_torusChart preserves_torusChart
    range_torusChart R A

end Skein.RP3

end
