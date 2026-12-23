/-
Diffeomorphisms of real projective three-space induced by linear isometries of four-space.
-/
import Canon.Lemmas.Skein.ProjectiveSpace.CircleSqrt
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Kirby.FullTwist

/-!
# Symmetries of real projective three-space

A linear isometry `A` of `ℝ⁴` commutes with the antipodal map, so it induces a diffeomorphism
`[x] ↦ [A x]` of real projective three-space.  It preserves the orientation of projective space
when `det A > 0` and reverses it when `det A < 0`.  Two of these diffeomorphisms are used in the
computation of the skein module: the reflection `(z, w) ↦ (z, w̄)` and the swap
`(z, w) ↦ (w, z)` of the two solid tori.

## Main definitions and results

* `Skein.RP3.isometryMap A`, `Skein.RP3.isometryDiffeomorph A`: the map `[x] ↦ [A x]`, as a map
  and as a diffeomorphism; `Skein.RP3.isometryMap_projectiveCover`, `Skein.RP3.isometryMap_point`:
  its values.
* `Skein.RP3.preserves_isometryMap_of_det_pos`, `Skein.RP3.reverses_isometryMap_of_det_neg`: its
  effect on the orientation.
* `Skein.RP3.exists_reflection`: the reflection `(z, w) ↦ (z, w̄)` reverses the orientation and
  keeps the circle `w = 0`.
* `Skein.RP3.exists_swap`: the swap `(z, w) ↦ (w, z)` preserves the orientation and is
  `((l, m), t) ↦ ((l m⁻², m⁻¹), -t)` in the torus chart.
* `Skein.RP3.eq_or_eq_neg_modelOrientation`: projective space has exactly two orientations.
-/

open Metric Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.RP3

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four

/-- The restriction of a linear isometry to the sphere commutes with the antipodal map. -/
theorem sphereEquiv_neg (A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Manifold.sphereEquiv A (-x) = -Manifold.sphereEquiv A x :=
  Subtype.ext (by simp)

/-- The map `[x] ↦ [A x]` of projective space induced by a linear isometry `A` of `ℝ⁴`. -/
def isometryMap (A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) (y : Space) :
    Space :=
  Manifold3.projectiveCover (Manifold.sphereEquiv A (lift y))

/-- The map induced by a linear isometry `A` sends the image of a point `x` of the sphere to the
image of `A x`. -/
theorem isometryMap_projectiveCover
    (A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    isometryMap A (Manifold3.projectiveCover x) =
      Manifold3.projectiveCover (Manifold.sphereEquiv A x) := by
  have h0 : Manifold3.projectiveCover (lift (Manifold3.projectiveCover x)) =
      Manifold3.projectiveCover x := by
    rw [← point_coe, point_lift]
  have h := Manifold3.projectiveCover_eq_iff.1 h0
  unfold isometryMap
  generalize lift (Manifold3.projectiveCover x) = l at h ⊢
  rcases h with rfl | rfl
  · rfl
  · rw [sphereEquiv_neg, Manifold3.projectiveCover_neg]

/-- The map induced by a linear isometry `A` sends the point `[v]` to the point `[A v]`. -/
theorem isometryMap_point (A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    {v : EuclideanSpace ℝ (Fin 4)} (hv : ‖v‖ = 1) : isometryMap A (point v) = point (A v) := by
  have h1 : ‖A v‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hv]
  have h2 : Manifold.sphereEquiv A (unitize v) = unitize (A v) := by
    apply Subtype.ext
    rw [Manifold.coe_sphereEquiv, coe_unitize_of_norm_eq_one hv, coe_unitize_of_norm_eq_one h1]
  rw [point, isometryMap_projectiveCover, h2, point]

/-- The map of projective space induced by a linear isometry is smooth. -/
theorem contMDiff_isometryMap (A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (isometryMap A) := by
  refine (isLocalDiffeomorph_projectiveCover.contMDiff_comp_iff
    Manifold3.projectiveCover_surjective).1 ?_
  have h : isometryMap A ∘ Manifold3.projectiveCover =
      Manifold3.projectiveCover ∘ Manifold.sphereEquiv A :=
    funext (isometryMap_projectiveCover A)
  rw [h]
  exact (Manifold3.contMDiff_projectiveCover.comp (Manifold.contMDiff_sphereEquiv A)).of_le
    le_top

/-- The maps induced by a linear isometry and by its inverse are inverse to each other. -/
theorem isometryMap_symm_isometryMap
    (A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) (y : Space) :
    isometryMap A.symm (isometryMap A y) = y := by
  obtain ⟨x, rfl⟩ := Manifold3.projectiveCover_surjective y
  rw [isometryMap_projectiveCover, isometryMap_projectiveCover]
  exact congrArg Manifold3.projectiveCover ((Manifold.sphereEquiv A).symm_apply_apply x)

/-- The diffeomorphism `[x] ↦ [A x]` of projective space induced by a linear isometry `A` of
`ℝ⁴`. -/
def isometryDiffeomorph (A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) :
    Space ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Space where
  toFun := isometryMap A
  invFun := isometryMap A.symm
  left_inv := isometryMap_symm_isometryMap A
  right_inv y := by
    have h := isometryMap_symm_isometryMap A.symm y
    rwa [LinearIsometryEquiv.symm_symm] at h
  contMDiff_toFun := contMDiff_isometryMap A
  contMDiff_invFun := contMDiff_isometryMap A.symm

/-- The diffeomorphism induced by a linear isometry is the induced map. -/
theorem coe_isometryDiffeomorph (A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) :
    ⇑(isometryDiffeomorph A) = isometryMap A :=
  rfl

/-- The map of projective space induced by a linear isometry of positive determinant preserves
the orientation. -/
theorem preserves_isometryMap_of_det_pos
    (A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (hA : 0 < LinearMap.det (A.toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4))) :
    modelOrientation.Preserves modelOrientation (isometryMap A) := by
  intro y
  obtain ⟨x, rfl⟩ := Manifold3.projectiveCover_surjective y
  exact Manifold.Orientation.PreservesAt.of_semiconj
    ((Manifold.preserves_sphereEquiv_iff 3 A).2 hA x) (Manifold3.preserves_projectiveCover x)
    (Manifold3.preserves_projectiveCover _) (isometryMap_projectiveCover A)
    (((Manifold.contMDiff_sphereEquiv A) x).mdifferentiableAt (by simp))
    ((Manifold3.contMDiff_projectiveCover x).mdifferentiableAt (by simp))
    ((Manifold3.contMDiff_projectiveCover _).mdifferentiableAt (by simp))
    (((contMDiff_isometryMap A) _).mdifferentiableAt (by simp))

/-- The map of projective space induced by a linear isometry of negative determinant reverses
the orientation. -/
theorem reverses_isometryMap_of_det_neg
    (A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (hA : LinearMap.det (A.toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) < 0) :
    modelOrientation.Preserves (-modelOrientation) (isometryMap A) := by
  intro y
  obtain ⟨x, rfl⟩ := Manifold3.projectiveCover_surjective y
  exact Manifold.Orientation.PreservesAt.of_semiconj
    ((Manifold.reverses_sphereEquiv_iff 3 A).2 hA x) (Manifold3.preserves_projectiveCover x)
    (Manifold3.preserves_projectiveCover _).neg_neg (isometryMap_projectiveCover A)
    (((Manifold.contMDiff_sphereEquiv A) x).mdifferentiableAt (by simp))
    ((Manifold3.contMDiff_projectiveCover x).mdifferentiableAt (by simp))
    ((Manifold3.contMDiff_projectiveCover _).mdifferentiableAt (by simp))
    (((contMDiff_isometryMap A) _).mdifferentiableAt (by simp))

/-- The reflection of `ℝ⁴` in the hyperplane orthogonal to the last basis vector: in complex
coordinates, `(z, w) ↦ (z, w̄)`. -/
def conjLast : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (Submodule.span ℝ {(EuclideanSpace.single 3 1 : EuclideanSpace ℝ (Fin 4))})ᗮ.reflection

/-- The reflection changes the sign of the last coordinate and keeps the others. -/
theorem conjLast_apply (v : EuclideanSpace ℝ (Fin 4)) :
    conjLast v = !₂[v 0, v 1, v 2, -v 3] := by
  unfold conjLast
  rw [Submodule.reflection_orthogonal, LinearIsometryEquiv.trans_apply,
    Submodule.reflection_singleton_apply]
  ext i
  fin_cases i <;> simp [EuclideanSpace.inner_single_left]
  ring

/-- The reflection has negative determinant. -/
theorem det_conjLast_neg :
    LinearMap.det (conjLast.toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) < 0 := by
  have hv : (EuclideanSpace.single 3 1 : EuclideanSpace ℝ (Fin 4)) ≠ 0 := by simp
  have h1 := (Submodule.span ℝ
    {(EuclideanSpace.single 3 1 : EuclideanSpace ℝ (Fin 4))})ᗮ.det_reflection
  rw [Submodule.orthogonal_orthogonal, finrank_span_singleton hv, pow_one] at h1
  exact h1.trans_lt (by norm_num)

/-- S1. The reflection `(z, w) ↦ (z, w̄)`: an orientation-reversing diffeomorphism of projective
space which keeps the circle `w = 0`. -/
theorem exists_reflection :
    ∃ ρ : Space ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Space,
      modelOrientation.Preserves (-modelOrientation) ρ ∧
      (-modelOrientation).Preserves modelOrientation ρ ∧ ρ '' coreA = coreA := by
  have h1 : modelOrientation.Preserves (-modelOrientation) (isometryMap conjLast) :=
    reverses_isometryMap_of_det_neg _ det_conjLast_neg
  have h2 : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0 →
      Manifold.sphereEquiv conjLast x = x := by
    intro x hx
    apply Subtype.ext
    rw [Manifold.coe_sphereEquiv, conjLast_apply]
    ext i
    fin_cases i <;> simp [hx.2]
  refine ⟨isometryDiffeomorph conjLast, h1,
    fun y => Manifold.Orientation.PreservesAt.of_neg_right (h1 y), ?_⟩
  rw [coe_isometryDiffeomorph]
  ext y
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [isometryMap_projectiveCover, h2 x hx]
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨Manifold3.projectiveCover x, ⟨x, hx, rfl⟩, ?_⟩
    rw [isometryMap_projectiveCover, h2 x hx]

/-- The swap of the two pairs of coordinates carries `(cos θ · a, sin θ · b)` to
`(cos θ' · b, sin θ' · a)` with `θ' = π / 2 - θ`. -/
theorem swapPairs_torusVec (θ : ℝ) (a b : Circle) :
    Manifold.swapPairs (torusVec θ a b) = torusVec (Real.pi / 2 - θ) b a := by
  rw [Manifold.swapPairs_apply]
  ext i
  fin_cases i <;> simp [torusVec, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]

/-- The colatitude of the opposite level is the complementary angle. -/
theorem angle_neg (t : ℝ) : angle (-t) = Real.pi / 2 - angle t := by
  unfold angle
  rw [Real.arctan_neg]
  ring

/-- S1. The swap `(z, w) ↦ (w, z)`: an orientation-preserving diffeomorphism of projective space
which exchanges the two solid tori; in the torus chart it is
`((l, m), t) ↦ ((l m⁻², m⁻¹), -t)`. -/
theorem exists_swap :
    ∃ σ : Space ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Space,
      modelOrientation.Preserves modelOrientation σ ∧
      ∀ (l m : Circle) (t : ℝ),
        σ (torusChart ((l, m), t)) = torusChart ((l * m⁻¹ ^ 2, m⁻¹), -t) := by
  refine ⟨isometryDiffeomorph Manifold.swapPairs,
    preserves_isometryMap_of_det_pos _ (by rw [Kirby.det_swapPairs]; exact one_pos), ?_⟩
  intro l m t
  have h1 : l * m⁻¹ ^ 2 = (circleSqrt l / m) ^ 2 := by
    rw [div_pow, circleSqrt_sq, inv_pow, div_eq_mul_inv]
  have h2 : m⁻¹ = circleSqrt l / m / circleSqrt l := by
    rw [div_div, mul_comm, ← div_div, div_self', one_div]
  rw [coe_isometryDiffeomorph, h1]
  conv_rhs => rw [h2]
  rw [torusChart_sq_div, angle_neg, ← swapPairs_torusVec, torusChart,
    isometryMap_point _ (norm_torusVec _ _ _)]

/-- S1 (or R1). Projective space is connected, so it has two orientations. -/
theorem eq_or_eq_neg_modelOrientation (o : Manifold.Orientation (𝓡 3) Space) :
    o = modelOrientation ∨ o = -modelOrientation :=
  Manifold.Orientation.eq_or_eq_neg o modelOrientation

end Skein.RP3
