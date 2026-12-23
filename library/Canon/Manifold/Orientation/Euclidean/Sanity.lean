/-
Tests for the standard orientation of Euclidean space.
-/
import Canon.Manifold.Orientation.Euclidean
import Canon.AlgebraicTopology.FactorizationHomology.Basic
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Knot.StereographicOrientation

/-!
# Tests for `Manifold.Orientation.euclidean`

Positive bases of `ℝⁿ` for the standard orientation: the standard basis, the criterion by the
determinant of the matrix of coordinates, the orderings of the standard basis (positive exactly
for even permutations), the right-hand rule in `ℝ³`, and bases that are not positive.  Maps: the
criterion by the Jacobian determinant, linear automorphisms (positive determinant preserves,
negative reverses), translations, the map `x ↦ -x` (preserving exactly in even dimension) and
reflections.  The standard orientation and its reverse are the two orientations of `ℝⁿ`.  Links
with the orientation of the line used for intervals, with the standard orientation of a segment,
with the standard orientation of the 3-sphere through the stereographic projection and with the
oriented manifold `ℝⁿ` of the category `OrientedMfld`.
-/

namespace Manifold.EuclideanSanity

open scoped Manifold
open Module Matrix

/-- Value: the standard basis `e₀, …, eₙ₋₁`, in this order, is positive at every point. -/
theorem standardBasis_positive (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm)).orientation =
      (Orientation.euclidean n).toFun x :=
  orientation_basisFun_reindex n x

/-- Characterisation: a basis of the tangent space at a point of `ℝⁿ` is positive exactly when
the matrix whose columns are the coordinates of its vectors has positive determinant. -/
theorem positive_basis_iff_det_pos {n : ℕ}
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    b.orientation = (Orientation.euclidean n).toFun x ↔
      0 < (Matrix.of fun a c : Fin n =>
        b (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm c) a).det :=
  orientation_eq_euclidean_iff b x

/-- In dimension zero every basis, that is the empty one, is positive. -/
theorem zero_basis_positive
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) ℝ (EuclideanSpace ℝ (Fin 0)))
    (x : EuclideanSpace ℝ (Fin 0)) : b.orientation = (Orientation.euclidean 0).toFun x := by
  rw [orientation_eq_euclidean_iff, Matrix.det_fin_zero]
  exact one_pos

/-- Non-example: negating one vector of a positive basis gives a basis that is not positive. -/
theorem negated_vector_not_positive {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (EuclideanSpace ℝ (Fin n)))
    (hb : b.orientation = (Orientation.euclidean n).toFun x)
    (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) :
    (b.unitsSMul (Function.update 1 i (-1))).orientation ≠ (Orientation.euclidean n).toFun x :=
  Orientation.unitsSMul_orientation_ne_euclidean x b hb i

/-- The standard basis taken in the order given by a permutation `σ`, with `eᵢ` in the place
`σ i`, is positive exactly when `σ` is even. -/
theorem permuted_standardBasis_positive_iff {n : ℕ} (σ : Equiv.Perm (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex
        (σ.trans (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm))).orientation =
      (Orientation.euclidean n).toFun x ↔ Equiv.Perm.sign σ = 1 :=
  Orientation.basisFun_reindex_perm_orientation_eq_euclidean_iff σ x

/-- Non-example in the plane: the basis `e₁, e₀` is not positive. -/
theorem plane_swapped_not_positive (x : EuclideanSpace ℝ (Fin 2)) :
    ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
        ((Equiv.swap (0 : Fin 2) 1).trans
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm))).orientation ≠
      (Orientation.euclidean 2).toFun x := by
  intro h
  rw [Orientation.basisFun_reindex_perm_orientation_eq_euclidean_iff,
    Equiv.Perm.sign_swap (by decide)] at h
  exact absurd h (by decide)

/-- Value in space: the basis `e₂, e₀, e₁`, a cyclic reordering of the standard basis, is
positive. -/
theorem space_cyclic_positive (x : EuclideanSpace ℝ (Fin 3)) :
    ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
        ((finRotate 3).trans
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm))).orientation =
      (Orientation.euclidean 3).toFun x := by
  rw [Orientation.basisFun_reindex_perm_orientation_eq_euclidean_iff, sign_finRotate]
  norm_num

/-- The right-hand rule: a basis `u, v, u × v` of `ℝ³` is positive. -/
theorem right_hand_rule (x : EuclideanSpace ℝ (Fin 3))
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3)))
    (hb : (b (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm 2)).ofLp =
      (b (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm 0)).ofLp ⨯₃
        (b (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm 1)).ofLp) :
    b.orientation = (Orientation.euclidean 3).toFun x :=
  Orientation.orientation_eq_euclidean_of_cross x b hb

/-- The right-hand rule is not empty: the standard basis `e₀, e₁, e₂` of `ℝ³` satisfies
`e₂ = e₀ × e₁`, and it is positive. -/
theorem exists_right_handed_basis (x : EuclideanSpace ℝ (Fin 3)) :
    ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3)),
      (b (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm 2)).ofLp =
        (b (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm 0)).ofLp ⨯₃
          (b (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm 1)).ofLp ∧
      b.orientation = (Orientation.euclidean 3).toFun x := by
  have hb : (((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm))
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm 2)).ofLp =
      (((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm))
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm 0)).ofLp ⨯₃
        (((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm))
            (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm 1)).ofLp := by
    ext i
    fin_cases i <;> simp [cross_apply, Basis.reindex_apply]
  exact ⟨_, hb, Orientation.orientation_eq_euclidean_of_cross x _ hb⟩

/-- The standard orientation is not its own reverse. -/
theorem ne_neg (n : ℕ) : Orientation.euclidean n ≠ -Orientation.euclidean n :=
  Orientation.euclidean_ne_neg n

/-- Euclidean space has exactly two orientations, the standard one and its reverse. -/
theorem eq_or_eq_neg {n : ℕ} (o : Orientation (𝓡 n) (EuclideanSpace ℝ (Fin n))) :
    o = Orientation.euclidean n ∨ o = -Orientation.euclidean n :=
  Orientation.eq_euclidean_or_eq_neg o

/-- A map of `ℝⁿ` to itself preserves the standard orientation at a point exactly when its
Jacobian determinant there, the determinant of the images of the standard basis vectors under
its derivative, is positive. -/
theorem preservesAt_iff_jacobian_pos {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} :
    (Orientation.euclidean n).PreservesAt (Orientation.euclidean n) f x ↔
      0 < (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det
        fun j => fderiv ℝ f x (EuclideanSpace.single j (1 : ℝ)) :=
  Orientation.euclidean_preservesAt_iff_det_pos

/-- A linear automorphism of `ℝⁿ` preserves the standard orientation exactly when its
determinant is positive. -/
theorem linear_preserves_iff_det_pos {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    (Orientation.euclidean n).Preserves (Orientation.euclidean n) A ↔
      0 < LinearMap.det (A.toLinearEquiv : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) :=
  Orientation.euclidean_preserves_continuousLinearEquiv_iff A

/-- A linear automorphism of `ℝⁿ` reverses the standard orientation exactly when its determinant
is negative. -/
theorem linear_reverses_iff_det_neg {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    (Orientation.euclidean n).Reverses (Orientation.euclidean n) A ↔
      LinearMap.det (A.toLinearEquiv : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) < 0 :=
  Orientation.euclidean_reverses_continuousLinearEquiv_iff A

/-- Value: the identity map of `ℝⁿ` preserves the standard orientation and does not reverse
it. -/
theorem refl_preserves_and_not_reverses (n : ℕ) :
    (Orientation.euclidean n).Preserves (Orientation.euclidean n)
        (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))) ∧
      ¬ (Orientation.euclidean n).Reverses (Orientation.euclidean n)
        (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))) :=
  have hdet : LinearMap.det ((ContinuousLinearEquiv.refl ℝ
      (EuclideanSpace ℝ (Fin n))).toLinearEquiv : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) = 1 :=
    LinearMap.det_id
  ⟨(linear_preserves_iff_det_pos _).2 (by rw [hdet]; exact one_pos),
    fun h => absurd ((linear_reverses_iff_det_neg _).1 h) (by rw [hdet]; norm_num)⟩

/-- Translations preserve the standard orientation. -/
theorem translation_preserves {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) :
    (Orientation.euclidean n).Preserves (Orientation.euclidean n) (fun x => c + x) :=
  Orientation.euclidean_preserves_add_left c

/-- The map `x ↦ -x` of `ℝⁿ` preserves the standard orientation exactly when `n` is even. -/
theorem neg_preserves_iff_even (n : ℕ) :
    (Orientation.euclidean n).Preserves (Orientation.euclidean n)
      (fun x : EuclideanSpace ℝ (Fin n) => -x) ↔ Even n :=
  Orientation.euclidean_preserves_neg_iff n

/-- Non-example: the map `x ↦ -x` of `ℝ³` does not preserve the standard orientation. -/
theorem space_neg_not_preserves :
    ¬ (Orientation.euclidean 3).Preserves (Orientation.euclidean 3)
      (fun x : EuclideanSpace ℝ (Fin 3) => -x) :=
  fun h => absurd ((Orientation.euclidean_preserves_neg_iff 3).1 h) (by decide)

/-- The reflection in the hyperplane orthogonal to a nonzero vector reverses the standard
orientation. -/
theorem reflection_reverses {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (hv : v ≠ 0) :
    (Orientation.euclidean n).Reverses (Orientation.euclidean n)
      ((Submodule.span ℝ {v})ᗮ.reflection) :=
  Orientation.euclidean_reverses_reflection v hv

/-- Link with the orientation of the line used for intervals: the standard orientation of `ℝ¹`
is the constant orientation given by `Manifold.Orientation.line`. -/
theorem one_eq_ofModel_line :
    Orientation.euclidean 1 = Orientation.ofModel (𝓡 1) Orientation.line :=
  Orientation.euclidean_one_eq_ofModel_line

/-- On the line a basis is positive exactly when its vector points in the direction of the
increasing coordinate: the vector field `∂ₜ` is positive. -/
theorem line_positive_iff (x : EuclideanSpace ℝ (Fin 1))
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (EuclideanSpace ℝ (Fin 1))) :
    b.orientation = (Orientation.euclidean 1).toFun x ↔
      0 < b (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm 0) 0 :=
  Orientation.orientation_eq_euclidean_one_iff x b

/-- Link with the standard orientation of a segment, in which the increasing parameter is
positive: the inclusion of the segment `[x, y]` into the line `ℝ¹` preserves orientation. -/
theorem segment_inclusion_preserves (x y : ℝ) [Fact (x < y)] :
    (Orientation.icc x y).Preserves (Orientation.euclidean 1)
      (fun s : Set.Icc x y => EuclideanSpace.single (0 : Fin 1) (s : ℝ)) :=
  Orientation.preserves_icc_euclidean x y

/-- Link with the standard orientation of the 3-sphere, the boundary orientation of the unit
ball of `ℝ⁴`: the inverse stereographic projection `ℝ³ → S³` preserves orientation. -/
theorem three_preserves_stereoInv :
    (Orientation.euclidean 3).Preserves (sphereOrientation 3) Knot.stereoInv :=
  Knot.preserves_stereoInv

/-- Link with `OrientedMfld.euclidean`, the oriented manifold `ℝⁿ` of the category of oriented
manifolds: an open embedding of `ℝⁿ` in itself is a morphism of that category exactly when it
preserves the standard orientation. -/
theorem exists_orientedMfld_hom_iff {n : ℕ} (φ : SmoothMfld.euclidean n ⟶ SmoothMfld.euclidean n) :
    (∃ ψ : OrientedMfld.euclidean n ⟶ OrientedMfld.euclidean n, ψ.1 = φ) ↔
      (Orientation.euclidean n).Preserves (Orientation.euclidean n) φ := by
  have h (x : EuclideanSpace ℝ (Fin n)) :
      (1 : SignType) = 1 * SmoothMfld.jacobianSign (M := .euclidean n) (N := .euclidean n) φ x ↔
        (Orientation.euclidean n).PreservesAt (Orientation.euclidean n) φ x := by
    have hd := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det_comp
      (fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x : _ →ₗ[ℝ] _)
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    rw [Basis.det_self, mul_one] at hd
    rw [one_mul, eq_comm, SmoothMfld.jacobianSign, sign_eq_one_iff, mfderiv_eq_fderiv,
      Orientation.euclidean_preservesAt_iff_det_pos]
    exact iff_of_eq (congrArg (0 < ·) (hd.symm.trans (congrArg _ (funext fun j ↦ by simp))))
  exact ⟨fun ⟨ψ, hψ⟩ x ↦ (h x).1 (hψ ▸ ψ.2 x), fun hφ ↦ ⟨⟨φ, fun x ↦ (h x).2 (hφ x)⟩, rfl⟩⟩

end Manifold.EuclideanSanity
