/-
Diffeomorphisms of the flat torus given by integer matrices of determinant one.
-/
import Canon.Lemmas.Bordism.FlatTorusCircleProduct
import Canon.Lemmas.Manifold.Orientation.EuclideanDeterminant
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Integer matrices acting on the flat torus

A square matrix `M` with integer entries maps the lattice `ℤᵈ` into itself, so the linear map
`x ↦ M x` of `ℝᵈ` descends to a map of the torus `ℝᵈ / ℤᵈ`.  For a matrix of determinant one the
map of the torus is a diffeomorphism, which preserves the standard orientation.  In dimension two
these are the diffeomorphisms of the torus up to isotopy: the matrix with the rows `(1, 1)` and
`(0, 1)` gives a Dehn twist.

## Main definitions and results

* `Manifold.FlatTorus.latticeMap M`: the linear map `x ↦ M x` of `ℝᵈ`, with its value
  `Manifold.FlatTorus.latticeMap_apply`, and `Manifold.FlatTorus.det_latticeMap`: its
  determinant is the determinant of `M`.
* `Manifold.FlatTorus.matrixMap M`: the map of the torus, the class of `x` going to the class of
  `M x` (`Manifold.FlatTorus.matrixMap_proj`); `Manifold.FlatTorus.matrixMap_one` and
  `Manifold.FlatTorus.matrixMap_mul`: the identity matrix gives the identity and a product of
  matrices gives the composite.
* `Manifold.FlatTorus.matrixDiffeo S`: the diffeomorphism of the torus with a matrix `S` of the
  special linear group `SL(d, ℤ)`; `Manifold.FlatTorus.preserves_matrixDiffeo`: it preserves
  the standard orientation.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Manifold

namespace FlatTorus

variable {d : ℕ}

/-- The linear map `x ↦ M x` of `ℝᵈ` with the integer matrix `M`. -/
def latticeMap (M : Matrix (Fin d) (Fin d) ℤ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (M.map (Int.cast : ℤ → ℝ))

/-- The coordinates of `M x`. -/
theorem latticeMap_apply (M : Matrix (Fin d) (Fin d) ℤ) (x : EuclideanSpace ℝ (Fin d))
    (i : Fin d) : latticeMap M x i = ∑ j, (M i j : ℝ) * x j := by
  change (Matrix.toEuclideanCLM (𝕜 := ℝ) (M.map (Int.cast : ℤ → ℝ)) x).ofLp i = _
  rw [Matrix.ofLp_toEuclideanCLM]
  rfl

/-- The identity matrix gives the identity of `ℝᵈ`. -/
theorem latticeMap_one : latticeMap (1 : Matrix (Fin d) (Fin d) ℤ) = 1 := by
  rw [latticeMap, Matrix.map_one _ Int.cast_zero Int.cast_one, map_one]

/-- A product of matrices gives the composite of the linear maps. -/
theorem latticeMap_mul (M N : Matrix (Fin d) (Fin d) ℤ) :
    latticeMap (M * N) = latticeMap M * latticeMap N := by
  have h : (M * N).map (Int.cast : ℤ → ℝ) = M.map (Int.cast : ℤ → ℝ) * N.map (Int.cast : ℤ → ℝ) :=
    Matrix.map_mul (f := Int.castRingHom ℝ)
  rw [latticeMap, h, map_mul]
  rfl

/-- The determinant of the linear map `x ↦ M x` is the determinant of the matrix `M`. -/
theorem det_latticeMap (M : Matrix (Fin d) (Fin d) ℤ) :
    LinearMap.det (latticeMap M : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      (M.det : ℝ) := by
  rw [latticeMap, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
    Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
  exact (RingHom.map_det (Int.castRingHom ℝ) M).symm

/-- The map of the torus `ℝᵈ / ℤᵈ` with the integer matrix `M`: the point with the coordinates
`qⱼ` goes to the point with the coordinates `∑ⱼ Mᵢⱼ qⱼ`, so that the class of `x` goes to the
class of `M x`. -/
def matrixMap (M : Matrix (Fin d) (Fin d) ℤ) (q : FlatTorus d) : FlatTorus d :=
  fun i => ∑ j, M i j • q j

/-- The map of the torus with the matrix `M` sends the class of `x` to the class of `M x`. -/
theorem matrixMap_proj (M : Matrix (Fin d) (Fin d) ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    matrixMap M (proj x) = proj (latticeMap M x) := by
  funext i
  change ∑ j, M i j • ((x j : ℝ) : AddCircle (1 : ℝ)) =
    ((latticeMap M x i : ℝ) : AddCircle (1 : ℝ))
  rw [latticeMap_apply]
  refine (Finset.sum_congr rfl fun j _ => ?_).trans
    (map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) _ _).symm
  rw [← zsmul_eq_mul]
  rfl

/-- The identity matrix gives the identity of the torus. -/
theorem matrixMap_one (q : FlatTorus d) : matrixMap (1 : Matrix (Fin d) (Fin d) ℤ) q = q := by
  obtain ⟨x, rfl⟩ := proj_surjective q
  rw [matrixMap_proj, latticeMap_one]
  rfl

/-- A product of matrices gives the composite of the maps of the torus. -/
theorem matrixMap_mul (M N : Matrix (Fin d) (Fin d) ℤ) (q : FlatTorus d) :
    matrixMap (M * N) q = matrixMap M (matrixMap N q) := by
  obtain ⟨x, rfl⟩ := proj_surjective q
  rw [matrixMap_proj, matrixMap_proj, matrixMap_proj, latticeMap_mul]
  rfl

/-- The map of the torus with an integer matrix is continuous. -/
theorem continuous_matrixMap (M : Matrix (Fin d) (Fin d) ℤ) : Continuous (matrixMap M) := by
  refine continuous_pi fun i => continuous_finsetSum _ fun j _ => ?_
  exact (continuous_apply j).zsmul (M i j)

/-- The linear automorphism `x ↦ S x` of `ℝᵈ` with an integer matrix `S` of determinant one;
its inverse is given by the inverse matrix. -/
def latticeEquiv (S : Matrix.SpecialLinearGroup (Fin d) ℤ) :
    EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ContinuousLinearEquiv.equivOfInverse (latticeMap S.1) (latticeMap (S⁻¹).1)
    (fun x => by
      have h : latticeMap (S⁻¹).1 * latticeMap S.1 = 1 := by
        rw [← latticeMap_mul, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
          Matrix.SpecialLinearGroup.coe_one, latticeMap_one]
      exact congrArg (fun T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) => T x) h)
    (fun x => by
      have h : latticeMap S.1 * latticeMap (S⁻¹).1 = 1 := by
        rw [← latticeMap_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
          Matrix.SpecialLinearGroup.coe_one, latticeMap_one]
      exact congrArg (fun T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) => T x) h)

/-- The covering projection intertwines the linear automorphism of `ℝᵈ` and the map of the
torus given by the same matrix. -/
theorem matrixMap_comp_proj (S : Matrix.SpecialLinearGroup (Fin d) ℤ) :
    matrixMap S.1 ∘ proj = proj ∘ latticeEquiv S :=
  funext fun x => matrixMap_proj S.1 x

/-- The map of the torus with an integer matrix of determinant one is a bijection: the inverse
matrix gives its inverse. -/
theorem bijective_matrixMap (S : Matrix.SpecialLinearGroup (Fin d) ℤ) :
    Function.Bijective (matrixMap S.1 : FlatTorus d → FlatTorus d) := by
  refine Function.bijective_iff_has_inverse.2 ⟨matrixMap (S⁻¹).1, fun q => ?_, fun q => ?_⟩
  · rw [← matrixMap_mul, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, matrixMap_one]
  · rw [← matrixMap_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, matrixMap_one]

/-- The map of the torus with an integer matrix of determinant one is a local
diffeomorphism. -/
theorem isLocalDiffeomorph_matrixMap (S : Matrix.SpecialLinearGroup (Fin d) ℤ) :
    IsLocalDiffeomorph (𝓡 d) (𝓡 d) ∞ (matrixMap S.1 : FlatTorus d → FlatTorus d) := by
  intro q
  obtain ⟨x, rfl⟩ := proj_surjective q
  refine IsLocalDiffeomorphAt.of_comp_right (isLocalDiffeomorph_proj ∞ x) ?_
  rw [matrixMap_comp_proj]
  exact IsLocalDiffeomorphAt.comp (𝓡 d) (FlatTorus d)
    ((latticeEquiv S).toDiffeomorph.isLocalDiffeomorph x) (isLocalDiffeomorph_proj ∞ _)

/-- The diffeomorphism of the torus `ℝᵈ / ℤᵈ` with an integer matrix `S` of determinant one:
the class of `x` goes to the class of `S x`. -/
def matrixDiffeo (S : Matrix.SpecialLinearGroup (Fin d) ℤ) :
    FlatTorus d ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ FlatTorus d :=
  (isLocalDiffeomorph_matrixMap S).diffeomorphOfBijective (bijective_matrixMap S)

/-- The diffeomorphism of the torus with the matrix `S` sends the class of `x` to the class of
`S x`. -/
theorem matrixDiffeo_proj (S : Matrix.SpecialLinearGroup (Fin d) ℤ)
    (x : EuclideanSpace ℝ (Fin d)) : matrixDiffeo S (proj x) = proj (latticeMap S.1 x) :=
  matrixMap_proj S.1 x

/-- The diffeomorphism of the torus with an integer matrix of determinant one preserves the
standard orientation. -/
theorem preserves_matrixDiffeo (S : Matrix.SpecialLinearGroup (Fin d) ℤ) :
    (orientation d).Preserves (orientation d) (matrixDiffeo S) := by
  intro q
  obtain ⟨x, rfl⟩ := proj_surjective q
  have h : (matrixDiffeo S : FlatTorus d → FlatTorus d) ∘ proj = proj ∘ latticeEquiv S :=
    matrixMap_comp_proj S
  have hdet : 0 < LinearMap.det ((latticeEquiv S).toLinearEquiv :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := by
    have h1 : ((latticeEquiv S).toLinearEquiv :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
        (latticeMap S.1 : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := rfl
    rw [h1, det_latticeMap, S.2]
    simp
  refine Orientation.PreservesAt.of_comp_right (preserves_proj d x) ?_
    (((matrixDiffeo S).mdifferentiable (by simp)) (proj x))
    ((contMDiff_proj 1 x).mdifferentiableAt one_ne_zero)
  rw [h]
  exact Orientation.PreservesAt.comp (preserves_proj d (latticeEquiv S x))
    ((Orientation.euclidean_preserves_continuousLinearEquiv_iff (latticeEquiv S)).2 hdet x)
    ((contMDiff_proj 1 _).mdifferentiableAt one_ne_zero)
    ((latticeEquiv S).differentiableAt.mdifferentiableAt)

end FlatTorus

end Manifold
