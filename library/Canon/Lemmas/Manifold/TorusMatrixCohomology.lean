/-
The action of integer matrices on the first cohomology of the flat torus of dimension two.
-/
import Canon.Lemmas.Manifold.FlatTorusMatrix

/-!
# Integer matrices and the first cohomology of the torus

The map of the torus `ℝ² / ℤ²` given by an integer matrix `M` carries the segment between two
points of the plane, read in the torus, to the segment between their images under `x ↦ M x`.
A `1`-cocycle takes on the segment from the origin to the point `(m, n)` of the lattice the value
`m p₁ + n p₂`, where `p₁` and `p₂` are the periods of its class, its values on the lower side and
on the left side of the unit square.  Hence the periods of the pull-back of a class `v` along the
map with the matrix `M` are `M₀₀ p₁(v) + M₁₀ p₂(v)` and `M₀₁ p₁(v) + M₁₁ p₂(v)`: the pull-back
acts on the periods by the transpose of `M`.

## Main definitions and results

* `Manifold.FlatTorus.map_matrixContinuousMap_seg`: the image of a segment.
* `Manifold.FlatTorus.apply_seg_pt_intCast`: the value of a cocycle on a segment of the lattice.
* `Manifold.FlatTorus.periodOne_map_matrixContinuousMap`,
  `Manifold.FlatTorus.periodTwo_map_matrixContinuousMap`: the periods of a pulled back class.
* `Manifold.FlatTorus.dehnTwist`: the Dehn twist `(x, y) ↦ (x + y, y)` of the torus, a
  diffeomorphism which preserves orientation (`Manifold.FlatTorus.preserves_dehnTwist`);
  `Manifold.FlatTorus.map_dehnTwist_windingClassOne`,
  `Manifold.FlatTorus.map_dehnTwist_windingClassTwo`: it pulls the first winding class back to
  the sum of the two winding classes and fixes the second.
-/

open scoped Manifold ContDiff
open AlgebraicTopology CategoryTheory Simplicial Opposite

noncomputable section

namespace Manifold

namespace FlatTorus

section Segments

variable {d : ℕ}

/-- The map of the torus with the integer matrix `M`, as a continuous map. -/
def matrixContinuousMap (M : Matrix (Fin d) (Fin d) ℤ) : C(FlatTorus d, FlatTorus d) :=
  ⟨matrixMap M, continuous_matrixMap M⟩

/-- The map of the torus with the matrix `M` carries a segment of `ℝᵈ` read in the torus to the
segment between the images of its end points under `x ↦ M x`. -/
theorem map_matrixContinuousMap_seg (M : Matrix (Fin d) (Fin d) ℤ)
    (P Q : EuclideanSpace ℝ (Fin d)) :
    (TopCat.toSSet.map (TopCat.ofHom (matrixContinuousMap M))).app (op ⦋1⦌)
        (SingularSimplex.seg (projMap d) P Q) =
      SingularSimplex.seg (projMap d) (latticeMap M P) (latticeMap M Q) := by
  refine SingularSimplex.ext_toMap fun s => ?_
  change matrixMap M (SingularSimplex.toMap (SingularSimplex.seg (projMap d) P Q) s) =
    SingularSimplex.toMap (SingularSimplex.seg (projMap d) (latticeMap M P) (latticeMap M Q)) s
  rw [SingularSimplex.seg, SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap,
    SingularSimplex.seg, SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap]
  change matrixMap M (proj (SingularSimplex.affine ![P, Q] s)) =
    proj (SingularSimplex.affine ![latticeMap M P, latticeMap M Q] s)
  rw [SingularSimplex.affine_pair, SingularSimplex.affine_pair, matrixMap_proj, map_add, map_smul,
    map_smul]

end Segments

section Periods

variable (R : Type*) [CommRing R]

/-- The point of the plane with the integer coordinates `m` and `n` lies over the base point of
the product of two circles. -/
theorem cover_pt_intCast (m n : ℤ) :
    TorusCup.cover ((pt m n) 0, (pt m n) 1) = TorusCup.base := by
  have h : ∀ k : ℤ, ((k : ℝ) : UnitAddCircle) = 0 := fun k =>
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨k, by simp⟩
  exact Prod.ext (h m) (h n)

/-- **The value of a cocycle on a segment of the lattice.**  A `1`-cocycle `φ` of the torus
`ℝ² / ℤ²` takes on the segment from the origin to the point `(m, n)` of the lattice the value
`m p₁ + n p₂`, where `p₁` and `p₂` are the periods of its class. -/
theorem apply_seg_pt_intCast (φ : singularCocyclesB R (FlatTorus 2) R 1) (m n : ℤ) :
    φ.1 (SingularSimplex.seg (projMap 2) (pt 0 0) (pt m n)) =
      m • periodOne R (Submodule.Quotient.mk φ) + n • periodTwo R (Submodule.Quotient.mk φ) := by
  rw [← singularCohomologyOneEquivHom_map_ofProd_segLoop R φ (pt 0 0) (pt m n)
    TorusCup.cover_zero (cover_pt_intCast m n)]
  have hloop : Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      (TorusCup.segLoop ((pt 0 0) 0, (pt 0 0) 1) ((pt m n) 0, (pt m n) 1)
        TorusCup.cover_zero (cover_pt_intCast m n)))) =
      m • TorusCup.loopOne + n • TorusCup.loopTwo := by
    apply TorusCup.eq_of_windOne_eq_of_windTwo_eq
    · refine (TorusCup.windOne_segLoop _ _ _ _ m (by simp [pt])).trans ?_
      rw [map_add, map_zsmul, map_zsmul, TorusCup.windOne_loopOne, TorusCup.windOne_loopTwo]
      simp
    · refine (TorusCup.windTwo_segLoop _ _ _ _ n (by simp [pt])).trans ?_
      rw [map_add, map_zsmul, map_zsmul, TorusCup.windTwo_loopOne, TorusCup.windTwo_loopTwo]
      simp
  rw [hloop, map_add, map_zsmul, map_zsmul]
  rfl

/-- The linear map of an integer matrix fixes the origin of the plane. -/
theorem latticeMap_pt_zero (M : Matrix (Fin 2) (Fin 2) ℤ) : latticeMap M (pt 0 0) = pt 0 0 := by
  ext i
  fin_cases i <;> simp [latticeMap_apply, pt, Fin.sum_univ_two]

/-- The linear map of an integer matrix sends the first basis vector of the plane to the first
column of the matrix. -/
theorem latticeMap_pt_one_zero (M : Matrix (Fin 2) (Fin 2) ℤ) :
    latticeMap M (pt 1 0) = pt (M 0 0) (M 1 0) := by
  ext i
  fin_cases i <;> simp [latticeMap_apply, pt, Fin.sum_univ_two]

/-- The linear map of an integer matrix sends the second basis vector of the plane to the second
column of the matrix. -/
theorem latticeMap_pt_zero_one (M : Matrix (Fin 2) (Fin 2) ℤ) :
    latticeMap M (pt 0 1) = pt (M 0 1) (M 1 1) := by
  ext i
  fin_cases i <;> simp [latticeMap_apply, pt, Fin.sum_univ_two]

/-- **The first period of a pulled back class.**  The pull-back of a class `v` of the first
cohomology of the torus `ℝ² / ℤ²` along the map with the integer matrix `M` has the first period
`M₀₀ p₁(v) + M₁₀ p₂(v)`: the lower side of the unit square goes to the segment from the origin
to the first column of `M`. -/
theorem periodOne_map_matrixContinuousMap (M : Matrix (Fin 2) (Fin 2) ℤ)
    (v : singularCohomologyB R (FlatTorus 2) R 1) :
    periodOne R (singularCohomologyB.map R R 1 (matrixContinuousMap M) v) =
      M 0 0 • periodOne R v + M 1 0 • periodTwo R v := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq v
  rw [singularCohomologyB.map_mk, periodOne_mk, coe_singularCocycleMap, singularCochainMap_apply,
    map_matrixContinuousMap_seg, latticeMap_pt_zero, latticeMap_pt_one_zero, apply_seg_pt_intCast]

/-- **The second period of a pulled back class.**  The pull-back of a class `v` of the first
cohomology of the torus `ℝ² / ℤ²` along the map with the integer matrix `M` has the second
period `M₀₁ p₁(v) + M₁₁ p₂(v)`: the left side of the unit square goes to the segment from the
origin to the second column of `M`. -/
theorem periodTwo_map_matrixContinuousMap (M : Matrix (Fin 2) (Fin 2) ℤ)
    (v : singularCohomologyB R (FlatTorus 2) R 1) :
    periodTwo R (singularCohomologyB.map R R 1 (matrixContinuousMap M) v) =
      M 0 1 • periodOne R v + M 1 1 • periodTwo R v := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq v
  rw [singularCohomologyB.map_mk, periodTwo_mk, coe_singularCocycleMap, singularCochainMap_apply,
    map_matrixContinuousMap_seg, latticeMap_pt_zero, latticeMap_pt_zero_one, apply_seg_pt_intCast]

end Periods

section DehnTwist

variable (R : Type*) [CommRing R]

/-- The matrix with the rows `(1, 1)` and `(0, 1)`, of determinant one. -/
def dehnTwistMatrix : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩

/-- The **Dehn twist** of the torus `ℝ² / ℤ²` along its first circle: the diffeomorphism
`(x, y) ↦ (x + y, y)`, given by the matrix with the rows `(1, 1)` and `(0, 1)`. -/
def dehnTwist : FlatTorus 2 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ FlatTorus 2 :=
  matrixDiffeo dehnTwistMatrix

/-- The Dehn twist sends the class of `(a, b)` to the class of `(a + b, b)`. -/
theorem dehnTwist_proj (a b : ℝ) : dehnTwist (proj (pt a b)) = proj (pt (a + b) b) := by
  refine (matrixDiffeo_proj dehnTwistMatrix (pt a b)).trans (congrArg proj ?_)
  ext i
  fin_cases i <;> simp [latticeMap_apply, pt, Fin.sum_univ_two, dehnTwistMatrix]

/-- The Dehn twist preserves the standard orientation of the torus. -/
theorem preserves_dehnTwist : (orientation 2).Preserves (orientation 2) dehnTwist :=
  preserves_matrixDiffeo dehnTwistMatrix

/-- The Dehn twist keeps the first period of a class of the first cohomology. -/
theorem periodOne_map_dehnTwist (v : singularCohomologyB R (FlatTorus 2) R 1) :
    periodOne R (singularCohomologyB.map R R 1 ⟨dehnTwist, dehnTwist.continuous⟩ v) =
      periodOne R v := by
  refine (periodOne_map_matrixContinuousMap R dehnTwistMatrix.1 v).trans ?_
  simp [dehnTwistMatrix]

/-- The second period of the pull-back of a class of the first cohomology along the Dehn twist
is the sum of the two periods of the class. -/
theorem periodTwo_map_dehnTwist (v : singularCohomologyB R (FlatTorus 2) R 1) :
    periodTwo R (singularCohomologyB.map R R 1 ⟨dehnTwist, dehnTwist.continuous⟩ v) =
      periodOne R v + periodTwo R v := by
  refine (periodTwo_map_matrixContinuousMap R dehnTwistMatrix.1 v).trans ?_
  simp [dehnTwistMatrix]

/-- The Dehn twist pulls the first winding class back to the sum of the two winding classes:
`d(x + y) = dx + dy`. -/
theorem map_dehnTwist_windingClassOne :
    singularCohomologyB.map R R 1 ⟨dehnTwist, dehnTwist.continuous⟩ (windingClassOne R) =
      windingClassOne R + windingClassTwo R := by
  refine eq_of_periodOne_eq_of_periodTwo_eq R ?_ ?_
  · rw [periodOne_map_dehnTwist, map_add, periodOne_windingClassOne, periodOne_windingClassTwo,
      add_zero]
  · rw [periodTwo_map_dehnTwist, map_add, periodOne_windingClassOne, periodTwo_windingClassOne,
      periodTwo_windingClassTwo, add_zero, zero_add]

/-- The Dehn twist fixes the second winding class. -/
theorem map_dehnTwist_windingClassTwo :
    singularCohomologyB.map R R 1 ⟨dehnTwist, dehnTwist.continuous⟩ (windingClassTwo R) =
      windingClassTwo R := by
  refine eq_of_periodOne_eq_of_periodTwo_eq R ?_ ?_
  · rw [periodOne_map_dehnTwist]
  · rw [periodTwo_map_dehnTwist, periodOne_windingClassTwo, periodTwo_windingClassTwo, zero_add]

end DehnTwist

end FlatTorus

end Manifold
