/-
Cup products and periods of singular cocycles on the flat torus of dimension two.
-/
import Canon.Lemmas.Manifold.TorusFundamentalCycle
import Canon.Lemmas.AlgebraicTopology.TorusCup
import Canon.Lemmas.SingularCohomology.Basic

/-!
# Cup products and periods on the flat torus

The value on the fundamental cycle of the flat torus `ℝ² / ℤ²`, the unit square cut along its
diagonal, of the cup product of two singular `1`-cochains `φ` and `ψ` is
`φ(a) ψ(b) - φ(b) ψ(a)`, where `a` and `b` are the lower side and the left side of the square
(`Manifold.FlatTorus.linearCombination_cochainCup_fundamentalCycle`).  The winding numbers in the
two directions give cocycles `Manifold.FlatTorus.windingCocycleOne R` and
`Manifold.FlatTorus.windingCocycleTwo R`, with values in any commutative ring `R`, with periods
`(1, 0)` and `(0, 1)` along `a` and `b`.
-/

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology

/-- A cocycle with integer values, read in a commutative ring, is a cocycle. -/
theorem intCast_mem_singularCocycles {X : Type*} [TopologicalSpace X] (R : Type*) [CommRing R]
    {n : ℕ} {φ : singularCochain X ℤ n} (hφ : φ ∈ singularCocyclesB ℤ X ℤ n) :
    (fun σ => ((φ σ : ℤ) : R)) ∈ singularCocyclesB R X R n := by
  rw [mem_singularCocycles_iff]
  funext σ
  have h0 := congrFun (mem_singularCocycles_iff.1 hφ) σ
  rw [singularCoboundary_apply_eq_sum] at h0 ⊢
  simp only [Pi.zero_apply] at h0 ⊢
  rw [← Int.cast_zero (R := R), ← h0, Int.cast_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [zsmul_eq_mul, zsmul_eq_mul]
    push_cast
    rfl

end AlgebraicTopology

namespace AlgebraicTopology.TorusCup

variable (R : Type*) [CommRing R]

/-- The winding number in the first direction as a singular `1`-cocycle of the torus with values
in a commutative ring. -/
noncomputable def windCocycleOne : singularCocyclesB R Torus R 1 :=
  ⟨fun σ => ((windCochainOne σ : ℤ) : R), intCast_mem_singularCocycles R windCochainOne_mem⟩

/-- The winding number in the second direction as a singular `1`-cocycle of the torus with
values in a commutative ring. -/
noncomputable def windCocycleTwo : singularCocyclesB R Torus R 1 :=
  ⟨fun σ => ((windCochainTwo σ : ℤ) : R), intCast_mem_singularCocycles R windCochainTwo_mem⟩

end AlgebraicTopology.TorusCup

namespace Manifold

namespace FlatTorus

open scoped Manifold
open AlgebraicTopology Module

/-- The lower side of the unit square, from `(0, 0)` to `(1, 0)`, as a singular `1`-simplex of
the torus of dimension two. -/
noncomputable def lowerSide : (TopCat.toSSet.obj (TopCat.of (FlatTorus 2))) _⦋1⦌ :=
  SingularSimplex.seg (projMap 2) (pt 0 0) (pt 1 0)

/-- The left side of the unit square, from `(0, 0)` to `(0, 1)`, as a singular `1`-simplex of
the torus of dimension two. -/
noncomputable def leftSide : (TopCat.toSSet.obj (TopCat.of (FlatTorus 2))) _⦋1⦌ :=
  SingularSimplex.seg (projMap 2) (pt 0 0) (pt 0 1)

/-- The value of the cup product of two `1`-cochains on the square: the first on the lower side
times the second on the left side, minus the first on the left side times the second on the lower
side. -/
theorem linearCombination_cochainCup_fundamentalCycle {R : Type*} [CommRing R]
    (φ ψ : singularCochain (FlatTorus 2) R 1) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul R R) 1 1 φ ψ) fundamentalCycle =
      φ (SingularSimplex.seg (projMap 2) (pt 0 0) (pt 1 0)) *
          ψ (SingularSimplex.seg (projMap 2) (pt 0 0) (pt 0 1)) -
        φ (SingularSimplex.seg (projMap 2) (pt 0 0) (pt 0 1)) *
          ψ (SingularSimplex.seg (projMap 2) (pt 0 0) (pt 1 0)) := by
  have e1 : SingularSimplex.seg (projMap 2) (pt 1 0) (pt 1 1) =
      SingularSimplex.seg (projMap 2) (pt 0 0) (pt 0 1) := by
    have h := affineSimplex_projMap_add ![pt 0 0, pt 0 1] proj_pt_one_zero
    have h' : (fun k => ![pt 0 0, pt 0 1] k + pt 1 0) = ![pt 1 0, pt 1 1] := by
      funext k
      fin_cases k <;> simp [pt_add_pt]
    rw [h'] at h
    exact h
  have e2 : SingularSimplex.seg (projMap 2) (pt 0 1) (pt 1 1) =
      SingularSimplex.seg (projMap 2) (pt 0 0) (pt 1 0) := by
    have h := affineSimplex_projMap_add ![pt 0 0, pt 1 0] proj_pt_zero_one
    have h' : (fun k => ![pt 0 0, pt 1 0] k + pt 0 1) = ![pt 0 1, pt 1 1] := by
      funext k
      fin_cases k <;> simp [pt_add_pt]
    rw [h'] at h
    exact h
  have h1 : cochainCup (LinearMap.mul R R) 1 1 φ ψ
      (SingularSimplex.affineSimplex (projMap 2) ![pt 0 0, pt 1 0, pt 1 1]) =
      φ (SingularSimplex.seg (projMap 2) (pt 0 0) (pt 1 0)) *
        ψ (SingularSimplex.seg (projMap 2) (pt 0 0) (pt 0 1)) := by
    rw [TorusCup.cochainCup_one_one_apply, LinearMap.mul_apply', ← e1]
    exact congrArg₂ (fun a b => φ a * ψ b) (SingularSimplex.δ_two_tri _ _ _ _)
      (SingularSimplex.δ_zero_tri _ _ _ _)
  have h2 : cochainCup (LinearMap.mul R R) 1 1 φ ψ
      (SingularSimplex.affineSimplex (projMap 2) ![pt 0 0, pt 0 1, pt 1 1]) =
      φ (SingularSimplex.seg (projMap 2) (pt 0 0) (pt 0 1)) *
        ψ (SingularSimplex.seg (projMap 2) (pt 0 0) (pt 1 0)) := by
    rw [TorusCup.cochainCup_one_one_apply, LinearMap.mul_apply', ← e2]
    exact congrArg₂ (fun a b => φ a * ψ b) (SingularSimplex.δ_two_tri _ _ _ _)
      (SingularSimplex.δ_zero_tri _ _ _ _)
  rw [fundamentalCycle, map_sub, affineChain, affineChain, Finsupp.linearCombination_single,
    Finsupp.linearCombination_single, one_smul, one_smul, h1, h2]

/-- The torus of dimension two as a product of two circles. -/
def toProd : C(FlatTorus 2, TorusCup.Torus) where
  toFun t := (t 0, t 1)
  continuous_toFun := (continuous_apply (0 : Fin 2)).prodMk (continuous_apply (1 : Fin 2))

/-- A segment of the plane read in the torus and then in the product of two circles is the
segment with the same end points read through the covering of the product. -/
theorem map_toProd_seg (P Q : EuclideanSpace ℝ (Fin 2)) :
    (TopCat.toSSet.map (TopCat.ofHom toProd)).app (op ⦋1⦌)
        (SingularSimplex.seg (projMap 2) P Q) =
      SingularSimplex.seg TorusCup.cover (P 0, P 1) (Q 0, Q 1) := by
  refine SingularSimplex.ext_toMap fun s => ?_
  change toProd (SingularSimplex.toMap (SingularSimplex.seg (projMap 2) P Q) s) =
    SingularSimplex.toMap (SingularSimplex.seg TorusCup.cover (P 0, P 1) (Q 0, Q 1)) s
  rw [SingularSimplex.seg, SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap,
    SingularSimplex.seg, SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap]
  change toProd (proj (SingularSimplex.affine ![P, Q] s)) =
    TorusCup.cover (SingularSimplex.affine ![(P 0, P 1), (Q 0, Q 1)] s)
  rw [SingularSimplex.affine_pair, SingularSimplex.affine_pair]
  rfl

variable (R : Type*) [CommRing R]

/-- The winding number in the first direction as a singular `1`-cocycle of the torus of
dimension two, with values in a commutative ring. -/
noncomputable def windingCocycleOne : singularCocyclesB R (FlatTorus 2) R 1 :=
  singularCocycleMap R R 1 toProd (TorusCup.windCocycleOne R)

/-- The winding number in the second direction as a singular `1`-cocycle of the torus of
dimension two, with values in a commutative ring. -/
noncomputable def windingCocycleTwo : singularCocyclesB R (FlatTorus 2) R 1 :=
  singularCocycleMap R R 1 toProd (TorusCup.windCocycleTwo R)

/-- The first winding cocycle on a segment of the plane read in the torus. -/
theorem windingCocycleOne_seg (P Q : EuclideanSpace ℝ (Fin 2)) :
    (windingCocycleOne R).1 (SingularSimplex.seg (projMap 2) P Q) =
      ((TorusCup.windCochainOne (SingularSimplex.seg TorusCup.cover (P 0, P 1) (Q 0, Q 1)) : ℤ) :
        R) := by
  rw [windingCocycleOne, coe_singularCocycleMap, singularCochainMap_apply, map_toProd_seg]
  rfl

/-- The second winding cocycle on a segment of the plane read in the torus. -/
theorem windingCocycleTwo_seg (P Q : EuclideanSpace ℝ (Fin 2)) :
    (windingCocycleTwo R).1 (SingularSimplex.seg (projMap 2) P Q) =
      ((TorusCup.windCochainTwo (SingularSimplex.seg TorusCup.cover (P 0, P 1) (Q 0, Q 1)) : ℤ) :
        R) := by
  rw [windingCocycleTwo, coe_singularCocycleMap, singularCochainMap_apply, map_toProd_seg]
  rfl

/-- The first winding cocycle has the value `1` on the lower side of the unit square. -/
theorem windingCocycleOne_lower :
    (windingCocycleOne R).1 (SingularSimplex.seg (projMap 2) (pt 0 0) (pt 1 0)) = 1 := by
  rw [windingCocycleOne_seg]
  change ((TorusCup.windCochainOne (SingularSimplex.seg TorusCup.cover (0, 0) (1, 0)) : ℤ) : R)
    = 1
  rw [TorusCup.windCochainOne_seg (0, 0) (1, 0) TorusCup.cover_zero TorusCup.cover_one_zero 1
    (by simp)]
  simp

/-- The first winding cocycle has the value `0` on the left side of the unit square. -/
theorem windingCocycleOne_left :
    (windingCocycleOne R).1 (SingularSimplex.seg (projMap 2) (pt 0 0) (pt 0 1)) = 0 := by
  rw [windingCocycleOne_seg]
  change ((TorusCup.windCochainOne (SingularSimplex.seg TorusCup.cover (0, 0) (0, 1)) : ℤ) : R)
    = 0
  rw [TorusCup.windCochainOne_seg (0, 0) (0, 1) TorusCup.cover_zero TorusCup.cover_zero_one 0
    (by simp)]
  simp

/-- The second winding cocycle has the value `0` on the lower side of the unit square. -/
theorem windingCocycleTwo_lower :
    (windingCocycleTwo R).1 (SingularSimplex.seg (projMap 2) (pt 0 0) (pt 1 0)) = 0 := by
  rw [windingCocycleTwo_seg]
  change ((TorusCup.windCochainTwo (SingularSimplex.seg TorusCup.cover (0, 0) (1, 0)) : ℤ) : R)
    = 0
  rw [TorusCup.windCochainTwo_seg (0, 0) (1, 0) TorusCup.cover_zero TorusCup.cover_one_zero 0
    (by simp)]
  simp

/-- The second winding cocycle has the value `1` on the left side of the unit square. -/
theorem windingCocycleTwo_left :
    (windingCocycleTwo R).1 (SingularSimplex.seg (projMap 2) (pt 0 0) (pt 0 1)) = 1 := by
  rw [windingCocycleTwo_seg]
  change ((TorusCup.windCochainTwo (SingularSimplex.seg TorusCup.cover (0, 0) (0, 1)) : ℤ) : R)
    = 1
  rw [TorusCup.windCochainTwo_seg (0, 0) (0, 1) TorusCup.cover_zero TorusCup.cover_zero_one 1
    (by simp)]
  simp


/-- **The periods.**  The torus of dimension two has singular `1`-cocycles, with values in any
commutative ring, which take the values `1` and `0`, respectively `0` and `1`, on the lower side
and on the left side of the unit square: the winding numbers in the two directions. -/
theorem exists_singularCocycles_apply_seg :
    ∃ φ₁ φ₂ : singularCocyclesB R (FlatTorus 2) R 1,
      φ₁.1 (SingularSimplex.seg (projMap 2) (pt 0 0) (pt 1 0)) = 1 ∧
        φ₁.1 (SingularSimplex.seg (projMap 2) (pt 0 0) (pt 0 1)) = 0 ∧
        φ₂.1 (SingularSimplex.seg (projMap 2) (pt 0 0) (pt 1 0)) = 0 ∧
        φ₂.1 (SingularSimplex.seg (projMap 2) (pt 0 0) (pt 0 1)) = 1 :=
  ⟨windingCocycleOne R, windingCocycleTwo R, windingCocycleOne_lower R, windingCocycleOne_left R,
    windingCocycleTwo_lower R, windingCocycleTwo_left R⟩

end FlatTorus

end Manifold
