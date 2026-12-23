/-
Affine space, with coordinates of given degrees.
-/
import Canon.Lemmas.SharedLemmasB.GradedFactorizations.Functor
import Canon.Lemmas.MatrixFactorization.CoordinateRing

/-!
# Affine space with coordinates of given degrees

Matrix factorizations over a graded polynomial ring live on an affine space on which the scaling
multiplies every coordinate by a power. There only the second scaling moves the points, so that
graded and equivariant factorizations over it have the same maps and the same homotopies.

## Main definitions

* `affineSpace`: the space.

## Main results

* `coordinate_mem_grading`: its coordinates have the given degrees.
* `homotopic_affineSpace_iff`: graded and equivariant homotopies over it are the same.
-/

namespace SharedLemmasB.GradedFactorizations

open CategoryTheory MatrixFactorization

noncomputable section

variable {σ : Type} [Finite σ] (n : ℕ) (k : σ → ℕ)

/-- Affine space, where the second scaling by `t` multiplies the coordinate `i` by `t ^ k i`. -/
def affineSpace : BorelSpace Unit (⊤ : Subalgebra ℂ (Unit → ℂ)) n 0 where
  Point := σ → ℂ
  action :=
    { smul := fun h z i => (h.2.2.2 : ℂ) ^ k i * z i
      one_smul := fun z => funext fun i => by
        change ((1 : ℂˣ) : ℂ) ^ k i * z i = z i
        simp
      mul_smul := fun g h z => funext fun i => by
        change ((g.2.2.2 * h.2.2.2 : ℂˣ) : ℂ) ^ k i * z i = _ * (_ * z i)
        rw [Units.val_mul, mul_pow, mul_assoc] }
  ring := Algebra.adjoin ℂ (Set.range fun i z => z i)
  variety := isCoordinateRing_pi σ
  regular_inv _ _ := Algebra.mem_top
  regular_smul a ha := by
    induction ha using Algebra.adjoin_induction with
    | mem f hf =>
      obtain ⟨i, rfl⟩ := hf
      have hμ : (fun h : EquivGroup Unit n 0 => (h.2.2.2 : ℂ)) ∈
          equivGroupRing (⊤ : Subalgebra ℂ (Unit → ℂ)) n 0 :=
        Algebra.subset_adjoin (Or.inr (by simp))
      exact mul_mem (fst_mem_prodRing (pow_mem hμ (k i)))
        (snd_mem_prodRing (Algebra.subset_adjoin (Set.mem_range_self i)))
    | algebraMap c => exact Subalgebra.algebraMap_mem _ c
    | add f g _ _ hf hg => exact add_mem hf hg
    | mul f g _ _ hf hg => exact mul_mem hf hg

/-- Only the second scaling moves the points of affine space. -/
theorem smul_affineSpace (h : EquivGroup Unit n 0) (z : (affineSpace n k).Point) :
    h • z = scaling Unit n h.2.2.2 • z :=
  rfl

/-- The coordinate `i` as a function on affine space. -/
def coordinate (i : σ) : (affineSpace n k).ring :=
  ⟨fun z : σ → ℂ => z i,
    Algebra.subset_adjoin (R := ℂ) (A := (σ → ℂ) → ℂ) (Set.mem_range_self i)⟩

/-- The coordinate `i` has degree `k i`. -/
theorem coordinate_mem_grading (i : σ) : coordinate n k i ∈ grading (affineSpace n k) (k i) :=
  fun t z => by
    rw [zpow_natCast]
    rfl

/-- Over affine space the homotopies of graded factorizations are those of equivariant ones. -/
theorem homotopic_affineSpace_iff {w : (affineSpace n k).ring}
    {M N : GradedMatrixFactorization.{0} (grading (affineSpace n k)) 1 w} (f g : M ⟶ N) :
    EquivariantFactorization.homotopic ((toEquivariant (smul_affineSpace n k)).map f)
        ((toEquivariant (smul_affineSpace n k)).map g) ↔
      GradedMatrixFactorization.homotopic f g :=
  homotopic_toEquivariant_iff _ f g

end

end SharedLemmasB.GradedFactorizations
