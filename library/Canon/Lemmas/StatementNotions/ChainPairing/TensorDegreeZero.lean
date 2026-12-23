/-
Tensor products and colimits of complexes in degree zero.
-/
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Complexes that are concentrated in degree zero

## Main results

* `StatementNotions.ChainPairing.isZero_tensor_X`: such a tensor product is concentrated in degree
  zero.
* `StatementNotions.ChainPairing.isZero_colimit_X`: the same for colimits.
-/

open CategoryTheory Limits MonoidalCategory

universe u

noncomputable section

namespace StatementNotions.ChainPairing

variable {R : Type u} [CommRing R]

/-- The tensor product of two complexes in degree zero is concentrated in degree zero. -/
theorem isZero_tensor_X {X Y : ChainComplex (ModuleCat.{u} R) ℕ}
    (hX : ∀ n, n ≠ 0 → IsZero (X.X n)) (hY : ∀ n, n ≠ 0 → IsZero (Y.X n)) {n : ℕ} (hn : n ≠ 0) :
    IsZero ((X ⊗ Y).X n) := by
  refine (IsZero.iff_id_eq_zero _).2 (HomologicalComplex.mapBifunctor.hom_ext fun i j hij => ?_)
  refine IsZero.eq_of_src ((IsZero.iff_id_eq_zero _).2 ?_) _ _
  obtain hi | hj : i ≠ 0 ∨ j ≠ 0 := by
    by_contra h
    push Not at h
    exact hn (hij.symm.trans (by simp [h]))
  · refine (id_whiskerRight (X.X i) (Y.X j)).symm.trans ?_
    rw [(hX i hi).eq_of_src (𝟙 _) 0, MonoidalPreadditive.zero_whiskerRight]
  · refine (MonoidalCategory.whiskerLeft_id (X.X i) (Y.X j)).symm.trans ?_
    rw [(hY j hj).eq_of_src (𝟙 _) 0, MonoidalPreadditive.whiskerLeft_zero]

/-- A colimit of complexes that vanish in a degree vanishes there. -/
theorem isZero_colimit_X {J : Type} [Category J] {F : J ⥤ ChainComplex (ModuleCat.{u} R) ℕ} {n : ℕ}
    (h : ∀ j, IsZero ((F.obj j).X n)) : IsZero ((colimit F).X n) :=
  (IsZero.iff_id_eq_zero _).2
    ((isColimitOfPreserves (HomologicalComplex.eval _ _ n) (colimit.isColimit F)).hom_ext
      fun j => (h j).eq_of_src _ _)

end StatementNotions.ChainPairing

end
