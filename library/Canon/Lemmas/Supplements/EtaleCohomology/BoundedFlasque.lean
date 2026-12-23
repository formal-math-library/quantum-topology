import Canon.Lemmas.Supplements.EtaleCohomology.MappingCones
import Canon.Lemmas.StatementNotions.EtaleCohomology.LocalEquiv

/-!
# Bounded below complexes of flasque functors

Such a complex of functors on algebras is exact at an algebra, if it is exact at all strictly local
algebras over it.

## Main definitions

* `EtaleCohomology.IsBoundedFlasque G`: bounded below complexes of flasque functors.

## Main results

* `EtaleCohomology.IsBoundedFlasque.isExact_of_isLocalRing`: from strictly local algebras to all
  algebras.
-/

universe u v

open CategoryTheory StatementNotions StatementNotions.EtaleCohomology
open StatementNotions.EtaleCohomology.FunctorComplex

namespace Supplements.EtaleCohomology

variable {R : Type u} [CommRing R]

/-- A complex of flasque functors on algebras that vanish in low degrees. -/
structure IsBoundedFlasque (G : FunctorComplex.{v} (CommAlgCat.{u} R)) : Prop where
  isFlasque (n : ℤ) : IsFlasque (G.X n)
  exists_eq_zero : ∃ n₀, ∀ n ≤ n₀, ∀ (E) (x : G.obj n E), x = 0

namespace IsBoundedFlasque

variable {G : FunctorComplex.{v} (CommAlgCat.{u} R)} (hG : IsBoundedFlasque G)

include hG

/-- The mapping cones along an extension of scalars. -/
theorem cone (A : CommAlgCat.{u} R) : IsBoundedFlasque (G.cone (toTensorRight A)) where
  isFlasque := isFlasque_cone hG.isFlasque A
  exists_eq_zero := by
    obtain ⟨n₀, h⟩ := hG.exists_eq_zero
    exact ⟨n₀ - 1, fun n hn E x ↦ Prod.ext (h _ (by omega) _ x.1) (h _ (by omega) _ x.2)⟩

/-- The complex is exact at an algebra, if it is exact at the strictly local algebras over it. -/
theorem isExact_of_isLocalRing {A : Type u} [CommRing A] [Algebra R A]
    (h : ∀ (C : Type u) [CommRing C] [IsLocalRing C] [HasEtaleSections C] [Algebra R C]
      [Algebra A C] [IsScalarTower R A C], IsExact G (.of R C)) : IsExact G (.of R A) := by
  obtain ⟨n₀, h₀⟩ := hG.exists_eq_zero
  refine fun n ↦ isExactAt_of_isStrictLocalization hG.isFlasque h₀ ?_
  intro E C _ _ _ _ _ _ _ _ _ hC _ _ _ j _
  let := ((algebraMap E C).comp (algebraMap A E)).toAlgebra
  have : IsScalarTower R A C := .of_algebraMap_eq fun r ↦ by
    rw [IsScalarTower.algebraMap_apply R E C, IsScalarTower.algebraMap_apply R A E]
    rfl
  have := hC.isLocalRing
  have := hC.hasEtaleSections
  exact h C j

end IsBoundedFlasque

end Supplements.EtaleCohomology
