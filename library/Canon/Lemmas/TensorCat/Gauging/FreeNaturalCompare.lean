/-
The comparison of free modules along a map of regular algebras.
-/
import Canon.Lemmas.TensorCat.Gauging.ModuleMap

/-!
# Free modules along a map of algebras

Let `P : AlgebraMap F T T'` have the isomorphism `φ : A' ≅ F A`.  For an object `X` of `D` the
morphism `(φ ▷ F X) ≫ μ` is an isomorphism `A' ⊗ F X ≅ F (A ⊗ X)`,
`TensorCat.Gauging.AlgebraMap.freeCompare`.  It is natural in `X`, carries the free action of `A'`
to the image of the free action of `A`, and commutes with the units.
-/

noncomputable section

open CategoryTheory MonoidalCategory MonObj
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe v₁ v₂ u₁ u₂ u

namespace TensorCat.Gauging

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]
  {D' : Type u₂} [Category.{v₂} D'] [MonoidalCategory D'] {F : D ⥤ D'} [F.Monoidal]
  {T : CentralFunctor (Rep.FinDim k G) D} {T' : CentralFunctor (Rep.FinDim k G) D'}
  (P : AlgebraMap F T T')

namespace AlgebraMap

/-- The isomorphism `A' ⊗ F X ≅ F (A ⊗ X)`. -/
def freeCompare (X : D) :
    T'.regularAlgebra.X ⊗ F.obj X ≅ F.obj (T.regularAlgebra.X ⊗ X) :=
  whiskerRightIso P.φ (F.obj X) ≪≫ Functor.Monoidal.μIso F T.regularAlgebra.X X

/-- The value of the comparison. -/
theorem freeCompare_hom (X : D) :
    (P.freeCompare X).hom =
      P.φ.hom ▷ F.obj X ≫ Functor.LaxMonoidal.μ F T.regularAlgebra.X X :=
  rfl

/-- The comparison is natural in the object. -/
theorem freeCompare_naturality {X Y : D} (f : X ⟶ Y) :
    T'.regularAlgebra.X ◁ F.map f ≫ (P.freeCompare Y).hom =
      (P.freeCompare X).hom ≫ F.map (T.regularAlgebra.X ◁ f) := by
  rw [freeCompare_hom, freeCompare_hom, whisker_exchange_assoc, μ_natural_right, Category.assoc]

/-- The comparison carries the free action of `A'` to the image of the free action of `A`. -/
theorem freeCompare_smul (X : D) :
    (α_ _ _ _).inv ≫ μ[T'.regularAlgebra.X] ▷ F.obj X ≫ (P.freeCompare X).hom =
      T'.regularAlgebra.X ◁ (P.freeCompare X).hom ≫
        P.φ.hom ▷ F.obj (T.regularAlgebra.X ⊗ X) ≫
          Functor.LaxMonoidal.μ F T.regularAlgebra.X (T.regularAlgebra.X ⊗ X) ≫
            F.map ((α_ _ _ _).inv ≫ μ[T.regularAlgebra.X] ▷ X) := by
  rw [freeCompare_hom, ← comp_whiskerRight_assoc, P.mul]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, comp_whiskerRight, Functor.map_comp]
  rw [μ_natural_left, whisker_exchange_assoc, Functor.LaxMonoidal.associativity_inv_assoc,
    MonoidalCategory.tensorHom_def', comp_whiskerRight_assoc]
  monoidal

/-- The comparison carries the unit of `A'` to the unit of `A`. -/
theorem freeCompare_unit (X : D) :
    (λ_ (F.obj X)).inv ≫ η[T'.regularAlgebra.X] ▷ F.obj X ≫ (P.freeCompare X).hom =
      F.map ((λ_ X).inv ≫ η[T.regularAlgebra.X] ▷ X) := by
  rw [freeCompare_hom, ← comp_whiskerRight_assoc, P.one, comp_whiskerRight_assoc, μ_natural_left,
    F.map_comp, Functor.LaxMonoidal.left_unitality_inv_assoc]

end AlgebraMap

end TensorCat.Gauging
