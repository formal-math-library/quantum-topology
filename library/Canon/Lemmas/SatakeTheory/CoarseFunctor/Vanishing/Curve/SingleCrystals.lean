import Canon.Lemmas.Algebra.Homology.DerivedCategory.GrothendieckTStructure
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Curve.ExactEquivalence
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.BoundedCohomology
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.CoherentCompact

/-!
# Images of D-modules under equivalences of triangulated categories

An equivalence from the derived category of an abelian category to a triangulated category, not
assumed to be exact, takes short exact sequences to distinguished triangles.

## Main results

* `SatakeTheory.CoarseFunctor.exists_distinguished_single`: short exact sequences.
* `SatakeTheory.CoarseFunctor.preservesCoproducts_single`: coproducts.
* `SatakeTheory.CoarseFunctor.factorsFiniteSums_single`: coherent D-modules.
-/

universe w w' v v' u u'

open AlgebraicGeometry CategoryTheory Limits Pretriangulated ClassicalLanglands DerivedGeometry
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)
open DerivedCategory (singleFunctor)

noncomputable section

namespace SatakeTheory.CoarseFunctor

section

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
  {D : Type u'} [Category.{v'} D] (E : DerivedCategory A ⥤ D) [E.IsEquivalence]

/-- Coproducts of objects in degree zero are kept. -/
theorem preservesCoproducts_single [IsGrothendieckAbelian.{w'} A] (J : Type w') :
    PreservesColimitsOfShape (Discrete J) (singleFunctor A 0 ⋙ E) := by
  have : PreservesColimitsOfShape (Discrete J) (singleFunctor A 0) :=
    inferInstanceAs (PreservesColimitsOfShape (Discrete J)
      (HomologicalComplex.single A (ComplexShape.up ℤ) 0 ⋙ DerivedCategory.Q))
  infer_instance

variable [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- **Short exact sequences give distinguished triangles** under an equivalence from the derived
category. -/
theorem exists_distinguished_single {S : ShortComplex A} (hS : S.ShortExact) :
    ∃ δ, Triangle.mk ((singleFunctor A 0 ⋙ E).map S.f) ((singleFunctor A 0 ⋙ E).map S.g) δ ∈
      distTriang D :=
  exists_distinguished_map_of_isEquivalence E hS.singleTriangle_distinguished fun f => by
    have : DerivedCategory.TStructure.t.IsLE (((singleFunctor A 0).obj S.X₁)⟦(1 : ℤ)⟧) (-1) :=
      DerivedCategory.TStructure.t.isLE_shift _ 0 1 (-1)
    exact DerivedCategory.TStructure.t.zero_of_isLE_of_isGE f (-1) 0 (by lia) this
      (inferInstanceAs (((singleFunctor A 0).obj S.X₃).IsGE 0))

end

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [X.left.IsSeparated] [IsNoetherian X.left] [HasDerivedCategory.{w} (DModule X)]
  {D : Type u'} [Category.{v'} D] [Preadditive D] (E : DerivedCategory (DModule X) ⥤ D)
  [E.IsEquivalence]

/-- **Coherent D-modules are compact.** -/
theorem factorsFiniteSums_single {M : DModule X} (hM : IsCoherentDModule M.obj) :
    factorsFiniteSums.{u} D (E.obj ((singleFunctor (DModule X) 0).obj M)) := by
  have : E.asEquivalence.functor.Additive := Functor.additive_of_preserves_binary_products E
  exact Triangulated.factorsFiniteSums_obj E.asEquivalence.toAdjunction
    (factorsFiniteSums_of_isCoherentDModule
      (boundedHomologyIn_single (S := coherentDModules X) hM 0))

end SatakeTheory.CoarseFunctor

end
