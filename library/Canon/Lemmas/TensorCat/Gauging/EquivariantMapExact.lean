/-
Equivariantizations of tensor functors are tensor functors.
-/
import Canon.TensorCat.Gauging.EquivariantBraiding
import Canon.Lemmas.TensorCat.Functor
import Canon.Lemmas.TensorCat.EquivariantFusion.Fusion
import Canon.Lemmas.TensorCat.Gauging.EquivariantMap
import Canon.Lemmas.TensorCat.Gauging.SemisimpleExact

/-!
# Equivariantizations of tensor functors

* `TensorCat.BraidedGCrossed.isTensorFunctor_mapFunctor`: for braided `G`-crossed fusion
  categories the functor between equivariantizations of an equivariant tensor functor is a
  tensor functor.
-/

open CategoryTheory MonoidalCategory

universe w w' v v' u u'

namespace TensorCat.BraidedGCrossed

variable {k : Type w} [Field k] [CharZero k] {G : Type w'} [Group G] [Finite G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [IsFusion k D] {S : BraidedGCrossed k G C} {S' : BraidedGCrossed k G D}
  {F : C ⥤ D} [F.Monoidal] {e : ∀ g : G, S.action.F g ⋙ F ≅ F ⋙ S'.action.F g}
  [∀ g, NatTrans.IsMonoidal (e g).hom]

/-- The functor between equivariantizations of an equivariant tensor functor is a tensor
functor. -/
theorem isTensorFunctor_mapFunctor (hF : IsTensorFunctor k F)
    (hγ : Equivariant.CompatibleWithγ F e) :
    IsTensorFunctor k (Equivariant.mapFunctor hγ) := by
  have := hF.additive
  have := hF.linear
  have := hF.faithful
  have := Equivariant.isFusion k S.action
  have := Equivariant.isFusion k S'.action
  have hl := Equivariant.mapFunctor_linear (k := k) hγ
  obtain ⟨h1, h2⟩ := Gauging.exact_of_isSemisimple k (Equivariant.mapFunctor hγ)
  exact ⟨inferInstance, hl, inferInstance, h1, h2⟩

end TensorCat.BraidedGCrossed
