/-
Conjugates of functors of braided G-crossed categories by equivalences.
-/
import Canon.Lemmas.TensorCat.Gauging.EquivariantConjugate
import Canon.TensorCat.Gauging.EquivariantFunctor

/-!
# Conjugating a functor of braided G-crossed categories

For functors `Φ : S ⟶ T`, `K : T ⟶ T'` and `E : S' ⟶ T'` of braided `G`-crossed categories, the
last an equivalence of categories, `Φ ⋙ K ⋙ E⁻¹` is a functor `S ⟶ S'`.  Its equivariantization is
the functor of `TensorCat.Equivariant.conjugateIso`.

## Main definitions

* `TensorCat.BraidedGCrossed.Hom.conjugate`: the functor.
-/

noncomputable section

open CategoryTheory MonoidalCategory

universe w w' v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace TensorCat.BraidedGCrossed.Hom

open Equivariant (inverseComparison conjugateComparison compComparison)

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalCategory M]
  {C' : Type u₃} [Category.{v₃} C'] [Preadditive C'] [Linear k C'] [MonoidalCategory C']
  {M' : Type u₄} [Category.{v₄} M'] [Preadditive M'] [Linear k M'] [MonoidalCategory M']
  {S : BraidedGCrossed k G C} {T : BraidedGCrossed k G M} {S' : BraidedGCrossed k G C'}
  {T' : BraidedGCrossed k G M'} (Φ : Hom S T) (K : Hom T T') (E : Hom S' T')
  [E.functor.IsEquivalence]

/-- The equivalence of a functor of crossed categories that is one is monoidal. -/
instance asEquivalence_monoidal : E.functor.asEquivalence.functor.Monoidal := E.monoidal

/-- The inverse of a functor of crossed categories that is an equivalence is monoidal. -/
instance inverse_monoidal : E.functor.asEquivalence.inverse.Monoidal :=
  E.functor.asEquivalence.inverseMonoidal

/-- The equivalence of a functor of crossed categories that is one is a monoidal equivalence. -/
instance asEquivalence_isMonoidal : E.functor.asEquivalence.IsMonoidal :=
  TensorCat.isMonoidal_inverseMonoidal E.functor.asEquivalence

/-- The composite `Φ ⋙ K ⋙ E⁻¹` as a functor of braided `G`-crossed categories. -/
def conjugate : Hom S S' where
  functor := (Φ.functor ⋙ K.functor) ⋙ E.functor.asEquivalence.inverse
  isTensorFunctor :=
    have := E.isTensorFunctor.1
    have := E.isTensorFunctor.2.1
    have : E.functor.asEquivalence.functor.Additive := E.isTensorFunctor.1
    have : E.functor.asEquivalence.functor.Linear k := E.isTensorFunctor.2.1
    have := Φ.isTensorFunctor.1
    have := Φ.isTensorFunctor.2.1
    have := Φ.isTensorFunctor.2.2.1
    have := Φ.isTensorFunctor.2.2.2.1
    have := Φ.isTensorFunctor.2.2.2.2
    have := K.isTensorFunctor.1
    have := K.isTensorFunctor.2.1
    have := K.isTensorFunctor.2.2.1
    have := K.isTensorFunctor.2.2.2.1
    have := K.isTensorFunctor.2.2.2.2
    have := Limits.comp_preservesFiniteLimits Φ.functor K.functor
    have := Limits.comp_preservesFiniteColimits Φ.functor K.functor
    have : Limits.PreservesFiniteLimits E.functor.asEquivalence.inverse := ⟨fun _ => inferInstance⟩
    have : Limits.PreservesFiniteColimits E.functor.asEquivalence.inverse := ⟨fun _ => inferInstance⟩
    ⟨inferInstance, inferInstance, inferInstance, Limits.comp_preservesFiniteLimits _ _,
      Limits.comp_preservesFiniteColimits _ _⟩
  map_component g X hX :=
    have : E.functor.asEquivalence.functor.Additive := E.isTensorFunctor.1
    component_inverse_obj (E := E.functor.asEquivalence) E.map_component g _
      (K.map_component g _ (Φ.map_component g X hX))
  η := conjugateComparison Φ.η K.η (E := E.functor.asEquivalence) E.η
  η_monoidal g :=
    have : ∀ g, NatTrans.IsMonoidal (compComparison Φ.η K.η g).hom := fun _ => inferInstance
    have : ∀ g, NatTrans.IsMonoidal
        (inverseComparison E.functor.asEquivalence E.η g).hom := fun _ =>
      @Equivariant.inverseComparison_isMonoidal _ _ _ _ _ _ _ _ _ _ E.functor.asEquivalence E.η
        _ _ _ E.η_monoidal _
    Equivariant.compComparison_isMonoidal (e := compComparison Φ.η K.η)
      (e' := inverseComparison E.functor.asEquivalence E.η) g
  η_γ := Equivariant.CompatibleWithγ.conjugate (E := E.functor.asEquivalence) Φ.η_γ K.η_γ E.η_γ
  map_braiding :=
    have : E.functor.asEquivalence.functor.Additive := E.isTensorFunctor.1
    comp_map_braiding (e := compComparison Φ.η K.η)
      (comp_map_braiding Φ.map_braiding K.map_braiding)
      (inverse_map_braiding (E := E.functor.asEquivalence) E.η E.map_component
        (component_inverse_obj E.map_component) E.map_braiding)

end TensorCat.BraidedGCrossed.Hom
