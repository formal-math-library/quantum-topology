/-
Disjoint unions of the cobordisms of morphisms of labelled marked surfaces.
-/
import Canon.TopologicalTheories.ConformalBlocks.SkeinFunctor
import Canon.Lemmas.DGGPR.LawsHold.UnionCylinder

/-!
# Morphism cobordisms and disjoint unions

Side by side, the cobordisms of two morphisms `(f, s)` and `(g, t)` are the cylinder of `f ⊔ g`
with the weight `-(s + t)`, which is that of the union of the morphisms.

## Main results

* `QuantisationTheory.SkeinFunctor.weight_of_isDisjointUnion`: the weights.
* `QuantisationTheory.SkeinFunctor.exists_isDisjointUnion_sumCongr`: the cylinders.
-/

open AlgebraicTopology BordismB BordismB.MarkedSurface CategoryTheory DGGPR MonoidalCategory Set
open FarTopology.ConformalBlocks
open scoped Manifold ContDiff

noncomputable section

universe u

namespace QuantisationTheory.SkeinFunctor

variable {C : Type u} [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C]
  {Λ : Type} {δ : ∀ S, SurfaceDecoration S} {col : Λ → C} {X X' Y Y' : Labeled Λ}

/-- **Monoidality of the weights**: a disjoint union of the cobordisms of two morphisms has the
weight of a cobordism of their disjoint union. -/
theorem weight_of_isDisjointUnion {f : X ⟶ Y} {g : X' ⟶ Y'}
    {M : DecoratedCobordism (decorationOf δ col X) (decorationOf δ col Y)}
    {N : DecoratedCobordism (decorationOf δ col X') (decorationOf δ col Y')}
    (hM : IsMorphismCobordism δ col f M) (hN : IsMorphismCobordism δ col g N)
    {K : DecoratedCobordism ((decorationOf δ col X).sum (decorationOf δ col X'))
      ((decorationOf δ col Y).sum (decorationOf δ col Y'))}
    (hK : M.IsDisjointUnion N K) {k : X.sum X' ⟶ Y.sum Y'}
    (hk : k.toMorphism = Morphism.sum f.toMorphism g.toMorphism) :
    K.weight = -k.toMorphism.weight := by
  obtain ⟨Ψ, -, -, -, hw⟩ := hK
  rw [hw, hM.1, hN.1, hk]
  exact (neg_add _ _).symm

/-- **Monoidality of the cylinders**: the cobordisms of `f` and `g` side by side are every
cylinder of a diffeomorphism `h ⊔ h'` of their classes, weighted by minus the sum. -/
theorem exists_isDisjointUnion_sumCongr {f : X ⟶ Y} {g : X' ⟶ Y'}
    {M : DecoratedCobordism (decorationOf δ col X) (decorationOf δ col Y)}
    {N : DecoratedCobordism (decorationOf δ col X') (decorationOf δ col Y')}
    (hM : IsMorphismCobordism δ col f M) (hN : IsMorphismCobordism δ col g N) :
    ∃ (h : Morphism.MarkedDiffeo X.toMarkedSurface Y.toMarkedSurface)
      (h' : Morphism.MarkedDiffeo X'.toMarkedSurface Y'.toMarkedSurface),
      Quot.mk _ h = f.toMorphism.isotopyClass ∧ Quot.mk _ h' = g.toMorphism.isotopyClass ∧
      ∀ K : DecoratedCobordism ((decorationOf δ col X).sum (decorationOf δ col X'))
          ((decorationOf δ col Y).sum (decorationOf δ col Y')),
        K.weight = -(f.toMorphism.weight + g.toMorphism.weight) →
          DecoratedCobordism.IsMappingCylinder (ClosedOrientedManifold.sumCongr h.1 h'.1)
            { K with weight := 0 } → M.IsDisjointUnion N K := by
  obtain ⟨hwM, h, hh, hcM⟩ := hM
  obtain ⟨hwN, h', hh', hcN⟩ := hN
  refine ⟨h, h', hh, hh', fun K hw hK => ?_⟩
  obtain ⟨Ψ, hΨ, h₁, h₂, -⟩ := hcM.isDisjointUnion hcN hK
  exact ⟨Ψ, hΨ, h₁, h₂, by rw [hw, hwM, hwN]; exact neg_add _ _⟩

end QuantisationTheory.SkeinFunctor

end
