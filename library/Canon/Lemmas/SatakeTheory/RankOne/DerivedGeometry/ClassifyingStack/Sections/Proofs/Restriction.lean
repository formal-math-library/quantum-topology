import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Tensor.Proofs.Extension
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingStack.Tensor.RestrictionFunctor

/-!
# Restriction between derived categories of representations

Along a map of bialgebras restriction of complexes of representations extends to a symmetric
monoidal functor of derived categories, when the source is the localisation of all tuples at the
quasi-isomorphisms.

## Main results

* `DerivedGeometry.ComoduleTuple.exists_restriction_extension`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.ComoduleTuple

open _root_.DerivedGeometry _root_.DerivedGeometry.ComoduleTuple

variable {k : Type u} [Field k] {H H' : Type u} [CommRing H] [Bialgebra k H] [CommRing H']
  [Bialgebra k H'] {L L' : SSet.{u + 1}} {p : L ⟶ NFin.{u + 1}} {p' : L' ⟶ NFin.{u + 1}}
  {l : nerve (ComoduleTuple k H) ⟶ L} {l' : nerve (ComoduleTuple k H') ⟶ L'}

/-- **Restriction extends to a symmetric monoidal functor of derived categories.** -/
theorem exists_restriction_extension (h : H →ₐc[k] H') (hp : IsSymmetricMonoidal p)
    (hl : IsSymMonFunctor (proj k H) p l)
    (hloc : IsLocalizationAt (nerveEdges (comoduleTupleQuasiIsos k H)) l)
    (hp' : IsSymmetricMonoidal p') (hl' : IsSymMonFunctor (proj k H') p' l')
    (hd' : IsDerivedRepresentationCategory k H' p' l') :
    ∃ Φ : L ⟶ L', IsSymMonFunctor p p' Φ ∧
      AreNaturallyEquivalentOver p' (l ≫ Φ) (nerveMap (restrict h) ≫ l') := by
  have hr := isSymMonFunctor_restrict h
  refine ComoduleTuple.exists_symMonFunctor_extension hp hl hloc hp'
    ⟨by rw [Category.assoc, hl'.1, hr.1], fun e he => hl'.2 _ (hr.2 e he)⟩ fun e he => ?_
  obtain ⟨X, Y, f, hf⟩ :=
    ComposableArrows.mk₁_surjective (C := ComoduleTuple k H) ((underlying (proj k H)).ι.app _ e)
  have hq : comoduleTupleQuasiIsos k H f := by
    have := (show ModuleTuple.IsQuasiIso
      ((ComoduleTuple.forget k H).map ((show ComposableArrows (ComoduleTuple k H) 1 from e.1).hom))
      from he)
    rw [show e.1 = ComposableArrows.mk₁ f from hf] at this
    exact this
  rw [hf]
  show L'.IsInvertibleEdge
    (l'.app (op ⦋1⦌) ((nerveMap (restrict h)).app (op ⦋1⦌) (ComposableArrows.mk₁ f)))
  rw [nerveMap_app_mk₁]
  exact invertsEdges_of_isDerivedRepresentationCategory hp' hl' hd'
    (ComposableArrows.mk₁ ((restrict h).map f)) (isQuasiIso_restrict_map h f hq)

end SatakeTheory.RankOne.DerivedGeometry.ComoduleTuple
