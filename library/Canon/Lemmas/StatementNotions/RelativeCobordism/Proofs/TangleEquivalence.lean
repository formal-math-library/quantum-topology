/-
Kirby tangles up to front boundary equivalence are relative cobordisms.
-/
import Canon.Lemmas.StatementNotions.RelativeCobordism.Proofs.Functor

/-!
# Relative cobordisms as classes of Kirby tangles

The functor that takes an admissible Kirby tangle, up to front boundary equivalence, to the relative
cobordism that it presents is an equivalence of categories.

## Main results

* `Kirby.isEquivalence_tangleCobordism`: the equivalence.
-/

open CategoryTheory StatementNotions

namespace Kirby

/-- **The category of relative cobordisms is that of Kirby tangles up to front boundary
equivalence**: every surface is the value of one object, every relative cobordism is presented by an
admissible Kirby tangle, and two of these present the same one only when they are front boundary
equivalent. -/
theorem isEquivalence_tangleCobordism :
    (tangleCobordism : CategoryTheory.Quotient boundaryRel ⥤ CobordismCat).IsEquivalence where
  faithful := ⟨fun {X Y} M N h => by
    obtain ⟨W, rfl⟩ := KirbyTangleCat.boundaryFunctor.map_surjective M
    obtain ⟨V, rfl⟩ := KirbyTangleCat.boundaryFunctor.map_surjective N
    exact (CategoryTheory.Quotient.functor_map_eq_iff boundaryRel W V).2
      ((boundaryFunctor_map_eq_iff W V).1 h)⟩
  full := ⟨fun {X Y} x =>
    let ⟨W, hW⟩ := boundaryFunctor.map_surjective (X := X.as) (Y := Y.as) x
    ⟨KirbyTangleCat.boundaryFunctor.map W, hW⟩⟩
  essSurj := ⟨fun n => ⟨⟨HandlebodyCat.mk n⟩, ⟨Iso.refl _⟩⟩⟩

end Kirby
