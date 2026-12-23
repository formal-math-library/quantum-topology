/-
The front boundary functor is full and sees front boundary equivalence only.
-/
import Canon.Kirby.CobordismCategory.BoundaryFunctor
import Canon.Lemmas.StatementNotions.RelativeCobordism.Proofs.Faithful
import Canon.Lemmas.StatementNotions.RelativeCobordism.Proofs.Full

/-!
# What the front boundary functor sees

Every relative cobordism is the front boundary of a 2-handlebody, and two 2-handlebodies have the
same front boundary just when their Kirby tangles are front boundary equivalent.

## Main results

* `Kirby.boundaryFunctor_map_eq_iff`: equal front boundaries.
* `Kirby.boundaryFunctor_full`: every relative cobordism is a front boundary.
* `StatementNotions.exists_equivalence_relativeCobordismCat`: the standard braiding of relative
  cobordisms, with the front boundary functor.
-/

open CategoryTheory MonoidalCategory StatementNotions

noncomputable section

namespace Kirby

variable {X Y : HandlebodyCat}

/-- **Two 2-handlebodies have the same front boundary** just when their Kirby tangles are front
boundary equivalent. -/
theorem boundaryFunctor_map_eq_iff (W W' : X ⟶ Y) :
    boundaryFunctor.map W = boundaryFunctor.map W' ↔ boundaryRel W W' := by
  refine ⟨fun h => ?_, boundaryFunctor_map_eq_of_boundaryRel⟩
  obtain ⟨D, hD⟩ := IsFrontBoundary.exists_mem_representatives W
  obtain ⟨E, hE⟩ := IsFrontBoundary.exists_mem_representatives W'
  have hx := isFrontBoundary_choose W D hD
  have key := hx.frontBoundaryEquiv ((congrArg (PresentsCobordism E) h).mpr
    (isFrontBoundary_choose W' E hE))
  rw [boundaryRel, ← show KirbyTangleCat.homMk D = HandlebodyCat.tangle W from hD.2,
    ← show KirbyTangleCat.homMk E = HandlebodyCat.tangle W' from hE.2]
  exact (KirbyTangleCat.frontBoundaryRel_homMk D E).2 key

/-- **Every relative cobordism is the front boundary of a 2-handlebody.** -/
instance boundaryFunctor_full : boundaryFunctor.Full where
  map_surjective x :=
    let ⟨f, _, hD, hx⟩ := exists_tangle_presentsCobordism x
    ⟨f, classBoundary_map_eq (.of_presents hD hx)⟩

end Kirby

namespace StatementNotions

open Kirby

/-- The front boundary functor is that of relative cobordisms with their standard braiding, in which
identity cobordisms cross. -/
theorem exists_equivalence_relativeCobordismCat :
    ∃ (_ : BraidedCategory RelativeCobordismCat) (E : CobordismCat ⥤ RelativeCobordismCat)
      (_ : E.Braided), E.IsEquivalence ∧ IsFrontBoundary (boundaryFunctor.toFunctor ⋙ E) ∧
      ∀ s t : ℕ, FurtherTheory.IsCobordismBraiding s t
        (β_ (RelativeCobordismCat.of s) (RelativeCobordismCat.of t)).hom := by
  refine ⟨cobordismBraided, 𝟭 CobordismCat, (inferInstance : (𝟭 CobordismCat).Braided),
    (inferInstance : (𝟭 CobordismCat).IsEquivalence), ⟨fun _ => rfl, fun X Y f => ?_⟩,
    isCobordismBraiding_exchangeCobordism⟩
  exact (congrArg (IsFrontBoundary.Of f) ((Category.id_comp _).trans (Category.comp_id _))).mpr
    (isFrontBoundary_choose f)

end StatementNotions

end
