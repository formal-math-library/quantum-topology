import Canon.Lemmas.SatakeTheory.Tori.Mates.ColourComparison
import Canon.Lemmas.SatakeTheory.Tori.Mates.FamilyMates
import Canon.Lemmas.SatakeTheory.Tori.Mates.OneColour

/-!
# Universal colours compared with the action of one colour

The universal colours with an arrow from their value are compared with the action of one colour, by
a transformation between maps to the colours.  Its invertibility at an object means that coCartesian
edges out of it are kept, and arrows into it are given by the action of the colour on the counit.

See more: Lurie, *Higher algebra*, Section 7.3.2.

## Main definitions and results

* `SatakeTheory.ColourEmbedding.relabelledProj`: the colours beside a module with new labels.
* `SatakeTheory.ColourEmbedding.exists_mate`: the comparison.
-/

universe w

open CategoryTheory Functor SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  Limits InfinityCat LanglandsStatement LanglandsTheory SegalAction
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo mapHo_comp_indexFunctor)
open InfinityCat.MapEdge (component)

noncomputable section

namespace SatakeTheory

namespace ColourEmbedding

open LabelledOperator

variable {E R : SSet.{w}} {q : E ⟶ nerve PlainOperator.{w}} {r : R ⟶ nerve FactorisationOperad.{w}}
  {col : E ⟶ R} (Y : ColourEmbedding q r col) (hq : IsCoCartesianFibration q)
  (hr : IsCoCartesianFibration r) (hcol : col ≫ r = q ≫ nerveMap PlainOperator.colours)

/-- The colours beside a module with new labels, over the base. -/
@[reducible] def relabelledProj (r : R ⟶ nerve FactorisationOperad.{w}) :
    relabelledColours r ⟶ nerve LabelledOperator.{w} :=
  pullback.snd r (nerveMap (relabel ⋙ PlainOperator.colours))

/-- The universal colours lie over the base, on homotopy categories. -/
theorem isHomLift_adjoint {S T : LabelledOperator.{w}} (f : S ⟶ T)
    {n n' : ((truncation 2).obj (relabelled q)).HomotopyCategory} (φ : n ⟶ n')
    (h : (mapHo (moduleColours hcol) ⋙ indexFunctor (relabelledProj r)).IsHomLift f φ) :
    (mapHo Y.keptMap ⋙ indexFunctor (relabelledProj r)).IsHomLift f ((mapHo Y.adjoint).map φ) :=
  isHomLift_mapHo Y.keptMap_comp (moduleColours_comp hcol) Y.isOver.2.1 f φ h

/-- The counit lies over identities, on homotopy categories. -/
theorem isHomLift_counit (n) : (mapHo (moduleColours hcol) ⋙
    indexFunctor (relabelledProj r)).IsHomLift
      (𝟙 ((mapHo (moduleColours hcol) ⋙ indexFunctor (relabelledProj r)).obj n))
        (Y.adjunction.homotopyCategoryAdjunction.counit.app n) :=
  SatakeTheory.isHomLift_counit Y.isOver (moduleColours_comp hcol) n

/-- **Universal colours compared with transports**: coCartesian edges are kept where the comparison
is invertible, and arrows into it are given by the action of words on the counit. -/
theorem exists_mate {m : ℕ}
    (hten : IsTensored (indexFunctor (relabelledProj r)) (mapHo Y.keptMap)
      (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) (ForgetsColours m))
    (hten' : IsTensored (indexFunctor (relabelledProj r)) (mapHo (moduleColours hcol))
      (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) (ForgetsColours m))
    {K : SSet.{w}} {d : LabelledOperator.{w}} {s t : d ⟶ labelled ⟨FinPtd.of 0, Fin.elim0⟩ m}
    (ht : ForgetsColours m t)
    {a : K ⟶ (fibre (pullback.snd q (nerveMap relabel)) (nerveEquiv.symm d) : SSet.{w})}
    {b : K ⟶ (fibre (pullback.snd q (nerveMap relabel)) (nerveEquiv.symm _) : SSet.{w})}
    (hb : Carries (pullback.snd q (nerveMap relabel)) s a b)
    {c : K ⟶ (fibre (pullback.snd r (nerveMap colours)) (nerveEquiv.symm _) : SSet.{w})}
    (hc : Carries (pullback.snd r (nerveMap colours)) s (a ≫ fibreMap Y.adjoint Y.isOver.2.1 _) c) :
    ∃ (θ : K ⊗ Δ[1] ⟶ (fibre (pullback.snd r (nerveMap colours)) (nerveEquiv.symm _) : SSet.{w}))
      (θ₀ : ι₀ ≫ θ = c) (θ₁ : ι₁ ≫ θ = b ≫ fibreMap Y.adjoint Y.isOver.2.1 _), ∀ k : K _⦋0⦌,
        (IsIso (HomotopyCategory.homMk (component θ θ₀ θ₁ k).toTruncated) →
          KeepsAt (indexFunctor (pullback.snd q (nerveMap relabel)))
            (indexFunctor (pullback.snd r (nerveMap colours))) (mapHo Y.adjoint) s
              (HomotopyCategory.mk (a.app _ k).1)) ∧
        ∀ {v : (indexFunctor (relabelledProj r)).Fiber d}
          (i : (mapHo (moduleColours hcol)).obj (HomotopyCategory.mk (a.app _ k).1) ≅
            Functor.Fiber.fiberInclusion.obj v),
              (indexFunctor (relabelledProj r)).IsHomLift (𝟙 d) i.hom →
          ∀ {n : (mapHo (moduleColours hcol) ⋙ indexFunctor (relabelledProj r)).Fiber
                (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m)}
            (π : HomotopyCategory.mk (a.app _ k).1 ⟶ Functor.Fiber.fiberInclusion.obj n),
            (mapHo (moduleColours hcol) ⋙ indexFunctor (relabelledProj r)).IsStronglyCocartesian
                t π →
              ∀ V : (mapHo Y.keptMap ⋙ indexFunctor (relabelledProj r)).Fiber
                  (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m),
                (Function.Bijective fun e : V ⟶
                    (hoFibre Y.keptMap_comp _).obj (HomotopyCategory.mk (c.app _ k)) =>
                  e ≫ (hoFibre Y.keptMap_comp _).map
                    (HomotopyCategory.homMk (component θ θ₀ θ₁ k).toTruncated)) ↔
                Function.Bijective fun e : V ⟶ hten.valueFiber ((fibreWord s ht).obj v)
                    (adjointValue (Y.isHomLift_adjoint hcol) n) =>
                  (Y.orbitHom hq hr hcol).fibreFunctor.map e ≫ actHom (Y.orbitHom hq hr hcol) hten
                    hten' ((fibreWord s ht).obj v) (counitHom (F := Y.orbitHom hq hr hcol)
                      Y.adjunction.homotopyCategoryAdjunction (Y.isHomLift_adjoint hcol)
                        (Y.isHomLift_counit hcol) n) := by
  have := Y.quasicategory_newColours
  have := Y.quasicategory_relabelled
  exact exists_mate_of_adjunction (F := Y.orbitHom hq hr hcol) Y.keptMap_comp
    (moduleColours_comp hcol) Y.isOver.2.1 Y.adjunction.homotopyCategoryAdjunction
    (Y.isHomLift_counit hcol) hten hten' (.of_isPullback (.of_hasPullback _ _) hr) ht hb hc

end ColourEmbedding

end SatakeTheory
