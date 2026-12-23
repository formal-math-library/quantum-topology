import Canon.Lemmas.SatakeTheory.Tori.Mates.ColourPairs

/-!
# The action of colours on pairs of colours and modules

The universal colours of pairs of colours and modules are compared with the action of the colours on
the universal colours of the modules.

See more: Lurie, *Higher algebra*, Section 7.3.2.

## Main results

* `SatakeTheory.ColourEmbedding.exists_pairMate`: the comparison.
-/

universe w

open CategoryTheory Functor SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  Limits InfinityCat LanglandsStatement LanglandsTheory SegalAction
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo mapHo_comp_indexFunctor)
open InfinityCat.MapEdge (component)

noncomputable section

namespace SatakeTheory

open LabelledOperator ColourEmbedding

/-- Carried families have cocartesian arrows to their ends. -/
theorem Carries.exists_arrow {D : Type w} [Category.{0} D] {A K : SSet.{w}} {p : A ⟶ nerve D}
    [Quasicategory A] {d o : D} {f : d ⟶ o} {a : K ⟶ (fibre p (nerveEquiv.symm d) : SSet.{w})}
    {b : K ⟶ (fibre p (nerveEquiv.symm o) : SSet.{w})} (h : Carries p f a b) (k : K _⦋0⦌) :
    ∃ β : HomotopyCategory.mk (V := (truncation 2).obj A) (a.app _ k).1 ⟶
        HomotopyCategory.mk (b.app _ k).1, (indexFunctor p).IsStronglyCocartesian f β := by
  obtain ⟨h, ⟨hp, hc⟩, h₀, h₁⟩ := h
  exact ⟨HomotopyCategory.homMk (component h h₀ h₁ k).toTruncated,
    IsCoCartesianEdge.isStronglyCocartesian_homMk (e := component h h₀ h₁ k) (hc k) f
      ((SSet.yonedaEquiv_comp _ _).symm.trans (by
        rw [Category.assoc, hp]
        exact component_snd_yonedaEquiv_symm _ k))⟩

namespace ColourEmbedding

variable {E R : SSet.{w}} {q : E ⟶ nerve PlainOperator.{w}} {r : R ⟶ nerve FactorisationOperad.{w}}
  {col : E ⟶ R} (Y : ColourEmbedding q r col) (hq : IsCoCartesianFibration q)
  (hr : IsCoCartesianFibration r) (hcol : col ≫ r = q ≫ nerveMap PlainOperator.colours)

/-- **The action of colours on universal colours of modules** compared with universal colours. -/
theorem exists_pairMate {m : ℕ}
    (hten : IsTensored (indexFunctor (relabelledProj r)) (mapHo Y.keptMap)
      (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) (ForgetsColours m))
    (hten' : IsTensored (indexFunctor (relabelledProj r)) (mapHo (moduleColours hcol))
      (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) (ForgetsColours m))
    {P₀ : FactorisationOperad.{w}} (ht : ForgetsColours m (labelled P₀ m).toModuleAlone)
    {s : labelled P₀ m ⟶ labelled ⟨FinPtd.of 0, Fin.elim0⟩ m} {C N : SSet.{w}}
    {P : C ⟶ fibre (relabelledProj r) (nerveEquiv.symm (labelled P₀ m))}
    {M : N ⟶ fibre (pullback.snd q (nerveMap relabel))
      (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m))}
    {a : C ⊗ N ⟶ fibre (pullback.snd q (nerveMap relabel)) (nerveEquiv.symm (labelled P₀ m))}
    (ha : AreNaturallyEquivalent (a ≫ fibreMap (moduleColours hcol) (moduleColours_comp hcol) _)
      (fst _ _ ≫ P))
    (haM : Carries (pullback.snd q (nerveMap relabel)) (labelled P₀ m).toModuleAlone a
      (snd _ _ ≫ M))
    {b : C ⊗ N ⟶ fibre (pullback.snd q (nerveMap relabel)) (nerveEquiv.symm _)}
    (hb : Carries (pullback.snd q (nerveMap relabel)) s a b)
    {c : C ⊗ N ⟶ fibre (pullback.snd r (nerveMap colours)) (nerveEquiv.symm _)}
    (hc : Carries (pullback.snd r (nerveMap colours)) s (a ≫ fibreMap Y.adjoint Y.isOver.2.1 _) c) :
    ∃ (θ : (C ⊗ N) ⊗ Δ[1] ⟶
        (fibre (pullback.snd r (nerveMap colours)) (nerveEquiv.symm _) : SSet.{w}))
      (θ₀ : ι₀ ≫ θ = c) (θ₁ : ι₁ ≫ θ = b ≫ fibreMap Y.adjoint Y.isOver.2.1 _),
      ∀ k : (C ⊗ N) _⦋0⦌,
        (IsIso (HomotopyCategory.homMk (component θ θ₀ θ₁ k).toTruncated) →
          KeepsAt (indexFunctor (pullback.snd q (nerveMap relabel)))
            (indexFunctor (pullback.snd r (nerveMap colours))) (mapHo Y.adjoint) s
              (HomotopyCategory.mk (a.app _ k).1)) ∧
        ∀ V : (mapHo Y.keptMap ⋙ indexFunctor (relabelledProj r)).Fiber
            (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m),
          let W := ((mapHo P ⋙ fibreToFiber _ _) ⋙ fibreWord s ht).obj (HomotopyCategory.mk k.1)
          let n := (hoFibre (moduleColours_comp hcol) _).obj (HomotopyCategory.mk (M.app _ k.2))
          (Function.Bijective fun e : V ⟶
              (hoFibre Y.keptMap_comp _).obj (HomotopyCategory.mk (c.app _ k)) =>
            e ≫ (hoFibre Y.keptMap_comp _).map
              (HomotopyCategory.homMk (component θ θ₀ θ₁ k).toTruncated)) ↔
          Function.Bijective fun e : V ⟶ hten.valueFiber W
              (adjointValue (Y.isHomLift_adjoint hcol) n) =>
            (Y.orbitHom hq hr hcol).fibreFunctor.map e ≫ actHom (Y.orbitHom hq hr hcol) hten hten' W
              (counitHom (F := Y.orbitHom hq hr hcol) Y.adjunction.homotopyCategoryAdjunction
                (Y.isHomLift_adjoint hcol) (Y.isHomLift_counit hcol) n) := by
  have := Y.quasicategory_relabelled
  have := (IsCoCartesianFibration.of_isPullback
    (IsPullback.of_hasPullback r (nerveMap (relabel ⋙ PlainOperator.colours))) hr).1
  have := quasicategory_fibre (relabelledProj r) (nerveEquiv.symm (labelled P₀ m))
  obtain ⟨θ, θ₀, θ₁, h⟩ := Y.exists_mate hq hr hcol hten hten' ht hb hc
  refine ⟨θ, θ₀, θ₁, fun k => ⟨(h k).1, fun V => ?_⟩⟩
  obtain ⟨e, he⟩ := AreNaturallyEquivalent.exists_edge ha k
  have := (isInvertibleEdge_iff_isIso_class e).1 he
  let i := (fibreToFiber (relabelledProj r) (nerveEquiv.symm (labelled P₀ m))).mapIso
    (asIso (HomotopyCategory.homMk e.toTruncated))
  obtain ⟨π, hπ⟩ := haM.exists_arrow k
  rw [← (mapHo_comp_indexFunctor (relabelledProj r) (moduleColours hcol)).trans
    (congrArg indexFunctor (moduleColours_comp hcol))] at hπ
  exact (h k).2 (Functor.Fiber.fiberInclusion.mapIso i) i.hom.2
    (n := (hoFibre (moduleColours_comp hcol) _).obj (HomotopyCategory.mk (M.app _ k.2))) π hπ V

end ColourEmbedding

end SatakeTheory
