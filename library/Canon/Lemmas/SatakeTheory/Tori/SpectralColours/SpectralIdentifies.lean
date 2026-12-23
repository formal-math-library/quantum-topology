import Canon.Lemmas.InfinityCat.LocallyCoCartesianSections
import Canon.Lemmas.LanglandsTheory.Family.LocallyCoCartesianOfFills
import Canon.Lemmas.LanglandsTheory.Family.PartsEdgeFills
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.ColouredDetection
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Forgetting.ForgettingOperator
import Canon.Lemmas.SatakeTheory.Tori.SpectralColours.ColourPoints
import Canon.Lemmas.SatakeTheory.Tori.SpectralColours.FamilyFibre
import Canon.Lemmas.SatakeTheory.Tori.SpectralColours.ForgettingLifts

/-!
# Forgetting the colours identifies fibres of the spectral family

Along an operator that forgets the colours and keeps the labels of the module, the fibre of the
sheaves on spectral spaces over the start is, by colours and transport, the product of the fibre of
representations and the fibre over the module alone.

See more: Gaitsgory's outline of geometric Langlands for GL(2), section 4.

## Main results

* `SatakeTheory.identifiesFibre_spectralFamily`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat CartesianMonoidalCategory LanglandsStatement LanglandsStatement.HeckeActionOperad SSet
  LanglandsTheory LanglandsTheory.SpectralFibration
open LanglandsSpectral (tupleFibre quasicategory_moduleBase hasPartitionExtensions_moduleFamilyProj)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- **Forgetting the colours identifies the fibre of the spectral family**: along an operator
without scalars in which no colour acts and whose labels are those of the module, colours and the
value are an equivalence to a product. -/
theorem identifiesFibre_spectralFamily {Y : HeckeActionOperad.{u + 1}} {t : ℕ}
    (f : Y ⟶ moduleObject t) (hY : Y.scalars.card = 0) (hact : ∀ a, f.act a = none)
    (hlabel : Function.Bijective f.label) :
    IdentifiesFibre (spectralFamily.keepColours_proj X W) f := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_moduleBase k
  have hp := isCoCartesianFibration_moduleFamilyProj k
  have hpart := hasPartitionExtensions_moduleFamilyProj k
  have hW := leftFibrations_dgPointsOver X W
  have hq := isCoCartesianFibration_spectralFamily X W
  let σ : ComposableArrows HeckeActionOperad.{u + 1} 1 := ComposableArrows.mk₁ f
  have hleaf : ∀ x : SubOperation toFinPtd σ, x.leaves.card = 1 :=
    card_leaves_forgetting f hY hact
  have hlow : LiftsAlongParts (dgOperations X W) (dgAlgebrasOf X W) σ :=
    liftsAlongParts_spectralPoints_forgetting X W f hact (fun i => (Fin.cast hY i).elim0) hlabel
  obtain ⟨ret, hret, hsect, hfst⟩ := exists_partRetraction hleaf hW (hlow.lowering const_zero_le)
  let r₁ : Fin (toFinPtd.obj ((levelTuple σ 1).obj 0)).card :=
    ModuleOperation.modulePosition (moduleObject.{u + 1} t)
  have hb₀ := hlow.hasBackwardLifts ((toCollapsedPart hleaf).app (levelPart 1 r₁))
  have hb₁ := hlow.hasBackwardLifts (LanglandsSpectral.lowerHom const_zero_le (levelPart 1 r₁))
  -- over the tuples of the levels
  suffices key : ∀ {s t₁ : (nerve HeckeActionOperad.{u + 1}) _⦋0⦌}, s = levelTuple σ 0 →
      t₁ = levelTuple σ 1 → ∀ e : Edge s t₁, e.edge = σ →
        ∃ F : (fibre (spectralFamily.proj X W) s : SSet.{u + 1}) ⟶
            fibre (spectralFamily.proj X W) t₁,
          IsAssociatedFunctor (spectralFamily.proj X W) e F ∧ InfinityCat.IsEquivalence
            (lift (colourMap (spectralFamily.keepColours_proj X W) s) F) from
    key (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl) (nerve.edgeMk f) rfl
  intro s t₁ hs ht e he
  subst hs ht
  obtain ⟨F, hF⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hq e
  have := hq.1
  have hqR : InnerFibration (representationFamily.proj X W) :=
    (LanglandsSpectral.isCoCartesianFibration_representationFamily X W).1
  have : Quasicategory (tupleFibre (dgOperations X W) (dgAlgebrasOf X W) (moduleFamilyProj k)
      (levelTuple σ 0)) := quasicategory_fibre (spectralFamily.proj X W) _
  have : Quasicategory (tupleFibre (dgOperations X W) (dgAlgebrasOf X W) (moduleFamilyProj k)
      (levelTuple σ 1)) := quasicategory_fibre (spectralFamily.proj X W) _
  have : Quasicategory (tupleFibre
      (pullback.fst (representationPoints.toAlgebras X W) (toAnimated k) ≫
        representationPoints.toOperation X W)
      (pullback.snd (representationPoints.toAlgebras X W) (toAnimated k)) (moduleFamilyProj k)
      (levelTuple σ 0 ⋙ algebraPart)) := quasicategory_fibre (representationFamily.proj X W) _
  refine ⟨F, hF, isEquivalence_lift_keep_transport (ι₁ := algebraEmbedding)
    (α₁ := spectralFamily.colourPoints X W) (hω₁ := spectralFamily.colourPoints_toOperation X W)
    (hβ₁ := pullback.lift_snd _ _ _) hp hq hret hsect
    (fun e₁ he₁ hcc => (isCoCartesianEdge_iff_isLocallyCoCartesianEdge hq _).2
      (isLocallyCoCartesianEdge_of_fillsHornsOverEdge
        (fillsHornsOverEdge_of_liftsAlongParts hW hp hpart (he₁.symm ▸ hlow) hcc)))
    (bijective_keptPosition_forgetting f hY)
    (descends_retractedPosition hret hfst hp.1 hW hsect (eq_modulePosition_forgetting f) hb₀ hb₁
      (startRoot_forgetting f hleaf))
    (fun a => isEquivalenceOver_keptPointsAt_colourPoints X W _) he hF
    (colourMap_ι (spectralFamily.keepColours_proj X W) (levelTuple σ 0))⟩

end SatakeTheory

end
