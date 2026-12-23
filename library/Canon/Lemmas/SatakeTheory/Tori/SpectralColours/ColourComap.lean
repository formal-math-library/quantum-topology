import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.FibrewiseOver
import Canon.Lemmas.SatakeTheory.Tori.SpectralColours.Triples

/-!
# Maps out of the points that count at colours

Restricting a map out of the triples of the factorisation operad to those at colours is an
equivalence, as these are the same up to homotopy over the algebras.

## Main results

* `SatakeTheory.isEquivalenceOver_comap_colourSupport`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet
  SSet.ArrowRetraction

noncomputable section

namespace SatakeTheory

/-- Restriction of mapping objects along a map of bases is an equivalence when it is one on maps
out of the triples of every point. -/
theorem isEquivalenceOver_comap_of_precomp {S S' : SSet.{u}} [Quasicategory S] [Quasicategory S']
    {s : S' ⟶ S} {N W : Over S} {N₁ : Over S'} {g : (Over.map s).obj N₁ ⟶ N}
    (hW : leftFibrations W.hom)
    (h : ∀ b : S' _⦋0⦌, HigherCat.IsWeakEquivalence (mapOver.precomp
      (mappingFibration.alongTriples s g (SSet.const b : Δ[0] ⟶ S') _ rfl)
        (mappingFibration.alongTriples_hom s g _) W.hom)) :
    IsEquivalenceOver ((Over.pullback s).obj (mappingFibration N W)).hom
      (mappingFibration N₁ ((Over.pullback s).obj W)).hom (mappingFibration.comap s g W).left := by
  refine SSet.leftFibrations.isEquivalenceOver_of_fibrewise
    (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
      (mappingFibration.isPullback_left s _) (mappingFibration.leftFibrations_hom hW))
    (mappingFibration.leftFibrations_hom
      (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
        (mappingFibration.isPullback_left s W) hW)) _ (Over.w (mappingFibration.comap s g W))
    fun b ↦ ?_
  let D : Over S' := Over.mk (SSet.const b : Δ[0] ⟶ S')
  have hmaps : HigherCat.IsWeakEquivalence
      (mapOver.postcomp D.hom (mappingFibration.comap s g W).left
        (Over.w (mappingFibration.comap s g W))) := by
    refine (HigherCat.isWeakEquivalence_of_isIso
      (mappingFibration.curriedMap D N₁ ((Over.pullback s).obj W) ≫
        (mapOverIsoOfIsPullback (mappingFibration.isPullback_left s W)
          (arrowTriples.hom D.hom N₁.hom)).hom)).of_comp_right ?_
    rw [mappingFibration.postcomp_comap_curriedMap]
    exact (HigherCat.isWeakEquivalence_of_isIso _).comp
      ((HigherCat.isWeakEquivalence_of_isIso _).comp (h b))
  refine (HigherCat.isWeakEquivalence_of_isIso
    (mapOver.pointIso ((Over.pullback s).obj (mappingFibration N W)).hom b).hom).of_comp_left ?_
  rw [← mapOver.pointIso_hom_naturality]
  exact hmaps.comp (HigherCat.isWeakEquivalence_of_isIso _)

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- **Maps out of the points that count at colours.** A map on the formal neighbourhood of a tuple
at a colour is the same as a map on that of the tuple of the factorisation operad. -/
theorem isEquivalenceOver_comap_colourSupport :
    IsEquivalenceOver
      ((Over.pullback (colourTuples.toOperationTuples X)).obj (representationPoints X W)).hom
      (mappingFibration (colourSupport X) ((Over.pullback (colourTuples.toOperationTuples X)).obj
        ((Over.pullback (operationTuples.toAlgebras X)).obj W.obj))).hom
      (mappingFibration.comap (colourTuples.toOperationTuples X)
        (colourSupportToOperationIncidence X)
        ((Over.pullback (operationTuples.toAlgebras X)).obj W.obj)).left := by
  have hA : Quasicategory (animatedAlgebras k) := animatedAlgebras.quasicategory k
  have := InfinityCat.quasicategory_tensorObj (nerve FactorisationOperation.{u + 1})
    (animatedAlgebras k)
  have := InfinityCat.quasicategory_tensorObj (nerve ColourOperation.{u + 1}) (animatedAlgebras k)
  have hT : leftFibrations (operationTuples X).hom :=
    (isDiscreteLeftFibration_nerveElements _ _).leftFibrations
  have hC : leftFibrations (colourTuples X).hom :=
    (isDiscreteLeftFibration_nerveElements _ _).leftFibrations
  have := SSet.leftFibrations.innerFibration hT
  have := SSet.leftFibrations.innerFibration hC
  have := quasicategory_of_innerFibration (operationTuples X).hom
  have := quasicategory_of_innerFibration (colourTuples X).hom
  refine isEquivalenceOver_comap_of_precomp
    (MorphismProperty.pullback_snd (P := leftHornInclusions.{u + 1}.rlp) W.obj.hom
      (operationTuples.toAlgebras X) W.property) fun b => ?_
  obtain ⟨j, h₁, h₂, h₃⟩ := exists_colourTriples X (SSet.const b : Δ[0] ⟶ (colourTuples X).left)
  obtain ⟨H, hH₀, hH₁, hH⟩ := exists_homotopy_colourTriples_along h₁ h₂ h₃
  obtain ⟨G, hG₀, hG₁, hG⟩ := exists_homotopy_along_colourTriples h₁ h₂ h₃
  refine isWeakEquivalence_precomp_of_isPullback
    (IsPullback.of_hasPullback W.obj.hom (operationTuples.toAlgebras X)) _ _ j ?_ H hH₀ hH₁ hH
      G hG₀ hG₁ ?_
  · rw [Category.assoc, colourTuples.toOperationTuples_toAlgebras]
    exact colourTriples_algebras h₂
  · rw [Category.assoc, colourTuples.toOperationTuples_toAlgebras]
    exact hG

end SatakeTheory

end
