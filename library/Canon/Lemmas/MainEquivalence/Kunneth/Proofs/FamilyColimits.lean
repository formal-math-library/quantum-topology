import Canon.Lemmas.MainEquivalence.Kunneth.ProductAdjoints
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.FamilyProducts
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.ColourPush

/-!
# Push-forward from products preserves small colimits

Let a space over operations and animated algebras be the product of another one with a prestack
whose structure sheaf is compact over every algebra.  The right adjoint of pullback of sheaves is
push-forward at each position of a tuple.  So it preserves small colimits on the fibre over every
tuple, for the adjunction over the operators, too.

## Main results

* `SatakeTheory.MainEquivalence.exists_cocontinuous_adjunction_fibreMap_of_isPullback`
* `SatakeTheory.MainEquivalence.preservesSmallColimits_fibreMap_of_isPullback`
-/

noncomputable section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
  DerivedGeometry LanglandsSpectral LanglandsStatement
open DerivedGeometry.Prestack (Hom.points dgPoints.algebra)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {W M : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)}
  {a : W ⟶ animatedAlgebras k} {ω' : M ⟶ nerve (Operation π)} {a' : M ⟶ animatedAlgebras k}
  {g : M ⟶ W} (hω : g ≫ ω = ω') (ha : g ≫ a = a') (hW : leftFibrations (lift ω a))
  (hM : leftFibrations (lift ω' a')) {A : Prestack k} {b : M ⟶ A.points}
  (sq : IsPullback b g A.proj a) [CharZero k] [Quasicategory (DGAlgebra k)]
  (hA : HasCompactUnits (isModuleFamily_moduleFamilyProj k) (𝟙 (DGAlgebra k)) (dgPoints.algebra A))

include hW hM sq hA

/-- **Pullback of sheaves over a tuple has a right adjoint that preserves small colimits.** -/
theorem exists_cocontinuous_adjunction_fibreMap_of_isPullback (σ₀ : ComposableArrows O 0)
    [hP : Quasicategory (tupleFibre (Limits.pullback.fst a (toAnimated k) ≫ ω)
      (Limits.pullback.snd a (toAnimated k)) (moduleFamilyProj k) σ₀)]
    [hQ : Quasicategory (tupleFibre (Limits.pullback.fst a' (toAnimated k) ≫ ω')
      (Limits.pullback.snd a' (toAnimated k)) (moduleFamilyProj k) σ₀)] :
    ∃ (R : (⟨_, hQ⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hP⟩) (_ : InfinityCat.Adjunction
      (ObjectProperty.homMk (fibreMap (correspondenceFamily.pullback (moduleFamilyProj k)
        (dgPointsOverMap g ha) (dgPointsOverMap_operation hω ha) (Limits.pullback.lift_snd _ _ _))
          (correspondenceFamily.pullback_proj _ _ _ _) (σ₀ : (nerve O) _⦋0⦌))) R),
      SSet.PreservesSmallColimits.{u} R.hom := by
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hp := isCoCartesianFibration_moduleFamilyProj k
  have := hp.1
  have := fun X : Prestack k => Prestack.quasicategory_qcoh X
  have h₁ := MarkedPair.quasicategory_sectionsOver hp.1 (LanglandsSpectral.vertexBase
    (Limits.pullback.fst a (toAnimated k) ≫ ω) (Limits.pullback.snd a (toAnimated k)) σ₀)
  have h₂ := MarkedPair.quasicategory_sectionsOver hp.1 (LanglandsSpectral.vertexBase
    (Limits.pullback.fst a' (toAnimated k) ≫ ω') (Limits.pullback.snd a' (toAnimated k)) σ₀)
  have key := fun r => by
    obtain ⟨h₁, h₂⟩ := hasCompactUnits_operationPrestackMap hω ha hW hM sq hA
      (LanglandsTheory.Sections.positionOperation σ₀ r)
    exact (exists_pushforward_of_hasCompactUnits _ h₁ h₂).2
  choose G adj hG _ using key
  obtain ⟨R, A, hR⟩ := InfinityCat.Adjunction.exists_of_isLimit_fan
    (C := ⟨sheavesOver ω a σ₀, h₁⟩) (D := ⟨sheavesOver ω' a' σ₀, h₂⟩)
    (F := ObjectProperty.homMk (LanglandsTheory.Sections.pullbackSections (moduleFamilyProj k) σ₀
      (dgPointsOverMap g ha) (dgPointsOverMap_operation hω ha) (Limits.pullback.lift_snd _ _ _)))
    (isLimitPositionSheaf hW σ₀) (isLimitPositionSheaf hM σ₀)
    (pullbackSections_positionSheaf hω ha hW hM σ₀) adj
  have hR' := preservesSmallColimits_of_isLimit_fan (isLimitPositionSheaf hW σ₀)
    (isLimitPositionSheaf hM σ₀) (fun r => Prestack.isCocomplete_qcoh _) hR hG
  exact exists_cocontinuous_rightAdjoint_of_model A hR' _
    (ΦC := ObjectProperty.homMk (toFibre _ _ _ σ₀)) (ΦD := ObjectProperty.homMk (toFibre _ _ _ σ₀))
    (LanglandsTheory.LevelFibre.isEquivalence_toFibre _ _ _ σ₀ hp)
    (LanglandsTheory.LevelFibre.isEquivalence_toFibre _ _ _ σ₀ hp)
    ((congrArg (AreNaturallyEquivalent · _)
      (LanglandsTheory.Sections.toFibre_fibreMap _ _ _ _ _).symm).mpr (areNaturallyEquivalent_refl _))

/-- **Push-forward over the operators preserves small colimits on fibres.** -/
theorem preservesSmallColimits_fibreMap_of_isPullback {hE : Quasicategory (operationSheaves ω a)}
    {hE' : Quasicategory (operationSheaves ω' a')}
    {G : (⟨_, hE'⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hE⟩}
    {adj : InfinityCat.Adjunction (ObjectProperty.homMk
      (correspondenceFamily.pullback (moduleFamilyProj k) (dgPointsOverMap g ha)
        (dgPointsOverMap_operation hω ha) (Limits.pullback.lift_snd _ _ _))) G}
    (hadj : adj.IsOver (correspondenceFamily.proj _ _ _) (correspondenceFamily.proj _ _ _))
    (s : (nerve O) _⦋0⦌) : SSet.PreservesSmallColimits.{u} (fibreMap G.hom hadj.2.1 s) := by
  have hp := isCoCartesianFibration_moduleFamilyProj k
  have := innerFibration_proj_of_leftFibration _ _ (LanglandsTheory.leftFibrations_dgLift hW) hp
    (hasPartitionExtensions_moduleFamilyProj k)
  have := innerFibration_proj_of_leftFibration _ _ (LanglandsTheory.leftFibrations_dgLift hM) hp
    (hasPartitionExtensions_moduleFamilyProj k)
  have h₁ := quasicategory_fibre (correspondenceFamily.proj
    (Limits.pullback.fst a (toAnimated k) ≫ ω) (Limits.pullback.snd a (toAnimated k))
      (moduleFamilyProj k)) s
  have h₂ := quasicategory_fibre (correspondenceFamily.proj
    (Limits.pullback.fst a' (toAnimated k) ≫ ω') (Limits.pullback.snd a' (toAnimated k))
      (moduleFamilyProj k)) s
  obtain ⟨R, adj₀, hR⟩ :=
    exists_cocontinuous_adjunction_fibreMap_of_isPullback hω ha hW hM sq hA s (hP := h₁) (hQ := h₂)
  obtain ⟨adj₁⟩ := hadj.exists_fibreAdjunction s
  exact (FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent
    (adj₀.areNaturallyEquivalent_right adj₁ (areNaturallyEquivalent_refl _))).1 hR

end SatakeTheory.MainEquivalence

end
