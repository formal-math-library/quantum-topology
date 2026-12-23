import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohHomotopy
import Canon.Lemmas.DerivedGeometry.AlgebraPushouts
import Canon.Lemmas.InfinityCat.PrLLimits.ProductColimit
import Canon.Lemmas.InfinityCat.PrLLimits.PullbackFree
import Canon.Lemmas.SatakeTheory.Existence.OperatorTuples
import Canon.Lemmas.SatakeTheory.Existence.Proofs.Colimits.PositionSheaves
import Canon.Lemmas.SatakeTheory.Existence.Proofs.PullbackColimits
import Canon.Lemmas.SatakeTheory.Existence.Proofs.SplitTuples
import Canon.Lemmas.SatakeTheory.Existence.TupleColimits

/-!
# Colimits of sheaves over tuples of colours

The sheaves on the points of a left fibration over a tuple of colours have small colimits.  When the
points lift backwards to single colours, a map of families of sheaves preserves these as soon as it
does so over single colours and keeps the members of tuples.

## Main results

* `SatakeTheory.isCocomplete_fibre_sheafFamily`: small colimits.
* `SatakeTheory.HasSheafTuples.preservesSmallColimits_fibreMap`: maps that preserve them.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat LanglandsStatement LanglandsTheory
open LanglandsSpectral (tupleFibre hasPartitionExtensions_moduleFamilyProj
  hasPartitionExtensions_of_isCoCartesianFamily innerFibration_proj_of_leftFibration
  quasicategory_moduleBase)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {V W : SSet.{u + 1}}
  {ω : V ⟶ nerve FactorisationOperation.{u + 1}} {a : V ⟶ animatedAlgebras k}
  {ω' : W ⟶ nerve FactorisationOperation.{u + 1}} {a' : W ⟶ animatedAlgebras k}

/-- **The sheaves over a tuple of colours have small colimits.** -/
theorem isCocomplete_fibre_sheafFamily (hV : SSet.leftFibrations (lift ω a))
    (s : (nerve FactorisationOperad.{u + 1}) _⦋0⦌) :
    SSet.IsCocomplete.{u} (fibre (sheafFamily.proj ω a) s : SSet.{u + 1}) := by
  have := quasicategory_moduleBase k
  have := quasicategory_dgAlgebra k
  have hp := isCoCartesianFibration_moduleFamilyProj k
  have : InnerFibration (sheafFamily.proj ω a) := innerFibration_proj_of_leftFibration _ _
    (leftFibrations_dgLift hV) hp (hasPartitionExtensions_moduleFamilyProj k)
  have hs : Quasicategory (fibre (sheafFamily.proj ω a) s : SSet.{u + 1}) := quasicategory_fibre _ _
  refine isCocomplete_of_hasColimitsOfShape fun K hK => ?_
  let σ₀ : ComposableArrows FactorisationOperad.{u + 1} 0 := s
  have : Quasicategory (tupleFibre (π := FactorisationOperad.toFinPtd)
    (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k)) (moduleFamilyProj k) σ₀) :=
      hs
  have := fun r => Prestack.quasicategory_qcoh
    (positionPrestack (π := FactorisationOperad.toFinPtd) hV σ₀ r)
  refine (LevelFibre.isEquivalence_toFibre _ _ _ σ₀ hp).hasColimitsOfShape fun d => ?_
  obtain ⟨h, x, hd, hx, -⟩ := exists_isColimitCocone_fan (isLimitPositionSheaf hV σ₀)
    (fun r => hasColimitsOfShape_of_isCocomplete (Prestack.isCocomplete_qcoh _) hK) d
  exact ⟨h, x, hd, hx⟩

namespace HasSheafTuples

variable (h : HasSheafTuples ω a)
include h

/-- The sheaves over a tuple are the families of those over its colours. -/
theorem hasProductFibre (S : FactorisationOperad.{u + 1}) [InnerFibration (sheafFamily.proj ω a)] :
    HasProductFibre (sheafFamily.proj ω a) (positionMap S) :=
  hasProductFibre_sheafFamily (leftFibrations_dgLift h.leftFibrations) (h.liftsAlongParts S)
    h.isCoCartesianFibration

/-- Their homotopy category has tuples. -/
theorem hasTuples : HasTuples (indexFunctor (sheafFamily.proj ω a)) :=
  have := h.isCoCartesianFibration.1
  hasTuples_indexFunctor h.isCoCartesianFibration fun S => h.hasProductFibre S

/-- Transport of sheaves to a single colour of a tuple preserves small colimits. -/
theorem preservesSmallColimits_positionMap {S : FactorisationOperad.{u + 1}}
    {b : Fin S.index.card} {F}
    (hF : IsAssociatedFunctor (sheafFamily.proj ω a) (nerve.edgeMk (positionMap S b)) F) :
    SSet.PreservesSmallColimits.{u} F := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have := h.isCoCartesianFibration.1
  have : InnerFibration (correspondenceFamily.proj (π := FactorisationOperad.toFinPtd)
    (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k)) (moduleFamilyProj k)) :=
      h.isCoCartesianFibration.1
  obtain ⟨g, hg, -, ht⟩ := (selectsPosition_positionMap S b).exists_restriction
    (leftFibrations_dgLift h.leftFibrations) (h.liftsAlongParts S b) hm.1
      (hasPartitionExtensions_of_isCoCartesianFamily hm) h.isCoCartesianFibration
  have hQ : ∀ σ₀ : ComposableArrows FactorisationOperad.{u + 1} 0,
      Quasicategory (tupleFibre (π := FactorisationOperad.toFinPtd)
        (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k)) (moduleFamilyProj k)
          σ₀) := quasicategory_fibre (sheafFamily.proj ω a)
  have hE := fun σ₀ : ComposableArrows FactorisationOperad.{u + 1} 0 =>
    LevelFibre.isEquivalence_toFibre (π := FactorisationOperad.toFinPtd)
      (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k)) (moduleFamilyProj k)
        σ₀ hm.1
  have : Quasicategory (fibre (sheafFamily.proj ω a)
      (nerveEquiv.symm (FactorisationOperad.single (S.colour b))) : SSet.{u + 1}) :=
    quasicategory_fibre _ _
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have := MarkedPair.quasicategory_sectionsOver hm.1.1 (LanglandsSpectral.vertexBase
    (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k))
      (nerveEquiv.symm (FactorisationOperad.single (S.colour b))))
  refine preservesSmallColimits_of_isEquivalence_comp (hE (nerveEquiv.symm S)) ?_
  exact (FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent (ht F hF)).2
    (PresentableObj.preservesSmallColimits_comp
      (preservesSmallColimits_restriction_vertexBase _ _ _ _ hg) (hE _).preservesSmallColimits)

/-- **A map of families of sheaves preserves small colimits** over all tuples when it does so over
single colours and keeps the members of tuples. -/
theorem preservesSmallColimits_fibreMap (h' : HasSheafTuples ω' a')
    {Φ : sheafFamily ω a ⟶ sheafFamily ω' a'}
    (hΦ : Φ ≫ sheafFamily.proj ω' a' = sheafFamily.proj ω a)
    (hk : ∀ (S : FactorisationOperad.{u + 1}) b,
      KeepsTransports (sheafFamily.proj ω a) (sheafFamily.proj ω' a') Φ (positionMap S b))
    (hc : ∀ d, SSet.PreservesSmallColimits.{u}
      (fibreMap Φ hΦ (nerveEquiv.symm (FactorisationOperad.single d))))
    (s : (nerve FactorisationOperad.{u + 1}) _⦋0⦌) :
    SSet.PreservesSmallColimits.{u} (fibreMap Φ hΦ s) := by
  obtain ⟨S, rfl⟩ := nerveEquiv.symm.surjective s
  have := h'.isCoCartesianFibration.1
  exact preservesSmallColimits_fibreMap_of_members h.isCoCartesianFibration
    h'.isCoCartesianFibration hΦ (h'.hasProductFibre S)
    (isCocomplete_fibre_sheafFamily h'.leftFibrations _)
    (fun _ _ => h.preservesSmallColimits_positionMap)
    (fun _ _ => h'.preservesSmallColimits_positionMap) (hk S) fun _ => hc _

end HasSheafTuples

end SatakeTheory
