import Canon.Lemmas.FurtherTheory.Yoneda.Proofs.CocontinuousTransfer
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.LocalSystemsPerfectReductive
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.ColourActions
import Canon.Lemmas.SatakeTheory.HeckeAssembly.TensorPairs
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.ProductPresentable
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.SpreadGeneration
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.HeckeAction
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.SpectralColimits
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.FamilyMap
import Canon.Lemmas.SatakeTheory.Tori.RightAdjoints.Proofs.SatakeAdjoint

/-!
# The spectral family in the sections of colours, by the orbit of a sheaf

Sheaves on local systems near tuples of points, as colours, act on a sheaf on the local systems by
the tensor product of the restrictions to local systems with a tuple of points.  This preserves
colimits, so it has a right adjoint, and each sheaf on the local systems has an orbit embedding.

See more: Lurie, *Higher topos theory*, Corollary 5.5.2.9.

## Main results

* `SatakeTheory.CoarseFunctor.exists_rightAdjoint_spectralMap`: acting on one sheaf.
* `SatakeTheory.CoarseFunctor.nonempty_orbitEmbedding_spectralFamily`: the orbit embeddings.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet LanglandsTheory
  DerivedGeometry.Prestack LanglandsStatement.HeckeActionOperad
open FoundationalLemmas.PrL (preservesSmallColimits_iff_of_areNaturallyEquivalent)
open LanglandsTheory.ModuleLabels (fromTupleSheaves isEquivalence_fromTupleSheaves)
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}

omit [IsAlgClosed k] in
/-- **Acting with sheaves on local systems near tuples of points on one sheaf** has a right
adjoint. -/
theorem exists_rightAdjoint_spectralMap (hGd : HopfAlgebra.IsReductive k Hd)
    (hη : IsClassifyingStack k Hd η) (hX : IsPerfectArtinStack (localSystems X BG)) (m : ℕ)
    (y : (fibre (spectralFamily.proj X BG) (nerveEquiv.symm (moduleObject 0)) : SSet.{u + 1}) _⦋0⦌)
    (s : (fibre (representationFamily.proj X BG) (nerveEquiv.symm (heckeObject m).points) :
        SSet.{u + 1}) ⟶
      fibre (spectralFamily.proj X BG) (nerveEquiv.symm (heckeObject m)))
    (F : (fibre (spectralFamily.proj X BG) (nerveEquiv.symm (heckeObject m)) : SSet.{u + 1}) ⟶
      fibre (spectralFamily.proj X BG) (nerveEquiv.symm (moduleObject 0)))
    (T : (fibre (spectralFamily.proj X BG) (nerveEquiv.symm (heckeObject m)) : SSet.{u + 1}) ⟶
      fibre (spectralFamily.proj X BG) (nerveEquiv.symm (moduleObject (m + 1))))
    (hF : IsAssociatedFunctor (spectralFamily.proj X BG)
      (nerve.edgeMk (ModuleFibre.forgetColours (heckeObject m).points 0)) F)
    (hT : IsAssociatedFunctor (spectralFamily.proj X BG) (nerve.edgeMk (heckeMap m)) T)
    (hs : AreNaturallyEquivalentOver (representationFamily.proj X BG)
      (s ≫ (fibre (spectralFamily.proj X BG) _).ι ≫ spectralFamily.keepColours X BG) (fibre _ _).ι)
    (hy : AreNaturallyEquivalent (s ≫ F) (SSet.const y)) :
    ∃ (h₁ : Quasicategory _) (h₂ : Quasicategory _) (G : (⟨_, h₂⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, h₁⟩),
      Nonempty (InfinityCat.Adjunction (ObjectProperty.homMk (s ≫ T)) G) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have hQ := SpectralFibration.isCoCartesianFibration_spectralFamily X BG
  have := hQ.1
  have := (LanglandsSpectral.isCoCartesianFibration_representationFamily X BG).1
  have h₁ := quasicategory_fibre (representationFamily.proj X BG)
    (nerveEquiv.symm (heckeObject.{u + 1} m).points)
  have h₂ := quasicategory_fibre (spectralFamily.proj X BG)
    (nerveEquiv.symm (moduleObject.{u + 1} (m + 1)))
  -- the source is presentable
  have hE := isEquivalence_fromSpreadSheaves X BG m
  let I : SurjectionIndex.{u} := ULift.up ⟨Labels m⟩
  have := hE.1
  have := hE.2.1
  have : Quasicategory ((spreadSheaves X BG).obj I) := hE.1
  have hR := hE.isPresentable_iff.1 (LanglandsSpectral.isPresentable_spreadSheaves X hη hGd I)
  -- the target has small mapping spaces
  obtain ⟨_, hT'⟩ := exists_isPresentable_qcoh_tuplesDeRham X (ULift.{u} (Fin (m + 1)))
  obtain ⟨i₁, hD⟩ := RankOne.DerivedGeometry.Prestack.exists_isPresentable_qcoh_prod hX hT'
  have hM := isEquivalence_fromTupleSheaves X BG (m + 1)
  have := hM.1
  -- the module is a sheaf
  obtain ⟨_, _, G₀, -, hG₀⟩ := isEquivalence_fromTupleSheaves X BG 0
  have hMy : AreNaturallyEquivalent (SSet.const (G₀.app _ y) ≫ fromTupleSheaves X BG 0)
      (SSet.const (X := (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1})) y) := by
    have h := hG₀.comp_left
      (SSet.const (X := (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1})) y)
    rwa [← Category.assoc, const_comp, Category.comp_id] at h
  have hp : IsPair (spectralFamily.keepColours_proj X BG)
      (ModuleFibre.forgetColours (heckeObject m).points 0)
      (𝟙 _ ≫ fromSpreadSheaves X BG m) (SSet.const (G₀.app _ y) ≫ fromTupleSheaves X BG 0)
      (fromSpreadSheaves X BG m ≫ s) := by
    let E := fromSpreadSheaves X BG m
    have e₁ : ((E ≫ s) ≫ coloursAt (spectralFamily.keepColours_proj X BG) _) ≫ (fibre _ _).ι =
        E ≫ s ≫ (fibre _ _).ι ≫ spectralFamily.keepColours X BG :=
      (Category.assoc _ _ _).trans ((congrArg ((E ≫ s) ≫ ·) (coloursAt_ι _ _)).trans
        (Category.assoc _ _ _))
    have e₂ : (𝟙 _ ≫ E) ≫ (fibre _ _).ι = E ≫ (fibre _ _).ι :=
      congrArg (· ≫ (fibre _ _).ι) (Category.id_comp E)
    have e₃ : AreNaturallyEquivalent ((E ≫ s) ≫ F) (SSet.const y) :=
      (congrArg₂ AreNaturallyEquivalent (Category.assoc E s F) (comp_const E y).symm).mpr
        (hy.comp_left E)
    exact ⟨areNaturallyEquivalent_of_fibre ((congrArg₂ (AreNaturallyEquivalentOver _) e₁ e₂).mpr
      (CatTransfer.areNaturallyEquivalentOver_comp_left E hs)),
        (carries_comp hF (E ≫ s)).of_target (e₃.trans hMy.symm)⟩
  let Y := localSystemsWithTuples X BG (ULift.{u} (Fin (m + 1)))
  obtain ⟨T', hT'⟩ := Operators.exists_tensorProduct (qcohMonoidal hq Y)
  obtain ⟨_, _, _, ht⟩ := exists_isPointwiseTensorOf_pair hT' (areNaturallyEquivalent_refl
    (lift (𝟙 _ ≫ underlyingPullback (restrictToPoints X BG (id : Fin (m + 1) → Fin (m + 1))))
      (SSet.const (G₀.app _ y) ≫
        underlyingPullback (tupleChange X BG (moduleLabelMap (heckeMap.{u + 1} m)))) ≫ T'))
  have key := (carries_heckeAction (f := heckeMap m) (e := id) rfl hp ht).unique hQ
    (carries_comp hT (fromSpreadSheaves X BG m ≫ s))
  let φ := underlyingPullback (restrictToPoints X BG (id : Fin (m + 1) → Fin (m + 1)))
  let ψ := underlyingPullback (tupleChange X BG (moduleLabelMap (heckeMap.{u + 1} m)))
  have hN : SSet.PreservesSmallColimits.{u} ((lift (𝟙 _ ≫ φ) (SSet.const (G₀.app _ y) ≫ ψ) ≫
      T') ≫ fromTupleSheaves X BG (m + 1)) := by
    have h := PresentableObj.preservesSmallColimits_comp
      (preservesSmallColimits_underlyingPullback_field _ : SSet.PreservesSmallColimits.{u} φ)
      ((preservesColimitsInEachVariable_qcoh_of_field _ Y hT').1 (ψ.app _ (G₀.app _ y)))
    have e : φ ≫ lift (𝟙 _) (SSet.const (ψ.app _ (G₀.app _ y))) ≫ T' =
        lift (𝟙 _ ≫ φ) (SSet.const (G₀.app _ y) ≫ ψ) ≫ T' := by
      rw [← Category.assoc, comp_lift, Category.comp_id, Category.id_comp, comp_const]
      exact congrArg (fun f => lift φ f ≫ T') (const_comp _ _).symm
    exact PresentableObj.preservesSmallColimits_comp (e ▸ h) hM.preservesSmallColimits
  have hc : SSet.PreservesSmallColimits.{u} (s ≫ T) :=
    (FurtherTheory.preservesSmallColimits_comp_equivalence_iff (hM.isPresentable_iff.1 hD).1 hE
      (s ≫ T)).1 ((preservesSmallColimits_iff_of_areNaturallyEquivalent key).1 hN)
  obtain ⟨hM₁, hM₂, G, hG₁, hG₂⟩ := hM
  exact ⟨h₁, h₂, exists_rightAdjoint_of_preservesSmallColimits hR
    (hasSmallFillers_of_locallySmall hD.2.1) (e := G) ⟨hM₂, hM₁, _, hG₂.symm, hG₁.symm⟩ hc⟩

/-- **The sheaves on the local systems have orbit embeddings.** -/
theorem nonempty_orbitEmbedding_spectralFamily [ConnectedSpace (PrimeSpectrum Hd)]
    (hGd : HopfAlgebra.IsReductive k Hd) (hη : IsClassifyingStack k Hd η)
    (y : (modulesOver (plainProj (spectralFamily.proj X BG)) 0) _⦋0⦌) :
    Nonempty (OrbitEmbedding (plainProj (spectralFamily.proj X BG)) (representationFamily.proj X BG)
      (pullback.fst _ _ ≫ spectralFamily.keepColours X BG) y) :=
  have : Algebra.Smooth k Hd := hGd.1
  nonempty_orbitEmbedding_plainPart (SpectralFibration.isCoCartesianFibration_spectralFamily X BG)
    (LanglandsSpectral.isCoCartesianFibration_representationFamily X BG)
    (spectralFamily.keepColours_proj X BG) (isCoCartesianEdge_spectralFamily_keepColours X BG)
    (identifiesFibre_spectralFamily X BG) (exists_isEquivalence_lift_representations X BG)
    (exists_rightAdjoint_spectralMap hGd hη
      (LanglandsSpectral.isPerfectArtinStack_localSystems (X := X) hGd hη)) y

end SatakeTheory.CoarseFunctor

end
