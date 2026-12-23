import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.ReductiveFamily
import Canon.Lemmas.MainEquivalence.Reducible.CouniversalReadings
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.CouniversalActions
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.SpectralReading
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.VacuumModules
import Canon.Lemmas.MainEquivalence.StepActions.Proofs.LanglandsModules

/-!
# Couniversal sheaves and modules without labels

A map `Φ` from the family over the sources of a Satake map to the spectral family takes half-twisted
crystals, which are the modules without labels, to sheaves on local systems.  The couniversal maps
of these sheaves are those of modules without labels.

## Main results

* `SatakeTheory.MainEquivalence.exists_natTrans_labelledModules`: half-twisted crystals as modules
  with labels come from modules without labels.
* `SatakeTheory.MainEquivalence.exists_isCouniversalOver`: couniversal maps.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry SSet InfinityCat ClassicalLanglands DerivedGeometry
  LanglandsStatement LanglandsTheory SatakeTheory.CoarseFunctor SatakeTheory.ModuleFibre LanglandsSpectral
  LanglandsSpectral.RankOne DerivedGeometry.Prestack InfinityCat.Operators
open InfinityCat.SegalFibration (mapHo mapHo_comp)
open LanglandsTheory.ModuleLabels (isEquivalence_fromTupleSheaves)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Crystals

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S) (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  {i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ S))
    (nerveEquiv.symm (PlainOperator.moduleObject 0))}
  (hi : i ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S =
    globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι)

include hL hA hi

/-- **Half-twisted crystals as modules with labels** come from modules without labels. -/
theorem exists_natTrans_labelledModules {n : ℕ}
    (f : PlainOperator.moduleObject.{u + 1} 0 ⟶ PlainOperator.moduleObject n) :
    ∃ σ : mapHo (i ≫ (fibre _ _).ι) ⟶
        hoHalfTwistedFst L (pointsStack X (ULift.{u} (Fin n))) ⋙ labelledModules hS hG n,
      ∀ T, (indexFunctor (plainProj (satakeFamily.proj hχ S))).IsStronglyCocartesian f
        (σ.app T) := by
  have hq : IsCoCartesianFibration (plainProj (satakeFamily.proj hχ S)) :=
    .of_isPullback (.of_hasPullback _ _) (isCoCartesianFibration_satakeFamily hχ hS hG hL hA)
  have := hq.1
  have : Quasicategory (fibre (plainProj (satakeFamily.proj hχ S))
    (nerveEquiv.symm (PlainOperator.moduleObject.{u + 1} n)) : SSet.{u + 1}) :=
      InfinityCat.quasicategory_fibre _ _
  obtain ⟨p, hp⟩ := exists_carries hq f (𝟙 _)
  have h₁ := areNaturallyEquivalent_halfTwistedFst hS hG hL hA hp
  have h₂ := hp.precomp i
  rw [eq_halfTwistedFst_labelledCrystals hS hG hi] at h₂ ⊢
  obtain ⟨σ, hσ⟩ := (h₂.of_target h₁.symm).exists_natTrans_ι hq.1
  have e : mapHo ((halfTwistedFst L (pointsStack X (ULift.{u} (Fin n))) ≫
      labelledCrystals hS hG n) ≫ (fibre _ _).ι) = hoHalfTwistedFst L _ ⋙ labelledModules hS hG n :=
    (congrArg mapHo (Category.assoc _ _ _)).trans (mapHo_comp _ _)
  exact e ▸ ⟨σ, hσ⟩

include hS hG

/-- **Half-twisted crystals** are all modules without labels. -/
theorem isFibreEquivalence_mapHo_halfTwisted :
    IsFibreEquivalence (indexFunctor (plainProj (satakeFamily.proj hχ S)))
      (PlainOperator.moduleObject.{u + 1} 0) (mapHo (i ≫ (fibre _ _).ι)) := by
  have hE := isEquivalence_halfTwistedFst (L := L) hG
  have := hE.1
  have := hE.2.1
  have e : mapHo (i ≫ (fibre _ _).ι) =
      mapHo (halfTwistedFst L _) ⋙ labelledModules hS hG 0 := by
    rw [eq_halfTwistedFst_labelledCrystals hS hG hi, Category.assoc, mapHo_comp]
    rfl
  rw [e]
  exact (isFibreEquivalence_labelledModules hS hG hL hA 0).comp_equivalence
    (isEquivalence_hoFunctor_map hE)

end Crystals

/-- Sheaves on local systems are those on local systems with the empty tuple of points. -/
theorem isEquivalence_pullbackColourMap_forgetTuple {k : Type u} [Field k] [CharZero k]
    [Quasicategory (DGAlgebra k)] (hm : IsCoCartesianFamily (moduleFamilyProj k))
    (X : Over (Spec (CommRingCat.of k))) (W : Prestack k) :
    (pullbackColourMap hm (forgetTuple X W (ULift.{u} (Fin 0)))).IsEquivalence :=
  isEquivalence_colourMap (C := qcohMonoidal hm _) (D := qcohMonoidal hm _)
    (isSymMonFunctor_pullback hm _) ((isEquivalence_fromTupleSheaves X W 0).of_comp_right
      (fromSheaves_eq X W ▸ LanglandsTheory.SpectralFibre.isEquivalence_fromSheaves X W))

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {BG : Prestack k} {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  [Quasicategory (DGAlgebra k)]

variable (hH : HopfAlgebra.IsReductive k H)
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S) {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ S))
    (nerveEquiv.symm (PlainOperator.moduleObject 0))}
  (hi : i ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S =
    globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι)
  {Φ : plainPart (satakeFamily.proj hχ S) ⟶ plainPart (spectralFamily.proj X BG)}
  (hΦ : KeepsLifts (indexFunctor (plainProj (satakeFamily.proj hχ S)))
    (indexFunctor (plainProj (spectralFamily.proj X BG))) (𝟭 _) (mapHo Φ))
  (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
  {b : HoHalfTwisted L ⥤ ColoursQCoh (isCoCartesianFamily_moduleFamilyProj k) (localSystems X BG)}
  {i₀ : mapHo (i ≫ (fibre _ _).ι) ⋙ mapHo Φ ⋙ mapHo (pullback.fst _ _) ≅
    (b ⋙ pullbackColourMap _ (forgetTuple X BG (ULift.{u} (Fin 0)))) ⋙
      (spectralReading x₀ BG (isCoCartesianFamily_moduleFamilyProj k)).module 0}
  (hi₀ : ∀ M, (indexFunctor (spectralFamily.proj X BG)).IsHomLift
    (𝟙 (HeckeActionOperad.moduleObject.{u + 1} 0)) (i₀.hom.app M))

include hH hS hi hΦ hi₀

/-- **Couniversal maps of sheaves** are those of couniversal maps of modules without labels. -/
theorem exists_isCouniversalOver {T : HoHalfTwisted L} {Q} {κ : b.obj T ⟶ Q}
    (hκ : ∀ M, Function.Bijective fun g : M ⟶ T => b.map g ≫ κ) :
    ∃ (N : ((truncation 2).obj (plainPart (spectralFamily.proj X BG))).HomotopyCategory)
      (ν : (mapHo Φ).obj ((mapHo (i ≫ (fibre _ _).ι)).obj T) ⟶ N)
      (j : (mapHo (pullback.fst _ _)).obj N ≅
        ((spectralReading x₀ BG (isCoCartesianFamily_moduleFamilyProj k)).module 0).obj
          ((pullbackColourMap _ (forgetTuple X BG (ULift.{u} (Fin 0)))).obj Q)),
      (indexFunctor (plainProj (spectralFamily.proj X BG))).IsHomLift
        (𝟙 (PlainOperator.moduleObject 0)) ν ∧ (indexFunctor (spectralFamily.proj X BG)).IsHomLift
          (𝟙 (HeckeActionOperad.moduleObject.{u + 1} 0)) j.hom ∧
      i₀.hom.app T ≫ ((spectralReading x₀ BG _).module 0).map ((pullbackColourMap _ _).map κ) =
        (mapHo (pullback.fst _ _)).map ν ≫ j.hom ∧
      IsCouniversalOver (indexFunctor (plainProj (satakeFamily.proj hχ S)))
        (indexFunctor (plainProj (spectralFamily.proj X BG))) (mapHo Φ)
          (PlainOperator.moduleObject 0) ν := by
  let hm := isCoCartesianFamily_moduleFamilyProj k
  let T₀ := spectralReading x₀ BG hm
  obtain ⟨hL, hG⟩ := leftFibrations_chains (X := X) hH
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  have hB := SpectralFibration.isCoCartesianFibration_spectralFamily X BG
  have hP := isPullbackFunctor_of_isCoCartesianFibration hB PlainOperator.toHecke
  have hI := isFibreEquivalence_mapHo_halfTwisted hS (hG L χ hχ) hL hA hi
  let f₀ := pullbackColourMap hm (forgetTuple X BG (ULift.{u} (Fin 0)))
  have : f₀.IsEquivalence := isEquivalence_pullbackColourMap_forgetTuple hm X BG
  have hQ := @IsHomLift.domain_eq _ _ _ _ _ _ _ _ _ _ _ (T₀.isHomLift_module (𝟙 (f₀.obj Q)))
  obtain ⟨N, hN, eN⟩ := hP.exists_obj (PlainOperator.moduleObject 0) ((T₀.module 0).obj (f₀.obj Q))
    hQ
  let F := mapHo (pullback.fst (spectralFamily.proj X BG) (nerveMap PlainOperator.toHecke))
  let j : F.obj N ≅ (T₀.module 0).obj (f₀.obj Q) := eqToIso eN
  have hj : (indexFunctor (spectralFamily.proj X BG)).IsHomLift
      (𝟙 (HeckeActionOperad.moduleObject.{u + 1} 0)) j.hom :=
    IsHomLift.eqToHom_codomain_lift_id eN hQ
  have hj' := @IsHomLift.lift_id_inv _ _ _ _ _ _ _ _ j hj
  have hT := @IsHomLift.domain_eq _ _ _ _ _ _ _ _ _ _ _
    (hΦ.isHomLift (hI.isHomLift_map (𝟙 T)))
  obtain ⟨ν, ⟨hν, hν'⟩, -⟩ := hP.existsUnique_hom (𝟙 (PlainOperator.moduleObject 0)) hT hN
    (i₀.hom.app T ≫ (T₀.module 0).map (f₀.map κ) ≫ j.inv)
    (((T₀.isHomLift_module (f₀.map κ)).comp_right_id hj').comp_left_id (hi₀ T))
  have h : F.map ν ≫ j.hom = i₀.hom.app T ≫ (T₀.module 0).map (f₀.map κ) := by
    rw [hν', Category.assoc, Category.assoc, j.inv_hom_id, Category.comp_id]
  exact ⟨N, ν, j, hν, hj, h.symm, isCouniversalOver_of_bijective (J := f₀ ⋙ T₀.module 0) hP
    hΦ.isHomLift hI (fun hφ => by
      obtain ⟨g, hg, hu⟩ := T₀.existsUnique hφ
      obtain ⟨g, rfl⟩ := f₀.map_surjective g
      exact ⟨g, hg, fun g' hg' => f₀.map_injective (hu _ hg')⟩)
    (fun f => T₀.isHomLift_module (f₀.map f)) i₀ hi₀ hκ hj hν h⟩

end SatakeTheory.MainEquivalence

end
