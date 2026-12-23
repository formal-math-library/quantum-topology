import Canon.Lemmas.MainEquivalence.Commutators.Proofs.HeckeModules
import Canon.Lemmas.MainEquivalence.StepActions.Proofs.LanglandsModules
import Canon.Lemmas.MainEquivalence.StepActions.Proofs.LinearValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.TrivialColour
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ColourActions

/-!
# Functors on bundles are linear by the values of colours

Let a functor on the family over the sources of a Satake map keep the colours.  Let half-twisted
crystals with one label contain the values of the colours at this label.  Then the functor is
linear on them, and its linear structure consists of these values.

## Main results

* `SatakeTheory.MainEquivalence.exists_isLinearOver_pointModules`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits MonoidalCategory DerivedGeometry InfinityCat
  LanglandsStatement SSet ClassicalLanglands LanglandsTheory LanglandsSpectral
  DerivedGeometry.Prestack SatakeTheory.ModuleFibre LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor
open CategoryTheory.Functor.LaxMonoidal
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- Every object of the monoidal category of sheaves is a sheaf. -/
theorem exists_obj_hoObj_eq {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
    {hm : IsCoCartesianFamily (moduleFamilyProj k)} {Y : Prestack k} (V : ColoursQCoh hm Y) :
    ∃ O : (QCoh Y : SSet.{u + 1}) _⦋0⦌, (hoToColours hm Y).obj (hoObj O) = V := by
  obtain ⟨J, -, hJ⟩ := exists_fromColours (qcohMonoidal hm Y)
  obtain ⟨O, hO⟩ := Truncated.HomotopyCategory.mk_surjective (J.obj V)
  exact ⟨O, (congrArg _ hO).trans (Functor.congr_obj hJ V)⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : HopfAlgebra.IsReductive k H) {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {η : classifyingPoints k Hd ⟶ BG.obj} {hS : IsSatakeMap P Pd η S}
  [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {F : ((truncation 2).obj (plainPart (satakeFamily.proj hχ S))).HomotopyCategory ⥤
    ((truncation 2).obj (spectralFamily X BG)).HomotopyCategory}
  (hF : ColouredFunctor (indexFunctor (representationFamily.proj X BG))
    (indexFunctor (plainProj (satakeFamily.proj hχ S)))
    (mapHo (pullback.fst _ _ ≫ pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S))
    (indexFunctor (spectralFamily.proj X BG)) (mapHo (spectralFamily.keepColours X BG)) F)
  {x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {𝒦 : Type*} [Category* 𝒦]
  {I : 𝒦 ⥤ HoHalfTwistedProd L (pointsStack X (Labels.{u} 0))} [I.Full] [I.Faithful]
  {S₁ : 𝒦 ⥤ ColoursQCoh hm (localSystemsWithTuples X BG (Labels.{u} 0))}
  {i : (I ⋙ labelledModules hS.1 hG 1) ⋙ F ≅ S₁ ⋙ (spectralReading x₀ BG hm).module 1}
  (hi : ∀ a, (indexFunctor (spectralFamily.proj X BG)).IsHomLift
    (𝟙 (HeckeActionOperad.moduleObject.{u + 1} 1)) (i.hom.app a))
  {A : ColoursQCoh hm (spreadPrestack X BG (Labels.{u} 0)) → 𝒦 ⥤ 𝒦}
  (v : ∀ V, ColourValues (indexFunctor (representationFamily.proj X BG))
    (indexFunctor (plainProj (satakeFamily.proj hχ S)))
    (mapHo (pullback.fst _ _ ≫ pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S))
    ((Functor.const 𝒦).map (actAt.{u} (id : Fin 1 → Fin 1) id))
    ((Functor.const 𝒦).obj (((representationReading X BG hm).colour 0).obj V))
    (I ⋙ labelledModules hS.1 hG 1) (A V ⋙ I ⋙ labelledModules hS.1 hG 1))
  {𝒮 : Type*} [Category* 𝒮] [MonoidalCategory 𝒮]
  (ρ : ColoursQCoh hm (localSystemsWithTuples X BG (Labels.{u} 0)) ⥤ 𝒮) [ρ.Monoidal]
  {S' : 𝒦 ⥤ 𝒮} (γ : S' ≅ S₁ ⋙ ρ)

include hH hS v γ

/-- **Actions of colours at a point are linear**, by their values. -/
theorem exists_isLinearOver_pointModules :
    ∃ w : ∀ V, A V ⋙ S' ≅ S' ⋙ tensorLeft ((systemRestrict hm X BG 0 ⋙ ρ).obj V),
      IsLinearOver (systemRestrict hm X BG 0 ⋙ ρ) S' w ∧
        ∀ V, hF.IsLabelValue hi (v V) γ rfl (w V) := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  have h := isFibreEquivalence_labelledModules hS.1 hG hL hA 1
  obtain ⟨O, hO⟩ := exists_obj_hoObj_eq (𝟙_ (ColoursQCoh hm (spreadPrestack X BG (Labels.{u} 0))))
  obtain ⟨a, ha⟩ := exists_isSheafAction hS.1 hG hL hA O
  obtain ⟨j⟩ := nonempty_action_iso_id hH
    (fun e _ h N => isAction_of_sheafClass_eq_one hG hL hH hS hA e N h) (congrArg toSkeleton hO) ha
  obtain ⟨v₀⟩ : Nonempty (ColourValues (indexFunctor (representationFamily.proj X BG))
      (indexFunctor (plainProj (satakeFamily.proj hχ S)))
      (mapHo (pullback.fst _ _ ≫ pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S))
      ((Functor.const _).map (actAt.{u} (id : Fin 1 → Fin 1) id))
      ((Functor.const _).obj (((representationReading X BG hm).colour 0).obj (𝟙_ _)))
      (labelledModules hS.1 hG 1) (labelledModules hS.1 hG 1)) := by
    have e : (mapHo (fromSpreadSheaves X BG 0 ≫ (fibre _ _).ι)).obj (hoObj O) =
        ((representationReading X BG hm).colour 0).obj (𝟙_ _) :=
      (Functor.congr_obj (toColours_comp_sheafColour X BG hm 0) (hoObj O)).symm.trans
        (congrArg ((representationReading X BG hm).colour 0).obj hO)
    exact exists_pointValues hH ha (I := 𝟭 _) (W := 𝟭 _) j.symm (eqToIso e)
      (IsHomLift.eqToHom_codomain_lift_id e
        (((representationReading X BG hm).point 0).obj (𝟙_ _)).obj_total)
  exact exists_isLinearOver_map_labelValue (isColouring_satakeFamily hχ hS.1 hG hL hA)
    (spectralReading x₀ BG hm) hF (fun f => h.isHomLift_map (I.map f)) (fun {a b φ} hφ => by
      obtain ⟨f, hf, hf'⟩ := h.existsUnique hφ
      exact ⟨I.preimage f, (congrArg _ (I.map_preimage f)).trans hf, fun g hg =>
        I.map_injective ((hf' _ hg).trans (I.map_preimage f).symm)⟩) hi
    (hasTuples_representationFamily X BG) v h v₀ ρ γ

end SatakeTheory.MainEquivalence

end
