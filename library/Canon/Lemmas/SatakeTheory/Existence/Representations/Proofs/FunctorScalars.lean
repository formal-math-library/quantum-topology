import Canon.Lemmas.LanglandsTheory.LevelFibre.IdentityPoints
import Canon.Lemmas.SatakeTheory.Existence.Representations.Proofs.SpectralSums
import Canon.Lemmas.SatakeTheory.Existence.Scalars.InverseScalars
import Canon.Lemmas.SatakeTheory.Existence.Scalars.Proofs.RepresentationScalars
import Canon.Lemmas.SatakeTheory.Unique.Scalars.ScalarUnits

/-!
# Multiples of representations over one label

If multiplication of representations by scalars is multiplication of their sheaves, it is also
multiplication of their values over one label.

## Main results

* `SatakeTheory.toFamily_map_smul`, `SatakeTheory.valueFunctor_map_smul`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
  InfinityCat LanglandsSpectral LanglandsStatement DerivedGeometry
open SSet.Truncated (mapHomotopyCategory)
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory

/-- Isomorphic functors to a fibre take an endomorphism to given natural ones together. -/
theorem map_val_eq_of_iso {C 𝒳 O : Type*} [Category* C] [Category* 𝒳] [Category* O] {P : 𝒳 ⥤ O}
    {S : O} {F G : C ⥤ P.Fiber S} (e : F ≅ G) {σ : ∀ x : 𝒳, x ⟶ x}
    (hσ : ∀ {x y : 𝒳} (g : x ⟶ y) [P.IsHomLift (𝟙 S) g], σ x ≫ g = g ≫ σ y) {U : C} {f : U ⟶ U}
    (h : (G.map f).1 = σ (G.obj U).1) : (F.map f).1 = σ (F.obj U).1 := by
  have : P.IsHomLift (𝟙 S) (e.hom.app U).1 := (e.hom.app U).2
  have : IsIso (e.hom.app U).1 :=
    inferInstanceAs (IsIso (Functor.Fiber.fiberInclusion.map (e.hom.app U)))
  refine (cancel_mono (e.hom.app U).1).1 ((congrArg Subtype.val (e.hom.naturality f)).trans
    (Eq.trans ?_ (hσ (e.hom.app U).1).symm))
  exact congrArg ((e.hom.app U).1 ≫ ·) h

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

section Family

variable {W Z : SSet.{u + 1}} {ω : W ⟶ nerve FactorisationOperation.{u + 1}} {β : W ⟶ DGAlgebra k}
  {b : Z ⟶ DGAlgebra k} {V : W.Subcomplex}
  (hV : ∀ {n : ℕ} {σ : ComposableArrows FactorisationOperad.{u + 1} n},
    (∀ i b, (σ.obj i).colour b = FactorisationColour.whole 0 true) →
      σ ∈ (chainsInto ω V).obj (op ⦋n⦌))
  (ev : (V : SSet.{u + 1}) ⟶ Z) [Quasicategory (DGAlgebra k ⊗ NFin.{u + 1})]
  (hp : IsCoCartesianFibration (moduleFamilyProj k))
  (hq : IsCoCartesianFibration (coCartesianSectionsProj (moduleFamilyProj k) (b ▷ NFin.{u + 1})))
  (hev : ev ≫ b = V.ι ≫ β)
  {g : nerve (ComoduleTuple k H) ⟶
    (coCartesianSections (moduleFamilyProj k) (b ▷ NFin.{u + 1}) : SSet.{u + 1})}
  (hg : IsSymMonFunctor (ComoduleTuple.proj k H)
    (coCartesianSectionsProj (moduleFamilyProj k) (b ▷ NFin.{u + 1})) g)
  [Quasicategory (correspondenceFamily ω β (moduleFamilyProj k))]
  (hEc : ∀ x : (chainObjects ω V (coCartesianSectionsProj (moduleFamilyProj k)
      (b ▷ NFin.{u + 1}))) _⦋1⦌,
    IsCoCartesianEdge (coCartesianSectionsProj (moduleFamilyProj k) (b ▷ NFin.{u + 1}))
      ((chainObjects.toObject _).app _ x) →
        IsCoCartesianEdge (correspondenceFamily.proj ω β (moduleFamilyProj k))
          ((evaluatedFamily ev (leafRestriction hq) hp hev (leafRestriction_comp hq)
            (isCoCartesianEdge_leafRestriction hq)).app _ x))
  (ha : HasStepTuples (indexFunctor (correspondenceFamily.proj ω β (moduleFamilyProj k))))

/-- **Values at representations keep multiplication by scalars** if their sheaves do. -/
theorem toFamily_map_smul (hk : ∀ (U : FDComod.{u, u} k H) (c : k),
      (nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map (repObjects hg.1))).map (c • 𝟙 U) =
        sectionScalar (a := b) _ c) (U : FDComod.{u, u} k H) (c : k) :
    (StepTuple.toFamily hV hg (evaluatedFamily ev (leafRestriction hq) hp hev
      (leafRestriction_comp hq) (isCoCartesianEdge_leafRestriction hq)) rfl hEc ha).toFunctor.map
        (c • 𝟙 U) = scalarMap _ fun _ => c := by
  have hσ := hV (σ := wholeVertex 0) fun _ _ => rfl
  let X : FactorisationOperad.{u + 1} := ⟨FinPtd.of 1, fun _ => FactorisationColour.whole 0 true⟩
  let r : Fin (FactorisationOperad.toFinPtd.obj X).card := (0 : Fin 1)
  have hr : ∀ s, s = r := fun s => Subsingleton.elim (α := Fin 1) _ _
  have := LanglandsTheory.LevelFibre.isIso_toIdentity hr ω
  let j := inv (partPoints.toIdentity hr ω 0) ≫ partPoints.toPart hσ ≫ ev
  have hj' : partPoints.toIdentity hr ω 0 ≫ j = partPoints.toPart hσ ≫ ev :=
    IsIso.hom_inv_id_assoc _ _
  have hj : j ≫ b = pullback.snd _ _ ≫ β := by
    refine (cancel_epi (partPoints.toIdentity hr ω 0)).1 ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ b) hj').trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (partPoints.toPart hσ ≫ ·) hev).trans
      ((partPoints.toPart_ι_assoc hσ β).trans ?_))
    exact (congrArg (· ≫ β) (pullback.lift_snd _ _ _)).symm.trans (Category.assoc _ _ _)
  obtain ⟨R, hR⟩ := LanglandsTheory.LevelFibre.exists_restrictToTuple hr ω β (moduleFamilyProj k) b
    j hj
  obtain ⟨e⟩ := nonempty_toFiber_iso hV ev hp hq hev hg hEc ha (R := R)
    (hR.trans (congrArg (· ▷ _ ≫ _) hj'))
  rw [LanglandsTheory.LevelFibre.restrictToTuple_toFibre hr ω β (moduleFamilyProj k) b j hj hR] at e
  have h' := map_ofSections_sectionScalar hr ω β b j hj
    ((nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map (repObjects hg.1))).obj U) c
  rw [← hk] at h'
  exact map_val_eq_of_iso e (σ := fun x => scalarMap x fun _ => c)
    (fun g => scalarMap_comp_of_isHomLift (𝟙 (steps 1)) g (s := fun _ => c) (t := fun _ => c)
      (congrFun (pushScalars_some _))) h'

end Family

section Value

variable [CharZero k] [Algebra.FiniteType k H]

/-- **Sheaves of representations keep multiplication by scalars** if those of sections do. -/
theorem repObjects_map_smul {Z : SSet.{u + 1}} {b : Z ⟶ DGAlgebra k}
    {G : (TrivialTorsors.sections k H : SSet.{u + 1}) ⟶ sectionsOn (moduleFamilyProj k) b}
    {hG : G ≫ coCartesianSectionsProj (moduleFamilyProj k) (b ▷ NFin.{u + 1}) =
      TrivialTorsors.sectionsProj k H}
    (hs : KeepsScalars (a := TrivialTorsors.resolutionsMap k H) hG)
    (hg : (ComoduleTuple.toSections k H ≫ G) ≫ coCartesianSectionsProj (moduleFamilyProj k)
      (b ▷ NFin.{u + 1}) = ComoduleTuple.proj k H) (V : FDComod.{u, u} k H) (c : k) :
    (nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map (repObjects hg))).map (c • 𝟙 V) =
      sectionScalar (a := b) _ c := by
  rw [nerveToHo_repObjects hG hg]
  exact (congrArg _ (toSectionsHo_map_smul V c)).trans (hs _ c)

variable {S : Prestack k} {T : SSet.{u + 1}} {ω : T ⟶ nerve FactorisationOperation.{u + 1}}
  {a : T ⟶ animatedAlgebras k} {V : T.Subcomplex} {v : (V : SSet.{u + 1}) ⟶ S.points}
  (hv : v ≫ S.proj = V.ι ≫ a) [Quasicategory (DGAlgebra k)]
  [Quasicategory (DGAlgebra k ⊗ NFin.{u + 1})] (hp : IsCoCartesianFibration (moduleFamilyProj k))
  (hpart : HasPartitionExtensions (moduleFamilyProj k))
  (hq : IsCoCartesianFibration (Prestack.qcohProj S))
  (hV : ∀ {n : ℕ} {σ : ComposableArrows FactorisationOperad.{u + 1} n},
    (∀ i b, (σ.obj i).colour b = FactorisationColour.whole 0 true) →
      σ ∈ (chainsInto (pullback.fst a (toAnimated k) ≫ ω) (dgPart a V)).obj (op ⦋n⦌))
  {G : (TrivialTorsors.sections k H : SSet.{u + 1}) ⟶ (Prestack.QCohTensor S : SSet.{u + 1})}
  {hG : G ≫ Prestack.qcohProj S = TrivialTorsors.sectionsProj k H}
  (hs : KeepsScalars (a := TrivialTorsors.resolutionsMap k H)
    (a' := Prestack.dgPoints.algebra S) hG)
  (hg : IsSymMonFunctor (ComoduleTuple.proj k H) (Prestack.qcohProj S)
    (ComoduleTuple.toSections k H ≫ G))
  (hW : leftFibrations (lift (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k))))
  (hO : LiftsAlongOutputs (π := FactorisationOperad.toFinPtd)
    (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k)))
  [Quasicategory (sheafFamily ω a)] (ht : HasTuples (indexFunctor (sheafFamily.proj ω a)))

include hs in
/-- **Values at sheaves of representations keep multiplication by scalars.** -/
theorem valueFunctor_map_smul (U : FDComod.{u, u} k H) (c : k) :
    (valueFunctor hv hp hpart hq hV hg hW hO ht).toFunctor.map (c • 𝟙 U) =
      scalarMap _ fun _ => c :=
  have : Quasicategory (correspondenceFamily (pullback.fst a (toAnimated k) ≫ ω)
    (pullback.snd a (toAnimated k)) (moduleFamilyProj k)) :=
    inferInstanceAs (Quasicategory (sheafFamily ω a))
  toFamily_map_smul hV (dgValue v hv) hp hq (dgValue_algebra v hv) hg
    (isCoCartesianEdge_evaluatedFamily _ _ hp _ _ _ hW hO hpart) ht.hasStepTuples
      (repObjects_map_smul hs hg.1) U c

end Value

end SatakeTheory

end
