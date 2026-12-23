import Canon.Lemmas.MainEquivalence.Commutators.Proofs.HeckeValueFunctors
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LabelledArrow
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.PointModules
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ValueComparisons
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.SatakeReadings

/-!
# Sections of a representation beside a half-twisted crystal

A representation beside a module that is a half-twisted crystal has as its value in the automorphic
family an object with known sections: the values of its Hecke colour, and those of the crystal at
the bundles with their points.

## Main results

* `SatakeTheory.ColourBeside.exists_imageIso`: the image of a colour beside a module.
* `SatakeTheory.MainEquivalence.exists_crystalsBeside`: crystals beside a Hecke colour.
* `SatakeTheory.MainEquivalence.exists_sections_of_colourBeside`: the sections of the value.
-/

universe u

open CategoryTheory Opposite Limits AlgebraicGeometry SSet DerivedGeometry ClassicalLanglands
  InfinityCat LanglandsStatement LanglandsTheory Simplicial SatakeTheory.MainEquivalence
open CategoryTheory.Functor (BaseChange)
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.RanTuples (wholeObj)
open LanglandsStatement.HeckeActionOperad (heckeObject)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory

section Images

variable {𝒳 𝒴 𝒳₁ 𝒴₁ : Type*} [Category* 𝒳] [Category* 𝒴] [Category* 𝒳₁] [Category* 𝒴₁]
  {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} {P' : 𝒴 ⥤ PlainOperator.{u + 1}} {c : 𝒴 ⥤ 𝒳}
  {P₁ : 𝒳₁ ⥤ FactorisationOperad.{u + 1}} {P₁' : 𝒴₁ ⥤ PlainOperator.{u + 1}} {c₁ : 𝒴₁ ⥤ 𝒳₁}
  {G : 𝒳 ⥤ 𝒳₁} {H : 𝒴 ⥤ 𝒴₁}

/-- **The image of a colour beside a module** is determined by those of the colour and the
module. -/
theorem ColourBeside.exists_imageIso {C : BaseChange PlainOperator.colours P} {M W : 𝒴}
    (w : ColourBeside P P' c C M W) (hH : KeepsActions P P' c P₁ P₁' c₁ G H)
    (hc : IsColouring P₁ P₁' c₁) {T : 𝒳} {κ : T ≅ C.total}
    (hκ : P.IsHomLift (𝟙 C.base.points) κ.hom) {N : 𝒴} {m : N ≅ M}
    (hm : P'.IsHomLift (𝟙 (PlainOperator.moduleObject C.base.size)) m.hom) {a : 𝒴₁}
    (ha : c₁.obj a = G.obj T) {t : a ⟶ H.obj N}
    (ht : P₁'.IsStronglyCocartesian C.base.toModule t) :
    ∃ e : a ≅ H.obj W, P₁'.IsHomLift (𝟙 C.base) e.hom := by
  have h₁ : P'.IsStronglyCocartesian (C.base.toModule ≫ 𝟙 _) (w.toModule ≫ m.inv) :=
    have := w.isStronglyCocartesian_toModule
    inferInstance
  have h₂ : P.IsHomLift (𝟙 C.base.points ≫ 𝟙 C.base.points) (κ.hom ≫ w.colour.inv) :=
    have := w.isHomLift_colour
    inferInstance
  rw [Category.comp_id] at h₁ h₂
  have hW : G.obj (c.obj W) = c₁.obj (H.obj W) := (Functor.congr_obj hH.comp_eq W).symm
  obtain ⟨e, he, -⟩ := hc.exists_iso ht (hH.modules.isStronglyCocartesian h₁)
    (eqToIso ha ≪≫ G.mapIso (κ ≪≫ w.colour.symm) ≪≫ eqToIso hW)
    ((IsHomLift.comp_eqToHom_lift_iff P₁ _ _ ha).2
      ((IsHomLift.eqToHom_comp_lift_iff P₁ _ _ hW).2 (hH.colours.isHomLift h₂)))
  exact ⟨e, he⟩

end Images

end SatakeTheory

namespace SatakeTheory.MainEquivalence

open SatakeTheory.ModuleFibre SatakeTheory.Tori

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))

section Modules

/-- Half-twisted crystals as modules on which Hecke colours act. -/
theorem mapHo_crystalsToFibre (s : ℕ) :
    mapHo ((crystalsToFibre hG s ≫ (plainFibreIso (globalAutomorphicFamily.proj χ hχ)
      (PlainOperator.moduleObject s)).inv) ≫ (fibre _ _).ι) =
      labelledModules hS hG s ⋙ mapHo (plainSource hχ S) := by
  rw [← CoarseFunctor.labelledCrystals_plainForget hS hG s]
  exact mapHo_plainSource _

include hA in
/-- What is carried to half-twisted crystals has them as its modules. -/
theorem exists_toLabelledModules {B : PlainOperator.{u + 1}}
    {g : (halfTwistedProd L (pointsStack X (ULift.{u} (Fin B.size))) : SSet.{u + 1}) ⟶
      (fibre (globalAutomorphicFamily.proj χ hχ) (nerveEquiv.symm B.operator) : SSet.{u + 1})}
    (h : Carries (globalAutomorphicFamily.proj χ hχ) (PlainOperator.toHecke.map B.toModule) g
      (crystalsToFibre hG B.size)) :
    ∃ t : mapHo ((g ≫ (plainFibreIso _ B).inv) ≫ (fibre _ _).ι) ⟶
        labelledModules hS hG B.size ⋙ mapHo (plainSource hχ S),
      ∀ x, (indexFunctor (plainProj (globalAutomorphicFamily.proj χ hχ))).IsStronglyCocartesian
        B.toModule (t.app x) := by
  have hp : IsCoCartesianFibration (plainProj (globalAutomorphicFamily.proj χ hχ)) :=
    .of_isPullback (.of_hasPullback _ _) hA
  have key {F} (e : mapHo ((crystalsToFibre hG B.size ≫ (plainFibreIso _
      (PlainOperator.moduleObject B.size)).inv) ≫ (fibre _ _).ι) = F) :
      ∃ t : mapHo ((g ≫ (plainFibreIso _ B).inv) ≫ (fibre _ _).ι) ⟶ F,
        ∀ x, (indexFunctor (plainProj (globalAutomorphicFamily.proj χ hχ))).IsStronglyCocartesian
          B.toModule (t.app x) := by
    subst e
    exact (Carries.comp_plainFibreIso_inv hA (f := B.toModule) h).exists_natTrans_ι hp.1
  exact key (mapHo_crystalsToFibre hS hG B.size)

end Modules

variable {n s : ℕ}
  {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} n) ⟶ moduleFamily k}
  {hv₀ : IsCorrespondenceSection
    (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} n) v₀}

include hL hA in
/-- **Half-twisted crystals beside a Hecke colour**, with their sections. -/
theorem exists_crystalsBeside {c₀ : (fibre (automorphicFamily.proj k H X)
      (nerveEquiv.symm (heckeObject n).points) : SSet.{u + 1}) _⦋0⦌} (hc₀ : c₀.1.1 = ⟨_, v₀, hv₀⟩) :
    ∃ g : (halfTwistedProd L (pointsStack X (ULift.{u} (Fin s))) : SSet.{u + 1}) ⟶
        (fibre (globalAutomorphicFamily.proj χ hχ) (nerveEquiv.symm (besideLabels.{u} n s)) :
          SSet.{u + 1}),
      Carries (globalAutomorphicFamily.proj χ hχ) (forgetColours (heckeObject n).points s) g
        (crystalsToFibre hG s) ∧
      ∀ M, (globalHeckeSheaves.keepColours χ hχ).app _ (g.app _ M).1.1 = c₀.1.1 ∧
        ∃ (s₀ : partPoints (globalOperations χ hχ) (ComposableArrows.mk₀ (besideLabels.{u} n s)) ⟶
            moduleFamily k) (hs₀ : IsCorrespondenceSection (globalOperations χ hχ)
            (globalAlgebras χ hχ) (moduleFamilyProj k)
              (ComposableArrows.mk₀ (besideLabels.{u} n s)) s₀),
          (g.app _ M).1.1 = (⟨ComposableArrows.mk₀ (besideLabels.{u} n s), s₀, hs₀⟩ :
            CorrespondenceSimplex _ _ _ _) ∧
          toPoints (globalOperations χ hχ) (ComposableArrows.mk₀ (besideLabels.{u} n s))
            (tuplePart (colourPosition.{u} n s)) ≫ s₀ = labelsValue χ hχ hv₀ s ∧
          toPoints (globalOperations χ hχ) (ComposableArrows.mk₀ (besideLabels.{u} n s))
            (tuplePart (modulePlace.{u} n s)) ≫ s₀ =
              operationMap hG (startFunctor L (identityOperation (besideLabels.{u} n s))) ≫
                Prestack.sectionMap _ (tupleCrystal (k := k) M) := by
  obtain ⟨C, rfl⟩ : ∃ C : (sectionsInto (LocalHecke.halfTwistedObjects k H X)
      (ComposableArrows.mk₀ (heckeObject n).points) : SSet.{u + 1}) _⦋0⦌,
      (toFullFibre _ _).app _ C = c₀ := exists_toFullFibre_eq c₀
  obtain ⟨a, g, haC, haM, hg, hcol⟩ := exists_isColoured_crystals hG hA hL
    (SSet.const C : (halfTwistedProd L (pointsStack X (ULift.{u} (Fin s))) : SSet.{u + 1}) ⟶ _)
    (𝟙 _)
  refine ⟨g, (congrArg (Carries _ _ g) (Category.id_comp _)).mp hcol.2, fun M => ?_⟩
  have h₀ := ConcreteCategory.congr_hom (NatTrans.congr_app hg (op ⦋0⦌)) M
  rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply, NatTrans.comp_app_apply] at h₀
  have h₁ := keepColours_toFamily
    ((ConcreteCategory.congr_hom (NatTrans.congr_app haC (op ⦋0⦌)) M).trans
      (congrArg Subtype.val (InfinityCat.const_app_zero C M)))
  obtain ⟨s₀, hs₀, hs, hv⟩ := exists_toFamily_app_eq (a.app _ M)
  exact ⟨(congrArg ((globalHeckeSheaves.keepColours χ hχ).app _) h₀).trans h₁, s₀, hs₀,
    h₀.trans hs, (hv _).trans (toParts_colourPosition hv₀ (h₁.trans hc₀)),
    (hv _).trans (toParts_modulePosition hG
      (ConcreteCategory.congr_hom (NatTrans.congr_app haM (op ⦋0⦌)) M))⟩

include hL hA in
/-- **The value of a representation beside a half-twisted crystal** has the sections of its Hecke
colour and of the crystal. -/
theorem exists_sections_of_colourBeside {T : (representationFamily X BG : SSet.{u + 1}) _⦋0⦌}
    (hT : (S.app _ T).1 = ⟨_, v₀, hv₀⟩) {K hK M' W}
    (w : ColourBeside (indexFunctor (representationFamily.proj X BG))
      (indexFunctor (plainProj (satakeFamily.proj hχ S)))
      (mapHo (pullback.fst _ _ ≫ pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S))
      ⟨⟨wholeObj n, s⟩, K, hK⟩ M' W) {κ : HomotopyCategory.mk T ≅ K}
    (hκ : (indexFunctor (representationFamily.proj X BG)).IsHomLift (𝟙 (wholeObj n)) κ.hom)
    {M : (halfTwistedProd L (pointsStack X (ULift.{u} (Fin s))) : SSet.{u + 1}) _⦋0⦌}
    {m : (labelledModules hS hG s).obj (hoObj M) ≅ M'}
    (hm : (indexFunctor (plainProj (satakeFamily.proj hχ S))).IsHomLift
      (𝟙 (PlainOperator.moduleObject s)) m.hom) :
    ∃ (x : (globalAutomorphicFamily χ hχ : SSet.{u + 1}) _⦋0⦌)
      (s₀ : partPoints (globalOperations χ hχ) (ComposableArrows.mk₀ (besideLabels.{u} n s)) ⟶
        moduleFamily k) (hs₀ : IsCorrespondenceSection (globalOperations χ hχ) (globalAlgebras χ hχ)
          (moduleFamilyProj k) (ComposableArrows.mk₀ (besideLabels.{u} n s)) s₀)
      (e : HomotopyCategory.mk x ≅ (satakeValues hχ S).obj W),
      (indexFunctor (globalAutomorphicFamily.proj χ hχ)).IsHomLift (𝟙 (besideLabels.{u} n s))
        e.hom ∧
      (globalAutomorphicFamily χ hχ).ι.app _ x =
        (⟨ComposableArrows.mk₀ (besideLabels.{u} n s), s₀, hs₀⟩ : CorrespondenceSimplex _ _ _ _) ∧
      toPoints (globalOperations χ hχ) (ComposableArrows.mk₀ (besideLabels.{u} n s))
        (tuplePart (colourPosition.{u} n s)) ≫ s₀ = labelsValue χ hχ hv₀ s ∧
      toPoints (globalOperations χ hχ) (ComposableArrows.mk₀ (besideLabels.{u} n s))
        (tuplePart (modulePlace.{u} n s)) ≫ s₀ =
          operationMap hG (startFunctor L (identityOperation (besideLabels.{u} n s))) ≫
            Prestack.sectionMap _ (tupleCrystal (k := k) M) := by
  have hmem : S.app _ T ∈ (fibre (automorphicFamily.proj k H X)
      (nerveEquiv.symm (heckeObject.{u + 1} n).points)).obj (op ⦋0⦌) := by
    have h : (automorphicFamily.proj k H X).app _ (S.app _ T) =
      nerveEquiv.symm (heckeObject.{u + 1} n).points := congrArg Sigma.fst hT
    exact h ▸ Subcomplex.mem_ofSimplex_obj _
  obtain ⟨g, hg, hM⟩ := exists_crystalsBeside (s := s) hG hL hA (c₀ := ⟨S.app _ T, hmem⟩) hT
  obtain ⟨hc, s₀, hs₀, hs, h⟩ := hM M
  let p := pullback.fst (globalAutomorphicFamily.proj χ hχ) (nerveMap PlainOperator.toHecke)
  let B : PlainOperator.{u + 1} := ⟨wholeObj n, s⟩
  obtain ⟨t, ht⟩ := exists_toLabelledModules (B := B) hS hG hA (g := g) hg
  let y : (plainPart (globalAutomorphicFamily.proj χ hχ) : SSet.{u + 1}) _⦋0⦌ :=
    ((g ≫ (plainFibreIso _ B).inv) ≫ (fibre _ _).ι).app _ M
  have hy : p.app _ y = (g.app _ M).1 := by
    have e : (plainFibreIso (globalAutomorphicFamily.proj χ hχ) B).inv ≫ (fibre _ _).ι ≫
        pullback.fst _ _ = (fibre _ _).ι := by
      rw [← plainFibreIso_hom_ι, Iso.inv_hom_id_assoc]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌)) (g.app _ M)
  have hy' : (globalAutomorphicFamily.keepColours χ hχ).app _ (p.app _ y) = S.app _ T :=
    (congrArg ((globalAutomorphicFamily.keepColours χ hχ).app _) hy).trans (Subtype.ext hc)
  have ha : (mapHo (p ≫ globalAutomorphicFamily.keepColours χ hχ)).obj (HomotopyCategory.mk y) =
      (mapHo S).obj (HomotopyCategory.mk T) :=
    congrArg (fun x => (HomotopyCategory.mk x :
      ((truncation 2).obj (automorphicFamily k H X : SSet.{u + 1})).HomotopyCategory)) hy'
  obtain ⟨e, he⟩ := w.exists_imageIso (keepsActions_plainSource hχ hS hG hL hA)
    (isColouring_globalAutomorphicFamily hχ hG hL hA) hκ hm ha (ht (HomotopyCategory.mk M))
  -- the value in the automorphic family
  have hW : (mapHo p).obj ((mapHo (plainSource hχ S)).obj W) = (satakeValues hχ S).obj W :=
    Functor.congr_obj ((SegalFibration.mapHo_comp _ _).symm.trans
      (congrArg mapHo (pullback.lift_fst _ _ _))) W
  have hp : IsCoCartesianFibration (plainProj (globalAutomorphicFamily.proj χ hχ)) :=
    .of_isPullback (.of_hasPullback _ _) hA
  have := hA.1
  have := hp.1
  have := quasicategory_of_innerFibration (globalAutomorphicFamily.proj χ hχ)
  have := quasicategory_of_innerFibration (plainProj (globalAutomorphicFamily.proj χ hχ))
  have he' := (keepsLifts_mapHo hp (g := p) pullback.condition fun he =>
    hA.isCoCartesianEdge_app_of_isPullback (.of_hasPullback _ _) he).isHomLift he
  rw [PlainOperator.toHecke.map_id] at he'
  exact ⟨p.app _ y, s₀, hs₀, (mapHo p).mapIso e ≪≫ eqToIso hW,
    (IsHomLift.eqToHom_comp_lift_iff _ _ _ hW).2 he', (congrArg Subtype.val hy).trans hs, h⟩

end SatakeTheory.MainEquivalence

end
