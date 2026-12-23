import Canon.Lemmas.MainEquivalence.Commutators.Proofs.HeckeCommutators
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.JoinedCrystals
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.NaturalColourArrow
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.JointDiscs

/-!
# The crystals of Hecke colours and their action

The universal arrow of an action of Hecke colours on half-twisted crystals has a functor from
colours to D-modules on the chains of the action.  These D-modules are inverse images of the
crystals of the colours on the chains of one step.

## Main definitions and results

* `SatakeTheory.MainEquivalence.twistedCrystal`: the crystals of half-twisted colours.
* `SatakeTheory.MainEquivalence.colourSheaves_eq`: D-modules of colours and crystals on discs.
* `SatakeTheory.MainEquivalence.exists_naturalArrow_of_crystals`: the universal arrow.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry Simplicial Limits MonoidalCategory DerivedGeometry InfinityCat
  ClassicalLanglands LanglandsStatement SSet LanglandsSpectral LanglandsTheory
  LanglandsStatement.HeckeActionOperad
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open LanglandsTheory.RanTuples (wholeObj)
open LanglandsTheory.Sections (positionPoints positionBase)
open SatakeTheory.LocalHecke (colourCrystal colourIdentity colourValue crystalSections
  halfTwistedObjects localFibre localMap localSpaceIso)
open SatakeTheory.ModuleFibre SatakeTheory.Tori

namespace SatakeTheory.MainEquivalence

section Sections

/-- Inverse images of sheaves, as sections at a position. -/
theorem underlyingPullback_positionSections {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)}
    [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)}
    {β : W ⟶ DGAlgebra k} {σ₀ : ComposableArrows O 0} {r : Fin (π.obj (σ₀.obj 0)).card}
    {A B : Prestack k} (f : A ⟶ B) {j : positionPoints ω σ₀ r ⟶ Prestack.dgPoints A}
    (hj : j ≫ Prestack.dgPoints.algebra A = pullback.snd _ _ ≫ β)
    {j' : positionPoints ω σ₀ r ⟶ Prestack.dgPoints B}
    (hj' : j' ≫ Prestack.dgPoints.algebra B = pullback.snd _ _ ≫ β)
    (h : j ≫ Prestack.dgPointsMap f = j') :
    Prestack.underlyingPullback f ≫ positionSections (moduleFamilyProj k) j hj =
      positionSections (moduleFamilyProj k) j' hj' := by
  subst h
  refine MarkedPair.sectionsAt_hom_ext ?_
  exact (MarkedPair.whiskerLeft_comp_sectionFamily (q := moduleFamilyProj k)
    (Prestack.whiskerLeft_underlyingPullback f)
    (positionSections_family (moduleFamilyProj k) j hj)).trans
      (positionSections_family (moduleFamilyProj k) _ hj').symm

/-- Sections at a position are sections along each space that is isomorphic to the points there. -/
theorem exists_eq_comp_positionSections {B E K L W : SSet.{w}} {O : Type w} [Category.{0} O]
    {π : O ⥤ FinPtd.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {σ₀ : ComposableArrows O 0}
    {r : Fin (π.obj (σ₀.obj 0)).card} {p : E ⟶ B ⊗ NFin.{w}} {a : K ⟶ B}
    {j : positionPoints ω σ₀ r ⟶ K} (h : IsIso j) (hj : j ≫ a = pullback.snd _ _ ≫ β)
    (G : L ⟶ (MarkedPair.sectionsOver p (positionBase ω β σ₀ r) : SSet.{w})) :
    ∃ M : L ⟶ (underlying (coCartesianSectionsProj p (a ▷ NFin.{w})) : SSet.{w}),
      G = M ≫ positionSections p j hj :=
  have := isIso_positionSections_of_isIso (p := p) j hj
  ⟨G ≫ inv (positionSections p j hj), by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩

end Sections

section Disc

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) (n s : ℕ)

/-- The points of the chains over an operation. -/
theorem localMap_id (ρ : FactorisationOperation.{u + 1}) :
    localMap hL (BasedFunctor.id (localFibre hL ρ).toBasedCategory) = (localSpaceIso hL ρ).inv :=
  (congrArg (_ ≫ ·) (Prestack.dgPointsMap_id _)).trans (Category.comp_id _)

/-- The discs of the points over a colour beside a module. -/
theorem toLabelsFibre_labelsDiscChain :
    toLabelsFibre hG n s ≫ Prestack.dgPointsMap (deRhamMap (labelsDiscChain hL hG n s)) =
      localMap hL (BasedFunctor.id (labelsDisc hL n).toBasedCategory) := by
  have key {C : Type (u + 2)} [Category.{u + 1} C] {P Q R S : C} (a : P ⟶ Q) [IsIso a] (e : R ≅ Q)
      (e' : S ≅ P) {f : R ⟶ S} (h : f ≫ e'.hom = e.hom ≫ inv a) : (a ≫ e.inv) ≫ f = e'.inv := by
    rw [← cancel_mono e'.hom, Category.assoc, h]
    simp
  exact (key (labelsFromLocal n s χ hχ) (labelsSpaceIso hG n s) (localSpaceIso hL _)
    (dgPointsMap_labelsDiscChain hL hG n s)).trans (localMap_id hL _).symm

/-- Sections over a colour are crystals on the chains over it. -/
theorem exists_eq_comp_crystalSections {Y : FactorisationOperad.{u + 1}} (r : Fin Y.index.card)
    {K : SSet.{u + 1}}
    (c : K ⟶ vertexSections (Hecke.localOperations k H X) (LocalHecke.localAlgebras k H X)
      (moduleFamilyProj k) (ComposableArrows.mk₀ Y)) :
    ∃ M : K ⟶ (Prestack.QCoh (localFibre hL (colourIdentity Y r)).deRham : SSet.{u + 1}),
      c ≫ colourValue k H X r = M ≫ crystalSections hL Y r :=
  exists_eq_comp_positionSections (σ₀ := ComposableArrows.mk₀ Y)
    ((congrArg (fun j => IsIso j) (localMap_id hL _)).mpr (Iso.isIso_inv _)) _ _

/-- **The D-modules of colours** are inverse images of crystals on discs. -/
theorem colourSheaves_eq {K : SSet.{u + 1}}
    {c : K ⟶ vertexSections (Hecke.localOperations k H X) (LocalHecke.localAlgebras k H X)
      (moduleFamilyProj k) (ComposableArrows.mk₀ (heckeObject n).points)}
    {M : K ⟶ (Prestack.QCoh (labelsDisc hL n).deRham : SSet.{u + 1})}
    (h : c ≫ colourValue k H X (Y := (heckeObject.{u + 1} n).points) (0 : Fin 1) =
      M ≫ crystalSections hL (heckeObject.{u + 1} n).points (0 : Fin 1)) :
    c ≫ colourSheaves hG n s =
      M ≫ Prestack.underlyingPullback (deRhamMap (labelsDiscChain hL hG n s)) := by
  have := isIso_ofLabelsSheaf hG n s
  refine (cancel_mono (ofLabelsSheaf hG n s)).1 ((Category.assoc _ _ _).trans
    ((congrArg (c ≫ ·) (colourSheaves_ofLabelsSheaf hG n s)).trans
      (h.trans (Eq.trans ?_ (Category.assoc _ _ _).symm))))
  exact congrArg (M ≫ ·) (underlyingPullback_positionSections _ _ _
    (toLabelsFibre_labelsDiscChain hL hG n s)).symm

end Disc

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {n s : ℕ} (e : Fin (n + 1) → Fin s)
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hH : HopfAlgebra.IsReductive k H)

/-- The crystals of half-twisted colours on the chains of one step. -/
abbrev twistedCrystal (n : ℕ) : heckeColours k H X n ⟶
    (Prestack.QCoh (localFibre hL (colourIdentity (wholeObj.{u} n) (0 : Fin 1))).deRham :
      SSet.{u + 1}) :=
  fibreMap (p := automorphicFamily.proj k H X)
    (q := sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) (automorphicFamily k H X).ι rfl
        (nerveEquiv.symm (wholeObj.{u} n)) ≫ colourCrystal hL hH (wholeObj.{u} n) (0 : Fin 1)

/-- The D-modules of half-twisted colours are inverse images of their crystals. -/
theorem areNaturallyEquivalent_colourSheaves
    {C : heckeColours k H X n ⟶ (sectionsInto (halfTwistedObjects k H X)
      (ComposableArrows.mk₀ (heckeObject.{u + 1} n).points) : SSet.{u + 1})}
    (hC : AreNaturallyEquivalent (C ≫ toFullFibre _ _) (𝟙 _)) (s : ℕ) :
    AreNaturallyEquivalent ((C ≫ (sectionsInto _ _).ι) ≫ colourSheaves hG n s)
      (twistedCrystal hL hH n ≫
        Prestack.underlyingPullback (deRhamMap (labelsDiscChain hL hG n s))) := by
  let P := (heckeObject.{u + 1} n).points
  have := (isCoCartesianFibration_localHeckeSheaves (X := X) hH).1
  have := fun Z : ClassicalPrestack k => (Prestack.isStableCategory_qcoh Z.deRham).quasicategory
  let c := C ≫ (sectionsInto (halfTwistedObjects k H X) (ComposableArrows.mk₀ P)).ι
  obtain ⟨M, h⟩ := exists_eq_comp_crystalSections hL (Y := P) (0 : Fin 1) c
  have h₁ : AreNaturallyEquivalent ((c ≫ LanglandsSpectral.toFibre _ _ _ _) ≫
      colourCrystal hL hH P (0 : Fin 1)) M :=
    LocalHecke.areNaturallyEquivalent_toFibre_colourCrystal hL hH P h
  have key {𝒞 : Type (u + 2)} [Category.{u + 1} 𝒞] {A B D E G V : 𝒞} (x : A ⟶ B) (a : B ⟶ D)
      (b : D ⟶ E) (t : E ⟶ G) {i : B ⟶ V} {d : V ⟶ E} (h : a ≫ b = i ≫ d) :
      (x ≫ a) ≫ b ≫ t = ((x ≫ i) ≫ d) ≫ t := by
    simp only [Category.assoc, reassoc_of% h]
  have h₂ := (congrArg₂ AreNaturallyEquivalent (key C _ _ (colourCrystal hL hH P (0 : Fin 1))
    (toFullFibre_fibreMap (halfTwistedObjects k H X) (ComposableArrows.mk₀ P)))
      (Category.id_comp _)).mp (hC.comp_right (twistedCrystal hL hH n))
  exact (congrArg (fun x => AreNaturallyEquivalent x _) (colourSheaves_eq hL hG n s h)).mpr
    ((h₁.symm.trans h₂).comp_right _)

variable [InnerFibration (automorphicFamily.proj k H X)]

/-- The D-modules of half-twisted colours on the chains of their action are inverse images of their
crystals. -/
theorem nonempty_chainSheaves_iso_colourCrystals
    {C : heckeColours k H X n ⟶ (sectionsInto (halfTwistedObjects k H X)
      (ComposableArrows.mk₀ (heckeObject.{u + 1} n).points) : SSet.{u + 1})}
    (hC : AreNaturallyEquivalent (C ≫ toFullFibre _ _) (𝟙 _)) :
    Nonempty ((hoFunctor.map (C ≫ chainSheaves hG e)).toFunctor ⋙ toSheafColours _ ≅
      hoToFiber X hH n ⋙ colourCrystals hL hH (wholeObj.{u} n) (0 : Fin 1) ⋙
        colourPullback (deRhamMap (actionDisc hG hL e))) := by
  have := fun Z : ClassicalPrestack k => (Prestack.isStableCategory_qcoh Z.deRham).quasicategory
  have : Quasicategory (heckeColours k H X n) :=
    quasicategory_fibre (automorphicFamily.proj k H X) _
  let T := twistedCrystal hL hH n
  let φ := deRhamMap (actionDisc hG hL e)
  obtain ⟨i⟩ := ((areNaturallyEquivalent_colourSheaves hG hL hH hC s).comp_right
    (Prestack.underlyingPullback (deRhamMap (labelsChainColour hG e)))).nonempty_iso_hoFunctor
  have h : (T ≫ Prestack.underlyingPullback (deRhamMap (labelsDiscChain hL hG n s))) ≫
      Prestack.underlyingPullback (deRhamMap (labelsChainColour hG e)) =
        T ≫ Prestack.underlyingPullback φ :=
    (Category.assoc _ _ _).trans (congrArg (T ≫ ·)
      ((Prestack.underlyingPullback_comp _ _).symm.trans
        (congrArg Prestack.underlyingPullback (LanglandsSpectral.deRhamMap_comp' _ _).symm)))
  let j : (hoFunctor.map (C ≫ chainSheaves hG e)).toFunctor ≅
      (hoFunctor.map T).toFunctor ⋙ Prestack.sheafPullback φ :=
    i ≪≫ eqToIso ((congrArg (fun f => (hoFunctor.map f).toFunctor) h).trans
      (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)))
  let c : toSheafColours _ ⋙ colourPullback φ ≅ Prestack.sheafPullback φ ⋙ toSheafColours _ :=
    Operators.underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback φ)
  exact ⟨Functor.isoWhiskerRight j (toSheafColours _) ≪≫
    Functor.isoWhiskerLeft (hoFunctor.map T).toFunctor c.symm ≪≫
      Functor.isoWhiskerRight (hoToFiber X hH n).asEquivalence.unitIso
        ((hoFunctor.map T).toFunctor ⋙ toSheafColours _ ⋙ colourPullback φ)⟩

/-- **The universal arrow of an action is natural in the colour**, and the D-modules of the colours
on the chains of the action are inverse images of their crystals. -/
theorem exists_naturalArrow_of_crystals
    (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
    (hU : ∀ (σ : ComposableArrows HeckeActionOperad.{u + 1} 1)
      (c : Fin (HeckeActionOperad.toFinPtd.obj (σ.obj 1)).card),
      Prestack.IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap
        (operationTransport (HeckeChain.toBase χ hχ) (exists_isHomLift_of_leftFibrations hG)
          (existsUnique_factor_of_leftFibrations hG)
          ((SubOperation.toOperation σ).map (pushHom c))))) :
    ∃ κ : heckeColours k H X n ⟶ (Prestack.QCoh (labelsActionFibre L e).deRham : SSet.{u + 1}),
      Nonempty ((hoFunctor.map κ).toFunctor ⋙ toSheafColours _ ≅
        hoToFiber X hH n ⋙ colourCrystals hL hH (wholeObj.{u} n) (0 : Fin 1) ⋙
          colourPullback (deRhamMap (actionDisc hG hL e))) ∧
      (∀ {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
          automorphicPoints.toOperation k H X) (colourChain.{u} n) ⟶ moduleFamily k}
        (hv₀ : IsCorrespondenceSection
          (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
            automorphicPoints.toOperation k H X)
          (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
          (colourChain.{u} n) v₀) {c₀ : (heckeColours k H X n) _⦋0⦌}, c₀.1.1 = ⟨_, v₀, hv₀⟩ →
        Nonempty (hoObj (κ.app _ c₀) ≅ hoObj (labelsChainSheaf hG e hv₀))) ∧
      ∀ {D : SSet.{u + 1}} [Quasicategory D] {c : D ⟶ heckeColours k H X n}
        {M N : D ⟶ halfTwistedProd L (pointsStack X (ULift.{u} (Fin s)))},
        ModuleFibre.IsAction χ hχ e c (M ≫ crystalsToFibre hG s) (N ≫ crystalsToFibre hG s) →
        ∃ η : ((hoFunctor.map M).toFunctor ⋙ tupleColours L s ⋙
              colourPullback (deRhamMap (labelsFirst L e))) ⊗
                ((hoFunctor.map (c ≫ κ)).toFunctor ⋙ toSheafColours _) ⟶
            (hoFunctor.map N).toFunctor ⋙ tupleColours L s ⋙
              colourPullback (deRhamMap (labelsLast L e)),
          ∀ F, (colourPullback (deRhamMap (labelsLast L e))).IsUniversalArrowTo (η.app F) := by
  have hR := (isCoCartesianFibration_automorphicFamily_of_global χ hχ hL hA).1
  have : Quasicategory (heckeColours k H X n) :=
    quasicategory_fibre (automorphicFamily.proj k H X) _
  obtain ⟨C, hC, -⟩ := LocalHecke.exists_colourValue hL (Y := (heckeObject.{u + 1} n).points)
    (r := (0 : Fin 1)) (Subsingleton.elim (α := Fin 1) 0) rfl
    (PresentableObj.preservesSmallColimits_id (heckeColours k H X n))
  refine ⟨C ≫ chainSheaves hG e, nonempty_chainSheaves_iso_colourCrystals hG e hL hH hC,
    fun hv₀ _ hc₀ => nonempty_chainSheaves_iso hG e hL hC hv₀ hc₀, fun {D} _ {c M N} h => ?_⟩
  have := (isEquivalence_crystalsToFibre (χ := χ) (hχ := hχ) hG s).2.1
  have hc' : AreNaturallyEquivalent (Y := heckeColours k H X n) ((c ≫ C) ≫ toFullFibre _ _) c :=
    hC.comp_left c
  exact exists_naturalArrow_of_sections hG hL hA hU (C := c ≫ C) (h.of_areNaturallyEquivalent hA hR
    hc'.symm (areNaturallyEquivalent_refl _) (areNaturallyEquivalent_refl _))

end SatakeTheory.MainEquivalence

end
