import Canon.Lemmas.MainEquivalence.Action.Proofs.LabelledFunctor
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.HeckeValueFunctors
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.KilledCommutators
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.LabelledModules
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.TurnReadings
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.RepresentationSheaves

/-!
# Values of Hecke colours, read by a Langlands functor

A map of families that keeps colours takes half-twisted crystals on the stack of bundles to sheaves
on local systems.  It reads the values of Hecke colours on a half-twisted crystal as sheaves on
local systems with points, and these are the values of a functor with labels.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.MainEquivalence.exists_moduleSheaf`: half-twisted crystals, read as sheaves.
* `SatakeTheory.MainEquivalence.exists_readValues`: **values of Hecke colours, read as sheaves.**
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet
  LanglandsTheory LanglandsSpectral DerivedGeometry.Prestack SatakeTheory.ModuleFibre SatakeTheory.Tori
  SatakeTheory.CoarseFunctor InfinityCat.SymmetricMonoidalInfinityCategory ClassicalLanglands
open LanglandsTheory.ModuleLabels (fromTupleSheaves isEquivalence_fromTupleSheaves)
open LanglandsTheory.RanTuples (Labels wholeObj)
open LanglandsStatement.HeckeActionOperad (moduleObject)
open InfinityCat.SegalFibration (mapHo mapHo_comp)

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] quasicategory_dgAlgebra

/-- Pullbacks of sheaves on homotopy categories. -/
private theorem toColours_comp_colourPullback {k : Type u} [Field k] [CharZero k] {Y Z : Prestack k}
    (f : Y ⟶ Z) : toColours Z ⋙ colourPullback f =
      StableHomotopy.map _ (isStableCategory_qcoh Y) (underlyingPullback f) ⋙ toColours Y :=
  fiber_functor_ext ((toColours_comp_pullbackColourMap
    (isCoCartesianFamily_moduleFamilyProj k) f).trans (mapHo_comp _ _))

private theorem exists_iso_of_eq {𝒦 𝒞 𝒵 𝒴 𝒮 : Type*} [Category* 𝒦] [Category* 𝒞] [Category* 𝒵]
    [Category* 𝒴] [Category* 𝒮] {P : 𝒴 ⥤ 𝒮} {s : 𝒮} {A A' : 𝒦 ⥤ 𝒵} {B B' : 𝒦 ⥤ 𝒞} {S : 𝒵 ⥤ 𝒴}
    {M : 𝒞 ⥤ 𝒴} (hA : A = A') (hB : B = B') (θ : A ⋙ S ≅ B ⋙ M)
    (hθ : ∀ x, P.IsHomLift (𝟙 s) (θ.hom.app x)) (x : 𝒦) :
    ∃ e : S.obj (A'.obj x) ≅ M.obj (B'.obj x), P.IsHomLift (𝟙 s) e.hom := by
  subst hA hB
  exact ⟨θ.app x, hθ x⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {BG : Prestack k} {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {χ χ' : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {hχ' : IsDetRatio χ'}

omit [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] in
/-- Half-twisted crystals are read as their sheaves on local systems. -/
theorem exists_moduleSheaf
    {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
    {j : (QCoh (localSystems X BG) : SSet.{u + 1}) ⟶ fibre (plainProj (spectralFamily.proj X BG))
      (nerveEquiv.symm (PlainOperator.moduleObject 0))}
    (hj : j ≫ (fibre _ _).ι ≫ pullback.fst _ _ =
      spectralFamily.fromSheaves X BG ≫ (fibre _ _).ι)
    {i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ S))
      (nerveEquiv.symm (PlainOperator.moduleObject 0))}
    {Φ : plainPart (satakeFamily.proj hχ S) ⟶ plainPart (spectralFamily.proj X BG)}
    (hΦ : Φ ≫ plainProj (spectralFamily.proj X BG) = plainProj (satakeFamily.proj hχ S))
    (hF : AreNaturallyEquivalent (i ≫ InfinityCat.fibreMap Φ hΦ _) (c ≫ j))
    (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) (F : HoHalfTwisted L) :
    ∃ e : (mapHo (Φ ≫ pullback.fst _ _)).obj ((mapHo (i ≫ (fibre _ _).ι)).obj F) ≅
        ((spectralReading x₀ BG (isCoCartesianFamily_moduleFamilyProj k)).module 0).obj
          ((colourPullback (forgetTuple X BG (ULift.{u} (Fin 0)))).obj ((toColours _).obj
            ((StableHomotopy.map _ (isStableCategory_qcoh _) c).obj F))),
      (indexFunctor (spectralFamily.proj X BG)).IsHomLift (𝟙 (moduleObject.{u + 1} 0)) e.hom := by
  let P : PlainOperator.{u + 1} := PlainOperator.moduleObject 0
  let f := underlyingPullback (forgetTuple X BG (ULift.{u} (Fin 0)))
  have : Quasicategory (fibre (spectralFamily.proj X BG) (nerveEquiv.symm P.operator) :
    SSet.{u + 1}) := (isEquivalence_fromTupleSheaves X BG 0).2.1
  have h : AreNaturallyEquivalent ((c ≫ f) ≫ fromTupleSheaves X BG 0)
      ((i ≫ (plainFibreIso _ P).hom) ≫ plainFibreMap hΦ P) := by
    have e₁ : (i ≫ (plainFibreIso _ P).hom) ≫ plainFibreMap hΦ P =
        (i ≫ InfinityCat.fibreMap Φ hΦ _) ≫ (plainFibreIso (spectralFamily.proj X BG) P).hom :=
      (Category.assoc _ _ _).trans ((congrArg (i ≫ ·) (plainFibreIso_hom_comp hΦ P)).trans
        (Category.assoc _ _ _).symm)
    have e₂ : (c ≫ j) ≫ (plainFibreIso (spectralFamily.proj X BG) P).hom =
        (c ≫ f) ≫ fromTupleSheaves X BG 0 :=
      (Category.assoc _ _ _).trans ((congrArg (c ≫ ·) (((cancel_mono (fibre _ _).ι).1
        ((Category.assoc _ _ _).trans ((congrArg (j ≫ ·) (plainFibreIso_hom_ι _ P)).trans
          hj))).trans (fromSheaves_eq X BG))).trans (Category.assoc _ _ _).symm)
    exact (congrArg₂ AreNaturallyEquivalent e₂ e₁.symm).mp (hF.comp_right _).symm
  have := Prestack.quasicategory_qcoh (squareRootGerbe L).deRham
  have : Quasicategory (halfTwisted L : SSet.{u + 1}) := InfinityCat.quasicategory_fullSubcomplex _
  obtain ⟨θ, hθ⟩ := exists_iso_module x₀ (isCoCartesianFamily_moduleFamilyProj k) hΦ (n := 0) h
  have e₁ : mapHo ((i ≫ (plainFibreIso _ P).hom) ≫ (plainFibreIso _ P).inv ≫ (fibre _ _).ι) =
      mapHo (i ≫ (fibre _ _).ι) :=
    congrArg mapHo ((Category.assoc _ _ _).trans (congrArg (i ≫ ·) (Iso.hom_inv_id_assoc _ _)))
  have e₂ : mapHo (c ≫ f) ⋙ toColours _ = (StableHomotopy.map (isStableCategory_halfTwisted L)
      (isStableCategory_qcoh _) c ⋙ toColours _) ⋙ colourPullback (forgetTuple X BG _) :=
    (congrArg (· ⋙ toColours _) (mapHo_comp c f)).trans
      (congrArg (mapHo c ⋙ ·) (toColours_comp_colourPullback _).symm)
  exact exists_iso_of_eq (S := mapHo (Φ ≫ pullback.fst _ _)) (M := (spectralReading x₀ BG
    (isCoCartesianFamily_moduleFamilyProj k)).module 0) e₁ e₂ θ hθ F

/-- **The values of Hecke colours on a half-twisted crystal** are read as the values of a functor
with labels. -/
theorem exists_readValues (hG : HopfAlgebra.IsReductive k H)
    (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
      (automorphicFamily.proj k H X) S)
    {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
    {j : (QCoh (localSystems X BG) : SSet.{u + 1}) ⟶ fibre (plainProj (spectralFamily.proj X BG))
      (nerveEquiv.symm (PlainOperator.moduleObject 0))}
    (hj : j ≫ (fibre _ _).ι ≫ pullback.fst _ _ =
      spectralFamily.fromSheaves X BG ≫ (fibre _ _).ι)
    {i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ' S))
      (nerveEquiv.symm (PlainOperator.moduleObject 0))}
    (hi : i ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S =
      globalAutomorphicFamily.fromBunSheaves χ' hχ' ≫ (fibre _ _).ι)
    {Φ : plainPart (satakeFamily.proj hχ' S) ⟶ plainPart (spectralFamily.proj X BG)}
    (hΦ : Φ ≫ plainProj (spectralFamily.proj X BG) = plainProj (satakeFamily.proj hχ' S))
    (hcc : ∀ e, IsCoCartesianEdge (plainProj (satakeFamily.proj hχ' S)) e →
      IsCoCartesianEdge (plainProj (spectralFamily.proj X BG)) (Φ.app _ e))
    (hcolim : ∀ s, SSet.PreservesSmallColimits.{u} (InfinityCat.fibreMap Φ hΦ s))
    (hcol : AreNaturallyEquivalentOver (representationFamily.proj X BG)
      (Φ ≫ pullback.fst _ _ ≫ spectralFamily.keepColours X BG)
      (pullback.fst _ _ ≫ pullback.snd _ S))
    (hF : AreNaturallyEquivalent (i ≫ InfinityCat.fibreMap Φ hΦ _) (c ≫ j))
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
    (hC : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
    (hC' : leftFibrations (nerveMap (HeckeChain.toBase χ' hχ')))
    (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
    (hA' : IsCoCartesianFibration (globalAutomorphicFamily.proj χ' hχ'))
    (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) (F : HoHalfTwisted L) (m : ℕ) :
    ∃ (c₁ : (halfTwistedProd L (pointsStack X (Labels.{u} m)) : SSet.{u + 1}) ⟶
        QCoh (localSystemsWithTuples X BG (Labels.{u} m))) (_ : IsLabelledFunctor hS hC c c₁)
      (a : heckeColours k H X m ⊗ (halfTwisted L : SSet.{u + 1}) ⟶
        halfTwistedProd L (pointsStack X (Labels.{u} m))) (_ : IsHeckeValue hC a)
      (Y : ValueFunctor (indexFunctor (plainProj (satakeFamily.proj hχ' S)))
        (indexFunctor (automorphicFamily.proj k H X))
        (indexFunctor (plainProj (globalAutomorphicFamily.proj χ' hχ')))
        (mapHo (pullback.fst _ _ ≫ globalAutomorphicFamily.keepColours χ' hχ'))
        (mapHo (plainSource hχ' S)) ((mapHo (i ≫ (fibre _ _).ι)).obj F) (hoToFiber X hG m))
      (K : ReadValues (spectralReading x₀ BG (isCoCartesianFamily_moduleFamilyProj k))
        (mapHo (Φ ≫ pullback.fst _ _)) Y),
      K.sheaf = (hoHeckeValue hG a).flip.obj F ⋙ StableHomotopy.map
        (isStableCategory_halfTwistedProd L _) (isStableCategory_qcoh _) c₁ ⋙ toColours _ := by
  obtain ⟨D, c₁, -, hDa, hc₁, hDi, h⟩ := exists_labelledFunctor_of_plainMap hG hS hj hi hΦ hcc
    hcolim hcol hF hL hC hC' hA hA' m
  obtain ⟨a, ha⟩ := exists_isHeckeValue hC hL hA m
  let iso := plainFibreIso (satakeFamily.proj hχ' S) (PlainOperator.moduleObject (m + 1))
  have e : (D ≫ iso.inv) ≫ iso.hom ≫ forgetSource hχ' S _ = D ≫ forgetSource hχ' S _ :=
    (Category.assoc _ _ _).trans (congrArg (D ≫ ·) (Iso.inv_hom_id_assoc _ _))
  obtain ⟨Y, hY⟩ := ha.exists_valueFunctor hG hC' hL hA' (D := D ≫ iso.inv) (i := i)
    (fun h => (congrArg (fun t => ModuleFibre.IsAction χ' hχ' id _ (_ ≫ t) (_ ≫ t)) e).mpr (hDa h))
    ((congrArg₂ (Carries _ _) (Category.assoc _ _ _)
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) e.symm))).mp
        (hDi.map rfl (isCoCartesianEdge_fst_satakeFamily hS hC' hL hA'))) F
  have := quasicategory_qcoh ((squareRootGerbe L).prod (pointsStack X (Labels.{u} m))).deRham
  have : Quasicategory (halfTwistedProd L (pointsStack X (Labels.{u} m)) : SSet.{u + 1}) :=
    InfinityCat.quasicategory_fullSubcomplex _
  obtain ⟨θ, hθ⟩ := exists_iso_module x₀ (isCoCartesianFamily_moduleFamilyProj k) hΦ
    (n := m + 1) hc₁
  obtain ⟨K, hK⟩ := exists_readValues_of_eq (S := mapHo (Φ ≫ pullback.fst _ _))
    (T := spectralReading x₀ BG (isCoCartesianFamily_moduleFamilyProj k))
    (V := (hoHeckeValue hG a).flip.obj F) (N := mapHo ((D ≫ iso.inv) ≫ (fibre _ _).ι)) hY
    (M := StableHomotopy.map (isStableCategory_halfTwistedProd L _) (isStableCategory_qcoh _) c₁ ⋙
      toColours _) θ hθ
  exact ⟨c₁, h, a, ha, Y, K, hK⟩

end SatakeTheory.MainEquivalence
