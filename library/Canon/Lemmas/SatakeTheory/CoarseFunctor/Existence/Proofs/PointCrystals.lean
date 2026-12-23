import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.PointActions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.CouniversalLabels
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.TensorCrystals

/-!
# The action of a colour supported at a point on half-twisted crystals

Let `x` be a tuple of points of a curve, and let `C` be the colour of the crystal that comes from
the structure sheaf of the point `x`.  The action of `C` on half-twisted crystals on the stack of
bundles is the exterior product with this crystal, which is left adjoint to restriction to `x` and
fully faithful.  So it has couniversal arrows to the pullbacks, also after further labels are added.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main results

* `SatakeTheory.CoarseFunctor.exists_bijective_halfTwistedFst`: exterior products of crystals.
* `SatakeTheory.CoarseFunctor.areNaturallyEquivalent_exteriorCrystal`: the action of a crystal.
* `SatakeTheory.CoarseFunctor.exists_isCouniversalAction_satakeFamily`: couniversal arrows.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet ClassicalLanglands
  LanglandsTheory LanglandsSpectral DerivedGeometry.Prestack SatakeTheory.ModuleFibre
  InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators LanglandsSpectral.RankOne
open InfinityCat.SegalFibration (mapHo mapHo_comp)
open LanglandsTheory.RanTuples (Labels)
open LanglandsStatement.HeckeActionOperad (heckeMap)

noncomputable section

namespace SatakeTheory.CoarseFunctor

open NewLabels

section Formal

variable {V H V' H' : Type*} [Category* V] [Category* H] [Category* V'] [Category* H']
  {b u : V ⥤ H} {b' u' : V' ⥤ H'} {J : V ⥤ V'} {K : H ⥤ H'}

/-- Couniversal arrows between the values of two functors, on equivalent categories. -/
theorem exists_bijective_of_squares [J.IsEquivalence] [K.Full] [K.Faithful]
    (s : b ⋙ K ≅ J ⋙ b') (s' : u ⋙ K ≅ J ⋙ u')
    (h : ∀ F, ∃ ε : b.obj F ⟶ u.obj F, ∀ M, Function.Bijective fun g : M ⟶ F => b.map g ≫ ε)
    (F : V') : ∃ ε : b'.obj F ⟶ u'.obj F,
      ∀ M, Function.Bijective fun g : M ⟶ F => b'.map g ≫ ε := by
  obtain ⟨ε, hε⟩ := h (J.objPreimage F)
  let e := J.objObjPreimageIso F
  refine ⟨b'.map e.inv ≫ s.inv.app _ ≫ K.map ε ≫ s'.hom.app _ ≫ u'.map e.hom, fun M => ?_⟩
  refine (congrArg Function.Bijective (funext fun g => ?_)).mp
    ((((s'.app _) ≪≫ u'.mapIso e).homToEquiv (Z := b'.obj M)).bijective.comp
      (((bijective_iff_of_square s ε).1 hε M).comp (e.symm.homToEquiv (Z := M)).bijective))
  simp

variable {C₀ D S T : Type*} [Category* C₀] [Category* D] [Category* S] [Category* T] {L : S ⥤ T}
  {I : T ⥤ S}

/-- A fully faithful left adjoint has couniversal arrows to the sections of its right adjoint. -/
theorem exists_bijective_of_adjunction (adj : L ⊣ I) [IsIso adj.unit] {b u : C₀ ⥤ D} {E₀ : C₀ ⥤ S}
    [E₀.Full] [E₀.Faithful] {E : D ⥤ T} [E.Full] [E.Faithful] (t : b ⋙ E ≅ E₀ ⋙ L) {P : S ⥤ T}
    (s : u ⋙ E ≅ E₀ ⋙ P) (d : P ⋙ I ≅ 𝟭 S) (F : C₀) :
    ∃ ε : b.obj F ⟶ u.obj F, ∀ M, Function.Bijective fun g : M ⟶ F => b.map g ≫ ε := by
  obtain ⟨ε, hε⟩ := exists_isIso_map adj t s d F
  refine ⟨ε, fun M => ?_⟩
  simpa using bijective_map_comp_of_isIso adj (p := 𝟭 _) (ψ := 𝟭 _)
    (b.leftUnitor ≪≫ b.rightUnitor.symm) t hε M

end Formal

section Crystals

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))} {ι : Type u}
  {B : ClassicalPrestack k} {L : StackLine B} {x : point k ⟶ tuplesDeRham X ι}
  (hx : IsUniversallyLeftAdjointable x) (hx' : leftFibrations x.hom.left)
  {N : (QCoh (tuplesDeRham X ι) : SSet.{u + 1}) _⦋0⦌}
  {v : 𝟙_ (ColoursQCoh hm (point k)) ⟶
    (pullbackColourMap hm x).obj ((hoToColours hm _).obj (hoObj N))}
  (hv : (pullbackColourMap hm x).IsUniversalArrowTo v)

include hx hx' hv

/-- **Exterior products of half-twisted crystals with a crystal supported at a point** have
couniversal arrows to the pullbacks. -/
theorem exists_bijective_halfTwistedFst {T} (hT : (qcohMonoidal hm
      ((squareRootGerbe L).prod (pointsStack X ι)).deRham).IsTensorProduct T)
    {e : (halfTwistedProd L (pointsStack X ι) : SSet.{u + 1}) ⟶
      halfTwistedProd L (pointsStack X ι)}
    (he : e ≫ (halfTwistedProd L _).ι = lift (halfTwistedProd L _).ι (SSet.const
      ((underlyingPullback (Tori.tuplePart (squareRootGerbe L) ι)).app _ N)) ≫ T)
    (F : Truncated.HomotopyCategory ((truncation 2).obj (halfTwisted L : SSet.{u + 1}))) :
    ∃ ε : (mapHo (halfTwistedFst L _) ⋙ mapHo e).obj F ⟶ (mapHo (halfTwistedFst L _)).obj F,
      ∀ M, Function.Bijective fun g : M ⟶ F =>
        (mapHo (halfTwistedFst L _) ⋙ mapHo e).map g ≫ ε := by
  let w := Tori.bundlePart X (squareRootGerbe L) ι
  obtain ⟨i, adj, h, hi, -⟩ := exists_adjunction_point
    (Tori.isIso_lift_bundlePart X (squareRootGerbe L) ι) hx hx' hv
  obtain ⟨d, -⟩ := exists_colourPullback_id hi
  let W := (squareRootGerbe L).deRham
  let Z := ((squareRootGerbe L).prod (pointsStack X ι)).deRham
  have hQ (Y : Prestack k) : (hoToColours hm Y).IsEquivalence :=
    isEquivalence_underlyingToColours (qcohMonoidal hm Y)
  have := quasicategory_qcoh W
  have := quasicategory_qcoh Z
  let J : _ ⥤ hoFunctor.obj (QCoh W : SSet.{u + 1}) := mapHo (halfTwisted L).ι
  let J' : _ ⥤ hoFunctor.obj (QCoh Z : SSet.{u + 1}) :=
    mapHo (halfTwistedProd L (pointsStack X ι)).ι
  obtain ⟨_, _⟩ : J.Full ∧ J.Faithful := OneLabel.full_faithful_fullSubcomplex_ι _
  obtain ⟨_, _⟩ : J'.Full ∧ J'.Faithful := OneLabel.full_faithful_fullSubcomplex_ι _
  obtain ⟨j⟩ := nonempty_tensorCrystal_iso hT he
  let s : mapHo (halfTwistedFst L (pointsStack X ι)) ⋙ J' ⋙ hoToColours hm Z ≅
      (J ⋙ hoToColours hm W) ⋙ pullbackColourMap hm w :=
    Functor.isoWhiskerRight (eqToIso ((mapHo_comp _ _).symm.trans ((congrArg mapHo
      (halfTwistedFst_ι L _)).trans (mapHo_comp _ _)))) (hoToColours hm Z) ≪≫
        Functor.isoWhiskerLeft J (Tori.hoToColoursSquare hm w)
  exact exists_bijective_of_adjunction adj (E := J' ⋙ hoToColours hm Z)
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ j ≪≫
      Functor.isoWhiskerRight s (tensorRight _)) s d F

end Crystals

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hH : HopfAlgebra.IsReductive k H) (hI : IsIdentityOnTuples S) {Hd : Type u} [CommRing Hd]
  [HopfAlgebra k Hd] {η : classifyingPoints k Hd ⟶ BG.obj}
  (hU : IsUnitalAt (satakeFamily.proj hχ S)
    (pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S) (IsTrivialColour X η))
  [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {Q : NewLabels.{u + 1} 0} {N : (QCoh (tuplesDeRham X (Labels.{u} Q.card)) : SSet.{u + 1}) _⦋0⦌}
  {O : (QCoh (spreadPrestack X BG (Labels.{u} Q.card)) : SSet.{u + 1}) _⦋0⦌}
  (hO : sheafClass O = pullbackClass (spreadProj X BG _) (sheafClass N))

include hS hG hH hI hU hO

/-- **The action of a crystal on the tuples of points**, as a colour, on half-twisted crystals on
bundles is the exterior product. -/
theorem areNaturallyEquivalent_exteriorCrystal
    {b : modulesOver (plainProj (satakeFamily.proj hχ S)) 0 ⟶ modulesOver _ (Q.card + 1)}
    (hb : IsColourAction (plainProj (satakeFamily.proj hχ S)) (pullback.fst _ _ ≫ pullback.snd _ S)
      ((fromSpreadSheaves X BG Q.card).app _ O) (heckeMap Q.card) b) {T} (hT : (qcohMonoidal hm
        ((squareRootGerbe L).prod (pointsStack X (Labels.{u} Q.card))).deRham).IsTensorProduct T)
    {e : (halfTwistedProd L (pointsStack X (Labels.{u} Q.card)) : SSet.{u + 1}) ⟶
      halfTwistedProd L (pointsStack X (Labels.{u} Q.card))}
    (he : e ≫ (halfTwistedProd L _).ι = lift (halfTwistedProd L _).ι (SSet.const
      ((underlyingPullback (Tori.tuplePart (squareRootGerbe L) _)).app _ N)) ≫ T) :
    AreNaturallyEquivalent ((halfTwistedFst L _ ≫ e) ≫ labelledCrystals hS hG (Q.card + 1))
      ((halfTwistedFst L (pointsStack X (ULift.{u} (Fin 0))) ≫ labelledCrystals hS hG 0) ≫ b) := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  have := hA.1
  have := (isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} Q.card))).quasicategory
  let E := labelledCrystals (hχ := hχ) hS hG (Q.card + 1)
  let D := halfTwistedFst L (pointsStack X (ULift.{u} (Fin 0))) ≫
    labelledCrystals (hχ := hχ) hS hG 0
  have := (isEquivalence_labelledCrystals (hχ := hχ) hS hG (Q.card + 1)).2.1
  obtain ⟨b', hb'⟩ : ∃ b' : (halfTwisted L : SSet.{u + 1}) ⟶
      halfTwistedProd L (pointsStack X (Labels.{u} Q.card)),
        AreNaturallyEquivalent (b' ≫ E) (D ≫ b) := by
    obtain ⟨_, _, G, -, h⟩ := isEquivalence_labelledCrystals (hχ := hχ) hS hG (Q.card + 1)
    exact ⟨(D ≫ b) ≫ G, (congrArg₂ AreNaturallyEquivalent (Category.assoc _ _ _).symm
      (Category.comp_id _)).mp (h.comp_left (D ≫ b))⟩
  have hm₀ := carries_halfTwistedFst (L := L) hG hA (m := 0) (n := Q.card + 1)
    (relabelModule _ Fin.elim0)
  have h₁ := hb.isAction hS hG hL hA (relabelModule_comp_colourAction Q.card) hm₀ hb'
  obtain ⟨β, hβ⟩ := exists_isColourValue hS hG hL hA Q.card
  obtain ⟨O₁, hO₁⟩ := exists_sheafClass_eq
    (1 : SheafClasses (spreadPrestack X BG (Labels.{u} Q.card)))
  have h₂ := hβ.areNaturallyEquivalent_tensor hI hL hA hT he (O := O₁) (O' := O)
    (by rw [hO, hO₁, mul_one])
  have hE := isEquivalence_crystalsToFibre (hχ := hχ) hG (Q.card + 1)
  have h₃ := hE.cancel_right ((hβ.isAction O₁).unique hG hL hA
    (Tori.isAction_structureSheaf hS hU hG hL hA hm₀ hO₁))
  have e₁ : (SSet.const ((fromSpreadSheaves X BG Q.card).app _ O) :
      (halfTwisted L : SSet.{u + 1}) ⟶ _) ≫ fibreMap S hS.choose _ =
        SSet.const O ≫ fromSpreadSheaves X BG Q.card ≫ fibreMap S hS.choose _ :=
    (congrArg (· ≫ fibreMap S hS.choose _) (SSet.const_comp O _).symm).trans (Category.assoc _ _ _)
  have h₄ := hE.cancel_right
    (((congrArg (IsAction χ hχ id · _ _) e₁).mp h₁).unique hG hL hA (hβ.isAction O))
  exact ((h₄.trans (h₂.trans (h₃.comp_right e))).symm.comp_right E).trans hb'

variable {x : point k ⟶ tuplesDeRham X (Labels.{u} Q.card)}
  (hx : IsUniversallyLeftAdjointable x) (hx' : leftFibrations x.hom.left)
  {v : 𝟙_ (ColoursQCoh hm (point k)) ⟶
    (pullbackColourMap hm x).obj ((hoToColours hm _).obj (hoObj N))}
  (hv : (pullbackColourMap hm x).IsUniversalArrowTo v)

include hx hx' hv

/-- **The action of a colour supported at a point** on modules without labels has couniversal arrows
to the pullbacks of these modules, also after further labels are added. -/
theorem exists_isCouniversalAction_satakeFamily
    {b u' : modulesOver (plainProj (satakeFamily.proj hχ S)) 0 ⟶ modulesOver _ (Q.card + 1)}
    (hb : IsColourAction (plainProj (satakeFamily.proj hχ S)) (pullback.fst _ _ ≫ pullback.snd _ S)
      ((fromSpreadSheaves X BG Q.card).app _ O) (heckeMap Q.card) b)
    (hu' : Carries (plainProj (satakeFamily.proj hχ S))
      (LabelledOperator.toRelabel.app (alone.obj Q)) (𝟙 _) u')
    (F : Truncated.HomotopyCategory ((truncation 2).obj
      (modulesOver (plainProj (satakeFamily.proj hχ S)) 0)))
    [InnerFibration (plainProj (satakeFamily.proj hχ S))] :
    ∃ ε : (mapHo b).obj F ⟶ (mapHo u').obj F, IsCouniversalAction
      (plainProj (satakeFamily.proj hχ S)) (pullback.fst _ _ ≫ pullback.snd _ S)
        ((fromSpreadSheaves X BG Q.card).app _ O) ε := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  have := hA.1
  have := (isStableCategory_halfTwisted L).quasicategory
  have := (isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} Q.card))).quasicategory
  let D := halfTwistedFst L (pointsStack X (ULift.{u} (Fin 0))) ≫
    labelledCrystals (hχ := hχ) hS hG 0
  let E := labelledCrystals (hχ := hχ) hS hG (Q.card + 1)
  have hD : IsEquivalence D := (isEquivalence_halfTwistedFst hG).comp
    (isEquivalence_labelledCrystals (hχ := hχ) hS hG 0)
  have hE : IsEquivalence E := isEquivalence_labelledCrystals (hχ := hχ) hS hG _
  have := hD.2.1
  have := hE.2.1
  have : (mapHo D).IsEquivalence := isEquivalence_hoFunctor_map hD
  have : (mapHo E).IsEquivalence := isEquivalence_hoFunctor_map hE
  obtain ⟨T, hT⟩ := exists_tensorProduct (qcohMonoidal hm
    ((squareRootGerbe L).prod (pointsStack X (Labels.{u} Q.card))).deRham)
  obtain ⟨e, he⟩ := exists_tensorCrystal L hT N
  obtain ⟨s⟩ := (areNaturallyEquivalent_exteriorCrystal hS hG hH hI hU hO hb hT
    he).nonempty_iso_hoFunctor
  have h : AreNaturallyEquivalent (halfTwistedFst L _ ≫ E) (D ≫ u') :=
    areNaturallyEquivalent_halfTwistedFst hS hG hL hA hu'
  obtain ⟨s'⟩ := h.nonempty_iso_hoFunctor
  obtain ⟨ε, hε⟩ := exists_bijective_of_squares (J := mapHo D) (K := mapHo E)
    (b := mapHo (halfTwistedFst L _) ⋙ mapHo e) (b' := mapHo b) (u' := mapHo u')
    (eqToIso ((congrArg (· ⋙ mapHo E) (mapHo_comp _ e)).symm.trans (mapHo_comp _ E).symm) ≪≫ s ≪≫
      eqToIso (mapHo_comp D b))
    (eqToIso (mapHo_comp _ _).symm ≪≫ s' ≪≫ eqToIso (mapHo_comp D u'))
    (exists_bijective_halfTwistedFst hx hx' hv hT he) F
  exact ⟨ε, isCouniversalAction_satakeFamily hS hG hH hI hU hb hε⟩

end SatakeTheory.CoarseFunctor
