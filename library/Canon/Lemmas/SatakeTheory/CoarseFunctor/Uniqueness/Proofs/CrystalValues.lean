import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.CrystalActions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.ValuesOfColours
import Canon.Lemmas.SatakeTheory.Tori.Proofs.PlainInstances

/-!
# Values of crystals on half-twisted crystals

In the family over the sources of a Satake map the modules without labels are the half-twisted
crystals on the stack of bundles.  Crystals on the tuples of points, as colours, act on them by
exterior products.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.4.

## Main results

* `SatakeTheory.CoarseFunctor.actsWithValues_of_isAction`: the values of any colours.
* `SatakeTheory.CoarseFunctor.actsWithValues_crystals`: crystals on the tuples of points.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet ClassicalLanglands
  LanglandsTheory DerivedGeometry.Prestack SatakeTheory.ModuleFibre SatakeTheory.Tori
  InfinityCat.SymmetricMonoidalInfinityCategory
open LanglandsTheory.RanTuples (Labels)
open LanglandsStatement.HeckeActionOperad (heckeObject moduleObject)

noncomputable section

namespace SatakeTheory.CoarseFunctor

open LabelledOperator ColourEmbedding

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {BG : Prestack k}
  {η : classifyingPoints k Hd ⟶ BG.obj}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S) (hI : IsIdentityOnTuples S)
  (hU : IsUnitalAt (satakeFamily.proj hχ S)
    (pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S) (IsTrivialColour X η))
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ)) {s m : ℕ}
  {l : Fin s → Fin (m + 1)}
  {i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ S))
    (nerveEquiv.symm (PlainOperator.moduleObject 0))}
  (hi : i ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S =
    globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι)
  {J : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⟶
    fibre (pullback.snd (representationFamily.proj X BG) (nerveMap colours))
      (nerveEquiv.symm ⟨PlainOperator.moduleObject s, m, l⟩)}
  (hJ : J ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X BG m ≫ (fibre _ _).ι)
  {M : (halfTwistedProd L (pointsStack X (Labels.{u} m)) : SSet.{u + 1}) ⟶
    fibre (pullback.snd (plainProj (satakeFamily.proj hχ S)) (nerveMap relabel))
      (nerveEquiv.symm ⟨PlainOperator.moduleObject s, m, l⟩)}
  (hM : M ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ pullback.fst _ S =
    crystalsToFibre hG (m + 1) ≫ (fibre _ _).ι) {K : SSet.{u + 1}} {N : K ⟶ halfTwisted L}
  {N' : K ⟶ halfTwistedProd L (pointsStack X (Labels.{u} m))}

include hS hL hA hi hJ hM

/-- **Colours act on half-twisted crystals** with the values of their actions on the pullbacks to
bundles with a tuple of points. -/
theorem actsWithValues_of_isAction
    {V : K ⟶ (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1})}
    (hact : IsAction χ hχ id (V ≫ fromSpreadSheaves X BG m ≫ fibreMap S hS.choose _)
      (N ≫ halfTwistedFst L _ ≫ crystalsToFibre hG (m + 1)) (N' ≫ crystalsToFibre hG (m + 1))) :
    ActsWithValues (plainProj (satakeFamily.proj hχ S)) (representationFamily.proj X BG)
      (pullback.fst _ _ ≫ pullback.snd _ S) (V ≫ J ≫ (fibre _ _).ι) (N ≫ i ≫ (fibre _ _).ι)
      (N' ≫ M ≫ (fibre _ _).ι) := by
  have hQ := isCoCartesianFibration_satakeFamily hχ hS hG hL hA
  have hR := LanglandsSpectral.isCoCartesianFibration_representationFamily X BG
  have hQ' : IsCoCartesianFibration (plainProj (satakeFamily.proj hχ S)) :=
    .of_isPullback (IsPullback.of_hasPullback _ _) hQ
  have hcol := plainPart_colours (satakeFamily_colours_proj hχ hS)
  obtain ⟨z, hz⟩ := exists_actsWithValues hQ' hR hcol (isCoCartesianEdge_plainPart_colours hQ
      (isCoCartesianEdge_satakeFamily_colours hχ hS hG hL hA))
    (fun P => exists_value_satakeFamily hχ hS hG hL hA (PlainOperator.forgetColours.app P)
      (fun _ => rfl) Function.bijective_id hcol) (V ≫ J ≫ (fibre _ _).ι) (N ≫ i)
  refine (congrArg (ActsWithValues _ _ _ _ · _) (Category.assoc _ _ _)).mp
    (hz.of_equivalent hQ' ?_)
  have hv : (V ≫ J ≫ (fibre _ _).ι) ≫ pullback.snd _ _ = SSet.const (nerveEquiv.symm
      (⟨PlainOperator.moduleObject s, m, l⟩ : LabelledOperator.{u + 1})) :=
    congrArg (fun f => V ≫ J ≫ f) (fibre_ι_comp _ _)
  -- the values as objects over the module with labels
  obtain ⟨z, rfl⟩ : ∃ z' : K ⟶ (fibre (pullback.snd (plainProj (satakeFamily.proj hχ S))
      (nerveMap relabel)) (nerveEquiv.symm ⟨PlainOperator.moduleObject s, m, l⟩) : SSet.{u + 1}),
      z' ≫ (fibre _ _).ι = z :=
    ⟨Subcomplex.lift _ (range_le_fibre _ _ _ (hz.comp_eq.trans hv)), Subcomplex.lift_ι _ _⟩
  obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback
    ((IsPullback.of_hasPullback _ (nerveMap LabelledOperator.relabel)).paste_horiz
      (IsPullback.of_hasPullback (satakeFamily.proj hχ S) (nerveMap PlainOperator.toHecke)))
    (s := nerveEquiv.symm (⟨PlainOperator.moduleObject s, m, l⟩ : LabelledOperator.{u + 1}))
    (v := nerveEquiv.symm (moduleObject (m + 1))) (ComposableArrows.ext₀ rfl)
  have := (hQ'.of_isPullback (IsPullback.of_hasPullback _ (nerveMap relabel.{u + 1}))).1
  rw [← Category.assoc]
  refine (areNaturallyEquivalent_of_comp_isIso e.isIso_hom (areNaturallyEquivalent_of_comp_isIso
    (isIso_fibreMap_of_card_eq_zero hS.choose rfl) ?_)).comp_fibre_ι
  -- pairs of crystals and modules
  obtain ⟨e₀, he₀, hie⟩ := exists_moduleIso hG hi
  let c := V ≫ fromSpreadSheaves X BG m
  let y₀ := N ≫ i ≫ e₀.hom
  have hfst := isCoCartesianEdge_fst_satakeFamily hS hG hL hA
  have hid := identifiesFibre_satakeFamily hχ hS hG hL hA
    (identifiesFibre_forgetColours hG hL hA (heckeObject m).points 0)
  obtain ⟨x, hx⟩ := exists_isPair (satakeFamily_colours_proj hχ hS) hQ hR.1 hid c y₀
  have hx' : IsColoured χ hχ (c ≫ fibreMap S hS.choose _) (y₀ ≫ forgetSource hχ S _)
      (x ≫ forgetSource hχ S _) := by
    refine ⟨?_, hx.2.map rfl hfst⟩
    have e := hx.1.comp_right (fibreMap S hS.choose _)
    rwa [Category.assoc, ← forgetSource_coloursAt hS, ← Category.assoc] at e
  have h := ActsWithValues.carries_heckeMap (hc := satakeFamily_colours_proj hχ hS) hz
    (y₀ := y₀) (congrArg (fun f => N ≫ i ≫ f) he₀) hQ hR.1 hv hid (c := c)
    (congrArg (V ≫ ·) hJ) hx (a := z ≫ e.hom) (congrArg (z ≫ ·) he)
  have hN : Carries (globalAutomorphicFamily.proj χ hχ) (relabelModule _ Fin.elim0)
      (y₀ ≫ forgetSource hχ S _) (N ≫ halfTwistedFst L _ ≫ crystalsToFibre hG (m + 1)) :=
    (congrArg (Carries _ _ · _) (congrArg (N ≫ ·) hie.symm)).mp
      ((carries_halfTwistedFst (L := L) hG hA (m := 0) (n := m + 1)
        (relabelModule _ Fin.elim0)).precomp N)
  have h₄ : M ≫ e.hom ≫ forgetSource hχ S _ = crystalsToFibre hG (m + 1) :=
    (cancel_mono (fibre _ _).ι).1 (((Category.assoc _ _ _).trans (congrArg (M ≫ ·)
      ((Category.assoc _ _ _).trans ((congrArg (e.hom ≫ ·) (forgetSource_ι _)).trans
        ((reassoc_of% he) _))))).trans hM)
  exact (congrArg (AreNaturallyEquivalent _) (congrArg (N' ≫ ·) h₄.symm)).mp
    ((h.map rfl hfst).unique hA (hact.carries_heckeMap hG hL hA hx' hN))

variable [Quasicategory (DGAlgebra k)] {hq : IsCoCartesianFamily (moduleFamilyProj k)}

include hI hU in
/-- **Crystals on the tuples of points act on half-twisted crystals by exterior products.** -/
theorem actsWithValues_crystals {T}
    (hT : (qcohMonoidal hq (rootedTuples L (m + 1)).deRham).IsTensorProduct T)
    {V : K ⟶ (QCoh (tuplesDeRham X (Labels.{u} m)) : SSet.{u + 1})}
    (hN' : N' ≫ (halfTwistedProd L _).ι =
      lift (V ≫ underlyingPullback (Tori.tuplePart (squareRootGerbe L) (Labels.{u} m)))
        (N ≫ halfTwistedFst L (pointsStack X (Labels.{u} m)) ≫ (halfTwistedProd L _).ι) ≫ T) :
    ActsWithValues (plainProj (satakeFamily.proj hχ S)) (representationFamily.proj X BG)
      (pullback.fst _ _ ≫ pullback.snd _ S)
      (V ≫ underlyingPullback (spreadProj X BG (Labels.{u} m)) ≫ J ≫ (fibre _ _).ι)
      (N ≫ i ≫ (fibre _ _).ι) (N' ≫ M ≫ (fibre _ _).ι) := by
  have hN := (carries_halfTwistedFst (L := L) hG hA (m := 0) (n := m + 1)
    (relabelModule _ Fin.elim0)).precomp N
  refine (congrArg (ActsWithValues _ _ _ · _ _) (Category.assoc _ _ _)).mp
    (actsWithValues_of_isAction hS hG hL hA hi hJ hM
      ((congrArg (IsAction χ hχ _ _ · _) (Category.assoc _ _ _)).mp
        (isAction_exteriorCrystals hS hI hU hG hL hA
          ((congrArg (Carries _ _ _) (Category.assoc _ _ _).symm).mp hN) hT
          (hN'.trans (congrArg (fun f => lift _ f ≫ T) (Category.assoc _ _ _).symm)))))

end SatakeTheory.CoarseFunctor

end
