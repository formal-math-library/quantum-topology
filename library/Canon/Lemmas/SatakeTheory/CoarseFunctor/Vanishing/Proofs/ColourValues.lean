import Canon.Lemmas.FurtherTheory.ModuleAlong.ActionColimits
import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeStable
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.BundleModules
import Canon.Lemmas.SatakeTheory.LocalHecke.Proofs.NegatedColimits
import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.Actions
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.NewLabelledCrystals
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.ActionColimits

/-!
# Values of colours on half-twisted crystals

A colour over the tuples of points acts on half-twisted crystals on the stack of bundles: the value
is a half-twisted crystal on the bundles with a tuple of points.  It preserves small colimits in the
colour and in the crystal.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.IsColourValue`: the values, in both variables.
* `SatakeTheory.CoarseFunctor.exists_crystalAction`: values of Hecke colours on half-twisted crystals.
* `SatakeTheory.CoarseFunctor.exists_isColourValue`: there are such values.
* `SatakeTheory.CoarseFunctor.IsColourValue.preservesColimitsInEachVariable`: they preserve colimits.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet ClassicalLanglands
  LanglandsTheory LanglandsTheory.Hecke LanglandsSpectral DerivedGeometry.Prestack
  SatakeTheory.ModuleFibre
open LanglandsTheory.RanTuples (Labels wholeObj)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {m : ℕ}

/-- **Values of colours** over the tuples of points on half-twisted crystals: half-twisted crystals
on the bundles with a tuple of points, as a functor in both variables. -/
def IsColourValue (b : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} m))) : Prop :=
  IsAction χ hχ id (fst _ _ ≫ fromSpreadSheaves X BG m ≫ fibreMap S hS.choose _)
    (snd _ _ ≫ halfTwistedFst L _ ≫ crystalsToFibre hG (m + 1)) (b ≫ crystalsToFibre hG (m + 1))

variable {hS hG} in
/-- The values of one colour are those of an action. -/
theorem IsColourValue.isAction
    {b : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⊗
      (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} m))}
    (hb : IsColourValue hS hG b)
    (O : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌) :
    IsAction χ hχ id (SSet.const O ≫ fromSpreadSheaves X BG m ≫ fibreMap S hS.choose _)
      (halfTwistedFst L _ ≫ crystalsToFibre hG (m + 1))
      ((lift (SSet.const O) (𝟙 (halfTwisted L : SSet.{u + 1})) ≫ b) ≫
        crystalsToFibre hG (m + 1)) := by
  have h := hb.precomp (lift (SSet.const O) (𝟙 _))
  rw [lift_fst_assoc, lift_snd_assoc, Category.id_comp] at h
  exact (congrArg (IsAction χ hχ _ _ _) (Category.assoc _ _ _).symm).mp h

/-- The values of Hecke colours on families of half-twisted crystals are half-twisted crystals. -/
theorem exists_crystalAction
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
    (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ)) {K : SSet.{u + 1}} {n : ℕ}
    (e : Fin (m + 1) → Fin (n + 1))
    (c : K ⟶ (fibre (automorphicFamily.proj k H X) (nerveEquiv.symm (wholeObj.{u} m)) :
      SSet.{u + 1})) (M : K ⟶ (halfTwistedProd L (pointsStack X (Labels.{u} n)) : SSet.{u + 1})) :
    ∃ N : K ⟶ (halfTwistedProd L (pointsStack X (Labels.{u} n)) : SSet.{u + 1}),
      IsAction χ hχ e c (M ≫ crystalsToFibre hG (n + 1)) (N ≫ crystalsToFibre hG (n + 1)) := by
  have := hA.1
  have : Quasicategory (fibre (globalAutomorphicFamily.proj χ hχ)
    (ModuleFibre.moduleTuple (n + 1)) : SSet.{u + 1}) := quasicategory_fibre _ _
  obtain ⟨a, ha⟩ := exists_isAction hG hL hA e c (M ≫ crystalsToFibre hG (n + 1))
  obtain ⟨-, -, G, -, h⟩ := isEquivalence_crystalsToFibre (hχ := hχ) hG (n + 1)
  refine ⟨a ≫ G, ha.of_areNaturallyEquivalent hA
    (isCoCartesianFibration_automorphicFamily_of_global χ hχ hL hA).1
    (areNaturallyEquivalent_refl _) (areNaturallyEquivalent_refl _) ?_⟩
  exact ((congrArg₂ AreNaturallyEquivalent (Category.assoc _ _ _).symm (Category.comp_id _)).mp
    (h.comp_left a)).symm

/-- Values of colours exist. -/
theorem exists_isColourValue
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
    (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ)) (m : ℕ) :
    ∃ b, IsColourValue hS hG (L := L) (m := m) b :=
  exists_crystalAction hG hL hA id (fst _ (halfTwisted L : SSet.{u + 1}) ≫
    fromSpreadSheaves X BG m ≫ fibreMap S hS.choose _) (snd _ _ ≫ halfTwistedFst L _)

/-- Pullback of half-twisted crystals to a product preserves small colimits. -/
theorem preservesSmallColimits_halfTwistedFst {k : Type u} [Field k] [CharZero k]
    {W : ClassicalPrestack k} (L : StackLine W) (T : ClassicalPrestack k) :
    SSet.PreservesSmallColimits.{u} (halfTwistedFst L T) :=
  preservesSmallColimits_negatedPullback (γ := gerbeCentre L) (δ := prodNegCentre (k := .of k) L T)
    _ (gerbeCentre_mul_self L) fun _ => rfl

end SatakeTheory.CoarseFunctor

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))} {m : ℕ}

/-- **Values of colours preserve small colimits** in the colour and in the half-twisted crystal. -/
theorem IsColourValue.preservesColimitsInEachVariable (hH : HopfAlgebra.IsReductive k H)
    {b : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⊗
      (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} m))}
    (hb : IsColourValue hS hG b) : PreservesColimitsInEachVariable.{u} b := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  have hQ := isCoCartesianFibration_satakeFamily hχ hS hG hL hA
  have hR := isCoCartesianFibration_representationFamily X BG
  have := hQ.1
  have := hA.1
  have hF := isIso_fibreMap_of_card_eq_zero (hχ := hχ) (S := S) hS.choose
    (Y := HeckeActionOperad.moduleObject.{u + 1} (m + 1)) rfl
  obtain ⟨E, hE, hE'⟩ := exists_isEquivalence_comp_eq hF (isEquivalence_crystalsToFibre hG (m + 1))
  obtain ⟨_, _, -⟩ := id hE
  have := (isStableCategory_halfTwisted L).quasicategory
  let D := halfTwistedFst L (pointsStack X (Labels.{u} m)) ≫ E
  have hD : SSet.PreservesSmallColimits.{u} D := PresentableObj.preservesSmallColimits_comp
    (preservesSmallColimits_halfTwistedFst L _) hE.preservesSmallColimits
  obtain ⟨g, hg⟩ := exists_isPair (satakeFamily_colours_proj hχ hS) hQ hR.1
    (identifiesFibre_satakeFamily hχ hS hG hL hA (identifiesFibre_forgetColours hG hL hA
      (wholeObj m) (m + 1))) (fst _ _ ≫ fromSpreadSheaves X BG m) (snd _ _ ≫ D)
  obtain ⟨N, hN⟩ := exists_carries hQ (colourAction m (id : Fin (m + 1) → _)) g
  have hc := isCoCartesianEdge_fst_satakeFamily hS hG hL hA
  have h₁ := hg.1.comp_right (fibreMap S hS.choose _)
  rw [Category.assoc, Category.assoc, ← forgetSource_coloursAt hS, ← Category.assoc] at h₁
  have h₂ := hg.2.map (q := globalAutomorphicFamily.proj χ hχ) rfl hc
  rw [Category.assoc, Category.assoc, hE'] at h₂
  have h := (hb.carries hG hL hA ⟨h₁, h₂⟩).unique hA (hN.map rfl hc)
  rw [← hE', ← Category.assoc] at h
  exact FurtherTheory.ModuleAlong.preservesColimitsInEachVariable_of_comp hE (F := 𝟙 _) (G := 𝟙 _)
    (fun _ _ _ _ hc => mapsToColimit_of_isIso _ hc) (fun _ _ _ _ hc => mapsToColimit_of_isIso _ hc)
    (preservesColimitsInEachVariable_satakeFamily hH hS hG hD hg hN)
    (by simpa using areNaturallyEquivalent_of_comp_isIso hF h)

end SatakeTheory.CoarseFunctor
