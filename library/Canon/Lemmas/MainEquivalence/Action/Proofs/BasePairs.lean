import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.LabelledCrystals
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.CrystalActions

/-!
# Crystals on tuples of points beside half-twisted crystals

A crystal on the tuples of points of the curve is a base colour.  Beside a half-twisted crystal on
the moduli of bundles it is an object over the operator of one base colour and a module without
labels.  The colour acts on the module by the exterior product.

## Main definitions and results

* `SatakeTheory.MainEquivalence.actCrystal`: a base colour acts on a module without labels.
* `SatakeTheory.MainEquivalence.carries_actCrystal`: its values are exterior products.
* `SatakeTheory.MainEquivalence.exists_basePairs`: the pairs.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet ClassicalLanglands
  LanglandsTheory LanglandsSpectral DerivedGeometry.Prestack SatakeTheory.ModuleFibre
  SatakeTheory.CoarseFunctor InfinityCat.SymmetricMonoidalInfinityCategory
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- **A base colour acts on a module without labels.** -/
def actCrystal (n : ℕ) : (⟨baseColour.{u + 1} n, 0⟩ : PlainOperator.{u + 1}) ⟶
    PlainOperator.moduleObject (n + 1) :=
  (relabelModule (baseColour n) (Fin.elim0 : Fin 0 → Fin (n + 1)) ≫ baseAction n id :
    ModuleFibre.withModule (baseColour n) 0 ⟶ HeckeActionOperad.moduleObject (n + 1))

/-- **The values of base colours** on half-twisted crystals are exterior products. -/
theorem carries_actCrystal {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
    {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L}
    {hχ : IsDetRatio χ} {BG : Prestack k}
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
      (automorphicFamily.proj k H X) S) (hI : IsIdentityOnTuples S)
    (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
    (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ)) {n : ℕ}
    [Quasicategory (DGAlgebra k)] {hq : IsCoCartesianFamily (moduleFamilyProj k)} {T}
    (hT : (qcohMonoidal hq ((squareRootGerbe L).prod
      (pointsStack X (Labels.{u} n))).deRham).IsTensorProduct T) {K : SSet.{u + 1}}
    {V : K ⟶ (QCoh (tuplesDeRham X (Labels.{u} n)) : SSet.{u + 1})}
    {M : K ⟶ (halfTwisted L : SSet.{u + 1})}
    {N : K ⟶ (halfTwistedProd L (pointsStack X (Labels.{u} n)) : SSet.{u + 1})}
    (hN : N ≫ (halfTwistedProd L _).ι =
      lift (V ≫ underlyingPullback (Tori.tuplePart (squareRootGerbe L) (Labels.{u} n)))
        ((M ≫ halfTwistedFst L (pointsStack X (Labels.{u} n))) ≫ (halfTwistedProd L _).ι) ≫ T)
    {g} (hg : IsColoured χ hχ (V ≫ crystalColour X BG n ≫ fibreMap S hS.choose _)
      (M ≫ halfTwistedFst L _ ≫ crystalsToFibre hG 0) g) :
    Carries (globalAutomorphicFamily.proj χ hχ)
      (relabelModule (baseColour n) (Fin.elim0 : Fin 0 → Fin (n + 1)) ≫ baseAction n id) g
        (N ≫ crystalsToFibre hG (n + 1)) := by
  have := hA.1
  have := (isCoCartesianFibration_automorphicFamily_of_global χ hχ hL hA).1
  obtain ⟨g₂, hg₂⟩ := exists_isColoured hG hL hA
    (V ≫ crystalColour X BG n ≫ fibreMap S hS.choose _) ((M ≫ halfTwistedFst L _) ≫
      crystalsToFibre hG (n + 1))
  have h₂ := hg.carries hG hL hA hg₂ (.id _) ((congrArg (Carries _ _ _)
    (Category.assoc _ _ _).symm).mp ((carries_halfTwistedFst (L := L) hG hA
      (relabelModule (⟨FinPtd.of 0, Fin.elim0⟩ : FactorisationOperad.{u + 1})
        (Fin.elim0 : Fin 0 → Fin (n + 1)))).precomp M))
  rw [← Tori.actingTuple_eq_tuplePart] at hN
  obtain ⟨_, _, _, hx⟩ := exists_isPointwiseTensorOf_pair hT
    ((congrArg (AreNaturallyEquivalent _) hN).mpr (areNaturallyEquivalent_refl _))
  exact h₂.comp (carries_baseAction_of_tensor hG id hL hA (congrArg (V ≫ ·)
    (crystalColour_source hS hI)) hg₂ hx)

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S) (hI : IsIdentityOnTuples S)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  {i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ S))
    (nerveEquiv.symm (PlainOperator.moduleObject 0))}
  (hi : i ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S =
    globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι) {n : ℕ}
  [Quasicategory (DGAlgebra k)] {hq : IsCoCartesianFamily (moduleFamilyProj k)} {T}
  (hT : (qcohMonoidal hq ((squareRootGerbe L).prod
    (pointsStack X (Labels.{u} n))).deRham).IsTensorProduct T)
  {E : (QCoh (tuplesDeRham X (Labels.{u} n)) : SSet.{u + 1}) ⊗ (halfTwisted L : SSet.{u + 1}) ⟶
    halfTwistedProd L (pointsStack X (Labels.{u} n))}
  (hE : E ≫ (halfTwistedProd L _).ι =
    lift (fst _ _ ≫ underlyingPullback (Tori.tuplePart (squareRootGerbe L) (Labels.{u} n)))
      (snd _ _ ≫ halfTwistedFst L (pointsStack X (Labels.{u} n)) ≫ (halfTwistedProd L _).ι) ≫ T)

include hI hL hA hi hT hE in
/-- **Pairs of crystals on the tuples of points and half-twisted crystals**, with their exterior
products. -/
theorem exists_basePairs :
    ∃ g : (QCoh (tuplesDeRham X (Labels.{u} n)) : SSet.{u + 1}) ⊗
        (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ S))
          (nerveEquiv.symm (⟨baseColour.{u + 1} n, 0⟩ : PlainOperator.{u + 1})),
      Carries (plainProj (satakeFamily.proj hχ S)) (PlainOperator.toModule _) g (snd _ _ ≫ i) ∧
      Carries (plainProj (satakeFamily.proj hχ S)) (actCrystal n) g
        (E ≫ labelledCrystals hS hG (n + 1)) ∧
      AreNaturallyEquivalent (g ≫ (plainFibreIso (satakeFamily.proj hχ S) _).hom ≫
        coloursAt (satakeFamily_colours_proj hχ hS) _) (fst _ _ ≫ crystalColour X BG n) := by
  have hQ := isCoCartesianFibration_satakeFamily hχ hS hG hL hA
  have hc := isCoCartesianEdge_fst_satakeFamily hS hG hL hA
  have (P : HeckeActionOperad.{u + 1}) : Quasicategory (fibre (satakeFamily.proj hχ S)
    (nerveEquiv.symm P) : SSet.{u + 1}) := @quasicategory_fibre _ _ _ hQ.1 _
  obtain ⟨D, hD, hi', hD'⟩ := exists_labelledCrystals hS hG hL hA hi
  obtain ⟨g, hg⟩ := exists_isPair (satakeFamily_colours_proj hχ hS) hQ
    (isCoCartesianFibration_representationFamily X BG).1
    (identifiesFibre_satakeFamily hχ hS hG hL hA (identifiesFibre_forgetColours hG hL hA
      (baseColour n) 0)) (fst (QCoh (tuplesDeRham X (Labels.{u} n)) : SSet.{u + 1}) _ ≫
        crystalColour X BG n) (snd _ _ ≫ halfTwistedFst L _ ≫ D 0)
  have h₁ : IsColoured χ hχ (fst (QCoh (tuplesDeRham X (Labels.{u} n)) : SSet.{u + 1}) _ ≫
      crystalColour X BG n ≫ fibreMap S hS.choose _) (snd _ _ ≫ halfTwistedFst L _ ≫
        crystalsToFibre hG 0) (g ≫ forgetSource hχ S _) := by
    have e₁ := hg.1.comp_right (fibreMap S hS.choose _)
    have e₂ := hg.2.map (q := globalAutomorphicFamily.proj χ hχ) rfl hc
    rw [Category.assoc, ← forgetSource_coloursAt hS, ← Category.assoc] at e₁
    rw [Category.assoc, Category.assoc, (hD 0).2] at e₂
    exact ⟨e₁, e₂⟩
  have h₂ := carries_actCrystal hS hI hG hL hA hT (hE.trans (by rw [Category.assoc])) h₁
  let e := plainFibreIso (satakeFamily.proj hχ S)
  have hie : (halfTwistedFst L _ ≫ D 0) ≫ (e (PlainOperator.moduleObject 0)).inv = i :=
    (Iso.comp_inv_eq _).2 ((cancel_mono (fibre _ _).ι).1 (hi'.symm.trans ((congrArg (i ≫ ·)
      (plainFibreIso_hom_ι _ _).symm).trans (Category.assoc _ _ _).symm)))
  have hDe : D (n + 1) ≫ (e (PlainOperator.moduleObject (n + 1))).inv =
      labelledCrystals hS hG (n + 1) := by
    have := isIso_plainForget (hχ := hχ) hS (n + 1)
    refine (cancel_mono (plainForget hχ S (PlainOperator.moduleObject (n + 1)))).1
      (Eq.trans ?_ (labelledCrystals_plainForget hS hG (n + 1)).symm)
    exact (Category.assoc _ _ _).trans ((congrArg (D (n + 1) ≫ ·)
      (Iso.inv_hom_id_assoc (e (PlainOperator.moduleObject (n + 1))) _)).trans (hD (n + 1)).2)
  have h₃ := carries_of_forgetSource hS hG hL hA (b := E ≫ D (n + 1)) rfl
    ((congrArg (Carries _ _ _) ((congrArg (E ≫ ·) (hD (n + 1)).2).symm.trans
      (Category.assoc _ _ _).symm)).mp h₂)
  refine ⟨g ≫ (e ⟨baseColour n, 0⟩).inv, ?_, ?_, ?_⟩
  · exact (congrArg (Carries _ _ _) ((Category.assoc _ _ _).trans (congrArg (snd _ _ ≫ ·) hie))).mp
      (Carries.comp_plainFibreIso_inv hQ (f := PlainOperator.toModule ⟨baseColour n, 0⟩) hg.2)
  · exact (congrArg (Carries _ _ _) ((Category.assoc _ _ _).trans (congrArg (E ≫ ·) hDe))).mp
      (Carries.comp_plainFibreIso_inv hQ (f := actCrystal n) h₃)
  · exact (congrArg (AreNaturallyEquivalent · _) ((Category.assoc _ _ _).trans (congrArg (g ≫ ·)
      (Iso.inv_hom_id_assoc _ _)))).mpr hg.1

end SatakeTheory.MainEquivalence

end
