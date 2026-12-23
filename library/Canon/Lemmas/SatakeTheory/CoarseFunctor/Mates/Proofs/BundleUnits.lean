import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.ReductiveFamily
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.BundleModules
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.OrbitAction
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.TrivialAction
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.CrystalParts

/-!
# The value of the unit colour on bundles

Let the sources of a Satake map act on half-twisted crystals on the stack of bundles, such that the
trivial colour acts trivially.  Then the universal colours of a half-twisted crystal send the
structure sheaf of the spread prestack to the pullback of the crystal to bundles with a tuple of
points.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4.

## Main results

* `SatakeTheory.CoarseFunctor.nonempty_orbit_unit_iso`
-/

universe u

open CategoryTheory AlgebraicGeometry SSet Simplicial MonoidalCategory CartesianMonoidalCategory
  Opposite Limits InfinityCat LanglandsStatement DerivedGeometry DerivedGeometry.Prestack
  ClassicalLanglands LanglandsTheory LanglandsTheory.ModuleLabels LanglandsSpectral
  SatakeTheory.ModuleFibre SatakeTheory.Tori InfinityCat.SymmetricMonoidalInfinityCategory SegalAction
open LanglandsTheory.RanTuples (Labels)
open InfinityCat.SegalFibration (mapHo fibreHoAt)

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
    (automorphicFamily.proj k H X) S)
  (hU : IsUnitalAt (satakeFamily.proj hχ S)
    (pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S) (IsTrivialColour X η))
  (hC : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  {i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ S))
    (nerveEquiv.symm (PlainOperator.moduleObject 0))} {A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌}

include hS hU hL hA in
/-- **The value of the unit colour** under the orbit of a half-twisted crystal is its pullback. -/
theorem nonempty_orbit_unit_iso
    (hi : i ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S =
      globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι)
    (Y : OrbitEmbedding (plainProj (satakeFamily.proj hχ S)) (representationFamily.proj X BG)
      (pullback.fst _ _ ≫ pullback.snd _ S) (i.app _ A)) {m : ℕ}
    (hq : IsCoCartesianFibration (plainProj (satakeFamily.proj hχ S)))
    (hR : IsCoCartesianFibration (representationFamily.proj X BG))
    (hcol : (pullback.fst _ _ ≫ pullback.snd _ S) ≫ representationFamily.proj X BG =
      plainProj (satakeFamily.proj hχ S) ≫ nerveMap PlainOperator.colours)
    {J : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⟶
      fibre (Y.keptMap ≫ relabelledProj (representationFamily.proj X BG))
          (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m))}
    (hJ : J ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X BG m ≫ (fibre _ _).ι)
    {M : (halfTwistedProd L (pointsStack X (Labels.{u} m)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (plainProj (satakeFamily.proj hχ S)) (nerveMap LabelledOperator.relabel))
        (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m))}
    (hM : M ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ pullback.fst _ S =
      crystalsToFibre hC (m + 1) ≫ (fibre _ _).ι) :
    Nonempty ((Y.orbitHom hq hR hcol).fibreFunctor.obj
      ((mapHo J ⋙ fibreHoAt _ _ _).obj (hoObj (structureSheaf _))) ≅
        (mapHo M ⋙ hoFibre (moduleColours_comp hcol) _).obj
          (hoObj ((halfTwistedFst L (pointsStack X (Labels.{u} m))).app _ A))) := by
  let O := structureSheaf (spreadPrestack X BG (Labels.{u} m))
  let N := (halfTwistedFst L (pointsStack X (Labels.{u} m))).app _ A
  obtain ⟨E, -, hE⟩ := exists_newColours_of_spreadSheaves X BG fun i : Fin (m + 1) => i
  -- the crystal with a tuple
  obtain ⟨e, he, hie⟩ := exists_moduleIso hC hi
  have hN : Carries (globalAutomorphicFamily.proj χ hχ) (relabelModule _ Fin.elim0)
      (SSet.const (e.hom.app _ (i.app _ A)) ≫ forgetSource hχ S _ : Δ[0] ⟶ _)
      (SSet.const N ≫ crystalsToFibre hC (m + 1)) := by
    refine (congrArg₂ (Carries _ _) ?_ ?_).mp ((carries_halfTwistedFst (L := L) hC hA (m := 0)
      (n := m + 1) (relabelModule _ Fin.elim0)).precomp (SSet.const A : Δ[0] ⟶ _))
    · exact (congrArg (SSet.const A ≫ ·) hie).symm.trans ((SSet.const_comp _ _).trans
        (SSet.const_comp (e.hom.app _ (i.app _ A)) (forgetSource hχ S _)).symm)
    · rfl
  have h₁ := isAction_structureSheaf hS hU hC hL hA hN (sheafClass_structureSheaf _)
  -- the value is an action
  obtain ⟨e', he'⟩ := exists_fibre_iso_of_isPullback
    ((IsPullback.of_hasPullback _ (nerveMap LabelledOperator.relabel)).paste_horiz
      (IsPullback.of_hasPullback (satakeFamily.proj hχ S) (nerveMap PlainOperator.toHecke)))
    (s := nerveEquiv.symm (labelled.{u + 1} ⟨FinPtd.of 0, Fin.elim0⟩ m))
    (v := nerveEquiv.symm (HeckeActionOperad.moduleObject (m + 1))) (ComposableArrows.ext₀ rfl)
  have h₂ := isAction_orbit hS hC hL hA Y
    (ConcreteCategory.congr_hom (NatTrans.congr_app he (op ⦋0⦌)) (i.app (op ⦋0⦌) A))
    (v := SSet.const O ≫ E) (c := SSet.const O ≫ fromSpreadSheaves X BG m)
    ((congrArg (SSet.const O ≫ ·) hE).trans (Category.assoc _ _ _).symm)
    (a := (SSet.const O ≫ E ≫ fibreMap Y.orbit Y.orbit_comp _) ≫ e'.hom)
    (by simp only [Category.assoc, he', InfinityCat.fibreMap, Subcomplex.lift_ι_assoc]) hN
  have h : AreNaturallyEquivalent (SSet.const O ≫ E ≫ fibreMap Y.orbit Y.orbit_comp _)
      (SSet.const N ≫ M : Δ[0] ⟶ _) := by
    refine areNaturallyEquivalent_of_comp_isIso e'.isIso_hom (areNaturallyEquivalent_of_comp_isIso
      (isIso_fibreMap_of_card_eq_zero hS.choose rfl) ?_)
    have h₄ : M ≫ e'.hom ≫ forgetSource hχ S _ = crystalsToFibre hC (m + 1) :=
      (cancel_mono (fibre _ _).ι).1 (((Category.assoc _ _ _).trans (congrArg (M ≫ ·)
        ((Category.assoc _ _ _).trans ((congrArg (e'.hom ≫ ·) (forgetSource_ι _)).trans
          ((reassoc_of% he') _))))).trans hM)
    refine (congrArg (AreNaturallyEquivalent _) ?_).mp (h₂.unique hC hL hA h₁)
    simp only [Category.assoc]
    exact congrArg (SSet.const N ≫ ·) h₄.symm
  rw [SSet.const_comp, SSet.const_comp] at h
  have hM' : InnerFibration (pullback.snd (plainProj (satakeFamily.proj hχ S))
    (nerveMap LabelledOperator.relabel)) := (IsCoCartesianFibration.of_isPullback
      (.of_hasPullback _ _) hq).1
  have := quasicategory_fibre (pullback.snd (plainProj (satakeFamily.proj hχ S))
    (nerveMap LabelledOperator.relabel)) (nerveEquiv.symm
      ⟨PlainOperator.moduleObject.{u + 1} (m + 1), m, fun i : Fin (m + 1) => i⟩)
  obtain ⟨a⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent h (stdSimplex.objEquiv.symm (𝟙 _))
  rw [SSet.const_app_vertex, SSet.const_app_vertex] at a
  rw [mapHo_comp_fibreHoAt_eq Y.keptMap_comp (.of_hasPullback _ _)
    (o := labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) (hJ.trans hE.symm)]
  exact ⟨(hoFibre (moduleColours_comp hcol) _).mapIso a⟩

end SatakeTheory.CoarseFunctor
