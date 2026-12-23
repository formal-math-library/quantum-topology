import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.ColourActions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.BundleModules
import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.Actions
import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.SourceColours
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.PlainFibreMaps

/-!
# Half-twisted crystals as modules with labels

The modules with labels of the family over the sources of a Satake map are the half-twisted crystals
on bundles with a tuple of points.  Pullbacks to more labels are pullbacks of crystals, and colours
that act on modules with labels act on crystals with the same values.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.labelledCrystals`: crystals as modules with labels.
* `SatakeTheory.CoarseFunctor.areNaturallyEquivalent_labelPullback`: the pullback to more labels.
* `SatakeTheory.CoarseFunctor.IsColourAction.isAction`: the actions of colours.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits DerivedGeometry InfinityCat
  LanglandsStatement SSet ClassicalLanglands LanglandsTheory LanglandsSpectral SatakeTheory.ModuleFibre

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}

variable (hχ S) in
/-- Over an operator without scalars, forgetting the sources of the colours. -/
def plainForget (P : PlainOperator.{u + 1}) :
    (fibre (plainProj (satakeFamily.proj hχ S)) (nerveEquiv.symm P) : SSet.{u + 1}) ⟶
      fibre (globalAutomorphicFamily.proj χ hχ) (nerveEquiv.symm P.operator) :=
  (plainFibreIso _ P).hom ≫ forgetSource hχ S P.operator

variable (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)

include hS in
/-- Over modules without colours nothing is forgotten. -/
theorem isIso_plainForget (n : ℕ) : IsIso (plainForget hχ S (PlainOperator.moduleObject n)) := by
  have := isIso_fibreMap_of_card_eq_zero (hχ := hχ) (S := S) hS.choose
    (Y := HeckeActionOperad.moduleObject.{u + 1} n) rfl
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance this

variable (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))

/-- Half-twisted crystals on bundles with a tuple of points as modules with labels. -/
def labelledCrystals (n : ℕ) :
    (halfTwistedProd L (pointsStack X (ULift.{u} (Fin n))) : SSet.{u + 1}) ⟶
      modulesOver (plainProj (satakeFamily.proj hχ S)) n :=
  crystalsToFibre hG n ≫ @inv _ _ _ _ _ (isIso_plainForget hS n)

theorem labelledCrystals_plainForget (n : ℕ) :
    labelledCrystals hS hG n ≫ plainForget hχ S (PlainOperator.moduleObject n) =
      crystalsToFibre hG n := by
  have := isIso_plainForget (hχ := hχ) hS n
  exact (Category.assoc _ _ _).trans ((congrArg (crystalsToFibre hG n ≫ ·)
    (IsIso.inv_hom_id (plainForget hχ S (PlainOperator.moduleObject n)))).trans
      (Category.comp_id _))

/-- They are all modules with these labels. -/
theorem isEquivalence_labelledCrystals (n : ℕ) : IsEquivalence (labelledCrystals hS hG n) := by
  have := isIso_plainForget (hχ := hχ) hS n
  obtain ⟨E, hE, h⟩ := exists_isEquivalence_comp_eq this (isEquivalence_crystalsToFibre hG n)
  exact (cancel_mono (plainForget hχ S (PlainOperator.moduleObject n))).1
    (h.trans (labelledCrystals_plainForget hS hG n).symm) ▸ hE

variable {K : SSet.{u + 1}}

/-- Equivalence of modules and crystals, in the automorphic family. -/
theorem areNaturallyEquivalent_labelledCrystals_iff {n : ℕ}
    {N : K ⟶ (halfTwistedProd L (pointsStack X (ULift.{u} (Fin n))) : SSet.{u + 1})}
    {M : K ⟶ modulesOver (plainProj (satakeFamily.proj hχ S)) n} :
    AreNaturallyEquivalent (N ≫ labelledCrystals hS hG n) M ↔
      AreNaturallyEquivalent (N ≫ crystalsToFibre hG n)
        (M ≫ plainForget hχ S (PlainOperator.moduleObject n)) := by
  have e := (Category.assoc N _ _).trans
    (congrArg (N ≫ ·) (labelledCrystals_plainForget (hχ := hχ) hS hG n))
  exact ⟨fun h => (congrArg (AreNaturallyEquivalent · _) e).mp (h.comp_right _), fun h =>
    areNaturallyEquivalent_of_comp_isIso (isIso_plainForget hS n)
      ((congrArg (AreNaturallyEquivalent · _) e).mpr h)⟩

variable (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))

include hS hG hL hA

/-- What is carried stays so when the sources of the colours are forgotten. -/
theorem carries_plainForget {P P' : PlainOperator.{u + 1}} {f : P ⟶ P'}
    {a : K ⟶ (fibre (plainProj (satakeFamily.proj hχ S)) (nerveEquiv.symm P) : SSet.{u + 1})}
    {b : K ⟶ (fibre (plainProj (satakeFamily.proj hχ S)) (nerveEquiv.symm P') : SSet.{u + 1})}
    (h : Carries (plainProj (satakeFamily.proj hχ S)) f a b) :
    Carries (globalAutomorphicFamily.proj χ hχ) (PlainOperator.toHecke.map f)
      (a ≫ plainForget hχ S P) (b ≫ plainForget hχ S P') := by
  have hQ := isCoCartesianFibration_satakeFamily hχ hS hG hL hA
  have s := IsPullback.of_hasPullback (satakeFamily.proj hχ S) (nerveMap PlainOperator.toHecke)
  exact (congrArg₂ (Carries _ _) (Category.assoc _ _ _) (Category.assoc _ _ _)).mp
    ((h.comp_nerveMap s.w (fun _ => hQ.isCoCartesianEdge_app_of_isPullback s)
      (plainFibreIso_hom_ι _ P) (plainFibreIso_hom_ι _ P')).map rfl
        (isCoCartesianEdge_fst_satakeFamily hS hG hL hA))

/-- **The pullback of modules to more labels** is the pullback of crystals. -/
theorem areNaturallyEquivalent_labelPullback {m n : ℕ} {φ : Fin m → Fin n}
    {f : PlainOperator.moduleObject.{u + 1} m ⟶ PlainOperator.moduleObject n}
    (hf : HeckeActionOperad.Hom.label (PlainOperator.toHecke.map f) = φ)
    {ψ : modulesOver (plainProj (satakeFamily.proj hχ S)) m ⟶ modulesOver (plainProj _) n}
    (h : Carries (plainProj (satakeFamily.proj hχ S)) f (𝟙 _) ψ) :
    AreNaturallyEquivalent (labelPullback L φ ≫ labelledCrystals hS hG n)
      (labelledCrystals hS hG m ≫ ψ) := by
  subst hf
  have h₁ := carries_plainForget hS hG hL hA (h.precomp (labelledCrystals hS hG m))
  have h₂ := carries_crystalsToFibre hG hA (PlainOperator.toHecke.map f) (M := 𝟙 _)
    ((congrArg (AreNaturallyEquivalent _) (labelPullback_ι L _)).mpr
      (areNaturallyEquivalent_refl _))
  refine (areNaturallyEquivalent_labelledCrystals_iff hS hG).2 (h₂.unique hA ?_)
  exact labelledCrystals_plainForget (hχ := hχ) hS hG m ▸ h₁

/-- The modules without labels are the crystals on bundles. -/
theorem areNaturallyEquivalent_halfTwistedFst {n : ℕ}
    {f : PlainOperator.moduleObject.{u + 1} 0 ⟶ PlainOperator.moduleObject n}
    {p : modulesOver (plainProj (satakeFamily.proj hχ S)) 0 ⟶ modulesOver (plainProj _) n}
    (h : Carries (plainProj (satakeFamily.proj hχ S)) f (𝟙 _) p) :
    AreNaturallyEquivalent (halfTwistedFst L _ ≫ labelledCrystals hS hG n)
      ((halfTwistedFst L _ ≫ labelledCrystals hS hG 0) ≫ p) := by
  have h₁ := carries_plainForget hS hG hL hA
    (h.precomp (halfTwistedFst L _ ≫ labelledCrystals hS hG 0))
  refine (areNaturallyEquivalent_labelledCrystals_iff hS hG).2
    ((carries_halfTwistedFst hG hA (PlainOperator.toHecke.map f)).unique hA ?_)
  exact labelledCrystals_plainForget (hχ := hχ) hS hG 0 ▸ h₁

omit hG hL hA in
/-- The colours in the automorphic family are the images of their sources. -/
theorem plainForget_coloursAt {P : PlainOperator.{u + 1}}
    {C : (fibre (representationFamily.proj X BG) (nerveEquiv.symm P.points) : SSet.{u + 1}) _⦋0⦌}
    {g : K ⟶ (fibre (plainProj (satakeFamily.proj hχ S)) (nerveEquiv.symm P) : SSet.{u + 1})}
    (h : AreNaturallyEquivalentOver (representationFamily.proj X BG)
      (g ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.snd _ S) (SSet.const C.1)) :
    AreNaturallyEquivalent ((g ≫ plainForget hχ S P) ≫ coloursAt
      (globalAutomorphicFamily.keepColours_proj χ hχ) P.operator)
        (SSet.const C ≫ fibreMap S hS.choose _) := by
  have h₁ : AreNaturallyEquivalent (g ≫ (plainFibreIso _ _).hom ≫
      coloursAt (satakeFamily_colours_proj hχ hS) _) (SSet.const C) := by
    refine areNaturallyEquivalent_of_ι ((congrArg₂ (AreNaturallyEquivalentOver _) ?_ ?_).mp h)
    · rw [Category.assoc, Category.assoc, coloursAt_ι, plainFibreIso_hom_ι_assoc]
    · rw [const_comp]
      rfl
  refine (congrArg (AreNaturallyEquivalent · _) ?_).mp (h₁.comp_right (fibreMap S hS.choose _))
  exact (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg ((plainFibreIso _ P).hom ≫ ·) (forgetSource_coloursAt hS P.operator).symm).trans
      (Category.assoc _ _ _).symm))).trans (Category.assoc _ _ _).symm)

/-- **Colours that act on modules with labels** act on half-twisted crystals. -/
theorem IsColourAction.isAction {Q : NewLabels.{u + 1} 0}
    {C : (fibre (representationFamily.proj X BG) (nerveEquiv.symm (NewLabels.colour.obj Q)) :
      SSet.{u + 1}) _⦋0⦌} {n t : ℕ} {l : Fin n → Fin t} {e : Fin (Q.card + 1) → Fin t}
    {f : (⟨NewLabels.colour.obj Q, n⟩ : PlainOperator.{u + 1}) ⟶ PlainOperator.moduleObject t}
    (hf : relabelModule _ l ≫ colourAction Q.card e = PlainOperator.toHecke.map f)
    {a : modulesOver (plainProj (satakeFamily.proj hχ S)) n ⟶ modulesOver (plainProj _) t}
    (h : IsColourAction (plainProj (satakeFamily.proj hχ S)) (pullback.fst _ _ ≫ pullback.snd _ S)
      C f a)
    {M : K ⟶ (halfTwistedProd L (pointsStack X (ULift.{u} (Fin n))) : SSet.{u + 1})}
    {M' N : K ⟶ (halfTwistedProd L (pointsStack X (ULift.{u} (Fin t))) : SSet.{u + 1})}
    (hm : Carries (globalAutomorphicFamily.proj χ hχ) (relabelModule _ l)
      (M ≫ crystalsToFibre hG n) (M' ≫ crystalsToFibre hG t))
    (hN : AreNaturallyEquivalent (N ≫ labelledCrystals hS hG t)
      (M ≫ labelledCrystals hS hG n ≫ a)) :
    IsAction χ hχ e (SSet.const C ≫ fibreMap S hS.choose _) (M' ≫ crystalsToFibre hG t)
      (N ≫ crystalsToFibre hG t) := by
  have hR := isCoCartesianFibration_automorphicFamily_of_global χ hχ hL hA
  have := hA.1
  have := hR.1
  have := isEquivalence_labelledCrystals (hχ := hχ) hS hG n |>.2.1
  have hq m : Quasicategory (fibre (globalAutomorphicFamily.proj χ hχ)
    (ModuleFibre.moduleTuple m) : SSet.{u + 1}) := quasicategory_fibre _ _
  obtain ⟨g, hg, hgC, hga⟩ := h
  let M₀ := M ≫ labelledCrystals hS hG n
  let G := (M₀ ≫ g) ≫ plainForget hχ S (⟨NewLabels.colour.obj Q, n⟩ : PlainOperator.{u + 1})
  have h₁ := (carries_plainForget hS hG hL hA (hg.precomp M₀)).of_target
    ((areNaturallyEquivalent_labelledCrystals_iff hS hG).1 (areNaturallyEquivalent_refl M₀)).symm
  have h₂ := (carries_plainForget hS hG hL hA (hga.precomp M₀)).of_target
    ((areNaturallyEquivalent_labelledCrystals_iff hS hG).1 hN).symm
  have h₃ := plainForget_coloursAt hS ((congrArg₂ (AreNaturallyEquivalentOver _)
    (Category.assoc _ _ _).symm (comp_const _ _)).mp
      (CatTransfer.areNaturallyEquivalentOver_comp_left M₀ hgC))
  obtain ⟨G', hG'⟩ := exists_carries hA (relabelModule _ l) G
  refine ⟨G', hG'.isPair hA hR (isCoCartesianEdge_keepColours hL hA) (.id _) h₃ ?_, ?_⟩
  · exact ofPoints_comp_forgetColours (𝟙 (NewLabels.colour.obj Q)) l ▸ h₁.comp hm
  · exact hG'.right_of_comp hA (hf ▸ h₂)

end SatakeTheory.CoarseFunctor

end
