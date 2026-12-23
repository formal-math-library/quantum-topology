import Canon.Lemmas.LanglandsSpectral.SL.Proofs.SpreadPresentable
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.ColourParts
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.DistinctCharacters
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.Generation
import Canon.Lemmas.SatakeTheory.Tori.Localisation.NewColours
import Canon.Lemmas.SatakeTheory.Tori.Proofs.FamilyColimits

/-!
# Colimits and maps from the Satake family of a torus

A map from the Satake family of a torus to the spectral family that is compatible with the values of
colours preserves small colimits, if these values are the restrictions of sheaves to tuples of
points in the spectral family, and those of characters correspond in both families.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `SatakeTheory.Tori.hasParts_of_values`
* `SatakeTheory.Tori.preservesSmallColimits_fibreMap_of_values`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral
  LanglandsTheory DerivedGeometry.Prestack
open LanglandsTheory.RanTuples (Labels wholeObj)

namespace SatakeTheory.Tori

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {BG : Prestack k}
  {η : classifyingPoints k Hd ⟶ BG.obj}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}

section Parts

variable [Quasicategory (DGAlgebra k)] (hq : IsCoCartesianFamily (moduleFamilyProj k))
  {E₁ E₂ : SSet.{u + 1}} {q₁ : E₁ ⟶ nerve PlainOperator.{u + 1}}
  {q₂ : E₂ ⟶ nerve PlainOperator.{u + 1}} {col₁ : E₁ ⟶ representationFamily X BG}
  {col₂ : E₂ ⟶ representationFamily X BG}
  [InnerFibration q₁] [InnerFibration q₂]
  (Y₁ : ColourEmbedding q₁ (representationFamily.proj X BG) col₁)
  (Y₂ : ColourEmbedding q₂ (representationFamily.proj X BG) col₂)
  {Λ : Type u} [AddCommGroup Λ] {ψ : Multiplicative Λ →* (SheafClasses BG)ˣ}

/-- **The colours of a torus over a module with labels have parts.** -/
theorem hasParts_moduleObject (hη : IsClassifyingStack k Hd η) (hHd : HopfAlgebra.IsReductive k Hd)
    (hW : IsPerfectArtinStack (localSystems X BG))
    (hψ : HasWeights BG fun l : Λ => (ψ (.ofAdd l) : SheafClasses BG)) {s m : ℕ}
    (l : Fin s → Fin (m + 1))
    {T : (QCoh (spreadPrestack X BG (Labels m)) : SSet.{u + 1}) ⊗
      (QCoh (spreadPrestack X BG (Labels m)) : SSet.{u + 1}) ⟶
        (QCoh (spreadPrestack X BG (Labels m)) : SSet.{u + 1})}
    (hT : (qcohMonoidal hq (spreadPrestack X BG (Labels m))).IsTensorProduct T)
    {O : (Labels m → Λ) → (QCoh (spreadPrestack X BG (Labels m)) : SSet.{u + 1}) _⦋0⦌}
    (hO : ∀ c, sheafClass (O c) = characterClass X ψ (Labels m) (.ofAdd c))
    {E : (QCoh (spreadPrestack X BG (Labels m)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (representationFamily.proj X BG) (nerveMap LabelledOperator.colours))
        (nerveEquiv.symm ⟨PlainOperator.moduleObject s, m, l⟩)} (hE : IsEquivalence E)
    (h₂ : ∃ M, IsEquivalence M ∧ AreNaturallyEquivalent
      (underlyingPullback (restrictToTuple X BG (Labels m)) ≫ M)
      (E ≫ fibreMap Y₂.orbit Y₂.orbit_comp _))
    (h₁ : ∀ c, ∃ N, IsEquivalence N ∧ AreNaturallyEquivalent
      ((twistedPullback hq (spreadProj X BG (Labels m)) T (O c)).hom ≫ E ≫
        fibreMap Y₁.orbit Y₁.orbit_comp _)
      (((twistedPullback hq (spreadProj X BG (Labels m)) T (O c)).hom ≫ E ≫
        fibreMap Y₂.orbit Y₂.orbit_comp _) ≫ N)) :
    ColourEmbedding.HasParts.{u, u} Y₁ Y₂
      (nerveEquiv.symm ⟨PlainOperator.moduleObject s, m, l⟩) := by
  let I : SurjectionIndex.{u} := ULift.up ⟨Labels m⟩
  have : Quasicategory ((spreadSheaves X BG).obj I) := hE.1
  have := (isCoCartesianFibration_representationFamily X BG).1
  exact hasParts_of_restriction hq X ψ Y₁ Y₂ hW
    (isPresentable_spreadSheaves X hη hHd I) (fun Z hZ => isZero_of_characterFunctor X ψ
      (fun K _ G hG => isZero_of_distinctCharacters X hη.2.1 ψ hψ hG) hZ) hT hO hE h₂ h₁

end Parts

/-- **The colours of a torus over all modules with labels have parts**, if their values are the
restrictions of sheaves to tuples of points in the second family and correspond in both for
characters. -/
theorem hasParts_of_values {E₁ E₂ : SSet.{u + 1}} {q₁ : E₁ ⟶ nerve PlainOperator.{u + 1}}
    {q₂ : E₂ ⟶ nerve PlainOperator.{u + 1}} [InnerFibration q₁] [InnerFibration q₂]
    {col₁ : E₁ ⟶ representationFamily X BG} {col₂ : E₂ ⟶ representationFamily X BG}
    (YA : ColourEmbedding q₁ (representationFamily.proj X BG) col₁)
    (YB : ColourEmbedding q₂ (representationFamily.proj X BG) col₂)
    (hη : IsClassifyingStack k Hd η) (hHd : HopfAlgebra.IsReductive k Hd)
    (hW : IsPerfectArtinStack (localSystems X BG)) {Λ : Type u} [AddCommGroup Λ]
    {ψ : Multiplicative Λ →* (SheafClasses BG)ˣ}
    (hψ : HasWeights BG fun l : Λ => (ψ (.ofAdd l) : SheafClasses BG))
    (hYB : ∀ {s m : ℕ} (l : Fin s → Fin (m + 1))
      {E : (QCoh (spreadPrestack X BG (Labels m)) : SSet.{u + 1}) ⟶
        fibre (pullback.snd (representationFamily.proj X BG) (nerveMap LabelledOperator.colours))
          (nerveEquiv.symm ⟨PlainOperator.moduleObject s, m, l⟩)},
      E ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X BG m ≫ (fibre _ _).ι →
        ∃ M, IsEquivalence M ∧ AreNaturallyEquivalent
          (underlyingPullback (restrictToTuple X BG (Labels m)) ≫ M)
          (E ≫ fibreMap YB.orbit YB.orbit_comp _))
    (hYA : ∀ {s m : ℕ} (l : Fin s → Fin (m + 1))
      {E : (QCoh (spreadPrestack X BG (Labels m)) : SSet.{u + 1}) ⟶
        fibre (pullback.snd (representationFamily.proj X BG) (nerveMap LabelledOperator.colours))
          (nerveEquiv.symm ⟨PlainOperator.moduleObject s, m, l⟩)},
      E ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X BG m ≫ (fibre _ _).ι →
        ∀ [Quasicategory (DGAlgebra k)] (hq : IsCoCartesianFamily (moduleFamilyProj k)) {T}
          (_ : (qcohMonoidal hq (spreadPrestack X BG (Labels m))).IsTensorProduct T)
          (c : Labels m → Λ) {O} (_ : sheafClass O = characterClass X ψ (Labels m) (.ofAdd c)),
          ∃ D, IsEquivalence D ∧ AreNaturallyEquivalent
            ((twistedPullback hq (spreadProj X BG (Labels m)) T O).hom ≫ E ≫
              fibreMap YA.orbit YA.orbit_comp _)
            (((twistedPullback hq (spreadProj X BG (Labels m)) T O).hom ≫ E ≫
              fibreMap YB.orbit YB.orbit_comp _) ≫ D)) {n : ℕ} (T : LabelledOperator.{u + 1})
    (hT : LabelledOperator.proj.obj T = PlainOperator.moduleObject n) :
    ColourEmbedding.HasParts.{u, u} YA YB (nerveEquiv.symm T) := by
  obtain ⟨_, m, l⟩ := T
  obtain rfl := hT
  obtain ⟨E, hE, hE'⟩ := exists_newColours_of_spreadSheaves X BG l
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨T, hT⟩ := Operators.exists_tensorProduct
    (qcohMonoidal hq (spreadPrestack X BG (Labels m)))
  choose O hO using fun c : Labels m → Λ => exists_sheafClass_eq
    (characterClass X ψ (Labels m) (.ofAdd c) : SheafClasses (spreadPrestack X BG (Labels m)))
  exact hasParts_moduleObject hq YA YB hη hHd hW hψ l hT hO hE (hYB l hE') fun c =>
    hYA l hE' hq hT c (hO c)

/-- **Maps from the Satake family of a torus preserve small colimits** if they preserve coCartesian
edges and are compatible with embeddings by values of colours, which are the restrictions of sheaves
to tuples of points in the spectral family and correspond in both families for characters. -/
theorem preservesSmallColimits_fibreMap_of_values
    (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
    (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
      (automorphicFamily.proj k H X) S)
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
    (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
    (YA : ColourEmbedding (plainProj (satakeFamily.proj hχ S)) (representationFamily.proj X BG)
      (pullback.fst _ _ ≫ pullback.snd _ S))
    (YB : ColourEmbedding (plainProj (spectralFamily.proj X BG)) (representationFamily.proj X BG)
      (pullback.fst _ _ ≫ spectralFamily.keepColours X BG))
    {Φ : plainPart (satakeFamily.proj hχ S) ⟶ plainPart (spectralFamily.proj X BG)}
    (hΦ : Φ ≫ plainProj (spectralFamily.proj X BG) = plainProj (satakeFamily.proj hχ S))
    (hcc : ∀ e, IsCoCartesianEdge (plainProj (satakeFamily.proj hχ S)) e →
      IsCoCartesianEdge (plainProj (spectralFamily.proj X BG)) (Φ.app _ e))
    (e : AreNaturallyEquivalentOver (SectionFamily.proj _ _) (Φ ≫ YB.map) YA.map)
    (hff : ∀ n, InfinityCat.IsFullyFaithful (fibreMap YB.map YB.map_proj
      (nerveEquiv.symm (PlainOperator.moduleObject.{u + 1} n))))
    (hη : IsClassifyingStack k Hd η) (hHd : HopfAlgebra.IsReductive k Hd)
    (hW : IsPerfectArtinStack (localSystems X BG)) {Λ : Type u} [AddCommGroup Λ]
    {ψ : Multiplicative Λ →* (SheafClasses BG)ˣ}
    (hψ : HasWeights BG fun l : Λ => (ψ (.ofAdd l) : SheafClasses BG))
    (hYB : ∀ {s m : ℕ} (l : Fin s → Fin (m + 1))
      {E : (QCoh (spreadPrestack X BG (Labels m)) : SSet.{u + 1}) ⟶
        fibre (pullback.snd (representationFamily.proj X BG) (nerveMap LabelledOperator.colours))
          (nerveEquiv.symm ⟨PlainOperator.moduleObject s, m, l⟩)},
      E ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X BG m ≫ (fibre _ _).ι →
        ∃ M, IsEquivalence M ∧ AreNaturallyEquivalent
          (underlyingPullback (restrictToTuple X BG (Labels m)) ≫ M)
          (E ≫ fibreMap YB.orbit YB.orbit_comp _))
    (hYA : ∀ {s m : ℕ} (l : Fin s → Fin (m + 1))
      {E : (QCoh (spreadPrestack X BG (Labels m)) : SSet.{u + 1}) ⟶
        fibre (pullback.snd (representationFamily.proj X BG) (nerveMap LabelledOperator.colours))
          (nerveEquiv.symm ⟨PlainOperator.moduleObject s, m, l⟩)},
      E ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X BG m ≫ (fibre _ _).ι →
        ∀ [Quasicategory (DGAlgebra k)] (hq : IsCoCartesianFamily (moduleFamilyProj k)) {T}
          (_ : (qcohMonoidal hq (spreadPrestack X BG (Labels m))).IsTensorProduct T)
          (c : Labels m → Λ) {O} (_ : sheafClass O = characterClass X ψ (Labels m) (.ofAdd c)),
          ∃ D, IsEquivalence D ∧ AreNaturallyEquivalent
            ((twistedPullback hq (spreadProj X BG (Labels m)) T O).hom ≫ E ≫
              fibreMap YA.orbit YA.orbit_comp _)
            (((twistedPullback hq (spreadProj X BG (Labels m)) T O).hom ≫ E ≫
              fibreMap YB.orbit YB.orbit_comp _) ≫ D)) (s) :
    SSet.PreservesSmallColimits.{u} (fibreMap Φ hΦ s) := by
  have : InnerFibration (plainProj (satakeFamily.proj hχ S)) :=
    (IsCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback _ _)
      (isCoCartesianFibration_satakeFamily hχ hS hG hL hA)).1
  have : InnerFibration (plainProj (spectralFamily.proj X BG)) :=
    (IsCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback _ _)
      (SpectralFibration.isCoCartesianFibration_spectralFamily X BG)).1
  exact preservesSmallColimits_fibreMap hG hS hL hA YA YB hΦ hcc e hff
    (fun _ => hasParts_of_values YA YB hη hHd hW hψ hYB hYA) s

end SatakeTheory.Tori

end
