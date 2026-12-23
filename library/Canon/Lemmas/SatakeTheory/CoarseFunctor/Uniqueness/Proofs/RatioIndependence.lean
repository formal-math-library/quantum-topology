import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.ReductiveFamily
import Canon.Lemmas.LanglandsTheory.Tori.AutomorphicFibre.SatakeLift
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.Proofs.OneColourFamily
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.Proofs.OneColourSections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.Proofs.RatioValues
import Canon.Lemmas.SatakeTheory.Tori.Proofs.PlainInstances

/-!
# Sections of colours do not depend on the identification of the ratios

The ratios of a line on the stack of bundles are identified with relative determinants, up to the
choice of units.  The family of a reductive group over the sources of a Satake map depends on this
identification.  The sections of colours at crystals on the stack of bundles do not, because the
families agree over the operators with at most one colour.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.1 and 1.4.

## Main results

* `SatakeTheory.CoarseFunctor.equivalent_sections_of_isDetRatio`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry SSet Simplicial Opposite Limits InfinityCat LanglandsTheory
  LanglandsStatement LanglandsSpectral DerivedGeometry ClassicalLanglands

namespace SatakeTheory.CoarseFunctor

section Fibre

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}

/-- The objects over the module without labels are determined by their crystals on the bundles. -/
theorem mono_fibre_ι_comp_fst_comp_fst
    (hS : S ≫ automorphicFamily.proj k H X = representationFamily.proj X BG) :
    Mono ((fibre (plainProj (satakeFamily.proj hχ S))
      (nerveEquiv.symm (PlainOperator.moduleObject 0))).ι ≫ pullback.fst _ _ ≫
        pullback.fst (globalAutomorphicFamily.keepColours χ hχ) S) := by
  obtain ⟨a, ha⟩ := exists_fibre_iso_of_isPullback
    (IsPullback.of_hasPullback (satakeFamily.proj hχ S) (nerveMap PlainOperator.toHecke))
    (s := nerveEquiv.symm (PlainOperator.moduleObject 0)) (v := moduleVertex)
    (ComposableArrows.ext₀ rfl)
  have := isIso_fibreMap_moduleVertex (hχ := hχ) hS
  rw [← reassoc_of% ha, ← Straightening.fibreMap_ι (p := satakeFamily.proj hχ S)
    (q := globalAutomorphicFamily.proj χ hχ) _ rfl moduleVertex]
  infer_instance

end Fibre

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ χ' : RatioFamily.{u, u + 1} L}
  {hχ : IsDetRatio χ} {hχ' : IsDetRatio χ'} {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}

/-- **The sections of colours at crystals on the bundles** do not depend on the identification of
the ratios. -/
theorem equivalent_sections_of_isDetRatio (hH : HopfAlgebra.IsReductive k H)
    (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
      (automorphicFamily.proj k H X) S)
    {i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ S))
      (nerveEquiv.symm (PlainOperator.moduleObject 0))}
    (hi : i ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S =
      globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι)
    {i' : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ' S))
      (nerveEquiv.symm (PlainOperator.moduleObject 0))}
    (hi' : i' ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S =
      globalAutomorphicFamily.fromBunSheaves χ' hχ' ≫ (fibre _ _).ι)
    {A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌}
    (Y : OrbitEmbedding (plainProj (satakeFamily.proj hχ S)) (representationFamily.proj X BG)
      (pullback.fst _ _ ≫ pullback.snd _ S) (i.app _ A))
    (Y' : OrbitEmbedding (plainProj (satakeFamily.proj hχ' S)) (representationFamily.proj X BG)
      (pullback.fst _ _ ≫ pullback.snd _ S) (i'.app _ A)) :
    AreNaturallyEquivalent (i ≫ InfinityCat.fibreMap Y.map Y.map_proj _)
      (i' ≫ InfinityCat.fibreMap Y'.map Y'.map_proj _) := by
  obtain ⟨hL, hG⟩ := leftFibrations_chains (X := X) hH
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  have hA' := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ' hχ'
  obtain ⟨w, hw, hw'⟩ := exists_ratioRoots hH hχ hχ'
  obtain ⟨e, he, hec, hei⟩ := exists_oneColourIso hχ hχ' w hw hw'
  exact equivalent_sections_of_iso (isCoCartesianFibration_representationFamily X BG)
    (isCoCartesianFibration_satakeFamily hχ hS (hG L χ hχ) hL hA)
    (isCoCartesianFibration_satakeFamily hχ' hS (hG L χ' hχ') hL hA')
    (satakeFamily_colours_proj hχ hS)
    (isCoCartesianEdge_satakeFamily_colours hχ hS (hG L χ hχ) hL hA)
    (fun Q => exists_value_satakeFamily hχ hS (hG L χ hχ) hL hA _ (fun _ => rfl)
      Function.bijective_id _) he hec
    (fun z hz => (hei _ z (𝟙 _) ((hz.trans hi).trans (Category.id_comp _).symm)).trans
      ((Category.id_comp _).trans hi'.symm)) (mono_fibre_ι_comp_fst_comp_fst hS.choose) Y Y'

end SatakeTheory.CoarseFunctor

end
