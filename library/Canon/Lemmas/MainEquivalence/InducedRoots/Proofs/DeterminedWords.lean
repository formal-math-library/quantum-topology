import Canon.Lemmas.MainEquivalence.Deformations.Proofs.RestrictedSheaves
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.TotalColours
import Canon.Lemmas.MainEquivalence.HighestParts.Proofs.DualWeights
import Canon.Lemmas.MainEquivalence.HighestParts.Proofs.ReductivePowers
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.DeterminedPowers
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.PowerSheaves
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordProjections

/-!
# Comparisons of words of one degree are determined where all labels are equal

Let `M` be a Levi subgroup of a reductive group `G`.  Words of representations of the dual group of
`G` have colours for `M`, by their highest parts, and colours for `G`.  Let a comparison of the two
colours of a word be an isomorphism on the chains that lose its degree.  Then comparisons of words
of the same degree with the second colour are determined where all labels are equal.

## Main result

* `MainEquivalence.LabelWord.eq_of_commutes_total`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory HopfAlgebra DerivedGeometry
  InfinityCat LanglandsStatement LanglandsSpectral LanglandsTheory SSet SatakeTheory Opposite
  SatakeTheory.Tori SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence
open ClassicalLanglands hiding schemePrestack
open DerivedGeometry.ClassicalPrestack (animatedPointsMap classifyingHom)
open DerivedGeometry.Prestack (point)

namespace MainEquivalence.LabelWord

open NewLabels (forgetMarks)

section Power

variable {k A A' : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing A] [HopfAlgebra k A]
  [CommRing A'] [HopfAlgebra k A'] [Algebra.FiniteType k A'] [ConnectedSpace (PrimeSpectrum A')]
  {X : Over (Spec (CommRingCat.of k))} {x : point k ⟶ schemeDeRham X} (hA' : IsReductive k A')
  {BM : Prestack k} {η' : classifyingPoints k A' ⟶ BM.obj} (hη' : IsClassifyingStack k A' η')
  {ψ : A →ₐc[k] AddMonoidAlgebra k ℤ} {j : A →ₐc[k] A'} (D : HighestPart ψ j)
  {ζ : A' →ₐc[k] AddMonoidAlgebra k ℤ} (hζ : ζ.comp j = ψ) {G : _} (hR : IsRealisation η' G)
  {V' : (levelRepresentations ψ).FullSubcategoryᵒᵖ ⥤ sheafColours BM}
  (hV' : AreDual (D.functor ⋙ hR.sheaves) V')

include hA' hη' D hζ hV'

/-- **Words of one degree** have the values of representations of one weight of a power. -/
theorem of_power (n : ℕ) {P : Prop} (h : ∀ {B : Type u} [CommRing B] [HopfAlgebra k B]
      [Algebra.FiniteType k B] [ConnectedSpace (PrimeSpectrum B)]
      {f : affineGroupFunctor k B ≅ powerGroup k A' (n + 1)} {q : Fin (n + 1) → (A' →ₐc[k] B)}
      {G : _} {δ : B →ₐc[k] AddMonoidAlgebra k ℤ} (_ : IsReductive k B)
      (_ : ∀ (R : CommAlgCat.{u} k) (g : HopfAlgebra.Points k B R) i,
        (f.hom.app R).hom g i = pointsPrecomp (q i) R g)
      (hB : IsRealisation (Z := prestackPower BM (n + 1))
        (animatedPointsMap (classifyingHom f.hom) ≫ powerClassifyingMap η' (n + 1)) G)
      (_ : ∀ i, δ.comp (q i) = ζ),
      (∀ {b : LabelWord x (levelRepresentations ψ).FullSubcategory} {w : ℤ} (_ : HasDegree b w)
        (r : Fin (b.length + 1) → Fin (n + 1)), ∃ U : FDComod.{u, u} k B, HasWeight δ (-w) U ∧
          Nonempty (b.valuesAt V' (fun j => entryValue X BM ⟨r j⟩) ≅
            (colourPullback (spreadValues X BM n)).obj (hB.sheaves.obj U))) → P) : P := by
  obtain ⟨B, _, _, q, _, _, hB, hq⟩ := exists_reductive_power hA' n
  obtain ⟨f, hf⟩ := exists_powerIso hq
  obtain ⟨δ, hδ⟩ := exists_comp_eq_of_power hq fun _ => ζ
  obtain ⟨G₀, hR₀⟩ := exists_isRealisation (isClassifyingStack_power hη' f)
  refine h hB hf hR₀ hδ fun {b w} hb r => ?_
  obtain ⟨m, n, hm, hn, rfl⟩ := hb
  obtain ⟨U, hU, hi⟩ := exists_powerSheaf_iso hR hf hR₀ hδ b r
    (exists_dualSheaf_of_degree hR D hζ hV' hm)
      fun j => exists_dualSheaf_of_degree hR D hζ hV' (hn j)
  rw [Finset.sum_neg_distrib, ← neg_add] at hU
  exact ⟨U, hU, hi⟩

end Power

variable {k H H' Λ A A' : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing H']
  [HopfAlgebra k H'] [Algebra.FiniteType k H'] [ConnectedSpace (PrimeSpectrum H')]
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [CommRing A] [HopfAlgebra k A]
  [CommRing A'] [HopfAlgebra k A'] [Algebra.FiniteType k A'] [ConnectedSpace (PrimeSpectrum A')]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {x : point k ⟶ schemeDeRham X} (hH : IsReductive k H) (hH' : IsReductive k H')
  (hA' : IsReductive k A') {P' : Pinning k H' Λ} {Pd' : Pinning k A' (Module.Dual ℤ Λ)}
  (hdual' : P'.IsDual Pd') {p : H →ₐc[k] H'} (hp : IsIntegralHom (isogenyHom p).left)
  {BG BM : Prestack k} {η' : classifyingPoints k A' ⟶ BM.obj} (hη' : IsClassifyingStack k A' η')
  -- the Satake functors
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {S' : representationFamily X BM ⟶ (automorphicFamily k H' X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hS' : IsSatakeMap P'.toBorelTorus Pd'.toBorelTorus η' S')
  -- the lines
  {L : StackLine (bunStack X (hopfGroup k H))} {L' R : StackLine (bunStack X (hopfGroup k H'))}
  (i : StackLine.Iso (L'.tensor (R.tensor R)) (L.pullback (bunHopfMap X p)))
  {χ : RatioFamily.{u, u + 1} L} {χ' : RatioFamily.{u, u + 1} L'} {hχ : IsDetRatio χ}
  {hχ' : IsDetRatio χ'} (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hM : leftFibrations (nerveMap (HeckeChain.toBase χ' hχ')))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hL' : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H') (X := X))))
  (hF : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  (hF' : IsCoCartesianFibration (globalAutomorphicFamily.proj χ' hχ'))
  (z : RepresentationsAlone hχ S) (z' : RepresentationsAlone hχ' S')
  -- a character
  {W : FDComod.{u, u} k H'} (hW : Module.finrank k W = 1) {ξ : Λ}
  (hW' : FDComod.weightSpace P'.torus W ξ = ⊤) {l : Module.Dual ℤ Λ →+ ℤ}
  (hl : ∀ ν : Module.Dual ℤ Λ, ν ξ = -l ν)
  -- highest parts
  {ψ : A →ₐc[k] AddMonoidAlgebra k ℤ} {j : A →ₐc[k] A'} (D : HighestPart ψ j)
  (hψ : ((AddMonoidAlgebra.mapDomainBialgHom k l).comp Pd'.torus).comp j = ψ)
  {G : _} (hR : IsRealisation η' G)
  {V' : (levelRepresentations ψ).FullSubcategoryᵒᵖ ⥤ sheafColours BM}
  (hV' : AreDual (D.functor ⋙ hR.sheaves) V')
  {V : (levelRepresentations ψ).FullSubcategoryᵒᵖ ⥤ sheafColours BG} {E : sheafColours (point k)}
  -- colours
  [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {K : SheafColours (indexFunctor (representationFamily.proj X BG)) (colourPullbacks hm)
    (labelledSpreads X BG) (firstLabels X BG) (secondLabels X BG)}
  (hK : K = (representationReading X BG hm).sheafColours rfl)
  {K' : SheafColours (indexFunctor (representationFamily.proj X BM)) (colourPullbacks hm)
    (labelledSpreads X BM) (firstLabels X BM) (secondLabels X BM)}
  (hK' : K' = (representationReading X BM hm).sheafColours rfl)

include hH hH' hA' hdual' hp hη' hW hW' hl D hψ hV' hK hK' in
/-- **Comparisons of words of one degree** are determined where all labels are equal. -/
theorem eq_of_commutes_total [V.Braided] [V'.Braided]
    {a b : LabelWord x (levelRepresentations ψ).FullSubcategory} {w : ℤ}
    (ha : HasDegree a w) (hb : HasDegree b w) (r : Fin (b.length + 1) → Fin (a.length + 1))
    {c₀ : ColourComparison (z'.readings (sourceSatakeReadings i hS'.1 hG hM hL' hF'))
      (z.readings (inducedSatakeReadings i hS hG hM hL hF))
        ((colours K' V').obj (op (a : Paths (LabelWord x _))))
        ((coloursWith V K E).obj (op (a : Paths (LabelWord x _))))}
    (h₀ : c₀.IsIsoLosing hG hM W w)
    {c d : ColourComparison (z'.readings (sourceSatakeReadings i hS'.1 hG hM hL' hF'))
      (z.readings (inducedSatakeReadings i hS hG hM hL hF))
        ((K'.colour ((forgetMarks 0).obj (a.labelSet 0))).obj
          (b.valuesAt V' fun j => entryValue X BM ⟨r j⟩))
        ((coloursWith V K E).obj (op (a : Paths (LabelWord x _))))} {S₁ t₁}
    (ht₁ : (indexFunctor (representationFamily.proj X BM)).IsStronglyCocartesian
      (NewLabels.colour.map a.allLabels) t₁)
    {e : ColourComparison _ _ S₁ _} (hc : c.Commutes e t₁ (a.toTotalWith V K E))
    (hd : d.Commutes e t₁ (a.toTotalWith V K E)) : c = d :=
  of_power (x := x) hA' hη' D hψ hR hV' a.length fun hB hf hR₀ hδ h =>
    (h hb r).elim fun _ hU => hU.2.elim fun iU => (h ha id).elim fun _ hU' => hU'.2.elim fun iU' =>
      eq_of_commutes_power hH hH' hA' hdual' hp hη' hS hS' i hG hM hL hL' hF hF' z z' hW hW' hl
        hB hf hR₀ hδ hU.1 hU'.1 hK hK' iU iU' h₀ ht₁ (a.isStronglyCocartesian_toTotalWith V K E)
          hc hd

end MainEquivalence.LabelWord

end
