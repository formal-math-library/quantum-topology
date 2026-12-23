import Canon.Lemmas.SatakeTheory.Tori.Proofs.FamilyOfTorus
import Canon.Lemmas.SatakeTheory.Tori.Proofs.ScalarsAsColours
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Automorphic.Proofs.ScalarMap

/-!
# Langlands functors from embeddings in the sections of colours

The family over the sources of a Satake map and the spectral family of a reductive group are
embedded in the sections of colours.  If the image of the first lies in that of the second and the
maps that are compatible with the embeddings keep colimits and take the coefficient to global
sections, then there is a Langlands functor that preserves colimits.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4 and 1.6.

## Main results

* `SatakeTheory.CoarseFunctor.exists_hasLanglandsLawsFor_of_embeddings`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory InfinityCat DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral LanglandsTheory HopfAlgebra DerivedGeometry.Prestack SatakeTheory.Tori

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ S))
    (nerveEquiv.symm (PlainOperator.moduleObject 0))}
  (hi : i ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S =
    globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι)

include hi in
/-- **Half-twisted crystals on the bundles are the colours of the module without labels.** -/
theorem isEquivalence_of_fromBunSheaves (hG : HopfAlgebra.IsReductive k H)
    (hS : S ≫ automorphicFamily.proj k H X = representationFamily.proj X BG) :
    InfinityCat.IsEquivalence i := by
  obtain ⟨-, hglobal⟩ := leftFibrations_chains (X := X) hG
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : InnerFibration (globalProjection χ hχ) :=
    innerFibration_proj_of_leftFibration _ _
      (leftFibrations_globalOperations χ hχ (hglobal L χ hχ))
      (isCoCartesianFibration_moduleFamilyProj k) (hasPartitionExtensions_moduleFamilyProj k)
  obtain ⟨a, ha⟩ := exists_plainFibre_iso (QA := satakeFamily.proj hχ S) moduleVertex_eq
  have h : InfinityCat.IsEquivalence (i ≫ a.hom) := isEquivalence_moduleVertex_lift hS (by
    rw [Category.assoc, reassoc_of% ha]
    exact hi)
  have := h.2.1
  have := quasicategory_of_iso a.symm
  exact .of_comp_right (isEquivalence_of_isIso a.hom) h

include hi in
/-- **A Langlands functor from embeddings in the sections of colours.** -/
theorem exists_hasLanglandsLawsFor_of_embeddings (hG : HopfAlgebra.IsReductive k H)
    (hη : IsClassifyingStack k Hd η) (hLS : (localSystems X BG).IsPerfectArtinStack)
    (hS : IsSatakeMap P Pd η S)
    {j : (QCoh (localSystems X BG) : SSet.{u + 1}) ⟶ fibre (plainProj (spectralFamily.proj X BG))
      (nerveEquiv.symm (PlainOperator.moduleObject 0))} (hje : InfinityCat.IsEquivalence j)
    (hj : j ≫ (fibre _ _).ι ≫ pullback.fst _ _ = spectralFamily.fromSheaves X BG ≫ (fibre _ _).ι)
    -- the embeddings in the sections of colours
    (YA : ColourEmbedding (plainProj (satakeFamily.proj hχ S)) (representationFamily.proj X BG)
      (pullback.fst _ _ ≫ pullback.snd _ S))
    (YB : ColourEmbedding (plainProj (spectralFamily.proj X BG)) (representationFamily.proj X BG)
      (pullback.fst _ _ ≫ spectralFamily.keepColours X BG))
    (hYA : ∀ e, IsCoCartesianEdge (plainProj (satakeFamily.proj hχ S)) e →
      IsCoCartesianEdge (SectionFamily.proj _ _) (YA.map.app _ e))
    (hYB : ∀ e, IsCoCartesianEdge (plainProj (spectralFamily.proj X BG)) e →
      IsCoCartesianEdge (SectionFamily.proj _ _) (YB.map.app _ e))
    (hff : ∀ s, InfinityCat.IsFullyFaithful (InfinityCat.fibreMap YB.map YB.map_proj s))
    (him : ∀ x, YA.map.app _ x ∈ fibrewiseImage (SectionFamily.proj _ _) YB.map)
    (hcolim : ∀ (Φ : plainPart (satakeFamily.proj hχ S) ⟶ plainPart (spectralFamily.proj X BG))
      (hΦ : Φ ≫ plainProj (spectralFamily.proj X BG) = plainProj (satakeFamily.proj hχ S)),
      (∀ e, IsCoCartesianEdge (plainProj (satakeFamily.proj hχ S)) e →
        IsCoCartesianEdge (plainProj (spectralFamily.proj X BG)) (Φ.app _ e)) →
        AreNaturallyEquivalentOver (SectionFamily.proj _ _) (Φ ≫ YB.map) YA.map →
          ∀ s, SSet.PreservesSmallColimits.{u} (InfinityCat.fibreMap Φ hΦ s))
    {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
    (hc : ∀ (Φ : plainPart (satakeFamily.proj hχ S) ⟶ plainPart (spectralFamily.proj X BG))
      (hΦ : Φ ≫ plainProj (spectralFamily.proj X BG) = plainProj (satakeFamily.proj hχ S)),
      AreNaturallyEquivalentOver (SectionFamily.proj _ _) (Φ ≫ YB.map) YA.map →
      (∀ e, IsCoCartesianEdge (plainProj (satakeFamily.proj hχ S)) e →
        IsCoCartesianEdge (plainProj (spectralFamily.proj X BG)) (Φ.app _ e)) →
      (∀ s, SSet.PreservesSmallColimits.{u} (InfinityCat.fibreMap Φ hΦ s)) →
      ∀ c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG),
        AreNaturallyEquivalent (i ≫ InfinityCat.fibreMap Φ hΦ _) (c ≫ j) →
        IsRightAdjointOn (underlyingPullback (toPoint (localSystems X BG))) c coeff) :
    ∃ c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG),
      SSet.PreservesSmallColimits.{u} c ∧ HasLanglandsLawsFor η S hχ coeff c := by
  have hie := isEquivalence_of_fromBunSheaves hi hG hS.1.choose
  obtain ⟨m, hm⟩ := exists_movesScalars (χ := χ) (hχ := hχ) hG
  obtain ⟨ε, σ, hσ, τ, hτ, hα, hβ⟩ := exists_scalarMaps hG hS.1 hS.2.1 hm hi
  obtain ⟨Φ, hq, hΦe, hΦ, hsc, hcol, h⟩ := exists_familyMap_of_orbits
    (Q := fun c => SSet.PreservesSmallColimits.{u} c ∧
      IsRightAdjointOn (underlyingPullback (toPoint (localSystems X BG))) c coeff)
    hG hS YA YB hYA hYB hff him hcolim hi ε hσ hτ hα hβ hje hj fun Φ hΦ hΦY hΦc hΦl c hc₀ => by
      refine ⟨?_, hc Φ hΦ hΦY hΦc hΦl c hc₀⟩
      have := hie.1
      have := hie.2.1
      obtain ⟨hQ, hF, g, hg, hg'⟩ := hje
      have := hQ
      have := hF
      have hgj : InfinityCat.IsEquivalence g := ⟨hF, hQ, j, hg'.symm, hg.symm⟩
      have h₁ := (hc₀.comp_right g).trans ((Category.assoc c j g).symm ▸ hg.symm.comp_left c)
      rw [Category.comp_id] at h₁
      exact (FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent h₁).1
        (PresentableObj.preservesSmallColimits_comp (PresentableObj.preservesSmallColimits_comp
          hie.preservesSmallColimits (hΦl _)) hgj.preservesSmallColimits)
  obtain ⟨e, he⟩ := exists_lift_of_isIso_fibreMap rfl
    (isIso_fibreMap_moduleVertex (hχ := hχ) hS.1.choose)
    (globalAutomorphicFamily.fromBunSheaves χ hχ)
  obtain ⟨c, hce, hcl, hcs⟩ := h e he
  exact ⟨c, hcl, hasLanglandsLawsFor_of_familyMap hG hη hLS hS hq hΦe hΦ hsc hcol he hce hcs⟩

end SatakeTheory.CoarseFunctor

end
