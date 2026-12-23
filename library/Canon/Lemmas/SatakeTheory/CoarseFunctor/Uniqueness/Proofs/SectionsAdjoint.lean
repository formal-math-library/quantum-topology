import Canon.Lemmas.LanglandsTheory.Sections.FromComplexes
import Canon.Lemmas.LanglandsTheory.Sections.ModuleFibre
import Canon.Lemmas.LanglandsTheory.Sections.Proofs.BaseChange
import Canon.Lemmas.LanglandsTheory.SpectralFibre.FromSheaves
import Canon.Lemmas.LanglandsSpectral.CF.GlobalSections

/-!
# The coefficient of a functor to sheaves on local systems

A map of families that underlies a functor to sheaves on the stack of local systems and has the
sections clause for a coefficient makes this coefficient the global sections of the values of the
functor.

## Main results

* `SatakeTheory.CoarseFunctor.isRightAdjointOn_of_sections`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory InfinityCat DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral LanglandsTheory DerivedGeometry.Prestack

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {BG : Prestack k}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
  {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}

/-- **The sections clause makes the coefficient the global sections** of the values of the functor,
for a perfect stack of local systems. -/
theorem isRightAdjointOn_of_sections (hLS : (localSystems X BG).IsPerfectArtinStack)
    {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    {Φ : satakeFamily hχ S ⟶ spectralFamily X BG}
    (hΦ : Φ ≫ spectralFamily.proj X BG = satakeFamily.proj hχ S)
    {e : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (satakeFamily.proj hχ S) moduleVertex}
    (hc : AreNaturallyEquivalent (e ≫ InfinityCat.fibreMap Φ hΦ moduleVertex)
      (c ≫ spectralFamily.fromSheaves X BG))
    (hs : HasSections (pointFamily.proj k) (pointFamily.toLocalSystems X BG)
      (spectralFamily.keepScalars X BG) (satakeFamily.proj hχ S)
      (pullback.fst _ _ ≫ globalAutomorphicFamily.keepScalars χ hχ) Φ e
      (pointFamily.fromComplexes k) coeff) :
    IsRightAdjointOn (underlyingPullback (toPoint (localSystems X BG))) c coeff := by
  have := quasicategory_dgAlgebra k
  obtain ⟨⟨G, ⟨adj⟩⟩, -⟩ := exists_globalSections (isCoCartesianFamily_moduleFamilyProj k) hLS
  have heB := SpectralFibre.isEquivalence_fromSheaves X BG
  refine isRightAdjointOn_of_hasSections hΦ (pointFamily.toLocalSystems_proj X BG) hs hc
    (Sections.isEquivalence_fromComplexes k) heB adj ?_
  have := heB.2.1
  change AreNaturallyEquivalent (underlyingPullback (toPoint (localSystems X BG)) ≫
    spectralFamily.fromSheaves X BG) _
  rw [← fromComplexes_toLocalSystems]
  exact areNaturallyEquivalent_refl _

end SatakeTheory.CoarseFunctor

end
