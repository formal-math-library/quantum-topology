import Canon.Lemmas.MainEquivalence.Comparison.Proofs.CompactObjects
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.FactorCharts

/-!
# Langlands functors of composed coefficients

Let `κ` take half-twisted crystals for one group to those for another, and let it go with a map of
classifying stacks.  If a coefficient for the second group has a Langlands functor, then so has its
composition with `κ`, and the direct image takes the second functor to the first.  A left adjoint of
`κ` takes the object of the first functor to that of the second.

## Main results

* `SatakeTheory.MainEquivalence.LanglandsDatum.exists_compactFunctor_comp`: the Langlands functor.
* `SatakeTheory.MainEquivalence.LanglandsDatum.CompactFunctor.nonempty_object_iso`: its object.
-/

universe u

open CategoryTheory AlgebraicGeometry InfinityCat LanglandsStatement HopfAlgebra
  SatakeTheory.CoarseFunctor
open _root_.MainEquivalence (representationRestriction)

noncomputable section

namespace SatakeTheory.MainEquivalence.LanglandsDatum

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H Hd : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [CommRing Hd]
  [HopfAlgebra k Hd] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : Pinning k H Λ} {Pd : Pinning k Hd (Module.Dual ℤ Λ)}
  {H₁ Hd₁ : Type u} [CommRing H₁] [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [CommRing Hd₁]
  [HopfAlgebra k Hd₁] {Λ₁ : Type u} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁] [Module.Finite ℤ Λ₁]
  {P₁ : Pinning k H₁ Λ₁} {Pd₁ : Pinning k Hd₁ (Module.Dual ℤ Λ₁)} {D : LanglandsDatum X P Pd}
  {D₁ : LanglandsDatum X P₁ Pd₁} {q : D.BG ⟶ D₁.BG} {R : D.Sheaves ⥤ D₁.Sheaves}
  (adj : hoPull (localSystemsMap X q) ⊣ R)

include adj

/-- **The object of a composed coefficient** comes from the left adjoint. -/
theorem CompactFunctor.nonempty_object_iso {C : D.CompactFunctor} {C₁ : D₁.CompactFunctor}
    {K : D.Crystals ⥤ D₁.Crystals} (i : K ⋙ C₁.functor ≅ C.functor ⋙ R)
    {l : D₁.Crystals ⥤ D.Crystals} (a : l ⊣ K) : Nonempty (C.object ≅ l.obj C₁.object) :=
  ⟨C.e.mapIso (eqToIso (hoPull_obj_unitObject (localSystemsMap X q)).symm) ≪≫
    ((((adj.comp C.adj).ofNatIsoRight i.symm).leftAdjointUniq (C₁.adj.comp a)).app D₁.unit)⟩

variable [ConnectedSpace (PrimeSpectrum H)] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] [ConnectedSpace (PrimeSpectrum H₁)]
  [Algebra.FiniteType k Hd₁] [ConnectedSpace (PrimeSpectrum Hd₁)] (hG : IsReductive k H)
  (hGd : IsReductive k Hd) (hG₁ : IsReductive k H₁) (hGd₁ : IsReductive k Hd₁)

include hG hGd hG₁ hGd₁

/-- **The Langlands functor of a composed coefficient.** -/
theorem exists_compactFunctor_comp {κ : (halfTwisted D.L : SSet.{u + 1}) ⟶ halfTwisted D₁.L}
    (hκ : CarriesColours (representationRestriction X q ≫ D.S) D₁.S κ) (C₁ : D₁.CompactFunctor)
    (h : IsCompactlyCorepresented (κ ≫ C₁.coeff)) :
    ∃ C : D.CompactFunctor, C.coeff = κ ≫ C₁.coeff ∧
      Nonempty (StableHomotopy.map _ _ κ ⋙ C₁.functor ≅ C.functor ⋙ R) := by
  obtain ⟨c, hc, hc'⟩ := exists_hasLanglandsLaws hG hGd D.isClassifyingStack D.isDetLine
    D.isSatakeMap h
  have := isRightAdjoint_map_of_hasLanglandsLaws hG hGd D.isClassifyingStack D.isSatakeMap h hc'
    hc
  exact ⟨⟨κ ≫ C₁.coeff, c, _, h, hc, hc', Adjunction.ofIsRightAdjoint _⟩, rfl,
    nonempty_iso_comp_directImage hG₁ hG hGd₁ D₁.isClassifyingStack D₁.isSatakeMap D.isSatakeMap
      C₁.isCompactlyCorepresented C₁.hasLanglandsLaws hκ (areNaturallyEquivalent_refl _) hGd
      D.isClassifyingStack h hc' adj⟩

end SatakeTheory.MainEquivalence.LanglandsDatum

end
