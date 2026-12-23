import Canon.Lemmas.MainEquivalence.Reducible.Proofs.PureLeviWords
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordProducts

/-!
# Values at products of highest parts

Let `M` be the Levi subgroup of a maximal parabolic subgroup of the dual group of `G`, and `e` the
left adjoint of a Langlands functor of `G`.  The values of `e` at the direct images of products of
highest parts are those of a Langlands functor of `M`.

## Main results

* `SatakeTheory.MainEquivalence.exists_agreeOnProducts`
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral ClassicalLanglands MonoidalCategory _root_.MainEquivalence

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] {BG : Prestack k}
  {η : classifyingPoints k Hd ⟶ BG.obj} {L : StackLine (bunStack X (hopfGroup k H))}
  (hG : HopfAlgebra.IsReductive k H) {P : HopfAlgebra.Pinning k H Λ}
  (hGd : HopfAlgebra.IsReductive k Hd) {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}
  (hdual : P.IsDual Pd) (hη : IsClassifyingStack k Hd η)
  {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
    StableHomotopy (isStableCategory_halfTwisted L)} (he : IsLanglandsAdjoint P Pd η e)
  {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
  {l : Module.Dual ℤ Λ →+ ℤ} {π : Hd →ₐc[k] A} {ι : A →ₐc[k] B} {ρ : B →ₐc[k] A}
  {ζ : B →ₐc[k] AddMonoidAlgebra k ℤ} (hD : IsLeviDatum Pd.torus l π ι ρ ζ)
  {BM : Prestack k} {ηM : classifyingPoints k B ⟶ BM.obj} (hηM : IsClassifyingStack k B ηM)
  (D : ParabolicStack π ι ρ η ηM) (x : point k ⟶ schemeDeRham X)

include hG hGd hdual hη he hD hηM

/-- **Values at products of highest parts** are those of a Langlands functor of the Levi
subgroup. -/
theorem exists_agreeOnProducts (hM : HasSmallerInvertibleUnits X P.toBorelTorus.simpleRoots.ncard)
    (hlr : Pd.toBorelTorus.radicalCoroots l = l) {α : Module.Dual ℤ Λ}
    (hα : α ∈ Pd.toBorelTorus.simpleRoots) (h₀ : 0 < l α)
    (h : ∀ β ∈ Pd.toBorelTorus.simpleRoots, β ≠ α → l β = 0)
    (hE : D.HasEdges X x ζ (unitBijective e)) {A' : Type u} [CommRing A'] [HopfAlgebra k A']
    {π' : Hd →ₐc[k] A'} {ι' : A' →ₐc[k] B} {ρ' : B →ₐc[k] A'} {ζ' : B →ₐc[k] AddMonoidAlgebra k ℤ}
    (hD' : IsLeviDatum Pd.torus (-l) π' ι' ρ' ζ') (hι : ι'.comp π' = ι.comp π)
    (D' : ParabolicStack π' ι' ρ' η ηM) (hE' : D'.HasEdges X x ζ' (unitBijective e)) :
    -- the Levi subgroup of `G` and its Langlands functor
    ∃ (H' : Type u) (_ : CommRing H') (_ : HopfAlgebra k H') (_ : Algebra.FiniteType k H')
      (_ : ConnectedSpace (PrimeSpectrum H')) (P' : HopfAlgebra.Pinning k H' Λ)
      (Pd' : HopfAlgebra.Pinning k B (Module.Dual ℤ Λ))
      (L' : StackLine (bunStack X (hopfGroup k H')))
      (e' : StableHomotopy (isStableCategory_qcoh (localSystems X BM)) ⥤
        StableHomotopy (isStableCategory_halfTwisted L')),
      HopfAlgebra.IsReductive k H' ∧ P'.IsDual Pd' ∧
        P'.simpleRoots.ncard < P.simpleRoots.ncard ∧ IsLanglandsAdjoint P' Pd' ηM e' ∧
    -- a family of local systems, and a highest part that moves
    ∀ {S : Prestack k} (_ : IsPerfectArtinStack S) {σ : S ⟶ localSystems X BM}
      (D₀ : HighestPart ((AddMonoidAlgebra.mapDomainBialgHom k l).comp Pd.torus) (ι.comp π)) {W : _}
      {W' : FDComod k B} {G : _} (hG : IsRealisation ηM G)
      {C : sheafColours (prod (localSystems X BM) S)}
      {η : (colourPullback (familyValue (prod.fst _ _))).obj (hG.sheaves.obj (D₀.functor.obj W)) ⊗
        (colourPullback (familyValue (prod.snd _ _ ≫ σ))).obj (hG.sheaves.obj W') ⟶
          (colourPullback (prod.fst _ (schemeDeRham X))).obj C}
      (_ : (colourPullback (prod.fst _ (schemeDeRham X))).IsUniversalArrowTo η)
      {R₁ R₂ : _} (_ : inverseImage (prod.fst (localSystems X BM) S) ⊣ R₁)
      (_ : inverseImage (localSystemsMap X (D.ofLevi ≫ D.toWhole)) ⊣ R₂) (i : ℤ),
      AgreeOnProducts (insertLabel x η) (ofSheafColours _ ⋙ R₁ ⋙ R₂ ⋙ vacuumValues e i)
        (ofSheafColours _ ⋙ R₁ ⋙ vacuumValues e' i) := by
  obtain ⟨H', _, _, _, _, P', Pd', L', e', hH', hdual', hn, he', hP⟩ := exists_agreeOnPureWords hG
    hGd hdual hη hD hηM D x he hlr hα h₀ h hE
  exact ⟨H', _, _, ‹_›, ‹_›, P', Pd', L', e', hH', hdual', hn, he', fun hS _ D₀ _ _ _ hG' _ _ hη'
    _ _ a₁ a₂ i => (agreeOnWords_of_pureLabels hGd hη he hD hηM D x hM hE hD' hι D' hE' hH' hdual'
      hn he' D₀ hG' a₂ (hP D₀ hG' a₂ i)).agreeOnProducts hS hη' a₁⟩

end SatakeTheory.MainEquivalence
