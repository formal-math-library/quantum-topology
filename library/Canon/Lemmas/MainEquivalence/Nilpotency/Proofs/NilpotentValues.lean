import Canon.Lemmas.MainEquivalence.Deformations.CoadjointDerivation
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.FullRepresentations
import Canon.Lemmas.MainEquivalence.Nilpotency.Proofs.CompactEndomorphisms
import Canon.Lemmas.MainEquivalence.Nilpotency.Proofs.PointOperators
import Canon.Lemmas.MainEquivalence.Nilpotency.Proofs.SupportOfSheaves
import Canon.Lemmas.SatakeTheory.CoarseFunctor.VacuumData

/-!
# Values of Langlands functors have nilpotent singular support

The universal derivation of representations at a point of the curve acts on the values of a
Langlands functor.  So a coherent value at a compact half-twisted crystal has nilpotent singular
support, if the functor is fully faithful on compact crystals.

## Main result

* `SatakeTheory.MainEquivalence.langlands_mem_supportedCoherent`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial SSet DerivedGeometry ClassicalLanglands
  LanglandsStatement DerivedGeometry.Prestack MonoidalCategory

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- **Coherent values at compact crystals have nilpotent singular support**, for a Langlands functor
that is fully faithful on compact half-twisted crystals. -/
theorem langlands_mem_supportedCoherent {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)]
    {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
    {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
    {L : StackLine (bunStack X (hopfGroup k H))}
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    {θ : X.left.Modules} (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
    (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
    (hG : HopfAlgebra.IsReductive k H) {P : HopfAlgebra.Pinning k H Λ}
    (hGd : HopfAlgebra.IsReductive k Hd) {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}
    (hdual : P.IsDual Pd) (hη : IsClassifyingStack k Hd η) (hL : IsDetLine L)
    (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
    {coeff : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
    (hcoeff : CoarseFunctor.IsVacuumCoefficient P θ coeff)
    {c : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
    (hc : SSet.PreservesSmallColimits.{u} c) (hc' : HasLanglandsLaws η S coeff c)
    (hff : ∀ {y : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) _⦋0⦌},
      IsCardinalCompact.{u} Cardinal.aleph0.{u} y →
        ∀ F : StableHomotopy (isStableCategory_halfTwisted L),
          Function.Bijective ((StableHomotopy.map (isStableCategory_halfTwisted L)
            (isStableCategory_qcoh (localSystems X BG)) c).map : (F ⟶ hoObj y) → _))
    {x : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) _⦋0⦌}
    (hx : IsCardinalCompact.{u} Cardinal.aleph0.{u} x)
    (h : c.app _ x ∈ (supportedCoherent (localSystems X BG) ⊤).obj _) :
    c.app _ x ∈ (supportedCoherent (localSystems X BG) (nilpotentSupport X Hd η)).obj _ := by
  have : Algebra.Smooth k Hd := hGd.1
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨w, hw⟩ := NaturalDerivation.exists_isUniversal (k := k) (A := Hd)
  obtain ⟨G, hG'⟩ := exists_isRealisation hη
  have := hG'.additive_sheaves
  have : hG'.sheaves.Full := full_repSheaves (hm := hm) hG'.isSymMon hG'.isEquivalence
  obtain ⟨z, F, ℓ, τ, χ, γ, hℓ, hz, hγ, hb⟩ := exists_universalOperators hθ hθω hG hGd hdual hη hL
    hS hcoeff hc hc' hG'.isRepresentationClass_sheaves hw
  obtain ⟨b, hb⟩ : ∃ b : (CoarseFunctor.toColours hm (localSystems X BG)).obj (hoObj (c.app _ x)) ⟶
      _ ⊗ pointCoefficients z ℓ ((ColourProduct.pointValues X hG'.sheaves).obj _),
        ContinuesDerivation hG'.sheaves w γ b := hb (hoObj x)
  exact mem_supportedCoherent_of_continuesDerivation hGd hη hG' hw hℓ hz hγ h hb fun U _ i =>
    exists_forall_colour_shift_eq_zero hG hGd hη hL hS hc hc' hG'.isRepresentationClass_sheaves hff
      hx z U i

end SatakeTheory.MainEquivalence

end
