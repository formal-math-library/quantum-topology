import Canon.Lemmas.MainEquivalence.Nilpotency.Proofs.CentralDerivations
import Canon.Lemmas.MainEquivalence.Nilpotency.Proofs.PointDerivations

/-!
# Operators of the universal derivation at a point of the curve

The universal derivation of the representations of the dual group is the sum of two others: one that
reaches the commutators of the Lie algebra, and one that reaches its centre.  At a point of the
curve both have Gysin operators on the integrals of products of representations, and operators on
the values of the Langlands functor continue them.  So the same holds for the universal derivation.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.MainEquivalence.exists_universalOperators`
-/

universe u

open CategoryTheory AlgebraicGeometry SSet InfinityCat DerivedGeometry ClassicalLanglands
  LanglandsStatement LanglandsTheory LanglandsSpectral DerivedGeometry.Prestack MonoidalCategory
  SatakeTheory.Tori

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] additiveColours

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {θ : X.left.Modules} (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
  (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
  (hG : HopfAlgebra.IsReductive k H) {P : HopfAlgebra.Pinning k H Λ}
  (hGd : HopfAlgebra.IsReductive k Hd) {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}
  (hdual : P.IsDual Pd) (hη : IsClassifyingStack k Hd η) (hL : IsDetLine L)
  (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
  {coeff : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
  (hcoeff : CoarseFunctor.IsVacuumCoefficient P θ coeff)
  {c : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (localSystems X BG)}
  (hc : SSet.PreservesSmallColimits.{u} c) (hc' : HasLanglandsLaws η S coeff c)
  {V : FDComod.{u, u} k Hd ⥤ sheafColours BG} [V.Braided] [V.Additive] [V.Full]
  (hV : ∀ U, IsRepresentationClass η (SatakeTheory.degreeZero U) (toSkeleton (V.obj U)))

include hθ hθω hG hGd hdual hη hL hS hcoeff hc hc' hV

/-- **Operators of the universal derivation** at a point of the curve are continued by operators on
the values of the Langlands functor. -/
theorem exists_universalOperators
    {w : NaturalDerivation (𝟭 (FDComod.{u, u} k Hd)) (HopfAlgebra.coadjointComodule k Hd)}
    (hw : w.IsUniversal) :
    ∃ (z : point k ⟶ tuplesDeRham X PUnit.{u + 1}) (G : sheafColours (tuplesDeRham X PUnit.{u + 1}))
      (ℓ : sheafColours (point k)) (τ : 𝟙_ _ ⟶ G) (χ : G ⟶ (constantColour _).obj ℓ)
      (γ : (ColourProduct.pointValues X V).obj (HopfAlgebra.coadjointComodule k Hd) ⟶
        (colourPullback (forgetTuple X BG PUnit)).obj (pointCoefficients z ℓ _)),
      Nonempty (ℓ ≅ (toColours _).obj ((hoObj (structureSheaf (point k)) :
        StableHomotopy (isStableCategory_qcoh (point k)))⟦(2 : ℤ)⟧)) ∧
      IsPointClass z τ χ ∧ IsPointGysin z τ χ γ ∧
        ∀ F : StableHomotopy (isStableCategory_halfTwisted L),
          ∃ b, ContinuesDerivation V w γ (M := (toColours _).obj
            ((StableHomotopy.map (isStableCategory_halfTwisted L)
              (isStableCategory_qcoh (localSystems X BG)) c).obj F)) b := by
  have := hGd.isSemisimple_comod
  obtain ⟨z, G, ℓ, τ, χ, Q₁, w₁, γ₁, hℓ, hz, hγ₁, hw₁, h₁⟩ := exists_continuesDerivation hθ hθω hG
    hGd hdual hη hL hS hcoeff hc hc' hV
  obtain ⟨Q₂, w₂, γ₂, hγ₂, hw₂, h₂⟩ := exists_continuesDerivation_centre hGd hη hV hℓ hz
  obtain ⟨r₁, r₂, hr⟩ := hw.exists_add_eq hGd hw₁ hw₂
  obtain ⟨γ, hγ⟩ := hz.exists_isPointGysin ((ColourProduct.pointValues X V).obj
    (HopfAlgebra.coadjointComodule k Hd))
  refine ⟨z, G, ℓ, τ, χ, γ, hℓ, hz, hγ, fun F => ?_⟩
  obtain ⟨b₁, hb₁⟩ := h₁ F
  obtain ⟨b₂, hb₂⟩ := h₂ ((toColours _).obj ((StableHomotopy.map (isStableCategory_halfTwisted L)
    (isStableCategory_qcoh (localSystems X BG)) c).obj F))
  exact hb₁.exists_add hz hr hγ hγ₁ hγ₂ hb₂

end SatakeTheory.MainEquivalence

end
