import Canon.Lemmas.MainEquivalence.Atlas.Proofs.VacuumArrow
import Canon.Lemmas.MainEquivalence.Vacuum.Proofs.DetectedMaps

/-!
# The vacuum object on an atlas of the bundles of constant type

The left adjoint of a Langlands functor takes the structure sheaf to the vacuum object.  Its maps to
half-twisted crystals are maps on a free atlas of the bundles of constant type.

## Main result

* `SatakeTheory.MainEquivalence.exists_vacuumArrow`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial DerivedGeometry LanglandsStatement
  ClassicalLanglands DerivedGeometry.Prestack
open LanglandsSpectral TensorProduct MainEquivalence SatakeTheory.CoarseFunctor
open LanglandsTheory.BunPicard (inducedFunctor)
open BunUnipotent (IsFreeExtension)

namespace SatakeTheory.MainEquivalence

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  (hGd : HopfAlgebra.IsReductive k Hd) (hη : IsClassifyingStack k Hd η)
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
  {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
  (hc : SSet.PreservesSmallColimits.{u} c) (hc' : HasLanglandsLaws η S coeff c)
  {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
    StableHomotopy (isStableCategory_halfTwisted L)}
  (adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L)
    (isStableCategory_qcoh (localSystems X BG)) c)
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.Pinning k H Λ} {F : SchemeTorsor P.toBorelTorus.torusGroup X}
  -- the data of the vacuum coefficient
  {M : ModuleCat.{u} k} [Module.Invertible k M]
  (i₀ : StackLine.Iso ((StackLine.constant (bunUnipotentStack P.toBorelTorus X F) M).tensor
    (StackLine.constant (bunUnipotentStack P.toBorelTorus X F) M))
      (L.pullback (bunUnipotentToBunGroup P.toBorelTorus X F)))
  {χ : (bunUnipotentStack P.toBorelTorus X F).toBasedCategory ⥤ᵇ
      (ClassicalPrestack.affineLine k).toBasedCategory}
  {E : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌} {δ : ℤ}
  (hE : IsExponentialCrystal E)
  (hcoeff : IsTwistedCohomology ((halfTwisted L).ι ≫ Prestack.underlyingPullback
    (ClassicalPrestack.deRhamMap (rootSection (bunUnipotentToBunGroup P.toBorelTorus X F) i₀)))
      ((Prestack.underlyingPullback (ClassicalPrestack.deRhamMap χ)).app _ E) (2 * δ) coeff)
  -- an atlas of the bundles of constant type, and roots
  {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.toBorelTorus.borel}
  (hinj : Function.Injective P.toBorelTorus.productHom)
  (hr : ∀ f, P.toBorelTorus.productHom (r f) = f ⊗ₜ[k] 1)
  {R : BunPoint X P.toBorelTorus.borelGroup ⥤ (squareRootGerbe L).obj}
  (i : R ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X P.toBorelTorus.borelInclusion)
  {b : BundlesOfType X (groupMap r) (constantType F)}
  (hb : IsFreeAtlas (BundlesOfType.toAlgebra X (groupMap r) (constantType F)) b)
  {n : ℕ} {x : Fin n → b.right.algebra} (hx : IsFreeExtension b.hom.map x)
  [Algebra.Smooth k ((squareRootGerbe L).p.obj (R.obj b.right))]

include hG hGd hη hE hcoeff hc hc' adj hb hx in
/-- **The vacuum object on an atlas of the bundles of constant type**: its maps to half-twisted
crystals are maps, on the atlas, from the dual of the exponential. -/
theorem exists_vacuumArrow :
    ∃ (E₀ : sheafColours (affineBase ((squareRootGerbe L).p.obj (R.obj b.right))).deRham)
      (_ : ExactPairing (shiftedExponential E ((i.inv.app b.right).map (lineValue χ
        ((constantTypeFunctor hinj hr F).obj b))) (2 * δ)) E₀)
      (w : E₀ ⟶ (colourPullback (ClassicalPrestack.deRhamMap
        (pointsTo (Z := squareRootGerbe L) (R.obj b.right)))).obj ((toSheafColours _).obj
          ((ofHalfTwisted L).obj (e.obj (unitObject (localSystems X BG)))))),
      ∀ N : StableHomotopy (isStableCategory_halfTwisted L), Function.Bijective
        fun φ : (toSheafColours _).obj ((ofHalfTwisted L).obj
            (e.obj (unitObject (localSystems X BG)))) ⟶
              (toSheafColours _).obj ((ofHalfTwisted L).obj N) =>
          w ≫ (colourPullback (ClassicalPrestack.deRhamMap
            (pointsTo (Z := squareRootGerbe L) (R.obj b.right)))).map φ := by
  obtain ⟨φ, hφ⟩ := exists_vacuumObject_equiv hGd hη hc hc' adj hG i₀ hE hcoeff hinj hr i hb hx
  exact exists_arrow_of_coefficient hE _ (fun N => (φ N).toEquiv) hφ

end SatakeTheory.MainEquivalence

end
