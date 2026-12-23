import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.CurveAdjoints
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.EmbeddedSquares

/-!
# Chains with a lift of a part, and their last parts

Let an integral map of reductive groups be given.  Chains of modifications on the curve for the
second group, with a lift of a part to the first one, have a lift of their last part.  They are an
embedded part of the chains with such a lift, and contain the chains for the first group as an
embedded part.

## Main definitions and results

* `MainEquivalence.laterCurveLifts`: a lift of a part gives one of a part of it.
* `MainEquivalence.isEmbeddedPart_toCurveLifts`: the chains for the first group are an embedded part
  of those for the second one with a lift of a part.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra DerivedGeometry
  LanglandsStatement LanglandsSpectral LanglandsTheory.Hecke SatakeTheory.ModuleFibre SatakeTheory.Tori
open SatakeTheory.MainEquivalence (isogenyHom)

namespace MainEquivalence

/-- **A part after which no colours act** has the last part of the whole. -/
theorem comp_toLastPart {Y Y' Z : HeckeActionOperad.{u + 1}} {f : Y ⟶ Z} {g : Y' ⟶ Z}
    {o : mapOperation f ⟶ mapOperation g} (ho : o.post = 𝟙 Z) :
    o ≫ toLastPart (mapOperation g) = toLastPart (mapOperation f) :=
  InfinityCat.Operation.Hom.ext ((congrArg (o.pre ≫ ·) ((Category.comp_id g).symm.trans
    (congrArg (g ≫ ·) ho.symm))).trans o.fac) ((Category.id_comp _).trans ho)

section Later

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L₁ : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  (i : StackLine.Iso L₁ (L₂.pullback (bunHopfMap X φ))) {ρ σ τ : ModuleOperation.{u + 1}}
  (o : ρ ⟶ σ) (o' : σ ⟶ τ)

/-- **A lift of a part** gives one of a part of it. -/
def laterCurveLifts : (curveLifts i o).toBasedCategory ⥤ᵇ (curveLifts i (o ≫ o')).toBasedCategory :=
  mapFiberProduct (a := BasedFunctor.id _) (b := rootedCurveTransport L₁ o')
    (PointArrows.transportComp (rootedCurveBase_exists_lift L₂)
      (rootedCurveBase_existsUnique_factor L₂) o o').hom (curveTransportAlong i o').inv

/-- It is compatible with the maps of the chains for the first group. -/
def toLaterCurveLifts :
    toCurveLifts i (o ≫ o') ⟶ (toCurveLifts i o).comp (laterCurveLifts i o o') :=
  pairLiftMapped (PointArrows.transportComp (rootedCurveBase_exists_lift L₁)
    (rootedCurveBase_existsUnique_factor L₁) o o').inv fun a =>
      (congrArg (_ ≫ ·) (PointArrows.transportAlong_comp (rootedCurveBase_exists_lift L₁)
        (rootedCurveBase_existsUnique_factor L₁) (rootedCurveBase_exists_lift L₂)
        (rootedCurveBase_existsUnique_factor L₂) o o' (rootedGlobalFunctor X i) rfl a)).trans
          ((transportCompIso (rootedCurveBase L₂) (rootedCurveBase_exists_lift L₂)
            (rootedCurveBase_existsUnique_factor L₂) o o').hom_inv_id_app_assoc _ _)

variable {i o'}

/-- **The chains with a lift of a part** are an embedded part of those with a lift of a part of
it. -/
theorem isEmbeddedPart_laterCurveLifts [CharZero k] (h : IsEmbeddedPart (toCurveLifts i o')) :
    IsEmbeddedPart (laterCurveLifts i o o') :=
  isEmbeddedPart_mapFiberProduct h

end Later

variable {k H₁ H₂ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H₁]
  [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [ConnectedSpace (PrimeSpectrum H₁)] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] [ConnectedSpace (PrimeSpectrum H₂)]
  {φ : H₂ →ₐc[k] H₁} {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L₁ : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  (i : StackLine.Iso L₁ (L₂.pullback (bunHopfMap X φ)))
  (hφ : IsIntegralHom (isogenyHom φ).left) (hH₁ : IsReductive k H₁) (hH₂ : IsReductive k H₂)

include hφ hH₁ hH₂

/-- The chains for the first group are an embedded part of those with a lift of the last part. -/
theorem isEmbeddedPart_toCurveLifts_toLastPart (ρ : ModuleOperation.{u + 1}) :
    IsEmbeddedPart (toCurveLifts i (toLastPart ρ)) :=
  have := hH₁.1
  ⟨bijective_toCurveLifts_map_of_isIntegralHom i hφ,
    isUniversallyLeftAdjointable_toCurveLifts_of_isIntegralHom i hφ hH₁ hH₂⟩

/-- **The chains for the first group are an embedded part** of those for the second one with a lift
of a part. -/
theorem isEmbeddedPart_toCurveLifts {Y Y' Z : HeckeActionOperad.{u + 1}} {f : Y ⟶ Z} {g : Y' ⟶ Z}
    {o : mapOperation f ⟶ mapOperation g} (ho : o.post = 𝟙 Z) :
    IsEmbeddedPart (toCurveLifts i o) :=
  have h := isEmbeddedPart_toCurveLifts_toLastPart i hφ hH₁ hH₂
  (isEmbeddedPart_laterCurveLifts o (h (mapOperation g))).of_comp
    (IsEmbeddedPart.congr (comp_toLastPart ho ▸ h (mapOperation f)) (toLaterCurveLifts i o _))

end MainEquivalence
