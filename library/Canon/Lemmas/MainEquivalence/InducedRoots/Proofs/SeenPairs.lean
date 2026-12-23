import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.JoinedLosses
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.LosingImages

/-!
# Chains over embedded parts of the induced pairs

Let `M → G` be an integral map of reductive groups.  The chains for `M` and for `G` with chosen
images, with a lift of a part to an embedded part of the induced pairs, are seen at fields: crystals
on them are zero if they vanish at all points over fields.

## Main results

* `MainEquivalence.isEmbeddedPart_fiberProductMap`: fibre products over an embedded part.
* `MainEquivalence.isSeenAtFields_firstPart`, `MainEquivalence.isSeenAtFields_secondPart`: the
  chains of both groups.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra DerivedGeometry
  LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke SatakeTheory
  SatakeTheory.HeckeKernel SatakeTheory.ModuleFibre SatakeTheory.Tori SatakeTheory.MainEquivalence
  SatakeTheory.CoarseFunctor
open DerivedGeometry.ClassicalPrestack (fiberProduct fiberProductSnd fiberProductMap
  restrictPointsι)

namespace MainEquivalence

/-- **Fibre products over an embedded part of the base** are an embedded part. -/
theorem isEmbeddedPart_fiberProductMap {k : Type u} [Field k] [CharZero k]
    {W V Q : ClassicalPrestack k} {b : W.toBasedCategory ⥤ᵇ V.toBasedCategory}
    {h : Q.toBasedCategory ⥤ᵇ V.toBasedCategory} {T : ObjectProperty Q.obj}
    {hT : ∀ {x y : Q.obj}, (x ⟶ y) → T x → T y} (hι : IsEmbeddedPart (restrictPointsι Q T hT)) :
    IsEmbeddedPart (fiberProductMap b h (restrictPointsι Q T hT)) :=
  hι.of_square (isPointEquivalence_pairLift_of_bijective (b := fiberProductSnd b h)
    (c := fiberProductMap b h (restrictPointsι Q T hT)) (y := restrictPointsι Q T hT)
    (p := fiberProductSnd b ((restrictPointsι Q T hT).comp h)) (𝟙 _)
    (bijective_fiberProductMap_restrictPointsι b h)
    (fun _ _ => ⟨fun _ _ e => T.hom_ext e, fun m => ⟨T.homMk m, rfl⟩⟩) fun x =>
      ⟨⟨x.fst.fst, ⟨x.fst.snd, hT x.iso.inv x.snd.property⟩, x.fst.iso, x.fst.isHomLift⟩,
        𝟙 x.fst, IsHomLift.id rfl⟩)

variable {k H₁ H₂ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H₁]
  [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [ConnectedSpace (PrimeSpectrum H₁)] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] [ConnectedSpace (PrimeSpectrum H₂)]
  {φ : H₂ →ₐc[k] H₁} {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L R : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  (i : StackLine.Iso (L.tensor (R.tensor R)) (L₂.pullback (bunHopfMap X φ)))
  (hφ : IsIntegralHom (isogenyHom φ).left) (hH₁ : IsReductive k H₁) (hH₂ : IsReductive k H₂)
  {χ : RatioFamily.{u, u + 1} L₂} {hχ : IsDetRatio χ} {χ' : RatioFamily.{u, u + 1} L}
  {hχ' : IsDetRatio χ'} (hG : SSet.leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hM : SSet.leftFibrations (nerveMap (HeckeChain.toBase χ' hχ')))

include hφ hH₁ hH₂

/-- **Chains of the first group over an embedded part of the induced pairs** are seen at fields. -/
theorem isSeenAtFields_firstPart {ρ σ : ModuleOperation.{u + 1}} (o : ρ ⟶ σ)
    {T : ObjectProperty (imagedPairs i hG hM σ).obj}
    {hT : ∀ {x y : (imagedPairs i hG hM σ).obj}, (x ⟶ y) → T x → T y}
    (h : IsEmbeddedPart (restrictPointsι _ T hT)) :
    IsSeenAtFields (fiberProduct (imagedPart hM o)
      ((restrictPointsι _ T hT).comp (imagedFirst i hG hM σ))) :=
  have h₁ := isEmbeddedPart_fiberProductMap (b := imagedPart hM o) (h := imagedFirst i hG hM σ) h
  ((isSeenAtFields_rootedCurveFibre i hφ hH₁ hH₂ ρ).of_isPointEquivalence
    (isPointEquivalence_firstChain i o hG hM)).of_bijective_map h₁.1 h₁.2

variable {Y Y' Z : HeckeActionOperad.{u + 1}} {f : Y ⟶ Z} {g : Y' ⟶ Z}
  {o : mapOperation f ⟶ mapOperation g} (ho : o.post = 𝟙 Z)

include ho

/-- **Chains on the curve with a lift of a part** are seen at fields. -/
theorem isSeenAtFields_curveLifts : IsSeenAtFields (curveLifts i o) :=
  have h := isEmbeddedPart_laterCurveLifts o
    (isEmbeddedPart_toCurveLifts_toLastPart i hφ hH₁ hH₂ (mapOperation g))
  .of_bijective_map h.1
    (comp_toLastPart ho ▸ isSeenAtFields_curveLifts_toLastPart i hH₁ hH₂ (mapOperation f)) h.2

/-- **Chains of the second group over an embedded part of the induced pairs** are seen at fields. -/
theorem isSeenAtFields_secondPart {T : ObjectProperty (imagedPairs i hG hM (mapOperation g)).obj}
    {hT : ∀ {x y : (imagedPairs i hG hM (mapOperation g)).obj}, (x ⟶ y) → T x → T y}
    (h : IsEmbeddedPart (restrictPointsι _ T hT)) :
    IsSeenAtFields (fiberProduct (imagedPart hG o)
      ((restrictPointsι _ T hT).comp (imagedSecond i hG hM (mapOperation g)))) := by
  have h₁ := isEmbeddedPart_fiberProductMap (b := imagedPart hG o)
    (h := imagedSecond i hG hM (mapOperation g)) h
  obtain ⟨Ψ, hΨ, -⟩ := exists_inducedLifts i o hG hM
  exact ((isSeenAtFields_curveLifts i hφ hH₁ hH₂ ho).of_isPointEquivalence hΨ).of_bijective_map
    h₁.1 h₁.2

end MainEquivalence

end
