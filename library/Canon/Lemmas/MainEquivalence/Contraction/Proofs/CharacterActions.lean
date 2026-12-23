import Canon.Lemmas.MainEquivalence.Contraction.Proofs.RestrictedFunctors
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ValueDegrees
import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.FixedPointValues
import Canon.Lemmas.MainEquivalence.Truncation.Proofs.OverOpenParts

/-!
# Characters of the dual group at a point of the curve

Representations of the dual group on which its torus acts by one character `ν` shift the degrees of
bundles by `ν`, so that they act on the crystals on open parts of the stack of bundles.

## Main results

* `SatakeTheory.MainEquivalence.exists_actionAtPoint_comp_iso`: the action from one open part to
  another.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory ClassicalLanglands DerivedGeometry LanglandsStatement SSet
open MonoidalCategory SatakeTheory.CoarseFunctor Simplicial
open DerivedGeometry.ClassicalPrestack (restrictPointsι)
open DerivedGeometry.Prestack (SheafClasses pullbackClass sheafClass)
open LanglandsTheory.RanTuples (Labels)
open _root_.MainEquivalence (HasBorelDegree HasWeightsLE ofBorelDegree)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [Algebra.FinitePresentation k H] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {BG : Prestack k}
  {η : classifyingPoints k Hd ⟶ BG.obj} {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  [ConnectedSpace (PrimeSpectrum H)] [ConnectedSpace (PrimeSpectrum Hd)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (hG : HopfAlgebra.IsReductive k H) {P : HopfAlgebra.Pinning k H Λ}
  (hGd : HopfAlgebra.IsReductive k Hd) {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}
  (hdual : P.IsDual Pd) (hη : IsClassifyingStack k Hd η)
  (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {hS' : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S} {hl : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {b : (Prestack.QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶
      halfTwistedProd L (pointsStack X (Labels.{u} 0))}
  (hb : IsColourValue hS' hl b)

include hG hGd hdual hη hS hb

/-- **Characters at a point of the curve descend to open parts**: let `U'` contain the bundles of
degree `d + ν` as soon as a bundle in `U` has the degree `d`.  Then the action of the character `ν`
of the dual group takes crystals on `U'` to crystals on `U`. -/
theorem exists_actionAtPoint_comp_iso {V : FDComod.{u, u} k Hd} {v : SheafClasses BG}
    (hv : IsRepresentationClass η (degreeZero V) v)
    {O : (Prestack.QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
    (hO : sheafClass O = pullbackClass (Tori.entryValue X BG ⟨0⟩) v) {ν : Module.Dual ℤ Λ}
    (hν : ∀ l : Module.Dual ℤ Λ →+ ℤ, HasWeightsLE
      ((AddMonoidAlgebra.mapDomainBialgHom k l).comp Pd.torus) (l ν) V.toComod)
    (x : Labels.{u} 0 → (testScheme (.of k k) ⟶ X))
    {U U' : ObjectProperty (bunStack X (hopfGroup k H)).obj}
    (hU : (bunStack X (hopfGroup k H)).IsOpenPart U)
    (hU' : (bunStack X (hopfGroup k H)).IsOpenPart U')
    (h : ∀ W : BunPoint X (hopfGroup k H), Function.Bijective (algebraMap k W.algebra) → U W →
      ∃ d : Module.Dual ℤ Λ, HasBorelDegree P.toBorelTorus W d.toAddMonoidHom ∧
        ofBorelDegree P.toBorelTorus {d + ν} ≤ U') :
    ∃ R, Nonempty (StableHomotopy.map (isStableCategory_halfTwisted L)
        (isStableCategory_halfTwisted L) (actionAtPoint b x O) ⋙
        pullHalfTwisted (restrictPointsι _ U hU.of_hom)
          (.refl (L.pullback (restrictPointsι _ U hU.of_hom))) ≅
      pullHalfTwisted (restrictPointsι _ U' hU'.of_hom)
        (.refl (L.pullback (restrictPointsι _ U' hU'.of_hom))) ⋙ R) := by
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_halfTwisted L) (hD := isStableCategory_halfTwisted L)
    (preservesSmallColimits_actionAtPoint x O hG hb)
  refine _root_.MainEquivalence.exists_comp_pullHalfTwisted_iso hU.of_hom hU'
    (fun a _ => exists_finiteType_squareRootGerbe hG L a) fun A hA => ?_
  have h₁ := zeroOver_pullback_iff (G := withConstant x (squareRootGerbe L)) |>.2 fun y hy =>
    zeroOver_valuesAlong_of_isOpenPart hG hGd hdual hη hS hb hv hO hU hU' (fun W hW hWU => by
      obtain ⟨d, hd, hd'⟩ := h W hW hWU
      refine ⟨d, hd, (_root_.MainEquivalence.ofBorelDegree_mono fun d' hd' => ?_).trans hd'⟩
      refine LinearMap.ext fun χ => ?_
      let l := (Module.Dual.eval ℤ Λ χ).toAddMonoidHom
      have h₁ : l d' ≤ l d + l ν := hd' l _ (hν l)
      have h₂ := hd' (-l) _ (hν (-l))
      simp only [AddMonoidHom.neg_apply] at h₂
      exact le_antisymm h₁ (by omega : l d + l ν ≤ l d')) hA y hy.1
  exact (Functor.congr_obj (map_actionAtPoint_ofHalfTwisted b O x) A).symm ▸ h₁

end SatakeTheory.MainEquivalence

end
