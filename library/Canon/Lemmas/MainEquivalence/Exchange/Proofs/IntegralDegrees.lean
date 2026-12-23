import Canon.Lemmas.LanglandsTheory.DetRatio.Exists
import Canon.Lemmas.MainEquivalence.CasselmanShalika.DualRepresentations
import Canon.Lemmas.MainEquivalence.Exchange.Proofs.CarriedColours
import Canon.Lemmas.MainEquivalence.Exchange.Proofs.KilledIntegrals
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ValueDegrees
import Canon.Lemmas.MainEquivalence.Kernels.Products
import Canon.Lemmas.MainEquivalence.ParabolicComodules.Weights
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.EmbeddedExtension

/-!
# Colours change the degrees of a carrier by weights

A representation of the dual group acts on half-twisted crystals on the stack of bundles at a moving
point.  It changes the degrees of the reductions of bundles to the Borel subgroup by its weights.
So do the integrals of its values over the curve, and products with a colour under the left adjoint
of a Langlands functor.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.MainEquivalence.zeroOver_of_isColourIntegralOf`: where integrals vanish.
* `SatakeTheory.MainEquivalence.isCarriedOver_colour`: the degrees of products with a colour.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement LanglandsTheory LanglandsSpectral ClassicalLanglands
  SatakeTheory.CoarseFunctor SatakeTheory.Tori _root_.MainEquivalence MonoidalCategory
open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.OneLabel (ZeroOver)

/-- The weights of a dual representation are the negatives of the weights. -/
theorem MainEquivalence.HasWeightsLE.neg {k A Z : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
    [AddCommGroup Z] {φ : A →ₐc[k] AddMonoidAlgebra k Z} {V V' : FDComod.{u, u} k A}
    [ExactPairing V V'] {l : Z →+ ℤ} {w : ℤ}
    (h : HasWeightsLE ((AddMonoidAlgebra.mapDomainBialgHom k l).comp φ) w V.toComod) :
    HasWeightsLE ((AddMonoidAlgebra.mapDomainBialgHom k (-l)).comp φ) w V'.toComod := by
  have : ExactPairing V' V := BraidedCategory.exactPairing_swap V V'
  refine hasWeightsLE_comp_iff.2 fun χ hχ => by_contra fun hne => ?_
  refine FDComod.weightSpace_neg_ne_bot φ (V := V') (V' := V) hne (hasWeightsLE_comp_iff.1 h _ ?_)
  rwa [map_neg]

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {BG : Prestack k}
  {η : classifyingPoints k Hd ⟶ BG.obj} {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  [ConnectedSpace (PrimeSpectrum H)] [ConnectedSpace (PrimeSpectrum Hd)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (hG : HopfAlgebra.IsReductive k H) {P : HopfAlgebra.Pinning k H Λ}
  (hGd : HopfAlgebra.IsReductive k Hd) {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}
  (hdual : P.IsDual Pd) (hη : IsClassifyingStack k Hd η)
  (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}

variable {hG' : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {a : (Prestack.QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶
      halfTwistedProd L (pointsStack X (Labels.{u} 0))}
  (ha : IsColourValue hS.1 hG' a) {D D' : Set (Module.Dual ℤ Λ)}

include hG hGd hdual hη hS

include ha in
/-- **Where integrals over the curve vanish**: the degrees change by weights. -/
theorem zeroOver_of_isColourIntegralOf {V : FDComod.{u, u} k Hd}
    (hD : ∀ d ∈ D, ∀ d' : Module.Dual ℤ Λ, (∀ (l : Module.Dual ℤ Λ →+ ℤ) (w : ℤ),
      HasWeightsLE ((AddMonoidAlgebra.mapDomainBialgHom k l).comp Pd.torus) w V.toComod →
        l d' ≤ l d + w) → d' ∈ D') {T T' : HoHalfTwisted L} (h : IsColourIntegralOf η a V T T')
    (hT : ZeroOver {y | ofBorelDegree P.toBorelTorus D' (SquareRootPoint.point y)}
      ((ofHalfTwisted L).obj T)) :
    ZeroOver {y | ofBorelDegree P.toBorelTorus D (SquareRootPoint.point y)}
      ((ofHalfTwisted L).obj T') := by
  have := Algebra.FinitePresentation.of_finiteType.1 ‹Algebra.FiniteType k H›
  obtain ⟨v, N, O, ζ, hv, hO, hζ⟩ := h
  obtain ⟨ζ', hζ'⟩ := exists_isUniversalArrowTo_bundlePart hζ
  have hU {y y' : (squareRootGerbe L).obj} (f : y ⟶ y')
      (hy : ofBorelDegree P.toBorelTorus D (SquareRootPoint.point y)) :
      ofBorelDegree P.toBorelTorus D (SquareRootPoint.point y') := by
    obtain ⟨E₀, d, hd, hE₀, hP, ⟨i⟩⟩ := hy
    exact ⟨E₀, d, hd, hE₀, hP, ⟨i ≫ f.point⟩⟩
  refine _root_.MainEquivalence.zeroOver_of_isUniversalArrowTo
    (CoarseFunctor.isUniversallyLeftAdjointable_bundlePart X _ _) (hO := hU) ?_ hζ'
  obtain ⟨O₁, hO₁⟩ := exists_sheafClass_eq (pullbackClass (entryValue X BG (⟨0⟩ : Labels.{u} 0)) v)
  have h := sheafClass_valuesAlong hG (hS := hS) ha (O := O₁) (O' := O) (N := N)
    (hO.trans (congrArg _ hO₁.symm)) T
  rw [ofHalfTwistedProd_map₂_obj]
  exact zeroOver_of_sheafClass_eq_mul (fun f => hU (BasedFunctor.toFunctor _ |>.map f))
    (h.trans (mul_comm _ _)) (zeroOver_valuesAlong hG hGd hdual hη hS ha
      hv hO₁ hD hT)

/-- **Products with a colour** of one label change the degrees of a carrier by weights of the
representation. -/
theorem isCarriedOver_colour (hL : IsDetLine L)
    {coeff : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
    {c : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
    (hc : SSet.PreservesSmallColimits.{u} c) (hc' : HasLanglandsLaws η S coeff c)
    {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤ HoHalfTwisted L}
    (adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L)
      (isStableCategory_qcoh (localSystems X BG)) c)
    {V : FDComod.{u, u} k Hd} {v : SheafClasses BG} (hv : IsRepresentationClass η (degreeZero V) v)
    {N : StableHomotopy (isStableCategory_qcoh (tuplesDeRham X (Labels.{u} 0)))}
    {E : (QCoh (localSystems X BG) : SSet.{u + 1}) _⦋0⦌}
    (hE : IsColour (universalMap X BG) (fun _ : Labels.{u} 0 => v) N (hoObj E))
    (hD : ∀ d ∈ D, ∀ d' : Module.Dual ℤ Λ, (∀ (l : Module.Dual ℤ Λ →+ ℤ) (w : ℤ),
      HasWeightsLE ((AddMonoidAlgebra.mapDomainBialgHom k l).comp Pd.torus) w V.toComod →
        l d ≤ l d' + w) → d' ∈ D')
    {M : StableHomotopy (isStableCategory_qcoh (localSystems X BG))}
    (hM : IsCarriedOver (ofBorelDegree P.toBorelTorus D) (e.obj M)) :
    IsCarriedOver (ofBorelDegree P.toBorelTorus D')
      (e.obj ((hoTensor (sheafClass E)).obj M)) := by
  obtain ⟨χ, hχ⟩ := exists_isDetRatio.{u, u + 1} hG hL
  obtain ⟨hlocal, hglobal⟩ := LanglandsTheory.leftFibrations_chains (X := X) hG
  obtain ⟨a, ha⟩ := exists_isColourValue hS.1 (hglobal L χ hχ) hlocal
    (Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ) 0
  refine isCarriedOver_hoTensor_colour hG hGd hη hL hS ha hc hc' adj hv hE
    (fun V' ⟨_⟩ T T' h hT => zeroOver_of_isColourIntegralOf hG hGd hdual hη hS ha
      (fun d hd d' hd' => hD d hd d' fun l w hw => ?_) h hT) hM
  have h := hd' (-l) w hw.neg
  simp only [AddMonoidHom.neg_apply] at h
  omega

end SatakeTheory.MainEquivalence

end
