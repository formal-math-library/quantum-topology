import Canon.Lemmas.MainEquivalence.TStructure.Proofs.BoundedAbove
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.CompactBounds
import Canon.Lemmas.MainEquivalence.TStructure.RightExact
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.RepresentationBound
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.LanglandsAtPoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.LanglandsLeftAdjoint
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.RationalPoints

/-!
# Langlands functors are right exact up to a shift

Let a Langlands functor kill the part of positive degrees of the values of the representations at
the points of the curve at the half-twisted crystals of degrees at most zero.  Then it raises the
degrees of all half-twisted crystals by a bounded number.

## Main results

* `SatakeTheory.MainEquivalence.exists_forall_le_of_hasLanglandsLaws`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits DerivedGeometry DerivedGeometry.Prestack
  InfinityCat LanglandsStatement SSet ClassicalLanglands LanglandsTheory LanglandsSpectral
  SatakeTheory.CoarseFunctor SatakeTheory.ModuleFibre SatakeTheory.Tori Triangulated MonoidalCategory
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] uniqueLabels

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}

/-- **Langlands functors are right exact up to one shift** if they kill the part of positive degrees
of the values of representations at objects of degrees at most zero. -/
theorem exists_forall_le_of_hasLanglandsLaws (hG : HopfAlgebra.IsReductive k H)
    (hGd : HopfAlgebra.IsReductive k Hd) (hη : IsClassifyingStack k Hd η) (hL : IsDetLine L)
    (hS : IsSatakeMap P Pd η S) {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
    (hcoeff : IsCompactlyCorepresented coeff)
    {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
    (hc' : SSet.PreservesSmallColimits.{u} c) (hc : HasLanglandsLaws η S coeff c)
    {T : TStructure (StableHomotopy (isStableCategory_qcoh (localSystems X BG)))}
    (hT : ∀ E, T.le 0 E ↔ E.as.as ∈ connectiveSheaves (localSystems X BG))
    {t : TStructure (StableHomotopy (isStableCategory_halfTwisted L))}
    (ht : IsReadOn t fun w => ofHalfTwisted L ⋙ chartHomology w)
    (hex : ∀ {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
      {hG' : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
      {b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
        (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))},
      IsColourValue hS.1 hG' b → ∀ p (O : RepresentationSheaf X η) F, t.le 0 F →
        IsZero ((StableHomotopy.map (isStableCategory_halfTwisted L)
          (isStableCategory_qcoh (localSystems X BG)) c).obj ((t.truncGT 0).obj
            ((StableHomotopy.map _ _ (actionAtPoint b p O.1)).obj F)))) :
    ∃ n : ℤ, ∀ F, t.le 0 F → T.le n ((StableHomotopy.map (isStableCategory_halfTwisted L)
      (isStableCategory_qcoh (localSystems X BG)) c).obj F) := by
  let R := StableHomotopy.map (isStableCategory_halfTwisted L)
    (isStableCategory_qcoh (localSystems X BG)) c
  have : Algebra.Smooth k Hd := hGd.1
  have : R.IsRightAdjoint := isRightAdjoint_map_of_hasLanglandsLaws hG hGd hη hS hcoeff hc hc'
  obtain ⟨χ, hχ, h⟩ := exists_map_actionAtPoint_iso hG hGd hη hS hc
  obtain ⟨hlocal, hglobal⟩ := leftFibrations_chains (X := X) hG
  obtain ⟨b, hb⟩ := exists_isColourValue hS.1 (hglobal L χ hχ) hlocal
    (Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ) 0
  choose z p hz hp using exists_withConstant_entryPoint (X := X) (ι := Labels.{u} 0)
  choose O hO using fun w => exists_sheafClass_eq
    (pullbackClass (entryValue X BG (⟨0⟩ : Labels.{u} 0)) w)
  have := (isStableCategory_halfTwisted L).quasicategory
  have : Quasicategory (QCoh (localSystems X BG) : SSet.{u + 1}) :=
    (isStableCategory_qcoh (localSystems X BG)).quasicategory
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_halfTwisted L)
    (hD := isStableCategory_qcoh (localSystems X BG)) hc'
  have := FurtherTheory.StableHomotopy.hasCoproducts (hC := isStableCategory_halfTwisted L)
    (isCocomplete_halfTwisted L)
  have := FurtherTheory.StableHomotopy.hasCoproducts
    (hC := isStableCategory_qcoh (localSystems X BG)) (isCocomplete_qcoh _)
  have : ∀ J : Type u, PreservesColimitsOfShape (Discrete J) R :=
    DiscreteDiagram.preservesCoproducts.{u, u + 1} _ (isCocomplete_halfTwisted L) fun S hS =>
      (preservesSmallColimits_iff _).1 hc' _ fun _ => hS
  let adj := CategoryTheory.Adjunction.ofIsRightAdjoint R
  refine T.exists_forall_le_of_truncGT t adj (P := factorsFiniteSums.{u} _)
    (J := fun _ => {w : SheafClasses BG // ∃ V : FDComod.{u, u} k Hd,
      IsRepresentationClass η (degreeZero V) w})
    (Φ := fun x w => StableHomotopy.map _ _ (actionAtPoint b (p x) (O w.1)))
    (W := fun x w => tensorClass (pullbackClass (evaluationAt x BG) w.1)) (fun K hK => ?_)
    (fun x w F => ?_) (fun x w F => ?_) fun M hM => exists_le_of_evaluations hGd hη hT
      fun x K hK => ?_
  · obtain ⟨a, ha⟩ := exists_forall_hom_eq_zero hG hL ht
      (Triangulated.factorsFiniteSums_obj adj hK)
    exact ⟨-a, fun N hN => ha N (.inl hN)⟩
  · have h' := h hb (hp x _) (hO w.1) F
    rwa [hz] at h'
  · obtain ⟨V, hV⟩ := w.2
    exact hex hb (p x) ⟨O w.1, V, w.1, hV, hO w.1⟩ F
  · obtain ⟨b, hb⟩ := hM x K hK
    exact ⟨b, fun V w hw => hb ⟨w, V, hw⟩⟩

end SatakeTheory.MainEquivalence

end
