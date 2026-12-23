import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ExchangedIntegrals
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.ColourIntegrals
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.SkyscraperArrows

/-!
# Hecke actions at a point and integrals of colours

The action of a colour at a point of the curve is the integral of its product with the skyscraper
sheaf at the point.  So it commutes with integrals of all colours.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4.

## Main results

* `SatakeTheory.MainEquivalence.exists_isColourIntegral_actionAtPoint`: actions as integrals.
* `SatakeTheory.MainEquivalence.IsColourIntegral.action`: they commute with integrals.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat LanglandsStatement SSet ClassicalLanglands LanglandsTheory LanglandsSpectral
  SatakeTheory.ModuleFibre SatakeTheory.Tori SatakeTheory.CoarseFunctor
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (QCoh isStableCategory_qcoh sheafClass pullbackClass toPoint
  exists_sheafClass_eq pullbackClass_sheafClass pullbackClass_pullbackClass)
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Isomorphisms

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} {L : StackLine (bunStack X (hopfGroup k H))}
  {BG : Prestack k} {m : ℕ}

/-- Integrals of values of colours depend on crystals up to isomorphism. -/
theorem IsColourIntegral.of_iso {b : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⊗
      (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels m))}
    {O : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}
    {F F' T T' : HoHalfTwisted L} (h : IsColourIntegral b O F T) (i : F' ≅ F) (j : T ≅ T') :
    IsColourIntegral b O F' T' := by
  obtain ⟨ξ, h⟩ := h
  exact ⟨_, (Functor.IsUniversalArrowTo.precomp_iff (CategoryTheory.Functor.map _ i.hom) _).2
    ((Functor.IsUniversalArrowTo.postcomp_iff j.hom ξ).2 h)⟩

end Isomorphisms

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {hG' : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))}

/-- **Actions of colours at a point are integrals** of their products with a skyscraper sheaf. -/
theorem exists_isColourIntegral_actionAtPoint (hG : HopfAlgebra.IsReductive k H)
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
      (automorphicFamily.proj k H X) S} (hI : IsIdentityOnTuples S) (hb : IsColourValue hS hG' b)
    (x : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X))
    (O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌) :
    ∃ O', ∀ F : HoHalfTwisted L,
      IsColourIntegral b O' F ((StableHomotopy.map _ _ (actionAtPoint b x O)).obj F) := by
  have hL := (leftFibrations_chains (X := X) hG).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ
  have hs := withConstant_comp_bundlePart x (squareRootGerbe L)
  have hs' := withConstant_comp_tuplePart x (squareRootGerbe L)
  obtain ⟨d, hd⟩ := exists_skyscraperClass X (constantTuplePoint x)
  obtain ⟨O', hO'⟩ := exists_sheafClass_eq (pullbackClass (spreadProj X BG _) d * sheafClass O)
  refine ⟨O', fun F => ?_⟩
  obtain ⟨F, rfl⟩ : ∃ F₀ : (halfTwisted L : SSet.{u + 1}) _⦋0⦌, hoObj F₀ = F :=
    SSet.Truncated.HomotopyCategory.mk_surjective F
  let F' := (actionAtPoint b x O).app _ F
  have hF' : sheafClass F'.1 = pullbackClass (deRhamMap (withConstant x (squareRootGerbe L)))
      (sheafClass (b.app _ (O, F)).1) := by
    rw [pullbackClass_sheafClass, ← atConstant_val, ← const_app_zero O F]
    rfl
  have hV := hb.sheafClass_skyscraper hI hL hA hs hs' (fun sq => mul_pullbackClass_eq (hd sq)) hO'
    hF'
  let N := (Prestack.underlyingPullback (bundlePart X _ (Labels.{u} 0))).app _ F'.1
  have hN : sheafClass N = pullbackClass (bundlePart X _ _) (sheafClass F'.1) :=
    (pullbackClass_sheafClass _ _).symm
  obtain ⟨u, hu⟩ := hd (isPullback_slice (isIso_lift_bundlePart X (squareRootGerbe L) _) hs hs')
    (M := F'.1) (N := N) (N' := (b.app _ (O', F)).1) (by
      rw [hN, pullbackClass_pullbackClass, hs, pullbackClass_sheafClass,
        Prestack.underlyingPullback_id]
      rfl) (hV.trans (by rw [hN]))
  obtain ⟨v, hv⟩ := exists_isUniversalArrowTo_hoAtConstant L x hu
  exact exists_isUniversalArrowTo_section (eqToIso (hoHalfTwistedFst_comp_hoAtConstant L x)) hv

variable {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : HopfAlgebra.BorelTorus k H Λ}
  {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)} {η : classifyingPoints k Hd ⟶ BG.obj}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}

/-- **The actions of representations at a point commute with integrals of colours.** -/
theorem IsColourIntegral.action (hG : HopfAlgebra.IsReductive k H)
    (hη : IsClassifyingStack k Hd η) (hS : IsSatakeMap P Pd η S) (hb : IsColourValue hS.1 hG' b)
    (x : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X)) (V : RepresentationSheaf X η)
    {O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌} {F T : HoHalfTwisted L}
    (h : IsColourIntegral b O F T) :
    IsColourIntegral b O ((representationActions η b x V).obj F)
      ((representationActions η b x V).obj T) := by
  have hL := (leftFibrations_chains (X := X) hG).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ
  have hU := isUnitalAt_satakeFamily_of_actsAsProjection hχ hG' hL hA hS.1
    (fun n v hv => exists_equiv_unitColour_of_trivial hη n v hv)
    (HeckeUnit.actsAsProjection_satakeFamily_unitColour_of_isSatakeMap hG hS hχ hG' hL hA)
  obtain ⟨O', hO'⟩ := exists_isColourIntegral_actionAtPoint hG hS.2.1 hb x V.1
  obtain ⟨T', η', -, hη'⟩ := exists_colourIntegral hG hb
  obtain ⟨i⟩ := hb.nonempty_iso_integral_comp hG hS.2.1 hU hη' hb (hη' (hoObj O'))
  let M := StableHomotopy.map₂ (isStableCategory_qcoh _) (isStableCategory_halfTwisted L)
    (isStableCategory_halfTwisted L) T'
  let A : HoHalfTwisted L ⥤ HoHalfTwisted L := M.obj (hoObj O)
  let J : HoHalfTwisted L ⥤ HoHalfTwisted L := M.obj (hoObj O')
  let c : A ⋙ J ≅ J ⋙ A := i.app (hoObj O)
  have hA (F : HoHalfTwisted L) : IsColourIntegral b O F (A.obj F) := ⟨_, hη' (hoObj O) F⟩
  have hJ (F : HoHalfTwisted L) : IsColourIntegral b O' F (J.obj F) := ⟨_, hη' (hoObj O') F⟩
  obtain ⟨j⟩ := h.nonempty_iso (hA F)
  obtain ⟨v⟩ := (hO' F).nonempty_iso (hJ F)
  obtain ⟨w⟩ := (hO' T).nonempty_iso (hJ T)
  exact (hA _).of_iso (Iso.refl _) (A.mapIso v ≪≫ (c.app F).symm ≪≫ J.mapIso j.symm ≪≫ w.symm)

end SatakeTheory.MainEquivalence

end
