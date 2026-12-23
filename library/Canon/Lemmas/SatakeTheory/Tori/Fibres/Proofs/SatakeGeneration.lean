import Canon.Lemmas.LanglandsTheory.Hecke.Unit.SatakeDetection
import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.SourceColours
import Canon.Lemmas.SatakeTheory.Tori.Fibres.CrystalColour
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.ExteriorGenerators
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.ExteriorTensors
import Canon.Lemmas.SatakeTheory.Tori.Orbit.ActionOrbit
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.FamilyMap

/-!
# Generators of the family over the sources of a Satake map

The objects over the module with labels are generated under colimits by those that base colours make
from objects without labels: these are the exterior products of half-twisted crystals on the bundles
with crystals on the tuples of points.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.

## Main results

* `SatakeTheory.Tori.generatesUnderColimits_satakeFamily`: the family over the sources of a Satake
  map.
* `SatakeTheory.Tori.generatesUnderColimits_plainPart`: its part without scalars.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory Limits
  DerivedGeometry LanglandsStatement InfinityCat LanglandsTheory ClassicalLanglands AlgebraicGeometry
  HopfAlgebra
open LanglandsSpectral (isCoCartesianFibration_representationFamily)

namespace SatakeTheory

namespace ModuleFibre

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S) (hI : IsIdentityOnTuples S)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ)) {n : ℕ}

include hI in
/-- The source map keeps crystals on powers of the curve. -/
theorem crystalColour_source :
    (crystalColour X BG n ≫ fibreMap S hS.choose (nerveEquiv.symm (baseColour.{u + 1} n))) ≫
      (fibre _ _).ι ≫ (automorphicFamily k H X).ι =
        crystalTuples X n ≫ automorphicPullback H X := by
  have h₁ : fibreMap S hS.choose (nerveEquiv.symm (baseColour.{u + 1} n)) ≫ (fibre _ _).ι =
    (fibre _ _).ι ≫ S := Subcomplex.lift_ι _ _
  rw [Category.assoc, reassoc_of% h₁, ← hI]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (crystalColour_ι X BG n)).trans
    (Category.assoc _ _ _))

include hA in
/-- Transport along a map of labels is the pullback. -/
theorem carries_comp_labelPullback {a b : ℕ}
    (f : HeckeActionOperad.moduleObject.{u + 1} a ⟶ HeckeActionOperad.moduleObject b)
    {K : SSet.{u + 1}}
    (M : K ⟶ (halfTwistedProd L (pointsStack X (ULift.{u} (Fin a))) : SSet.{u + 1})) :
    Carries (globalAutomorphicFamily.proj χ hχ) f (M ≫ crystalsToFibre hG a)
      ((M ≫ labelPullback L f.label) ≫ crystalsToFibre hG b) :=
  carries_crystalsToFibre hG hA f ((congrArg (AreNaturallyEquivalent _)
    ((Category.assoc _ _ _).trans (congrArg (M ≫ ·) (labelPullback_ι L _)))).mpr
      (areNaturallyEquivalent_refl _))

include hS hG hL hA

/-- Crystals on a power of the curve beside crystals without labels, over the sources. -/
theorem exists_coloured_source {K : SSet.{u + 1}}
    (V : K ⟶ (Prestack.QCoh (tuplesDeRham X (ULift.{u} (Fin (n + 1)))) : SSet.{u + 1}))
    (M : K ⟶ (halfTwistedProd L (pointsStack X (ULift.{u} (Fin 0))) : SSet.{u + 1})) :
    ∃ m y z, Carries (satakeFamily.proj hχ S)
        (relabelModule (⟨FinPtd.of 0, Fin.elim0⟩ : FactorisationOperad.{u + 1})
          (Fin.elim0 : Fin 0 → Fin (n + 1))) m y ∧
      Carries (satakeFamily.proj hχ S) (forgetColours (baseColour n) (n + 1)) z y ∧
      IsColoured χ hχ (V ≫ crystalColour X BG n ≫ fibreMap S hS.choose _)
        ((M ≫ labelPullback L Fin.elim0) ≫ crystalsToFibre hG (n + 1))
        (z ≫ forgetSource hχ S _) := by
  have hq := isCoCartesianFibration_satakeFamily hχ hS hG hL hA
  have := hA.1
  have hfst := isCoCartesianEdge_fst_satakeFamily hS hG hL hA
  obtain ⟨m, hm⟩ : ∃ m, m ≫ forgetSource hχ S _ = M ≫ crystalsToFibre hG 0 := by
    obtain ⟨e, -, he⟩ := exists_isEquivalence_comp_eq (f := forgetSource hχ S _)
      (isIso_fibreMap_of_card_eq_zero hS.choose rfl) (isEquivalence_crystalsToFibre hG 0)
    exact ⟨M ≫ e, (Category.assoc _ _ _).trans (congrArg (M ≫ ·) he)⟩
  obtain ⟨y, hy⟩ := exists_carries hq
    (relabelModule (⟨FinPtd.of 0, Fin.elim0⟩ : FactorisationOperad.{u + 1})
          (Fin.elim0 : Fin 0 → Fin (n + 1))) m
  obtain ⟨z, hz⟩ := exists_isPair (satakeFamily_colours_proj hχ hS) hq
    (isCoCartesianFibration_representationFamily X BG).1
    (identifiesFibre_satakeFamily hχ hS hG hL hA
      (identifiesFibre_forgetColours hG hL hA (baseColour n) (n + 1))) (V ≫ crystalColour X BG n) y
  refine ⟨m, y, z, hy, hz.2, ?_, (hz.2.map rfl hfst).of_target ((hy.map rfl hfst).unique hA
    ((congrArg (Carries _ _ · _) hm).mpr (carries_comp_labelPullback hG hA _ M)))⟩
  have e := hz.1.comp_right (fibreMap S hS.choose _)
  rwa [Category.assoc, ← forgetSource_coloursAt hS, ← Category.assoc, Category.assoc V] at e

include hI in
/-- **An exterior product is made by a base colour** from an object without labels. -/
theorem exists_mem_actionOrbit
    {N : (halfTwistedProd L (pointsStack X (ULift.{u} (Fin (n + 1)))) : SSet.{u + 1}) _⦋0⦌}
    (hN : N ∈ Tori.twistedExteriorCrystals L (pointsStack X (ULift.{u} (Fin (n + 1))))) :
    ∃ x ∈ actionOrbit (satakeFamily.proj hχ S)
        (relabelModule (⟨FinPtd.of 0, Fin.elim0⟩ : FactorisationOperad.{u + 1})
          (Fin.elim0 : Fin 0 → Fin (n + 1))) (forgetColours (baseColour n) (n + 1))
        (baseAction n id),
      AreNaturallyEquivalent ((SSet.const x : Δ[0] ⟶ _) ≫ forgetSource hχ S _)
        (SSet.const N ≫ crystalsToFibre hG (n + 1)) := by
  obtain ⟨V, M, h⟩ := exists_isPointwiseTensorOf_actingTuple hN
  obtain ⟨_, _, _, h⟩ := h Δ[0]
  obtain ⟨m, y, z, hy, hz, hg⟩ :=
    exists_coloured_source hS hG hL hA (SSet.const V : Δ[0] ⟶ _) (SSet.const M)
  obtain ⟨x, hx⟩ := exists_carries (isCoCartesianFibration_satakeFamily hχ hS hG hL hA)
    (baseAction n id) z
  have e := (hx.map rfl (isCoCartesianEdge_fst_satakeFamily hS hG hL hA)).unique hA
    (carries_baseAction_of_tensor hG id hL hA (V := SSet.const V) (N := SSet.const N)
      (congrArg ((SSet.const V : Δ[0] ⟶ _) ≫ ·) (crystalColour_source hS hI (n := n))) hg h)
  have hx₀ : SSet.const (yonedaEquiv x) = x := yonedaEquiv.injective (SSet.yonedaEquiv_const _)
  exact ⟨yonedaEquiv x, ⟨m, y, z, hy, hz, hx₀.symm ▸ hx⟩, hx₀.symm ▸ e⟩

end ModuleFibre

namespace Tori

open ModuleFibre

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S) (hI : IsIdentityOnTuples S)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ)) {n : ℕ}
  (hgen : GeneratesUnderColimits (fun K : SSet.{u + 1} => ∀ m, Small.{u} (K.obj m))
    (twistedExteriorCrystals L (pointsStack X (ULift.{u} (Fin (n + 1))))))

include hS hI hG hL hA hgen

/-- **Base colours and objects without labels generate** the objects over the module with labels, if
exterior products generate the half-twisted crystals on the bundles with a tuple of points. -/
theorem generatesUnderColimits_satakeFamily :
    GeneratesUnderColimits (fun K : SSet.{u + 1} => ∀ m, Small.{u} (K.obj m))
      (actionOrbit (satakeFamily.proj hχ S)
        (relabelModule (⟨FinPtd.of 0, Fin.elim0⟩ : FactorisationOperad.{u + 1})
          (Fin.elim0 : Fin 0 → Fin (n + 1))) (forgetColours (baseColour n) (n + 1))
        (baseAction n id)) := by
  have hq := isCoCartesianFibration_satakeFamily hχ hS hG hL hA
  have := hq.1
  have := hA.1
  have := quasicategory_fibre (satakeFamily.proj hχ S)
    (nerveEquiv.symm (HeckeActionOperad.moduleObject.{u + 1} (n + 1)))
  have hE := isEquivalence_crystalsToFibre hG (n + 1)
  have := hE.1
  have := hE.2.1
  obtain ⟨F, hF, hFc⟩ := exists_isEquivalence_comp_eq (f := forgetSource hχ S _)
    (isIso_fibreMap_of_card_eq_zero hS.choose rfl) hE
  refine (generatesUnderColimits_image hF hgen).of_invertible_edges ?_
  rintro _ ⟨N, hN, rfl⟩
  obtain ⟨x, hx, e⟩ := exists_mem_actionOrbit hS hI hG hL hA hN
  obtain ⟨g, hg⟩ := exists_edge_of_const (areNaturallyEquivalent_of_comp_isIso
    (isIso_fibreMap_of_card_eq_zero hS.choose rfl) ((congrArg (AreNaturallyEquivalent _)
      ((congrArg (SSet.const N ≫ ·) hFc.symm).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ forgetSource hχ S _) (SSet.const_comp N F))))).mp e))
  exact ⟨x, g, hx, hg⟩

/-- **The same for the part without scalars.** -/
theorem generatesUnderColimits_plainPart :
    GeneratesUnderColimits (fun K : SSet.{u + 1} => ∀ m, Small.{u} (K.obj m))
      (actionOrbit (plainProj (satakeFamily.proj hχ S)) (o := PlainOperator.moduleObject 0)
        (o' := PlainOperator.moduleObject (n + 1)) (w := ⟨baseColour n, n + 1⟩)
        (relabelModule (⟨FinPtd.of 0, Fin.elim0⟩ : FactorisationOperad.{u + 1})
          (Fin.elim0 : Fin 0 → Fin (n + 1))) (forgetColours (baseColour n) (n + 1))
        (baseAction n id)) := by
  have hq := isCoCartesianFibration_satakeFamily hχ hS hG hL hA
  have sq := IsPullback.of_hasPullback (satakeFamily.proj hχ S)
    (nerveMap PlainOperator.toHecke.{u + 1})
  obtain ⟨η, hη⟩ := exists_fibre_iso_of_isPullback sq (s := nerveEquiv.symm
    (PlainOperator.moduleObject (n + 1))) (v := nerveEquiv.symm
      (HeckeActionOperad.moduleObject (n + 1))) (ComposableArrows.ext₀ rfl)
  have := hq.1
  have := quasicategory_fibre (satakeFamily.proj hχ S)
    (nerveEquiv.symm (HeckeActionOperad.moduleObject.{u + 1} (n + 1)))
  have := quasicategory_of_iso η.symm
  refine (generatesUnderColimits_image (isEquivalence_of_isIso η.inv)
    (generatesUnderColimits_satakeFamily hS hI hG hL hA hgen)).mono ?_
  rintro _ ⟨x, hx, rfl⟩
  have hx' : η.hom.app _ (η.inv.app _ x) = x := congrArg (fun f => f.app _ x) η.inv_hom_id
  exact mem_actionOrbit_of_isPullback sq hq (F := PlainOperator.toHecke) (η := η.hom) hη
    η.isIso_hom (hx'.symm ▸ hx)

end Tori

end SatakeTheory
