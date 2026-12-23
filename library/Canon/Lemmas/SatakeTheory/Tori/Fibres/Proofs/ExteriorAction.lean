import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.ExteriorProducts
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.GivenColours
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.NewLabelledCrystals
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.TrivialAction
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.TwistedValues

/-!
# Crystals on the tuples acting on modules without labels

A crystal on the tuples of points, as a Hecke colour, acts on a module that comes from one without
labels by the tensor product.  Under a transform from sheaves on the local systems this is the
exterior product, naturally in both factors.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.4.

## Main results

* `SatakeTheory.Tori.isAction_exterior`: the action on half-twisted crystals.
* `SatakeTheory.Tori.actsByExteriorProducts_satakeFamily`: the family over the sources of a Satake
  map.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet ClassicalLanglands
  LanglandsTheory InfinityCat.Operators InfinityCat.SymmetricMonoidalInfinityCategory
  DerivedGeometry.Prestack
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.Tori

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {BG : Prestack k}
  {η : classifyingPoints k Hd ⟶ BG.obj}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S) (hI : IsIdentityOnTuples S)
  (hU : IsUnitalAt (satakeFamily.proj hχ S)
    (pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S) (IsTrivialColour X η))
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ)) {n : ℕ} {K : SSet.{u + 1}}

variable [Quasicategory (DGAlgebra k)] {hq : IsCoCartesianFamily (moduleFamilyProj k)}
  {e : StackLine.Iso (StackLine.trivial (bunStack X (hopfGroup k H))) L}
  {c : SheafClasses (prod (localSystems X BG) (bunStack X (hopfGroup k H)).deRham)}
  {D : (QCoh (localSystemsWithTuples X BG (Labels.{u} n)) : SSet.{u + 1}) ⟶
    (halfTwistedProd L (pointsStack X (Labels.{u} n)) : SSet.{u + 1})}

include hI hU hG hL hA in
/-- **Crystals on the tuples act by exterior products** on modules that come from those without
labels, under a transform from sheaves on the local systems with tuples. -/
theorem isAction_exterior (hW : IsPerfectArtinStack (localSystems X BG))
    (h : IsTupleTransform (Labels.{u} n) hq e c D)
    {T : (QCoh (localSystemsWithTuples X BG (Labels.{u} n)) : SSet.{u + 1}) ⊗
        (QCoh (localSystemsWithTuples X BG (Labels.{u} n)) : SSet.{u + 1}) ⟶
      (QCoh (localSystemsWithTuples X BG (Labels.{u} n)) : SSet.{u + 1})}
    (hT : (qcohMonoidal hq (localSystemsWithTuples X BG (Labels.{u} n))).IsTensorProduct T)
    {M : K ⟶ (QCoh (localSystemsWithTuples X BG (Labels.{u} n)) : SSet.{u + 1})}
    {m₀ : K ⟶ (fibre (globalAutomorphicFamily.proj χ hχ)
        (nerveEquiv.symm (HeckeActionOperad.moduleObject 0)) : SSet.{u + 1})}
    (hm : Carries (globalAutomorphicFamily.proj χ hχ) (ModuleFibre.relabelModule _ Fin.elim0) m₀
      ((M ≫ D) ≫ ModuleFibre.crystalsToFibre hG (n + 1)))
    (V : K ⟶ (QCoh (tuplesDeRham X (Labels.{u} n)) : SSet.{u + 1})) :
    ModuleFibre.IsAction χ hχ id ((V ≫ underlyingPullback (spreadProj X BG (Labels.{u} n))) ≫
        fromSpreadSheaves X BG n ≫ fibreMap S hS.choose _)
      ((M ≫ D) ≫ ModuleFibre.crystalsToFibre hG (n + 1))
      (((lift M (V ≫ underlyingPullback (prod.snd (localSystems X BG)
        (tuplesDeRham X (Labels.{u} n)))) ≫ T) ≫ D) ≫ ModuleFibre.crystalsToFibre hG (n + 1)) := by
  obtain ⟨T', hT'⟩ := Operators.exists_tensorProduct
    (qcohMonoidal hq (spreadPrestack X BG (Labels.{u} n)))
  obtain ⟨O, hO⟩ := exists_sheafClass_eq (1 : SheafClasses (spreadPrestack X BG (Labels.{u} n)))
  obtain ⟨x, pr, u, hu⟩ := h.exists_isPointwiseTensorOf hW hT M V
  rw [← actingTuple_eq_tuplePart] at hu
  have hV := (LanglandsSpectral.RK1.areNaturallyEquivalent_tensor_of_eq_one hq hO hT').comp_left
    (V ≫ underlyingPullback (spreadProj X BG (Labels.{u} n)))
  rw [comp_lift_assoc, SSet.comp_const, Category.comp_id] at hV
  obtain ⟨_, _, _, ht⟩ := exists_isPointwiseTensorOf_pair hT' hV
  exact (isAction_structureSheaf hS hU hG hL hA hm hO).tensor_base hS hI hG hL hA
    ht.isTensorOfSheaves hm hu

include hI hU hG hL hA in
/-- **In the family of a Satake map crystals on the tuples act by exterior products**, when its
modules come from a transform of sheaves on local systems with tuples. -/
theorem actsByExteriorProducts_satakeFamily (hW : IsPerfectArtinStack (localSystems X BG))
    (h : IsTupleTransform (Labels.{u} n) hq e c D)
    {E : (QCoh (localSystemsWithTuples X BG (Labels.{u} n)) : SSet.{u + 1}) ⟶
      fibre (satakeFamily.proj hχ S) (nerveEquiv.symm (HeckeActionOperad.moduleObject (n + 1)))}
    (hE : E ≫ ModuleFibre.forgetSource hχ S _ = D ≫ ModuleFibre.crystalsToFibre hG (n + 1))
    {E₀ : (QCoh (localSystems X BG) : SSet.{u + 1}) ⟶
      fibre (satakeFamily.proj hχ S) (nerveEquiv.symm (HeckeActionOperad.moduleObject 0))}
    (hE₀ : Carries (satakeFamily.proj hχ S) (ModuleFibre.relabelModule _ Fin.elim0) E₀
      (underlyingPullback (forgetTuple X BG (Labels.{u} n)) ≫ E)) :
    ActsByExteriorProducts (satakeFamily_colours_proj hχ hS) E := by
  intro K V M g hg hq' T hT
  have hfst := ModuleFibre.isCoCartesianEdge_fst_satakeFamily hS hG hL hA
  have := hA.1
  obtain ⟨N, hN⟩ : ∃ N, M ≫ underlyingPullback (forgetTuple X BG (Labels.{u} n)) = N := ⟨_, rfl⟩
  have hD (F : K ⟶ (QCoh (localSystemsWithTuples X BG (Labels.{u} n)) : SSet.{u + 1})) :
      (F ≫ E) ≫ ModuleFibre.forgetSource hχ S _ =
        (F ≫ D) ≫ ModuleFibre.crystalsToFibre hG (n + 1) :=
    (Category.assoc _ _ _).trans ((congrArg (F ≫ ·) hE).trans (Category.assoc _ _ _).symm)
  have hm := ((congrArg (Carries (satakeFamily.proj hχ S) _ _) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ E) hN))).mp (hE₀.precomp M)).map rfl hfst
  rw [hN] at hg ⊢
  have hg' : ModuleFibre.IsColoured χ hχ
      (((V ≫ underlyingPullback (spreadProj X BG (Labels.{u} n))) ≫ fromSpreadSheaves X BG n) ≫
        fibreMap S hS.choose _) ((N ≫ D) ≫ ModuleFibre.crystalsToFibre hG (n + 1))
          (g ≫ ModuleFibre.forgetSource hχ S _) := by
    refine ⟨?_, (congrArg (Carries _ _ _) (hD N)).mp (hg.2.map rfl hfst)⟩
    have e := hg.1.comp_right (fibreMap S hS.choose _)
    rwa [Category.assoc, ← ModuleFibre.forgetSource_coloursAt hS, ← Category.assoc] at e
  have h₁ := (isAction_exterior hS hI hU hG hL hA hW h hT ((congrArg (Carries _ _ _) (hD N)).mp hm)
    V).carries hG hL hA hg'
  have := (isCoCartesianFibration_satakeFamily hχ hS hG hL hA).1
  have := quasicategory_qcoh (localSystemsWithTuples X BG (Labels.{u} n))
  have := InfinityCat.quasicategory_fibre (satakeFamily.proj hχ S)
    (nerveEquiv.symm (HeckeActionOperad.moduleObject (n + 1)))
  exact (ModuleFibre.carries_of_forgetSource hS hG hL hA rfl ((congrArg (Carries _ _ _)
    (hD _)).mpr h₁)).of_target ((areNaturallyEquivalent_tensor_comm
      (C := qcohMonoidal hq (localSystemsWithTuples X BG (Labels.{u} n))) hT _ _).comp_right E)

end SatakeTheory.Tori

end
