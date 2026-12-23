import Canon.Lemmas.MainEquivalence.Hecke.Proofs.SatakeLines
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.PrestackWindow
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.PointVanishing

/-!
# Values of a Satake functor at sums

The values of a functor on the family of representations are additive.  So the value at a sum of
irreducible representations vanishes at a point where those at the summands do.

## Main results

* `MainEquivalence.isZero_obj_of_isSemisimpleObject`: additive functors on semisimple objects.
* `MainEquivalence.vanishesAt_of_isSemisimpleObject`: values of a Satake functor.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry HopfAlgebra LanglandsStatement DerivedGeometry
  InfinityCat SSet Simplicial LanglandsSpectral SatakeTheory SatakeTheory.LocalHecke ClassicalLanglands
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.UnitAssociative (steps)
open LanglandsStatement.FactorisationOperation (identity)
open SSet.Truncated (HomotopyCategory)

namespace MainEquivalence

/-- A functor that keeps finite sums is zero on a semisimple object if it is zero on the simple ones
that map to it. -/
theorem isZero_obj_of_isSemisimpleObject {C D : Type*} [Category* C] [Preadditive C] [Category* D]
    [Preadditive D] (F : C ⥤ D) [PreservesFiniteCoproducts F] {X : C}
    (h : TensorCat.IsSemisimpleObject X)
    (hF : ∀ (S : C) (f : S ⟶ X), Simple S → f ≠ 0 → IsZero (F.obj S)) : IsZero (F.obj X) := by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := h
  have hc := isColimitCofanMkObjOfIsColimit F _ _ hb.isColimit
  refine IsZero.of_iso ((IsZero.iff_id_eq_zero _).2 (hc.hom_ext fun j => ?_)) (F.mapIso e)
  refine (hF _ (b.ι j.as ≫ e.inv) (hS j.as) fun h => ?_).eq_of_src _ _
  have := hS j.as
  refine id_nonzero (S j.as) ?_
  rw [← bicone_ι_π_self b, (cancel_mono e.inv).1 (h.trans zero_comp.symm), zero_comp]

attribute [local instance] preadditiveCrystals

variable {k H B : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [CommRing B] [HopfAlgebra k B]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  [InnerFibration (automorphicFamily.proj k H X)] {W : Prestack k}
  {η : classifyingPoints k B ⟶ W.obj}
  {S : representationFamily X W ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {x : (localFibre hL (identity (heckeColour.{u} 0))).obj} [IsAlgClosed k]
  [ConnectedSpace (PrimeSpectrum H)] [Algebra.FiniteType k B]

/-- **The value of a Satake functor** at a sum of irreducible representations vanishes at a point
when those at the irreducible ones that map to the sum do. -/
theorem vanishesAt_of_isSemisimpleObject (hH : IsReductive k H) (hη : IsClassifyingStack k B η)
    (hq : IsCoCartesianFibration (automorphicFamily.proj k H X))
    (hS : PreservesValuesAndColimits (representationFamily.proj X W)
      (automorphicFamily.proj k H X) S) {V : FDComod.{u, u} k B}
    (hV : TensorCat.IsSemisimpleObject V)
    (hx : ∀ (U : FDComod.{u, u} k B) (f : U ⟶ V), Simple U → f ≠ 0 →
      ∀ v, IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule U) v →
        ∀ y : (twistedIndex k H X).Fiber (steps 1), y.1 = HomotopyCategory.mk (S.app _ v) →
          Tori.VanishesAt ((stepCrystals hL).obj y) x)
    {v} (hv : IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) v)
    {y : (twistedIndex k H X).Fiber (steps 1)} (hy : y.1 = HomotopyCategory.mk (S.app _ v)) :
    Tori.VanishesAt ((stepCrystals hL).obj y) x := by
  have := quasicategory_of_innerFibration (automorphicFamily.proj k H X)
  have hQ := hasTuples_automorphicFamily hH hq
  obtain ⟨R, -, _, -, hR⟩ := SatakeTheory.MainEquivalence.exists_representationLabels X hη
  let G := imageFunctor hq hQ R hS
  have := preservesFiniteCoproducts_imageFunctor hq hQ hS (F := R)
  let hF : (stepCrystals hL).FullyFaithful := .ofFullyFaithful _
  let := Preadditive.ofFullyFaithful hF
  have := hF.additive_ofFullyFaithful
  let P := localFibre hL (identity (heckeColour.{u} 0))
  have := Prestack.quasicategory_qcoh P.deRham
  have := Prestack.quasicategory_qcoh
    (ClassicalPrestack.elementsPrestack P (coyoneda.obj (.op x))).deRham
  let D := LanglandsTheory.hoPullback (ClassicalPrestack.elementsProj P (coyoneda.obj (.op x)))
  have : PreservesFiniteCoproducts (stepCrystals hL ⋙ D) := ⟨fun n => inferInstance⟩
  have : PreservesFiniteCoproducts (G.toFiber ⋙ stepCrystals hL ⋙ D) := ⟨fun n => inferInstance⟩
  have key : Tori.VanishesAt ((stepCrystals hL).obj (G.toFiber.obj V)) x := by
    refine isZero_obj_of_isSemisimpleObject (G.toFiber ⋙ stepCrystals hL ⋙ D) hV
      fun U f hU hf => ?_
    obtain ⟨w, hw, hw'⟩ := hR U
    exact hx U f hU hf w hw' _ (congrArg (mapHo S).obj hw)
  obtain ⟨w, hw, hw'⟩ := hR V
  obtain ⟨a, ha⟩ := exists_iso_of_isGivenByRepresentation hη hv hw'
  let b := (mapHo S).mapIso a
  have hb : (twistedIndex k H X).IsHomLift (𝟙 (steps 1)) b.hom :=
    LanglandsTheory.Hecke.isHomLift_map ((mapHomotopyCategory_comp_indexFunctor _ _).trans
      (congrArg indexFunctor hS.choose)) ha
  have hb' := IsHomLift.lift_id_inv (twistedIndex k H X) (steps 1) b
  have hz := IsHomLift.codomain_eq (twistedIndex k H X) (𝟙 (steps 1)) b.hom
  obtain ⟨_, h⟩ := y
  subst hy
  let y : (twistedIndex k H X).Fiber (steps 1) := ⟨HomotopyCategory.mk (S.app _ v), h⟩
  let z : (twistedIndex k H X).Fiber (steps 1) := ⟨HomotopyCategory.mk (S.app _ w), hz⟩
  let c : y ≅ z :=
    ⟨⟨b.hom, hb⟩, ⟨b.inv, hb'⟩, Subtype.ext b.hom_inv_id, Subtype.ext b.inv_hom_id⟩
  have e : G.toFiber.obj V = z := Subtype.ext (congrArg (mapHo S).obj hw)
  rw [e] at key
  exact key.of_iso (D.mapIso ((stepCrystals hL).mapIso c))

end MainEquivalence

end
