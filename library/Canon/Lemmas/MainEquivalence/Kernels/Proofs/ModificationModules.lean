import Canon.Lemmas.MainEquivalence.Kernels.Proofs.UnitKernelSupport
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.InverseModules
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.RootModules
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.UnitDegree

/-!
# Modules of kernels on the trivial modifications

The kernel of a Hecke colour is a crystal on discs, pulled back to the chains by which the colour
acts.  The discs of trivial modifications are trivial smooth locally, so the modules of the kernel
there are those of the crystal at the trivial chains on discs.

## Main results

* `MainEquivalence.isZero_chartModule_colouredSection`: crystals from the discs.
* `MainEquivalence.IsActionKernelClass.isZero_chartModule_unit`: the unit kernel is in degree zero.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits ClassicalLanglands SSet LanglandsStatement
  LanglandsTheory DerivedGeometry SatakeTheory SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint
  SatakeTheory.MainEquivalence
open AlgebraicGeometry.BeilinsonDrinfeld (tuple)
open DerivedGeometry.ClassicalPrestack (deRhamMap ofFunctor)
open DerivedGeometry.Prestack (isStableCategory_qcoh pullbackClass sheafClass)

noncomputable section

namespace MainEquivalence

section Points

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {V V' W : ClassicalPrestack k}

/-- The modules of the inverse images of a crystal at two points with isomorphic images are zero
together. -/
theorem isZero_chartModule_hoPull_of_iso {F : V.toBasedCategory ⥤ᵇ W.toBasedCategory}
    {G : V'.toBasedCategory ⥤ᵇ W.toBasedCategory} {v : V.obj} {y : V'.obj}
    [Algebra.Smooth k (V.p.obj v)] (i : F.obj v ≅ G.obj y)
    {M : StableHomotopy (isStableCategory_qcoh W.deRham)} {d : ℤ}
    (h : ∀ _ : Algebra.Smooth k (V'.p.obj y),
      IsZero ((chartModule y).obj (((hoPull (deRhamMap G)).obj M)⟦d⟧))) :
    IsZero ((chartModule v).obj (((hoPull (deRhamMap F)).obj M)⟦d⟧)) := by
  have hs {a b : W.obj} (m : a ⟶ b) [IsIso m] : (W.p.map m).hom.toRingHom.Smooth :=
    .of_bijective (ConcreteCategory.bijective_of_isIso (W.p.map m))
  have hv : Algebra.Smooth k (W.p.obj (F.obj v)) := by
    rw [F.w_obj]
    infer_instance
  have hy := smooth_of_hom i.hom (hs _)
  have hy' : Algebra.Smooth k (V'.p.obj y) := by
    rw [← G.w_obj]
    exact hy
  have h := h hy'
  rw [isZero_chartModule_hoPull] at h ⊢
  exact isZero_chartModule_of_hom i.inv (hs _) h

end Points

attribute [local instance] Tori.flat_hopfGroup Tori.locallyOfFinitePresentation_hopfGroup

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H) {n s : ℕ} {e : Fin (n + 1) → Fin s}
  {N : StableHomotopy (isStableCategory_qcoh (labelsActionFibre L e).deRham)}

/-- **The modules of a crystal from the discs** at a trivial modification are zero when those at the
trivial chains on discs are.  These chains have a smooth tuple of points if the modification has. -/
theorem isZero_chartModule_colouredSection
    {D : StableHomotopy (isStableCategory_qcoh (labelsDisc hL n).deRham)}
    (hN : sheafClass N.as.as = pullbackClass (deRhamMap (labelsChainDisc hL hG e))
      (sheafClass D.as.as))
    (w : (droppedPairs L n e).obj) [Algebra.Smooth k ((droppedPairs L n e).p.obj w)] {d : ℤ}
    (h : ∀ (y : (ofFunctor (colourTuples X (heckeColour.{u} n))).obj)
      (_ : Algebra.Smooth k ((ofFunctor (colourTuples X (heckeColour.{u} n))).p.obj y)),
      (Smooth (tuple fun i : ULift.{u} (Fin (n + 1)) =>
          ((pairEnds L n e).obj w).snd.2 ⟨e i.down⟩).left →
        Smooth (tuple fun i : ULift.{u} (Fin (n + 1)) => y.2.1 i.down).left) →
      IsZero ((chartModule y).obj (((hoPull (deRhamMap (trivialFibre hL hH
        (FactorisationOperation.identity (heckeColour.{u} n))))).obj D)⟦d⟧))) :
    IsZero ((chartModule w).obj (((hoPull (deRhamMap (colouredSection L n e))).obj N)⟦d⟧)) := by
  let F := (colouredSection L n e).comp (labelsChainDisc hL hG e)
  let G := trivialFibre hL hH (FactorisationOperation.identity (heckeColour.{u} n))
  obtain ⟨i⟩ : Nonempty ((hoPull (deRhamMap F)).obj D ≅
      (hoPull (deRhamMap (colouredSection L n e))).obj N) :=
    Prestack.sheafClass_eq_iff.1 ((Prestack.pullbackClass_sheafClass _ _).symm.trans
      (((Tori.pullbackClass_deRhamMap_comp _ _ _).trans (congrArg _ hN.symm)).trans
        (Prestack.pullbackClass_sheafClass _ _)))
  refine IsZero.of_iso ?_ ((chartModule w).mapIso ((shiftFunctor _ d).mapIso i.symm))
  refine isZero_chartModule_of_forall fun p => ?_
  obtain ⟨w', m, y, hm, hp, ⟨j⟩, hy⟩ := exists_trivialDisc hG hL hH w p
  have hw' := smooth_of_hom m hm
  exact ⟨w', hw', m, hm, hp, isZero_chartModule_hoPull_of_iso (F := F) (G := G) j
    fun hy' => h y hy' hy⟩

variable {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : IsSatakeMap P Pd η S)

include hL hH hS in
/-- **The unit kernel is in degree zero** on the trivial modifications. -/
theorem IsActionKernelClass.isZero_chartModule_unit
    (hN : IsActionKernelClass S hG e 1 (sheafClass N.as.as)) (w : (droppedPairs L n e).obj)
    [Algebra.Smooth k ((droppedPairs L n e).p.obj w)] {d : ℤ} (hd : d ≠ 0) :
    IsZero ((chartModule w).obj (((hoPull (deRhamMap (colouredSection L n e))).obj N)⟦d⟧)) := by
  obtain ⟨D, hD, hN⟩ := hN.exists_isChainUnit hL hH hS
  refine isZero_chartModule_colouredSection hL hH (D := hoObj D) hN w fun y _ _ => ?_
  obtain ⟨i⟩ := Prestack.sheafClass_eq_iff.1 ((Prestack.pullbackClass_sheafClass _ D).symm.trans
    (hD.pullbackClass_eq.trans (Prestack.sheafClass_structureSheaf _).symm))
  exact (isZero_chartModule_unitObject y hd).of_iso
    ((chartModule y).mapIso ((shiftFunctor _ d).mapIso i))

end MainEquivalence

end
