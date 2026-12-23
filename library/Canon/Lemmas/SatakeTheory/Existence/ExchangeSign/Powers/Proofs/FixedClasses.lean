import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.SectionClasses
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Powers.FixedElements
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Powers.NonzeroClasses

/-!
# Maps of sheaves that keep a class

The homology of a sheaf at a point is torsion-free and additive in the sheaf.  A class of the value
of a sheaf that is not zero is an element of it, fixed by the endomorphisms whose values take the
class to itself.

## Main results

* `SatakeTheory.hasFixedElement_valueEdgeAt`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat DerivedGeometry LanglandsTheory
open DerivedGeometry.Prestack (QCoh dgPoints valueHomology valueHomologyGroup)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k} {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
  {B : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  (hy : (dgPoints.algebra Y).app _ y = algebraVertex B)

/-- The homology at a point is torsion-free. -/
theorem isAddTorsionFree_valueHomology (A : hoFunctor.obj (QCoh Y : SSet.{u + 1})) :
    IsAddTorsionFree ((valueHomologyGroup hy).obj A) := by
  let : Module ℚ ((valueHomologyGroup hy).obj A) := Module.compHom ((valueHomology hy).obj A)
    ((algebraMap k B.1.zeroHomology).comp (algebraMap ℚ k))
  exact IsAddTorsionFree.of_module_rat _

variable {v : (QCoh Y : SSet.{u + 1}) _⦋0⦌} {ξ : ClassTuple k}

/-- **Endomorphisms of a sheaf that keep a class** that is not zero fix an element. -/
theorem hasFixedElement_valueEdgeAt (hξ : ξ.vertex = valueVertexAt hy v) (h0 : ξ.IsNonzero) :
    HasFixedElement.{u} fun φ : (hoObj v : hoFunctor.obj (QCoh Y : SSet.{u + 1})) ⟶ hoObj v =>
      ∃ e : SSet.Edge v v, SSet.Truncated.HomotopyCategory.homMk e.toTruncated = φ ∧
        Takes (valueEdgeAt hy e) ξ ξ := by
  have hC := Prestack.isStableCategory_qcoh Y
  have := hC.quasicategory
  let := hoPreadditive hC
  let := suspensionHasShift hC
  have := hasZeroObject_hoFunctor hC.exists_zero
  have := additive_shiftFunctor_hoFunctor hC
  let := cofiberPretriangulated hC (suspensionShiftIso hC)
  have := Prestack.isHomological_valueHomology hy (suspensionShiftIso hC) hC fun _ => Iff.rfl
  obtain ⟨q⟩ := nonempty_position hy v
  obtain ⟨_, x⟩ := ξ
  dsimp only at hξ
  subst hξ
  obtain ⟨ε, hε⟩ := exists_valueHomology_shift_classes hy (suspensionShiftIso hC)
    (fun _ => Iff.rfl) (x q).1
  have hc : ε v q ((ε v q).symm (x q).2) = (x q).2 := (ε v q).apply_symm_apply _
  refine ⟨shiftFunctor _ (-(x q).1) ⋙ valueHomologyGroup hy, inferInstance,
    isAddTorsionFree_valueHomology hy _, (ε v q).symm (x q).2, fun h => h0 q ?_, ?_⟩
  · exact hc.symm.trans ((congrArg (ε v q) h).trans (map_zero _))
  · rintro _ ⟨e, rfl, x', h₁, h₂⟩
    refine (ε v q).injective ((hε e q q (fibre_valueEdgeAt hy e q q) _).trans ?_)
    obtain rfl := eq_of_heq (ClassTuple.mk.inj h₁).2
    have h := congrFun (eq_of_heq (ClassTuple.mk.inj h₂).2) q
    rw [degreeValue_of_fibre_eq _ _ (fibre_valueEdgeAt hy e q q)] at h
    rw [hc]
    exact (eq_of_heq (Sigma.mk.inj h).2).symm

end SatakeTheory
