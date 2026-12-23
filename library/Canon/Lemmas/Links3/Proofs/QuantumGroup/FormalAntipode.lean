import Canon.Lemmas.Links3.Proofs.QuantumGroup.FormalElements

/-!
# The antipode on the symbols of the quantum group over formal power series

The proof's antipode `Canon.FormalQuantumGroup.antipode d` takes an element of the free algebra on
the symbols `H_i`, `E_i`, `F_i` to a series over the opposite free algebra. The class of this series
is the value of the official antipode at the class of the element.

## Main results

* `antipode_equiv`: the two antipodes agree.
-/

noncomputable section

open PowerSeries QuantumGroup Canon.FormalQuantumGroup
open QuantumGroup.UhB (halfParameter)
open Published3.Links.FormalQuantumGroup

namespace Published3.Links.FormalAntipode

variable {I k : Type*} [CommRing k] [Algebra ℚ k] {C : CartanDatum I} {d : I → kˣ}

/-- **The antipode on the symbols.** The official antipode of the class of an element of the free
algebra is the class of the proof's antipode of this element, read in the free algebra. -/
theorem antipode_equiv (hd : ∀ i, (d i : k) = C.d i) (x : Free I k) :
    UhB.antipode k C (halfParameter k) (equiv C d hd (mk C.toOther.a d (PowerSeries.C x))) =
      equiv C d hd (mk C.toOther.a d (Canon.HAdic.unopSeriesHom (k := k) (antipode d x)).unop) := by
  rw [← antipodeSeries_C]
  induction x using FreeAlgebra.induction with
  | grade0 c =>
    have h : PowerSeries.C (algebraMap k (Free I k) c) = scalarSeries (PowerSeries.C c) :=
      (PowerSeries.map_C _ _).symm
    rw [h, antipodeSeries_scalarSeries]
    change UhB.antipode k C _ (equiv C d hd (algebraMap k⟦X⟧ _ _)) =
      equiv C d hd (algebraMap k⟦X⟧ _ _)
    rw [AlgEquiv.commutes, Algebra.algebraMap_eq_smul_one, map_smul, UhB.antipode_one]
  | grade1 x =>
    rcases x with i | i | i
    · refine (congrArg _ (equiv_H hd i)).trans ?_
      rw [UhB.antipode_H, ← equiv_H hd, ← map_neg]
      exact congrArg (equiv C d hd) ((map_neg _ _).symm.trans
        (congrArg _ (antipodeSeries_H d i).symm))
    · refine (congrArg _ (equiv_E hd i)).trans ?_
      rw [UhB.antipode_E, ← equiv_E hd, ← equiv_kElement_false hd, ← map_mul, ← map_neg]
      exact congrArg (equiv C d hd) (((congrArg _ (map_mul _ _ _).symm).trans
        (map_neg _ _).symm).trans (congrArg _ (antipodeSeries_E d i).symm))
    · refine (congrArg _ (equiv_F hd i)).trans ?_
      rw [UhB.antipode_F, ← equiv_F hd, ← equiv_kElement_true hd, ← map_mul, ← map_neg]
      exact congrArg (equiv C d hd) (((congrArg _ (map_mul _ _ _).symm).trans
        (map_neg _ _).symm).trans (congrArg _ (antipodeSeries_F d i).symm))
  | mul a b ha hb =>
    simp only [map_mul, UhB.antipode_mul, ha, hb, MulOpposite.unop_mul]
  | add a b ha hb => simp only [map_add, ha, hb, MulOpposite.unop_add]

end Published3.Links.FormalAntipode
