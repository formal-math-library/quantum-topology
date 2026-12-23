/-
The dual of a categorified projector is a categorified projector.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.OneSummand
import Canon.Lemmas.BarNatan.JonesWenzl.ProjectorModel
import Canon.Models.FurtherTheory.CobordismDual.Operation

/-!
# The dual of a categorified projector

The axioms of a categorified projector for falling differentials and for rising ones are exchanged
by duality.

## Main results

* `FurtherTheory.CobordismDual.isCategorifiedProjector_dualComplex`: the dual of a projector is a
  projector.
-/

namespace FurtherTheory

namespace CobordismDual

open BarNatan CategoryTheory Limits

variable {R : Type} [CommRing R] {sh : ComplexShape ℤ}

/-- The complex of a single flat diagram is its own dual. -/
theorem nonempty_dualComplex_diagramComplex_iso {k : ℕ} (O : Smoothing k) :
    Nonempty (dualComplex (diagramComplex R sh O) ≅ diagramComplex R sh.symm O) := by
  have h : dualObj (ShiftedDotted.of R O 0) = ShiftedDotted.of R O 0 :=
    ShiftedDotted.eq_of_obj_eq rfl neg_zero
  refine ⟨dualComplexIso (diagramIsoOneSummand O) ≪≫ ?_ ≪≫
    oneSummandMapIso 0 (eqToIso h) ≪≫ (diagramIsoOneSummand O).symm⟩
  refine HomologicalComplex.Hom.isoOfComponents (fun i => Iso.refl _) fun i j _ => ?_
  refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
  ext x y
  exact (dualMap_zero _ _).symm

variable {a b c : ℕ}

/-- The dual of a stack of two complexes is the stack of their duals. -/
theorem nonempty_stackComplex_dualComplex_iso (hc : StepsByOne sh) (hc' : StepsByOne sh.symm)
    {X : HomologicalComplex (Mat_ (ShiftedDotted R (b + c))) sh}
    {Y : HomologicalComplex (Mat_ (ShiftedDotted R (a + b))) sh} (hX : boundedAbove X)
    (hY : boundedAbove Y) :
    Nonempty (stackComplex hc' (dualComplex X) (dualComplex Y) (boundedAbove_dualComplex hX)
      (boundedAbove_dualComplex hY) ≅ dualComplex (stackComplex hc X Y hX hY)) := by
  obtain ⟨e⟩ := nonempty_dualComplex_aboveComplexOp_iso (stackArcs a b c)
    (isDrawable_stackArcs a b c) hc hc' (stackFamily X Y) (boundedAbove_stackFamily hX hY)
  refine ⟨boundedAboveMapIso _ _ isSlotAdditive_stackOp hc' (fun i => eqToIso ?_) ≪≫ e⟩
  fin_cases i <;> rfl

/-- **The dual of a categorified projector is a categorified projector** for differentials of the
other direction. -/
theorem isCategorifiedProjector_dualComplex {n : ℕ} {hc : StepsByOne sh} (hc' : StepsByOne sh.symm)
    {C : HomologicalComplex (Mat_ (ShiftedDotted R (n + n))) sh}
    (hC : IsCategorifiedProjector hc C) : IsCategorifiedProjector hc' (dualComplex C) where
  isZero_of_pos p hp := isZero_dualMat (hC.isZero_of_pos p hp)
  subsingleton_zero := hC.subsingleton_zero
  exists_identity := by
    obtain ⟨x, hx, hs, hid, hy⟩ := hC.exists_identity
    exact ⟨x, hx, neg_eq_zero.2 hs, hid, hy⟩
  shift_nonneg h x := neg_nonneg.2 (hC.shift_nonpos h x)
  shift_nonpos h x := neg_nonpos.2 (hC.shift_nonneg h x)
  cap_contractible i h := by
    obtain ⟨e⟩ := nonempty_stackComplex_dualComplex_iso hc hc'
      (boundedAbove_diagramComplex R sh (Smoothing.ofDiagram (capDiagram n i h))) hC.boundedAbove
    obtain ⟨d⟩ := nonempty_dualComplex_diagramComplex_iso (R := R) (sh := sh)
      (Smoothing.ofDiagram (capDiagram n i h))
    exact (isContractibleComplex_dualComplex (hC.cap_contractible i h)).of_homotopyEquiv
      (HomotopyEquiv.ofIso (e.symm ≪≫ boundedAboveMapIso _ _ isSlotAdditive_stackOp hc'
        (Fin.cons d (Fin.cons (Iso.refl _) finZeroElim))))
  cup_contractible i h := by
    obtain ⟨e⟩ := nonempty_stackComplex_dualComplex_iso hc hc' hC.boundedAbove
      (boundedAbove_diagramComplex R sh (Smoothing.ofDiagram (cupDiagram n i h)))
    obtain ⟨d⟩ := nonempty_dualComplex_diagramComplex_iso (R := R) (sh := sh)
      (Smoothing.ofDiagram (cupDiagram n i h))
    exact (isContractibleComplex_dualComplex (hC.cup_contractible i h)).of_homotopyEquiv
      (HomotopyEquiv.ofIso (e.symm ≪≫ boundedAboveMapIso _ _ isSlotAdditive_stackOp hc'
        (Fin.cons (Iso.refl _) (Fin.cons d finZeroElim))))

end CobordismDual

end FurtherTheory
