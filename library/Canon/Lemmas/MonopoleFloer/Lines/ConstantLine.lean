/-
Constant lines of monopole Floer theory are cylinders.
-/
import Canon.Lemmas.MonopoleFloer.Lines.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cylinder.EndTerms
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cylinder.WeightedEquation

/-!
# Constant lines

The constant line over a datum is the cylinder, where the perturbation is missing between the ends.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.Line.isCylinder_const`: constant lines are cylinders.
* `FurtherProofs.MonopoleKnot.SliceDatum.Line.exists_equation_const`: their equations.
-/

open scoped Manifold ContDiff
open Set Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum.Line

open SpincBundle.Cobordism.IsCylinder

variable {D : SliceDatum} {R : ℝ} (hR : 0 ≤ R)

/-- The cylinders of the constant line. -/
private theorem map_const (c c' : D.Change) (p : ℝ × D.Slice) :
    ((const D hR).change c c').ends.map (.inl ()) p = (p.1 - (R + 21), p.2) ∧
      ((const D hR).change c c').ends.map (.inr ()) p = (p.1 + (R + 21), p.2) :=
  ⟨Prod.ext (show p.1 + -1 * 20 + -1 * R + -1 = p.1 - (R + 21) by ring) rfl,
    Prod.ext (show p.1 + 1 * 20 + 1 * R + 1 = p.1 + (R + 21) by ring) rfl⟩

/-- **Constant lines are cylinders.** -/
theorem isCylinder_const (c : D.Change) : ((const D hR).change c c).ends.IsCylinder fun _ =>
    OpenPartialHomeomorph.refl (ℝ × D.Slice) where
  source_eq _ := rfl
  isIdentification_plus _ := D.spinc.plus.isIdentification_refl
  isIdentification_minus _ := D.spinc.minus.isIdentification_refl
  disjoint := Subsingleton.pairwise
  iUnion_target := iUnion_const _
  exists_shift := ⟨R + 21, fun _ p =>
    ⟨fun _ => (map_const hR c c p).1, fun _ => (map_const hR c c p).2⟩⟩

/-- **The equations of constant lines** are those of the cylinder with a weight.  The allowed pairs
of the second datum do not matter. -/
theorem exists_equation_const (hc : IsTame D.isLocalFrameOn D.field fun _ => (0, 0)) :
    ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ (∀ t, β t ∈ Icc 0 1) ∧ (∀ t, R + 23 < |t| → β t = 1) ∧
      ∀ c c' : D.Change, c'.perturbation = c.perturbation →
        ((const D hR).change c c').ends.equation 1 =
          (isCylinder_const hR c).equation (D := c.datum) hc β := by
  refine ⟨endWeight (R + 21), contDiff_endWeight, fun t => endWeight_mem_Icc (by linarith),
    fun t ht => endWeight_eq_one (by linarith) (by linarith), fun c c' h => ?_⟩
  obtain ⟨q, hq, A, hA⟩ := c'
  obtain rfl : q = c.perturbation := h
  refine congrArg (Equation.mk 1) (funext₂ fun v x => ?_)
  have h1 := (isCylinder_const hR c).finsum_endTerm (r := R + 21)
    (fun _ p => ⟨fun _ => (map_const hR c c p).1, fun _ => (map_const hR c c p).2⟩) v x
  rw [finsum_eq_sum_of_fintype, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique,
    Fintype.sum_unique] at h1
  have h2 : (((isCylinder_const hR c).neck ()).perturb hc).term
      (fun t => 1 - endWeight (R + 21) t) v x = 0 := by
    refine (if_pos (mem_univ x)).trans ((congrArg _ ?_).trans (smul_zero _))
    exact congrFun (map_zero D.pathLinear) x
  refine Eq.trans ?_ (h1.trans ((add_zero _).symm.trans (congrArg _ h2.symm)))
  rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique]
  rfl

end FurtherProofs.MonopoleKnot.SliceDatum.Line
