/-
Moving cylinders that do not move as cylinders.
-/
import Canon.Lemmas.MonopoleFloer.Lines.Moving
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cylinder.EndTerms
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cylinder.WeightedEquation

/-!
# Resting lines

A constant function of the time gives a cylinder with a constant metric.  On it the one-forms of the
path act where the perturbation is missing.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.isCylinder_toLine`: these lines are cylinders.
* `FurtherProofs.MonopoleKnot.DataPath.exists_equation_toLine`: their equations.
-/

open MonopoleFloer Set Manifold
open Real (smoothTransition)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

open SpincBundle.Cobordism.IsCylinder

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] (P : DataPath Y V) {s : V} {L : TimeLine s s}

/-- The cylinders of a moving cylinder between two equal times. -/
private theorem map_toLine (c : (P.datum s).Change) (p : ℝ × Y) :
    ((P.toLine L).change c c).ends.map (.inl ()) p = (p.1 - (L.bound + 20), p.2) ∧
      ((P.toLine L).change c c).ends.map (.inr ()) p = (p.1 + (L.bound + 20), p.2) :=
  ⟨Prod.ext (show p.1 + -1 * 20 + -1 * L.bound = p.1 - (L.bound + 20) by ring) rfl,
    Prod.ext (show p.1 + 1 * 20 + 1 * L.bound = p.1 + (L.bound + 20) by ring) rfl⟩

variable (hL : ∀ τ, L.toFun τ = s)
include hL

/-- **Moving cylinders which do not move** are cylinders. -/
theorem isCylinder_toLine (c : (P.datum s).Change) : ((P.toLine L).change c c).ends.IsCylinder
    fun _ => OpenPartialHomeomorph.refl (ℝ × Y) := by
  have h0 : OpenPartialHomeomorph.ofSet (univ : Set (ℝ × Y)) isOpen_univ = .refl _ :=
    OpenPartialHomeomorph.ofSet_univ_eq_refl
  obtain ⟨h1, h2⟩ := (P.comp L.contDiff).isIdentification_lineSpinors (Q := P) rfl isOpen_univ
    fun p _ => congrArg P.frame (hL p.1)
  exact ⟨fun _ => rfl, fun _ => h0 ▸ h1, fun _ => h0 ▸ h2, Subsingleton.pairwise,
    iUnion_const _, L.bound + 20, fun _ p =>
      ⟨fun _ => (P.map_toLine c p).1, fun _ => (P.map_toLine c p).2⟩⟩

/-- **The equations on moving cylinders which do not move** are those of the cylinder with a weight.
The allowed pairs of the second datum do not matter. -/
theorem exists_equation_toLine
    (hc : IsTame (P.datum s).isLocalFrameOn (P.datum s).field fun _ => (P.form s, 0)) :
    ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ (∀ t, β t ∈ Icc 0 1) ∧ (∀ t, L.bound + 22 < |t| → β t = 1) ∧
      (∀ t, |t| ≤ L.bound + 21 → β t = 0) ∧ ∀ c c' : (P.datum s).Change,
        c'.perturbation = c.perturbation → ((P.toLine L).change c c').equation 1 =
          (P.isCylinder_toLine hL c).equation (D := c.datum) hc β := by
  have h0 := L.one_le_bound
  refine ⟨endWeight (L.bound + 20), contDiff_endWeight, fun t => endWeight_mem_Icc (by linarith),
    fun t ht => endWeight_eq_one (by linarith) (by linarith),
    fun t ht => endWeight_eq_zero (by linarith), fun c c' h => ?_⟩
  obtain ⟨q, hq, A, hA⟩ := c'
  obtain rfl : q = c.perturbation := h
  refine congrArg (Equation.mk 1) (funext₂ fun v x => ?_)
  have h1 := (P.isCylinder_toLine hL c).finsum_endTerm (r := L.bound + 20)
    (fun _ p => ⟨fun _ => (P.map_toLine c p).1, fun _ => (P.map_toLine c p).2⟩) v x
  rw [finsum_eq_sum_of_fintype, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique,
    Fintype.sum_unique] at h1
  have h2 : (P.toLine L).base x = (((P.isCylinder_toLine hL c).neck ()).perturb hc).term
      (fun t => 1 - endWeight (L.bound + 20) t) v x := by
    refine ((P.pathEquiv_form L (hL x.1) x.1).trans (congrArg (· • _) ?_)).trans
      (if_pos (mem_univ x)).symm
    change 1 - smoothTransition (-x.1 - L.bound - 21) - smoothTransition (x.1 - L.bound - 21) =
      1 - (smoothTransition (-(x.1 + (L.bound + 20)) - 1) +
        smoothTransition (x.1 - (L.bound + 20) - 1))
    ring_nf
  refine congrArg₂ (· + ·) (Eq.trans ?_ h1) h2
  rw [SpincBundle.Ends.equation_term, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique]
  rfl

end FurtherProofs.MonopoleKnot.DataPath
