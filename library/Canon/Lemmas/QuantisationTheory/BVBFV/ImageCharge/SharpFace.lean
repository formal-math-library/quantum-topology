/-
Forms of sharp orders at one face from a side and a smooth form.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.LegSide
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.SharpAssembly

/-!
# One face

The limit of a side is moved to any smooth form by adding a form in the parameters alone.  Two
sides with one limit make a form of sharp orders whose differential at the face is that of the
limit.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.HasSideLimit.change_limit`: the change of the limit.
* `QuantisationTheory.BVBFV.SeamRegularisation.HasSideLimit.exists_isSharp_face`: the form with its
  values.
-/

open Set Filter Function Module
open QuantisationTheory.BVBFV.SeamRegularisation
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {U : Set X} {p : ℕ} {δ : ℝ}
  {κ : Type*} {b : Basis κ ℝ X}
  {Gp Gm : X × (Unit → ℝ) → (X × (Unit → ℝ)) [⋀^Fin p]→L[ℝ] ℝ} {L L' : X → X [⋀^Fin p]→L[ℝ] ℝ}

/-- **A side with another limit.** -/
theorem _root_.QuantisationTheory.BVBFV.SeamRegularisation.HasSideLimit.change_limit
    (h : HasSideLimit b U δ Gp L) (hU : IsOpen U) (hδ : 0 ≤ δ)
    (hL : ContDiff ℝ ∞ L) (hL' : ContDiff ℝ ∞ L') :
    HasSideLimit b U δ
      (fun z => Gp z +
        linearPullback (ContinuousLinearMap.fst ℝ X (Unit → ℝ)) (fun u => L' u - L u) z) L' := by
  have h₂ := hasSideLimit_linearPullback_smooth (U := U) (b := b) (hL'.sub hL)
    (ContinuousLinearMap.fst ℝ X (Unit → ℝ)) hδ
  have he : ∀ u, L u + linearPullback ((ContinuousLinearMap.fst ℝ X (Unit → ℝ)).comp
      (ContinuousLinearMap.inl ℝ X (Unit → ℝ))) (fun u => L' u - L u) u = L' u := fun u =>
    ContinuousAlternatingMap.ext fun v => by simp [linearPullback]
  simpa only [he] using h.add hU h₂

/-- **Two sides with one limit**, on the sides and at the face. -/
theorem _root_.QuantisationTheory.BVBFV.SeamRegularisation.HasSideLimit.exists_isSharp_face
    (hU : IsOpen U) (hδ : δ < 1)
    (hp : HasSideLimit b U δ Gp L) (hm : HasSideLimit b U δ Gm L) (hL : ContDiff ℝ ∞ L) :
    ∃ F : X × (Unit → ℝ) → (X × (Unit → ℝ)) [⋀^Fin p]→L[ℝ] ℝ, IsSharp b U δ F ∧
      (∀ z, 0 < z.2 () → F z = Gp z) ∧
      (∀ z, z.2 () < 0 → F z = linearPullback
        ((ContinuousLinearMap.id ℝ X).prodMap (-ContinuousLinearMap.id ℝ (Unit → ℝ))) Gm z) ∧
      ∀ z, z.1 ∈ U → z.2 () = 0 →
        F z = linearPullback (ContinuousLinearMap.fst ℝ X (Unit → ℝ)) L z ∧
        SeamRegularisation.strataDeriv F z =
          linearPullback (ContinuousLinearMap.fst ℝ X (Unit → ℝ)) (extDeriv L) z := by
  refine ⟨joinSides Gp Gm L,
    SeamRegularisation.HasSideLimit.isSharp_joinSides hU hδ hL.contDiffOn hp hm,
    fun z hz => if_pos hz, fun z hz => ?_, fun z hzU hz => ⟨?_, ?_⟩⟩
  · exact (if_neg hz.not_gt).trans (if_pos hz)
  · exact (if_neg (by rw [hz]; exact lt_irrefl 0)).trans (if_neg (by rw [hz]; exact lt_irrefl 0))
  · rw [strataDeriv_eq_of_eqOn hU
      (ContinuousLinearMap.fst ℝ X ((∅ : Finset Unit) → ℝ)) (K := L) (S := ∅) (c := isEmptyElim)
      (fun y _ => ContinuousAlternatingMap.ext fun v => by
        simp [linearPullback, signedHeights_apply, joinSides, comp_def]) hzU
      (fun i => by simp [Subsingleton.elim i (), hz]) (fun i => isEmptyElim i)
      (hL.differentiable (by simp) _)]
    exact ContinuousAlternatingMap.ext fun v => by
      simp [linearPullback, comp_def, signedProjection]

end QuantisationTheory.BVBFV

end
