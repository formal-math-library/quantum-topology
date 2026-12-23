/-
The turns of a loop that crosses the two arcs of the annulus in turn.
-/
import Canon.Lemmas.Topology.CircleDegree
import Canon.MarkedSurface.BandGraph.Witnesses.AnnulusLoop
import Canon.MarkedSurface.SnakeGraph.Witnesses.WindingArc

/-!
# Loops around the core of the annulus turn once

A closed loop that crosses the arc `0` and then the arc `1` lifts to the strip from a triangle to
its next translate, so it goes round the annulus once, in the positive direction. Loops that are
freely homotopic go round equally often, so none of these is homotopic to the reversed core.
-/

open Set Surface Surface.CutExamples Skein.AnnulusTriangles
open scoped Manifold Real

noncomputable section

namespace MarkedSurface.TestLoops

/-- The angle of a closed loop in the annulus, as a map of the circle to itself. -/
def loopAngle : C({x : Annulus // x ∉ (↑AnnulusModel.marked : Set Annulus)}, Circle) :=
  ⟨fun x => WindingArc.angle x.1, WindingArc.continuous_angle.comp continuous_subtype_val⟩

/-- A closed loop that crosses the arc `0` and then the arc `1` goes round the annulus once. -/
theorem degree_of_followsLoop {η : C(Circle, {x : Annulus // x ∉ (↑AnnulusModel.marked : Set _)})}
    (h : corePath.FollowsLoop η) : Circle.degree (loopAngle.comp η) = 1 := by
  obtain ⟨-, θ, t, b, hP, hb, -⟩ := h
  obtain ⟨F, hF⟩ := Circle.exists_lift (loopAngle.comp η)
  choose m hm using WindingArc.exists_turns hP (X := fun s => F (θ + 2 * π * s) / (2 * π))
    (by fun_prop) fun s _ => by rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', hF]; rfl
  obtain ⟨-, ht, ht0, ht1, -, -, hon⟩ := hP
  have step := fun j : Fin 2 => WindingArc.crossing_step (corePath.side_exit j)
    (corePath.side_entry j) (corePath.exit_ne_entry j)
    (hm j.castSucc _ ⟨(ht Fin.castSucc_lt_succ).le, le_rfl⟩).1
    (hm j.succ _ ⟨le_rfl, (ht Fin.castSucc_lt_succ).le⟩).1 (hon j).1 (hon j).2
    ((hm j.castSucc _ ⟨(ht Fin.castSucc_lt_succ).le, le_rfl⟩).2.2.symm.trans
      (hm j.succ _ ⟨le_rfl, (ht Fin.castSucc_lt_succ).le⟩).2.2)
  have e0 : 2 * m 1 + 1 = 2 * m 0 + 0 + 1 :=
    ((step 0).resolve_right fun e => absurd e.2 (show (0 : Fin 2) ≠ 1 by decide)).1
  have e1 : 2 * m 2 + 0 = 2 * m 1 + 1 + 1 :=
    ((step 1).resolve_right fun e => absurd e.2 (show (1 : Fin 2) ≠ 0 by decide)).1
  have h0 : F (θ + 2 * π * 0) / (2 * π) = m 0 + squarePoint 0 (b 0 0) 0 :=
    (hm 0 0 ⟨ht0.le, ht0 ▸ ht.monotone (Fin.zero_le _)⟩).2.2
  have h1 : F (θ + 2 * π * 1) / (2 * π) = m 2 + squarePoint 0 (b 2 1) 0 :=
    (hm 2 1 ⟨ht1 ▸ ht.monotone (Fin.le_last _), ht1.ge⟩).2.2
  rw [div_eq_iff Real.two_pi_pos.ne'] at h0 h1
  refine Circle.degree_eq_of_lift F.continuous hF (t := θ) ?_
  have e2 : m 2 = m 0 + 1 := by omega
  have hb' : b 0 0 = b 2 1 := hb
  rw [mul_one, ← hb', e2] at h1
  rw [mul_zero, add_zero] at h0
  rw [h1, h0]
  push_cast
  ring

/-- The core run through backwards is not homotopic to a loop that crosses the arc `0` and then the
arc `1`. -/
theorem not_followsLoop_of_homotopic_inv
    {η : C(Circle, {x : Annulus // x ∉ (↑AnnulusModel.marked : Set _)})}
    (h : ((turned 1).comp ⟨fun z => z⁻¹, continuous_inv⟩).Homotopic η) :
    ¬ corePath.FollowsLoop η := fun hη => by
  have e := Circle.degree_eq_of_homotopic (ContinuousMap.Homotopic.comp (.refl loopAngle) h)
  have e1 : Circle.degree ⟨fun z => z⁻¹, continuous_inv⟩ = -1 := by
    simpa only [zpow_neg_one] using Circle.degree_zpow (-1)
  rw [degree_of_followsLoop hη, ← ContinuousMap.comp_assoc, Circle.degree_comp,
    degree_of_followsLoop followsLoop_corePath, e1] at e
  omega

end MarkedSurface.TestLoops

end
