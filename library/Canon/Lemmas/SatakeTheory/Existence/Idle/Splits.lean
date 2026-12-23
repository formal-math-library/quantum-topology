import Canon.Lemmas.LanglandsTheory.ChainSections.Agreeing
import Canon.Lemmas.SatakeTheory.Existence.Idle.Agreement
import Canon.Lemmas.SatakeTheory.Existence.Idle.Runs

/-!
# Idle parts of runs

A run is idle when the bundles before and after it agree around any labels beyond those that it
reaches.  So a run split into an earlier and a later idle one is idle.

## Main results

* `SatakeTheory.isIdleRun_iff_nodesAgree`: a run is idle when its ends agree around more labels.
* `SatakeTheory.isIdleRun_left_iff`, `SatakeTheory.isIdleRun_right_iff`: for the parts of a split run.
* `SatakeTheory.IsIdleRun.of_isSplit`: two idle parts make an idle run.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsTheory
open LanglandsStatement.FactorisationOperation

namespace SatakeTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]
  {A : ChainPoint.{u, w} X (hopfGroup k H)} {n n' : ChainNode A.operation}
  {L : Set (Label A.operation)}

/-- A node restricts from one with the same restrictions around its labels. -/
theorem le_around_of_around_le {ρ : FactorisationOperation.{w}} {m n : ChainNode ρ}
    {L : Set (Label ρ)} (hm : m.punctured = ∅) (h : n.around L ≤ m) : m ≤ n.around m.support :=
  ⟨subset_rfl, fun j hj _ => by rwa [hm] at hj, fun a e j hj hn => by
    have := h.2.2 a (fun e' => e e'.symm) j hj hn
    rwa [hm] at this⟩

/-- **A run is idle when the bundles before and after it agree around more labels.** -/
theorem isIdleRun_iff_nodesAgree {D : RootSet A.operation} (hL : D.labels ⊆ L)
    (h : ChainNode.AgreesOff n n' L) (hb : n.around L ≤ D.before) (ha : n'.around L ≤ D.after)
    (hd : ∀ a, ¬ (a ∈ n.inputs ↔ a ∈ n'.inputs) → ∀ j, Reaches A.operation a j → j ∈ D.labels) :
    IsIdleRun A D ↔ UnitLocus.NodesAgree A h.around_le (n'.around_le_offPoints L)
      (𝟙 ((n.around L).disc A.points)) := by
  have hD : ChainNode.AgreesOff n n' D.labels := fun a ha j hj _ => hd a ha j hj
  have hb' : D.before ≤ n.around D.labels := le_around_of_around_le rfl hb
  have ha' : D.after ≤ n'.around D.labels := le_around_of_around_le rfl ha
  have hm' : D.after.offPoints D.labels ≤ n'.offPoints D.labels :=
    ⟨subset_rfl, fun _ hj _ => hj, fun a e j hj hn => (ha'.2.2 a e j hj hn).elim⟩
  refine ⟨fun hi => UnitLocus.nodesAgree_of_around hL (fun a ha j hj _ => hd a ha j hj) hD h
    (UnitLocus.NodesAgree.mono hi rfl hb' ha' hm' _ _ _ rfl), fun hi => ?_⟩
  let m : ChainNode A.operation :=
    { n' with
      support := L
      punctured := D.labels
      punctured_subset := hL }
  have h₀ : n.around L ≤ m := ⟨subset_rfl, fun _ hj => hj.elim, fun a ha j hj _ => hd a ha j hj⟩
  have h₁ : n'.around L ≤ m := ⟨subset_rfl, fun _ hj => hj.elim, fun _ ha => absurd Iff.rfl ha⟩
  have hm : m ≤ n'.offPoints L := ⟨subset_rfl, fun _ hj _ => hL hj, fun _ ha => absurd Iff.rfl ha⟩
  have hm₁ : m ≤ D.after.offPoints D.labels :=
    ⟨hL, fun _ hj _ => hj, fun a e j hj hn => (ha.2.2 a e j hj hn).elim⟩
  exact UnitLocus.NodesAgree.mono (hi.of_le rfl h₀ h₁ hm rfl rfl) rfl hb ha hm₁ _ _ _ rfl

section Split

variable {D₁ D₂ D₃ : RootSet A.operation} (h : RootSet.IsSplit D₁ D₂ D₃)

include h

/-- The earlier part of a split run is idle when the bundles before the run and between its parts
agree around the labels of the run. -/
theorem isIdleRun_left_iff : IsIdleRun A D₁ ↔
    UnitLocus.NodesAgree A h.agreesOff_before_middle.around_le
      (h.middle.around_le_offPoints D₃.labels) (𝟙 ((D₃.before.around D₃.labels).disc A.points)) :=
  isIdleRun_iff_nodesAgree h.labels_left h.agreesOff_before_middle h.before_le_left
    h.middle_le_left fun _ ha _ hj =>
      ⟨_, by_contra fun h' => ha ⟨Or.inl, fun h'' => h''.resolve_right h'⟩, hj⟩

/-- The later part of a split run is idle when the bundles between its parts and after the run
agree around the labels of the run. -/
theorem isIdleRun_right_iff : IsIdleRun A D₂ ↔
    UnitLocus.NodesAgree A h.agreesOff_middle_after.around_le
      (D₃.after.around_le_offPoints D₃.labels) (𝟙 ((h.middle.around D₃.labels).disc A.points)) :=
  isIdleRun_iff_nodesAgree h.labels_right h.agreesOff_middle_after h.middle_le_right
    h.after_le_right fun _ ha _ hj =>
      ⟨_, by_contra fun h' => ha ⟨fun h'' => h''.imp id fun h₁ => h.subset_left h₁,
        fun h'' => h''.imp id fun h₃ => (h.mem_or_mem h₃).resolve_right h'⟩, hj⟩

/-- **A run split into an earlier and a later idle one is idle.** -/
theorem IsIdleRun.of_isSplit (h₁ : IsIdleRun A D₁) (h₂ : IsIdleRun A D₂) : IsIdleRun A D₃ := by
  have e₁ := UnitLocus.NodesAgree.mono ((isIdleRun_left_iff h).1 h₁) rfl le_rfl le_rfl
    (ChainSections.offPoints_le_offPoints h.agreesOff_middle_after)
    D₃.agreesOff_before_after.around_le h.agreesOff_middle_after.around_le
    (𝟙 ((D₃.before.around D₃.labels).disc A.points)) rfl
  exact e₁.trans ((isIdleRun_right_iff h).1 h₂) _ (Category.comp_id _)

end Split

end SatakeTheory

end
