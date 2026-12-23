import Canon.LanglandsStatement.SatakeFunctor.RootSet

/-!
# Runs of steps at one point

Over an operation with one label the steps are in a line.  So the node after an earlier run is the
one before the later run that follows it, and no two runs can follow each other in both orders.

## Main results

* `LanglandsStatement.RootSet.IsSplit.after_left`: the node between two runs.
* `LanglandsStatement.RootSet.IsSplit.not_symm`: the order of two runs is determined.
-/

universe w

open CategoryTheory LanglandsStatement LanglandsStatement.FactorisationOperation

namespace LanglandsStatement.RootSet

variable {ρ : FactorisationOperation.{w}} [Subsingleton (Label ρ)]

/-- A Hecke input reaches the label. -/
theorem reaches_of_mem {a : Fin ρ.src.index.card} (ha : a ∈ heckeInputs ρ) (j : Label ρ) :
    Reaches ρ a j :=
  ⟨ha.2, 0, Subsingleton.elim _ _⟩

theorem labels_eq_univ (D : RootSet ρ) : D.labels = Set.univ :=
  Set.eq_univ_of_forall fun j =>
    D.nonempty.imp fun _ ha => ⟨ha, reaches_of_mem (D.subset_heckeInputs ha) j⟩

variable {D D₁ D₂ D₃ : RootSet ρ}

/-- There is one set just before a run. -/
theorem IsBefore.eq {U V : Set (Fin ρ.src.index.card)} (hU : D.IsBefore U) (hV : D.IsBefore V) :
    U = V := by
  ext a
  by_cases ha : a ∈ heckeInputs ρ
  · let j : Label ρ := ρ.hom.label a ρ.root ha.2 0
    exact hU.mem_iff hV (reaches_of_mem ha j)
      ⟨j, D.labels_eq_univ.ge trivial, (colour ρ).cluster.refl j⟩
  · exact iff_of_false (fun h => ha (hU.subset h)) fun h => ha (hV.subset h)

namespace IsSplit

variable (h : IsSplit D₁ D₂ D₃)
include h

theorem before_left : D₁.before = D₃.before :=
  ChainNode.ext (D₁.labels_eq_univ.trans D₃.labels_eq_univ.symm) rfl
    (D₁.isBefore_before.eq h.isBefore_left)

theorem middle_eq : h.middle = D₁.after :=
  ChainNode.ext (D₃.labels_eq_univ.trans D₁.labels_eq_univ.symm) rfl
    (congrArg (· ∪ D₁.carrier) (congrArg ChainNode.inputs h.before_left.symm))

theorem before_right : D₂.before = h.middle :=
  ChainNode.ext (D₂.labels_eq_univ.trans D₃.labels_eq_univ.symm) rfl
    (D₂.isBefore_before.eq h.isBefore_right)

/-- **The node between two runs** is after the first and before the second. -/
theorem after_left : D₁.after = D₂.before :=
  h.middle_eq.symm.trans h.before_right.symm

theorem after_right : D₂.after = D₃.after :=
  ChainNode.ext (D₂.labels_eq_univ.trans D₃.labels_eq_univ.symm) rfl <|
    (congrArg (· ∪ D₂.carrier) (congrArg ChainNode.inputs h.before_right)).trans
      ((Set.union_assoc _ _ _).trans (congrArg (D₃.before.inputs ∪ ·) h.union_eq))

/-- **Two runs follow each other in one order only.** -/
theorem not_symm : ¬ IsSplit D₂ D₁ D₃ := fun h' => by
  obtain ⟨a, ha⟩ := D₁.nonempty
  obtain ⟨b, hb⟩ := D₂.nonempty
  let j : Label ρ := ρ.hom.label a ρ.root (D₁.subset_heckeInputs ha).2 0
  have hj {c : Fin ρ.src.index.card} (hc : c ∈ heckeInputs ρ) :
      (colour ρ).cluster (ρ.hom.label c ρ.root hc.2 0) j := by
    rw [Subsingleton.elim (ρ.hom.label c ρ.root hc.2 0) j]
  have ha' := D₁.subset_heckeInputs ha
  have hb' := D₂.subset_heckeInputs hb
  rcases ρ.hom.before_total ρ.root j a b ⟨ha'.1, ha'.2, 0, hj ha'⟩ ⟨hb'.1, hb'.2, 0, hj hb'⟩
    (fun e => Set.disjoint_left.1 h.disjoint ha (e ▸ hb)) with hab | hab
  · exact h'.not_precedes hb ha ⟨j, hab⟩
  · exact h.not_precedes ha hb ⟨j, hab⟩

end IsSplit

end LanglandsStatement.RootSet
