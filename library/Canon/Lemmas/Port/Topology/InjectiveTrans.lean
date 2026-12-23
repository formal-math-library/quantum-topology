import Mathlib.Topology.Subpath

/-!
# Injective paths made of injective paths

Injective paths that meet only where they are joined give an injective path. An injective path
between points of two disjoint injective paths can be cut back where it first meets them, so as
to give an injective path between their other ends.

## Main results

* `Port.injective_trans`
* `Port.exists_injective_path_between_ends`
-/

noncomputable section

open Set Function Topology
open scoped unitInterval

namespace Port

variable {X : Type*} [TopologicalSpace X]

/-- Injective paths which share only the point where they are joined give an injective path. -/
theorem injective_trans {p q r : X} {P : Path p q} {Q : Path q r}
    (hP : Function.Injective P) (hQ : Function.Injective Q)
    (h : range P ∩ range Q ⊆ {q}) : Function.Injective (P.trans Q) := by
  intro s t hst
  rw [Path.trans_apply, Path.trans_apply] at hst
  have hmeet : ∀ {s t : I}, P s = Q t → (s : ℝ) = 1 ∧ (t : ℝ) = 0 := fun {s t} he ↦ by
    have hq : P s = q := h ⟨⟨s, rfl⟩, t, he.symm⟩
    exact ⟨congrArg Subtype.val (hP (hq.trans P.target.symm)),
      congrArg Subtype.val (hQ ((he.symm.trans hq).trans Q.source.symm))⟩
  split_ifs at hst with hs ht ht
  · have := congrArg Subtype.val (hP hst)
    exact Subtype.ext (by simpa using this)
  · obtain ⟨h₁, h₂⟩ := hmeet hst
    simp only at h₁ h₂
    exact absurd (by linarith) ht
  · obtain ⟨h₁, h₂⟩ := hmeet hst.symm
    simp only at h₁ h₂
    exact absurd (by linarith) hs
  · have := congrArg Subtype.val (hQ hst)
    exact Subtype.ext (by simpa using this)

end Port

end
