/-
Symmetries of completed coverings.
-/
import Canon.Lemmas.CassonGordon.SliceCover.BranchedCompletion
import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Symmetries of completions

A group acting compatibly on a covering and on its base, carrying the branch set into itself, acts
on the completion, and the points over the branch set are moved as their images.

## Main definitions

* `FarTopology.CG.completionAction`: the action on the completion.

## Main results

* `FarTopology.CG.continuousConstSMul_completion`: the action is continuous.
* `FarTopology.CG.completion_smul_eq_self_iff`: its fixed points.
-/

open Set Topology CassonGordon

noncomputable section

namespace FarTopology.CG

variable {X : Type} [TopologicalSpace X] {Z : Set X} {E : Type} [TopologicalSpace E]
  {p : E → ↥Zᶜ}

variable {G : Type*} [Group G] [MulAction G E] [MulAction G X]

/-- The action on the completion of compatible actions on the covering and on the base. -/
@[reducible] def completionAction (hZ : ∀ (c : G), ∀ x ∈ Z, c • x ∈ Z) :
    MulAction G (Completion p) where
  smul c := Completion.map (c • ·) fun z => ⟨c • (z : X), hZ c z z.2⟩
  one_smul u := by
    rcases Completion.exists_eq u with ⟨a, rfl⟩ | ⟨z, rfl⟩
    · exact congrArg Completion.ofCover (one_smul G a)
    · exact congrArg Completion.ofBranch (Subtype.ext (one_smul G (z : X)))
  mul_smul c d u := by
    rcases Completion.exists_eq u with ⟨a, rfl⟩ | ⟨z, rfl⟩
    · exact congrArg Completion.ofCover (mul_smul c d a)
    · exact congrArg Completion.ofBranch (Subtype.ext (mul_smul c d (z : X)))

variable (hG : ∀ (c : G) (a : E), (p (c • a) : X) = c • (p a : X))
  (hZ : ∀ (c : G), ∀ x ∈ Z, c • x ∈ Z)

omit [TopologicalSpace X] [TopologicalSpace E] in
/-- The action on the points of the covering. -/
theorem completion_smul_ofCover (c : G) (a : E) :
    letI := completionAction (p := p) hZ
    c • Completion.ofCover (p := p) a = Completion.ofCover (c • a) :=
  rfl

omit [TopologicalSpace X] [TopologicalSpace E] in
/-- The action on the points over the branch set. -/
theorem completion_smul_ofBranch (c : G) (z : Z) :
    letI := completionAction (p := p) hZ
    c • Completion.ofBranch (p := p) z = Completion.ofBranch ⟨c • (z : X), hZ c z z.2⟩ :=
  rfl

include hG in
omit [TopologicalSpace X] [TopologicalSpace E] in
/-- The projection of the completion is equivariant. -/
theorem proj_completion_smul (c : G) (u : Completion p) :
    letI := completionAction (p := p) hZ
    Completion.proj (c • u) = c • Completion.proj u := by
  rcases Completion.exists_eq u with ⟨a, rfl⟩ | ⟨z, rfl⟩
  · exact hG c a
  · rfl

include hG in
/-- The action on the completion is by homeomorphisms. -/
theorem continuousConstSMul_completion [ContinuousConstSMul G E] [ContinuousConstSMul G X] :
    letI := completionAction (p := p) hZ
    ContinuousConstSMul G (Completion p) :=
  letI := completionAction (p := p) hZ
  ⟨fun c => Completion.continuous_map (continuous_const_smul c) (continuous_const_smul c)
    (hG c) fun _ => rfl⟩

omit [TopologicalSpace X] [TopologicalSpace E] in
/-- The fixed points of the action on the completion: the fixed points of the covering and the
points over the fixed points of the branch set. -/
theorem completion_smul_eq_self_iff (c : G) (u : Completion p) :
    letI := completionAction (p := p) hZ
    c • u = u ↔ (∃ a, c • a = a ∧ u = Completion.ofCover a) ∨
      Completion.proj u ∈ Z ∧ c • Completion.proj u = Completion.proj u := by
  rcases Completion.exists_eq u with ⟨a, rfl⟩ | ⟨z, rfl⟩
  · rw [completion_smul_ofCover]
    refine ⟨fun h => Or.inl ⟨a, Completion.ofCover_injective h, rfl⟩, ?_⟩
    rintro (⟨b, hb, hab⟩ | ⟨h, -⟩)
    · rw [Completion.ofCover_injective hab, hb]
    · exact absurd h (p a).2
  · rw [completion_smul_ofBranch]
    refine ⟨fun h => Or.inr ⟨z.2, congrArg Completion.proj h⟩, ?_⟩
    rintro (⟨b, -, hb⟩ | ⟨-, h⟩)
    · exact absurd hb Sum.inr_ne_inl
    · exact congrArg Completion.ofBranch (Subtype.ext h)

end FarTopology.CG
