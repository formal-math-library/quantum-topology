/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# A Hausdorff space in two compact parts

Two continuous injections of compact spaces into a Hausdorff space with complementary images
give a homeomorphism from the sum of the two spaces.

## Main definitions

* `Homeomorph.ofIsComplRange`: the homeomorphism.
-/

open Set

namespace Homeomorph

variable {A B Y : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace Y]
  [CompactSpace A] [CompactSpace B] [T2Space Y] {f : A → Y} {g : B → Y}

/-- The homeomorphism from a sum of compact spaces onto a Hausdorff space given by continuous
injections with complementary images. -/
noncomputable def ofIsComplRange (hf : Continuous f) (hg : Continuous g)
    (hif : Function.Injective f) (hig : Function.Injective g)
    (h : IsCompl (range f) (range g)) : A ⊕ B ≃ₜ Y :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective (Sum.elim f g)
    ⟨hif.sumElim hig fun a b e => disjoint_left.1 h.disjoint ⟨a, rfl⟩ ⟨b, e.symm⟩, fun y => by
      rcases (h.sup_eq_top.ge (mem_univ y) : y ∈ range f ∪ range g) with ⟨a, rfl⟩ | ⟨b, rfl⟩
      exacts [⟨Sum.inl a, rfl⟩, ⟨Sum.inr b, rfl⟩]⟩) (hf.sumElim hg)

end Homeomorph
