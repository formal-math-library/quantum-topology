/-
The Euler characteristic of the union of two disjoint compact sets.
-/
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerCover

/-!
# The Euler characteristic of a disjoint union of compact sets

## Main results

* `Manifold3.DoubleSum.hasEulerChar_union_of_disjoint`
-/

noncomputable section

open Set Topology

namespace Manifold3.DoubleSum

open Canon

variable {N : Type} [TopologicalSpace N]

/-- Two disjoint compact sets with Euler characteristics make one with their sum. -/
theorem hasEulerChar_union_of_disjoint [T2Space N] {A B : Set N} (hA : IsCompact A)
    (hB : IsCompact B) (hd : Disjoint A B) {a b : ℤ} (ha : HasEulerChar A a)
    (hb : HasEulerChar B b) :
    HasEulerChar ↥(A ∪ B) (a + b) := by
  classical
  have := isCompact_iff_compactSpace.1 hA
  have := isCompact_iff_compactSpace.1 hB
  let f : A ⊕ B → ↥(A ∪ B) := Sum.elim (fun x => ⟨x.1, Or.inl x.2⟩) fun x => ⟨x.1, Or.inr x.2⟩
  have hf : Continuous f := Continuous.sumElim (continuous_subtype_val.subtype_mk _)
    (continuous_subtype_val.subtype_mk _)
  refine (ha.sum hb).of_homeomorph
    (hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨?_, ?_⟩))
  · rintro (x | x) (y | y) hxy <;>
      have h := congrArg Subtype.val hxy <;> simp only [f, Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact (hd.le_bot ⟨x.2, h ▸ y.2⟩).elim
    · exact (hd.le_bot ⟨h ▸ y.2, x.2⟩).elim
    · exact congrArg Sum.inr (Subtype.ext h)
  · rintro ⟨x, hx | hx⟩
    exacts [⟨Sum.inl ⟨x, hx⟩, rfl⟩, ⟨Sum.inr ⟨x, hx⟩, rfl⟩]

end Manifold3.DoubleSum

end
