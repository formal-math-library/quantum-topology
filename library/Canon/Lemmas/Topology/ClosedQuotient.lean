/-
Quotient maps and closed maps with the same fibres: the closed embedding of the quotient.
-/
import Mathlib.Topology.Maps.Basic

/-!
# Closed embeddings of quotients

`Manifold3.exists_isClosedEmbedding_of_isQuotientMap`: a continuous closed map with the same fibres
as a quotient map descends to a closed embedding of the quotient. It recognises a subspace as the
result of gluing, without compactness.
-/

open Set Topology

namespace Manifold3

/-- A continuous closed map `F` with the same fibres as a quotient map `π` descends to a closed
embedding of the quotient. -/
theorem exists_isClosedEmbedding_of_isQuotientMap {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {π : X → Y} (hπ : IsQuotientMap π) {F : X → Z}
    (hF : Continuous F) (hcl : IsClosedMap F) (h : ∀ a b, π a = π b ↔ F a = F b) :
    ∃ j : Y → Z, IsClosedEmbedding j ∧ ∀ a, j (π a) = F a := by
  have hsurj := hπ.surjective
  have hj : ∀ a, F (Function.surjInv hsurj (π a)) = F a := fun a =>
    (h _ _).1 (Function.surjInv_eq hsurj (π a))
  refine ⟨fun y => F (Function.surjInv hsurj y), ?_, hj⟩
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap ?_ ?_ ?_
  · rw [hπ.continuous_iff]
    have hcomp : (fun y => F (Function.surjInv hsurj y)) ∘ π = F := funext hj
    rw [hcomp]
    exact hF
  · intro y y' hyy'
    obtain ⟨a, rfl⟩ := hsurj y
    obtain ⟨b, rfl⟩ := hsurj y'
    have hab : F a = F b := by rw [← hj a, ← hj b]; exact hyy'
    exact (h a b).2 hab
  · intro C hC
    have himg : (fun y => F (Function.surjInv hsurj y)) '' C = F '' (π ⁻¹' C) := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨a, rfl⟩ := hsurj y
        exact ⟨a, hy, (hj a).symm⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨π a, ha, hj a⟩
    rw [himg]
    exact hcl _ (hC.preimage hπ.continuous)

end Manifold3
