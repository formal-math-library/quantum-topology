import Canon.Hopf.QuantumTrace

/-!
# Pivotal elements: the two conditions agree

`Hopf.IsPivotalElem` asks of a group-like element `g` that `S (S x) = g * x * S g`. The lemmas on
ribbon Hopf algebras ask that `g * x = S (S x) * g`. The two conditions have the same members:
`SharedLemmasB.isPivotalElem_iff`.
-/

open HopfAlgebra Hopf

namespace SharedLemmasB

variable {R A : Type*} [CommSemiring R] [Semiring A] [HopfAlgebra R A] {g : A}

/-- **Pivotal elements.** An element is pivotal exactly when it is group-like and multiplication
by it on the left is multiplication by it on the right after the square of the antipode. -/
theorem isPivotalElem_iff : IsPivotalElem R g ↔
    IsGroupLikeElem R g ∧ ∀ x : A, g * x = antipode R (antipode R x) * g := by
  refine ⟨fun h => ⟨h.isGroupLikeElem, fun x => ?_⟩, fun ⟨hg, h⟩ => ⟨hg, fun x => ?_⟩⟩
  · rw [h.antipode_antipode, mul_assoc, h.isGroupLikeElem.antipode_mul_cancel, mul_one]
  · rw [h, mul_assoc, hg.mul_antipode_cancel, mul_one]

end SharedLemmasB
