/-
Pairs that satisfy the relations of the punctured torus: the two versions agree.
-/
import Canon.Other.Proofs.Lemmas.QuantumInvariant.TwistMonodromy.TorusPair
import Canon.Published3.Skein.PuncturedTorus

/-!
# Pairs of curves of the punctured torus

The proofs about the monodromy of twists use, for two elements of a complex algebra, the deformed
bracket, the loop round the puncture, the relations of a torus pair and the two twists.  They are
the official notions of `Published3.PuncturedTorus`, at every parameter `A` for which
`δ = A² - A⁻²` is invertible.  At the other parameters the bracket of the proofs divides by zero
and is zero, and the official notions do not apply.

## Main results

* `Published3.Links.torusBracket_eq`, `Published3.Links.torusBoundary_eq`,
  `Published3.Links.turnFirst_eq`, `Published3.Links.turnSecond_eq`: the operations.
* `Published3.Links.isTorusPair_iff`: the relations.
-/

namespace Published3.Links

open Canon.TwistMonodromy

variable {B : Type*} [Ring B] [Algebra ℂ B] (A : ℂˣ) [Invertible (Kauffman.delta A)]

/-- **The deformed bracket is the official bracket.** -/
theorem torusBracket_eq (a b : B) : torusBracket A a b = PuncturedTorus.bracket A a b := by
  rw [torusBracket, PuncturedTorus.bracket, invOf_eq_inv]
  rfl

/-- **The loop round the puncture is the official one**, at the two elements and their bracket. -/
theorem torusBoundary_eq (a b : B) :
    torusBoundary A a b = PuncturedTorus.boundary A a b (PuncturedTorus.bracket A a b) := by
  rw [torusBoundary, PuncturedTorus.boundary, torusBracket_eq, Algebra.algebraMap_eq_smul_one]

/-- **The twist along the first curve is the official one.** -/
theorem turnFirst_eq (p : B × B) : turnFirst A p = PuncturedTorus.twistFirst A p := by
  rw [turnFirst, PuncturedTorus.twistFirst, torusBracket_eq]

/-- **The twist along the second curve is the official one.** -/
theorem turnSecond_eq (p : B × B) : turnSecond A p = PuncturedTorus.twistSecond A p := by
  rw [turnSecond, PuncturedTorus.twistSecond, torusBracket_eq]

/-- The third curve is the bracket of the first two, for which one of the relations holds. -/
theorem torusBracket_eq_iff (a b c : B) :
    torusBracket A a b = c ↔ deformedCommutator A a b - Kauffman.delta A • c = 0 := by
  rw [torusBracket_eq, PuncturedTorus.bracket, invOf_smul_eq_iff, sub_eq_zero]

/-- **The relations of a torus pair are the official relations of a pair of curves**, with the same
scalar for the loop round the puncture. -/
theorem isTorusPair_iff (e : ℂ) (a b : B) :
    IsTorusPair A e a b ↔ PuncturedTorus.IsCurvePair A e a b := by
  have h : ∀ c : B, Skein.cyclicCommutatorRelators A ![a, b, c] ⊆ {0} ↔
      torusBracket A a b = c ∧ torusBracket A b c = a ∧ torusBracket A c a = b := fun c => by
    simp only [torusBracket_eq_iff]
    refine Set.range_subset_iff.trans ⟨fun h => ⟨h 0, h 1, h 2⟩, fun h i => ?_⟩
    fin_cases i
    exacts [h.1, h.2.1, h.2.2]
  have hb : torusBoundary A a b = e • 1 ↔
      PuncturedTorus.boundary A a b (torusBracket A a b) = algebraMap ℂ B e := by
    rw [torusBoundary_eq, torusBracket_eq, Algebra.algebraMap_eq_smul_one]
  simp only [PuncturedTorus.IsCurvePair, h]
  refine ⟨fun h => ⟨_, ⟨rfl, h.1, h.2⟩, hb.1 h.3⟩, ?_⟩
  rintro ⟨_, ⟨rfl, h₁, h₂⟩, h₃⟩
  exact ⟨h₁, h₂, hb.2 h₃⟩

end Published3.Links
