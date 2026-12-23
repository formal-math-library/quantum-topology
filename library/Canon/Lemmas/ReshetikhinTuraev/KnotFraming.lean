/-
The blackboard framing of a closed braid that is a knot.
-/
import Canon.Lemmas.Braid.ExponentSum
import Canon.Lemmas.QuantumInvariant.WordTrace
import Canon.Lemmas.ReshetikhinTuraev.LinkingMatrix

/-!
# The framing of a closed braid with one component

When the strands of a braid word form one cycle, the closure has one component, every crossing
is a crossing of this component with itself, and the diagonal entry of the linking matrix of the
word, the blackboard framing of the closure, is the exponent sum of the word.
-/

namespace ReshetikhinTuraev

/-- **Framing.** The blackboard framing of the closure of a braid word whose closure is a
knot is the writhe of the word. -/
theorem linkingMatrix_self_eq_wordWrithe {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (hcyc : ∀ j k : Fin n, (Braid.strandPerm w).SameCycle j k) (c : Component w) :
    linkingMatrix w c c = QuantumInvariant.wordWrithe w := by
  obtain ⟨a₀, rfl⟩ := Component.mk_surjective w c
  have hmk : ∀ a : Fin n, Component.mk w a = Component.mk w a₀ := fun a =>
    (Component.mk_eq_mk_iff w a a₀).2 (hcyc a a₀)
  have h2 := two_mul_linkingMatrix w (Component.mk w a₀) (Component.mk w a₀)
  have hsum : (∑ a, ∑ b, if Component.mk w a = Component.mk w a₀ ∧
      Component.mk w b = Component.mk w a₀ then crossing w a b else 0) =
      ∑ a, ∑ b, crossing w a b :=
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => if_pos ⟨hmk a, hmk b⟩
  rw [hsum, sum_sum_crossing] at h2
  have hw : QuantumInvariant.wordWrithe w =
      (w.countP fun x => x.2 = true : ℤ) - (w.countP fun x => x.2 = false) :=
    Braid.BraidGroup.toAdd_exponentSum_mk w
  rw [hw]
  omega

end ReshetikhinTuraev
