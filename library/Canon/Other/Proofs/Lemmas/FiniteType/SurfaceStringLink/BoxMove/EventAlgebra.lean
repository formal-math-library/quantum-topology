import Canon.Other.Proofs.Lemmas.FiniteType.Tree.Word
import Canon.Other.Proofs.Lemmas.FiniteType.BandCalculus.TreeSubgroup

/-!
# The algebra of an event

A further strand `q` is carried from the position `k` to the last one behind the others or in
front of them. The two ways differ by a product of loops of the last strand, so a braid on the
other strands seen from the two positions of `q` differs from itself by commutators with such
loops, which are products of conjugates of grown trees.

## Main results

* `Canon.BraidGroup.toLast_mul_behindLast`: behind after in front backwards is a product of loops;
* `Canon.BraidGroup.behindLast_conj_mul_inv_toLast_conj`: the braid seen from behind is the
  braid seen from in front times a conjugate of an element of every subgroup normal among pure
  braids that holds the commutators with single loops.
-/

noncomputable section

open scoped commutatorElement

namespace Canon

namespace BraidGroup

variable {m : ℕ}

/-- The braid `σ k σ (k + 1) ⋯` that carries the position `k` to the last one behind the others;
the inverse of `toLast m k` carries it in front. -/
def behindLast (m : ℕ) (k : ℕ) : BraidGroup (m + 1) :=
  (List.ofFn fun j : Fin (m - k) => natGen (m + 1) (k + j)).prod

theorem behindLast_of_le {k : ℕ} (h : m ≤ k) : behindLast m k = 1 := by
  simp [behindLast, Nat.sub_eq_zero_of_le h]

theorem behindLast_succ {k : ℕ} (h : k < m) :
    behindLast m k = natGen (m + 1) k * behindLast m (k + 1) := by
  have e : m - k = m - (k + 1) + 1 := by omega
  rw [behindLast, List.ofFn_congr e, List.ofFn_succ, List.prod_cons]
  simp [behindLast, Nat.add_assoc, Nat.add_comm 1]

/-- Behind, after in front backwards, is a product of loops of the last strand. -/
theorem toLast_mul_behindLast (k : ℕ) :
    toLast m k * behindLast m k ∈ (lastLoops m).range := by
  induction h : m - k generalizing k with
  | zero => simp [toLast_of_le m (show m ≤ k by omega), behindLast_of_le (show m ≤ k by omega)]
  | succ d ih =>
    have hk : k < m := by omega
    have e : toLast m k * behindLast m k =
        lastLoop m ⟨k, hk⟩ * (toLast m (k + 1) * behindLast m (k + 1)) := by
      rw [toLast_succ m hk, behindLast_succ hk, lastLoop, pow_two]
      group
    rw [e]
    exact mul_mem ⟨.of ⟨k, hk⟩, by simp [lastLoops]⟩ (ih (k + 1) (by omega))

variable {b : BraidGroup m}

/-- A subgroup normal among pure braids that holds the commutators of a braid with the loops
round single strands holds those with all loops of the last strand. -/
theorem commutator_lastLoops_mem {K : Subgroup (BraidGroup (m + 1))}
    (hK : ∀ g ∈ K, ∀ p ∈ pureBraidGroup (m + 1), p * g * p⁻¹ ∈ K)
    (h : ∀ i, ⁅inclusion m.le_succ b, lastLoop m i⁆ ∈ K) (f : FreeGroup (Fin m)) :
    ⁅inclusion m.le_succ b, lastLoops m f⁆ ∈ K := by
  set x := inclusion m.le_succ b
  have hpure : ∀ a, lastLoops m a ∈ pureBraidGroup (m + 1) := fun a =>
    lastLoops_range_le_pure ⟨a, rfl⟩
  induction f using FreeGroup.induction_on with
  | C1 => simp
  | of i => simpa [lastLoops] using h i
  | inv_of i hi =>
    have e : ⁅x, lastLoops m (FreeGroup.of i)⁻¹⁆ = (lastLoops m (.of i))⁻¹ *
        ⁅x, lastLoops m (.of i)⁆⁻¹ * ((lastLoops m (.of i))⁻¹)⁻¹ := by
      rw [map_inv]
      simp only [commutatorElement_def]
      group
    exact e ▸ hK _ (inv_mem hi) _ (inv_mem (hpure _))
  | mul a c ha hc =>
    have e : ⁅x, lastLoops m (a * c)⁆ = ⁅x, lastLoops m a⁆ *
        (lastLoops m a * ⁅x, lastLoops m c⁆ * (lastLoops m a)⁻¹) := by
      rw [map_mul]
      simp only [commutatorElement_def]
      group
    exact e ▸ mul_mem ha (hK _ hc _ (hpure a))

/-- Seen from a new strand behind and from one in front, a pure braid differs by conjugates of
its commutators with the loops round single strands. -/
theorem behindLast_conj_mul_inv_toLast_conj {K : Subgroup (BraidGroup (m + 1))}
    (hK : ∀ g ∈ K, ∀ p ∈ pureBraidGroup (m + 1), p * g * p⁻¹ ∈ K)
    (h : ∀ i, ⁅inclusion m.le_succ b, lastLoop m i⁆ ∈ K) (k : ℕ) :
    ∃ c ∈ K, behindLast m k * inclusion m.le_succ b * (behindLast m k)⁻¹ =
      (toLast m k)⁻¹ * c * toLast m k * ((toLast m k)⁻¹ * inclusion m.le_succ b * toLast m k) := by
  obtain ⟨f, hf⟩ := toLast_mul_behindLast (m := m) k
  refine ⟨lastLoops m f * inclusion m.le_succ b * (lastLoops m f)⁻¹ *
    (inclusion m.le_succ b)⁻¹, ?_, ?_⟩
  · have e := inv_mem (commutator_lastLoops_mem hK h f)
    rw [commutatorElement_def] at e
    simpa [mul_assoc] using e
  · rw [hf]
    group

end BraidGroup

end Canon
