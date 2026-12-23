/-
The ends of the chains with zero `low` in the tower of a weight.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Configuration.Hyperplane.Defs
import Canon.Lemmas.QuantumGroup.Positivity.Word.Cascade

/-!
# The ends of the first chains

In the tower of a weight only the nodes of the first chains have zero `low`, so the node at level
`0` of the first chain ends the chain of its block.

## Main results

* `QuantumGroup.PositivityRoute.Stage.isChainEnd_tower`
-/

open Finset HodgeRiemann

namespace QuantumGroup.PositivityRoute.Stage

variable {I : Type} [Fintype I] [DecidableEq I] {ν : I → ℕ} {N : ℕ}

/-- The level `0` of every first chain has codimension `ν i`, zero `low` and no node with zero
`low` inside it. -/
def HasFirstEnds (S : Stage ν N) : Prop :=
  ∀ i, ((S.first i 0).map S.codim).getD 0 = ν i ∧ (∀ s, S.first i 0 = some s → S.low s = none) ∧
    ∀ r, S.nodeBlock r = i → S.low r = none → S.up r ≠ S.first i 0

theorem hasFirstEnds_base : (base ν N).HasFirstEnds := by
  intro i
  refine ⟨?_, fun _ _ => rfl, fun n hb _ hu => ?_⟩
  · show ((baseChain ν i 0).map (base ν N).codim).getD 0 = ν i
    by_cases h : 0 < ν i
    · have := codim_base (ν := ν) (N := N) ⟨i, ⟨0, h⟩⟩
      rw [show baseChain ν i 0 = some (nodeIndex ν ⟨i, ⟨0, h⟩⟩) from dif_pos h]
      simpa using this
    · simp [baseChain, Nat.eq_zero_of_not_pos h]
  · obtain ⟨v, rfl⟩ := (nodeIndex ν).surjective n
    obtain rfl : v.1 = i := (nodeBlock_base (N := N) v).symm.trans hb
    have hu' : baseChain ν v.1 v.2.succ = baseChain ν v.1 0 := (up_base (N := N) v).symm.trans hu
    have hpos : 0 < ν v.1 := lt_of_le_of_lt (Nat.zero_le _) v.2.isLt
    rw [show baseChain ν v.1 0 = some (nodeIndex ν ⟨v.1, ⟨0, hpos⟩⟩) from dif_pos hpos,
      baseChain] at hu'
    split_ifs at hu' with h
    have := (nodeIndex ν).injective (Option.some.inj hu')
    simp at this

variable {S : Stage ν N}

theorem HasFirstEnds.push (h : S.HasFirstEnds) (hS : S.IsGood) (i : I) (a b : Fin (ν i)) :
    (S.push i a b).HasFirstEnds := by
  intro j
  obtain ⟨h₁, h₂, h₃⟩ := h j
  refine ⟨?_, fun s hs => ?_, fun r => ?_⟩
  · refine Eq.trans ?_ h₁
    show (((S.first j 0).map Fin.castSucc).map (Fin.snoc S.codim _)).getD 0 = _
    cases S.first j 0 <;> simp
  · obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hs
    show (Fin.snoc (fun r => (S.low r).map Fin.castSucc) _ : Fin (S.numNodes + 1) → _)
      t.castSucc = none
    simp [h₂ t ht]
  · induction r using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last, Option.map_eq_none_iff]
      exact fun _ hl => absurd hl (hS.chain_ne_none i a)
    | cast r =>
      simp only [Fin.snoc_castSucc, Option.map_eq_none_iff]
      intro hb hl hu
      exact h₃ r hb hl (Option.map_injective (Fin.castSucc_injective _) hu)

theorem HasFirstEnds.pushList (h : S.HasFirstEnds) (hS : S.IsGood) (l : List (Exchange ν)) :
    (S.pushList l).HasFirstEnds := by
  induction l generalizing S with
  | nil => exact h
  | cons e l ih => exact ih (h.push hS e.vertex e.lower e.upper) (hS.push e.succ_eq)

/-- The level `0` of a first chain of the tower ends its chain unless the chain is full. -/
theorem isChainEnd_tower (i : I) :
    (∀ s, (tower ν N).first i 0 = some s →
        (tower ν N).nodeBlock s = i ∧ (tower ν N).low s = none) ∧
      (#((tower ν N).config.blockSet i) ≤
          (((tower ν N).first i 0).map (tower ν N).codim).getD 0 + 1 ∨
        (tower ν N).config.IsChainEnd i ((tower ν N).first i 0)) := by
  obtain ⟨h₁, h₂, h₃⟩ := (hasFirstEnds_base (N := N) (ν := ν)).pushList isGood_base
    (cascadeExchanges ν) i
  have hb := fun s hs => (isGood_tower (ν := ν) (N := N)).first_block i 0 s hs
  refine ⟨fun s hs => ⟨hb s hs, h₂ s hs⟩, ?_⟩
  refine (Nat.lt_or_ge (ν i) #((tower ν N).config.blockSet i)).symm.imp
    (fun h => ?_) fun h => ⟨hb, h₂, h₃, ?_⟩
  · rw [h₁]
    exact h.trans (Nat.le_succ _)
  · exact lt_of_eq_of_lt h₁ h

end QuantumGroup.PositivityRoute.Stage
