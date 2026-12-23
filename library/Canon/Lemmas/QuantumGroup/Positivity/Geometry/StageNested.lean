/-
The stages of the tower of a weight are nested.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Geometry.NodeFrame
import Canon.Lemmas.QuantumGroup.Positivity.Word.Cascade

/-!
# Nested stages

At all choices and parameters the spaces of the two chains of a stage of the tower of a weight
increase with the level, so in its configuration a node below lies in the node above.

## Main results

* `QuantumGroup.PositivityRoute.Stage.IsNested`: the node and both chains are nested.
* `QuantumGroup.PositivityRoute.Stage.IsNested.push`
* `QuantumGroup.PositivityRoute.Stage.isNested_tower`
-/

open Finset HodgeRiemann

noncomputable section

/-- The space of a node does not depend on the block. -/
theorem HodgeRiemann.Configuration.space_some_congr {X V : Type} [Fintype X] [DecidableEq X]
    [DecidableEq V] (c : Configuration X V) (pick : Fin c.numNodes → X)
    (z : Fin c.numNodes → X → ℂ) (v w : V) (s : Fin c.numNodes) :
    c.space pick z v (some s) = c.space pick z w (some s) := rfl

namespace QuantumGroup.PositivityRoute

variable {I : Type} [Fintype I] [DecidableEq I] {ν : I → ℕ} {N : ℕ}

namespace Stage

/-- A stage is nested: its configuration is, and the spaces of both chains increase with the
level. -/
structure IsNested (S : Stage ν N) : Prop where
  config : S.config.IsNested
  first : ∀ pick, S.config.IsPick pick → ∀ z i (r : Fin (ν i)),
    S.config.space pick z i (S.first i r.castSucc) ≤ S.config.space pick z i (S.first i r.succ)
  chain : ∀ pick, S.config.IsPick pick → ∀ z i (r : Fin (ν i)),
    S.config.space pick z i (S.chain i r.castSucc) ≤ S.config.space pick z i (S.chain i r.succ)

variable (S : Stage ν N) (i : I) (a b : Fin (ν i))

theorem frame_push (q : Fin (S.numNodes + 1) → I × Fin N)
    (z : Fin (S.numNodes + 1) → I × Fin N → ℂ) :
    ∀ r : Fin S.numNodes, (S.push i a b).config.frame q z r.castSucc =
      S.config.frame (Fin.init q) (Fin.init z) r := by
  intro r
  induction r using WellFoundedLT.induction with
  | _ r ih =>
    have hopt : ∀ o : Option (Fin S.numNodes), (∀ s, o = some s → s < r) →
        (S.push i a b).config.optFrame q z (o.map Fin.castSucc) =
          S.config.optFrame (Fin.init q) (Fin.init z) o := by
      rintro (_ | s) hs
      · rfl
      · exact ih s (hs s rfl)
    funext x
    rw [Configuration.frame_eq, Configuration.frame_eq, Configuration.coefficient,
      Configuration.coefficient, up_push_castSucc, low_push_castSucc, lowSet_push,
      kernel_push, hopt (S.up r) (S.up_lt r), hopt (S.low r) (S.low_lt r)]
    rfl

theorem space_push (q : Fin (S.numNodes + 1) → I × Fin N)
    (z : Fin (S.numNodes + 1) → I × Fin N → ℂ) (j : I) (o : Option (Fin S.numNodes)) :
    (S.push i a b).config.space q z j (o.map Fin.castSucc) =
      S.config.space (Fin.init q) (Fin.init z) j o := by
  rw [Configuration.space, Configuration.space, upSet_push]
  congr 1
  rcases o with _ | s
  · rfl
  · exact S.frame_push i a b q z s

theorem lowSpace_push (q : Fin (S.numNodes + 1) → I × Fin N)
    (z : Fin (S.numNodes + 1) → I × Fin N → ℂ) (o : Option (Fin S.numNodes)) :
    (S.push i a b).config.lowSpace q z (o.map Fin.castSucc) =
      S.config.lowSpace (Fin.init q) (Fin.init z) o := by
  rw [Configuration.lowSpace, Configuration.lowSpace, lowSet_push]
  congr 1
  rcases o with _ | s
  · rfl
  · exact S.frame_push i a b q z s

variable {S i a b}

/-- Pushing keeps a good stage nested. -/
theorem IsNested.push (hS : S.IsGood) (hn : S.IsNested) (hab : (b : ℕ) = a + 1) :
    (S.push i a b).IsNested := by
  have hval := hS.isValid_push hab
  have hmid : a.succ = b.castSucc := Fin.ext (by simp [hab])
  have hinit : ∀ q, (S.push i a b).config.IsPick q → S.config.IsPick (Fin.init q) :=
    fun q hq => ((S.isPick_push i a b q).1 hq).1
  obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 (hS.chain_ne_none i a)
  have hlast : ∀ q, (S.push i a b).config.IsPick q → ∀ z,
      (S.push i a b).config.lowSpace q z ((S.chain i a.castSucc).map Fin.castSucc) ≤
        (S.push i a b).config.space q z i ((S.chain i b.succ).map Fin.castSucc) := fun q hq z => by
    rw [lowSpace_push, space_push, ht, Configuration.lowSpace_some,
      S.config.space_some_congr _ _ (S.config.nodeBlock t) i t, ← ht]
    exact (hn.chain _ (hinit q hq) _ i a).trans
      (hmid ▸ hn.chain _ (hinit q hq) _ i b)
  have hconfig : (S.push i a b).config.IsNested := fun q hq z r => by
    induction r using Fin.lastCases with
    | last =>
      rw [low_push_last, up_push_last, nodeBlock_push_last]
      exact hlast q hq z
    | cast r =>
      rw [low_push_castSucc, up_push_castSucc, nodeBlock_push_castSucc, lowSpace_push, space_push]
      exact hn.config _ (hinit q hq) _ r
  refine ⟨hconfig, fun q hq z j r => ?_, fun q hq z j r => ?_⟩
  · show (S.push i a b).config.space q z j ((S.first j r.castSucc).map Fin.castSucc) ≤
      (S.push i a b).config.space q z j ((S.first j r.succ).map Fin.castSucc)
    rw [space_push, space_push]
    exact hn.first _ (hinit q hq) _ j r
  · rcases eq_or_ne j i with rfl | hj
    · rw [push_chain_self, push_chain_self]
      rcases eq_or_ne r b with rfl | hrb
      · rw [if_pos (by simp), if_neg (by simp)]
        have h := Configuration.space_le_up (c := (S.push j a r).config) (z := z) hq (Fin.last _)
        rwa [up_push_last, nodeBlock_push_last] at h
      rcases eq_or_ne r a with rfl | hra
      · rw [if_neg (by simp; omega), if_pos (by simp; omega)]
        have h := Configuration.lowSpace_le (z := z) hval hconfig hq (Fin.last _)
        rw [low_push_last, ht] at h
        rw [ht]
        exact h.trans_eq (Configuration.space_some_congr _ _ _ _ _ _)
      · rw [if_neg (by simpa using fun h => hrb (Fin.ext h)),
          if_neg (by simp only [Fin.val_succ]; exact fun h => hra (Fin.ext (by omega))),
          space_push, space_push]
        exact hn.chain _ (hinit q hq) _ j r
    · rw [push_chain_of_ne S i a b hj, push_chain_of_ne S i a b hj, space_push, space_push]
      exact hn.chain _ (hinit q hq) _ j r

/-- Pushing along a list keeps a good stage nested. -/
theorem IsNested.pushList (hS : S.IsGood) (hn : S.IsNested) (l : List (Exchange ν)) :
    (S.pushList l).IsNested := by
  induction l generalizing S with
  | nil => exact hn
  | cons e l ih => exact ih (hS.push e.succ_eq) (hn.push hS e.succ_eq)

/-- The first stage is nested. -/
theorem isNested_base : (base ν N).IsNested := by
  have hchain : ∀ pick, (base ν N).config.IsPick pick → ∀ z i (r : Fin (ν i)),
      (base ν N).config.space pick z i (baseChain ν i r.castSucc) ≤
        (base ν N).config.space pick z i (baseChain ν i r.succ) := by
    intro pick hp z i r
    have h := Configuration.space_le_up (z := z) hp (nodeIndex ν ⟨i, r⟩)
    rw [nodeBlock_base, up_base] at h
    rwa [baseChain_castSucc]
  exact ⟨fun pick hp z r => Configuration.lowSpace_none.trans_le bot_le, hchain, hchain⟩

/-- The tower of a weight is nested. -/
theorem isNested_tower : (tower ν N).IsNested :=
  isNested_base.pushList isGood_base _

end Stage

end QuantumGroup.PositivityRoute
