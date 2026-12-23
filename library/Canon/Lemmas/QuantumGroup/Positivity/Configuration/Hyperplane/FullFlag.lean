/-
Continuing the chains of all blocks to full flags.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Configuration.Hyperplane.MixedHR

/-!
# The mixed Hodge–Riemann property from configurations with full flags

In a configuration with full flags every block has a chain of nodes with zero `low` down to a
kernel of at most one coordinate.  Continuing the chains one hyperplane after the other shows that
it is enough to prove the mixed Hodge–Riemann property for such configurations.

## Main definitions and results

* `HodgeRiemann.Configuration.HasFullFlags`
* `HodgeRiemann.Configuration.IsValidWith.isMixedHR_of_fullFlags`
-/

open Finset

namespace HodgeRiemann.Configuration

variable {X V : Type} [Fintype X] [DecidableEq X] [DecidableEq V]

/-- In every block with more than one coordinate some node with zero `low` has a kernel of at
most one coordinate. -/
def HasFullFlags (c : Configuration X V) : Prop :=
  ∀ v, ∃ o : Option (Fin c.numNodes),
    (∀ s, o = some s → c.nodeBlock s = v ∧ c.low s = none) ∧
      #(c.blockSet v) ≤ (o.map c.codim).getD 0 + 1

variable {c : Configuration X V} {v : V} {o : Option (Fin c.numNodes)}

/-- The appended node ends the chain unless its kernel is zero. -/
theorem isChainEnd_addHyperplane_self
    (h : (o.map c.codim).getD 0 + 1 < #(c.blockSet v)) :
    (c.addHyperplane v o).IsChainEnd v (some (Fin.last _)) := by
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun r _ _ hu => ?_, ?_⟩
  · obtain rfl := Option.some.inj hs
    simp
  · obtain rfl := Option.some.inj hs
    simp
  · exact absurd ((c.addHyperplane v o).up_lt _ _ hu) (not_lt.2 (Fin.le_last _))
  · simp only [Option.map_some, Option.getD_some, Fin.snoc_last]
    exact h

/-- The ends of the chains of the other blocks stay ends. -/
theorem IsChainEnd.addHyperplane_of_ne {w : V} {o' : Option (Fin c.numNodes)}
    (h : c.IsChainEnd w o') (hw : w ≠ v) :
    (c.addHyperplane v o).IsChainEnd w (o'.map Fin.castSucc) := by
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun r => ?_, ?_⟩
  · obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hs
    simpa using h.block_eq t ht
  · obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hs
    simpa using h.low_eq_none t ht
  · induction r using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last]
      exact fun hb => absurd hb hw.symm
    | cast r =>
      simp only [Fin.snoc_castSucc, Option.map_eq_none_iff]
      intro hb hl hu
      exact h.up_ne r hb hl (Option.map_injective (Fin.castSucc_injective _) hu)
  · have := h.codim_lt
    cases o' <;> simp_all <;> exact this

variable {k : ℕ}

/-- **Full flags suffice.** If every block has the end of a chain or a full flag, it is enough to
prove the mixed Hodge–Riemann property for configurations with full flags; a property `P` that
appended hyperplanes keep may be assumed of them. -/
theorem IsValidWith.isMixedHR_of_fullFlags [Fintype V]
    (P : ∀ c : Configuration X V, (Fin k → c.Arrow) → Prop)
    (hP : ∀ (c : Configuration X V) (arr : Fin k → c.Arrow) (v : V)
      (o : Option (Fin c.numNodes)), c.IsValidWith arr → c.IsChainEnd v o → P c arr →
        P (c.addHyperplane v o) (c.hyperArrows arr v o))
    (hfull : ∀ (c : Configuration X V) (arr : Fin k → c.Arrow) (h : c.IsValidWith arr),
      P c arr → c.HasFullFlags → IsMixedHR h.lefschetz (c.ampleCone arr) 1 h.lefschetz.dim)
    {arr : Fin k → c.Arrow} (h : c.IsValidWith arr) (hc : P c arr)
    (hend : ∀ v, ∃ o : Option (Fin c.numNodes),
      (∀ s, o = some s → c.nodeBlock s = v ∧ c.low s = none) ∧
        (#(c.blockSet v) ≤ (o.map c.codim).getD 0 + 1 ∨ c.IsChainEnd v o)) :
    IsMixedHR h.lefschetz (c.ampleCone arr) 1 h.lefschetz.dim := by
  classical
  choose e he he' using hend
  obtain ⟨n, hn⟩ : ∃ n, ∑ v, (#(c.blockSet v) - ((e v).map c.codim).getD 0 - 1) = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    by_cases hall : ∀ v, #(c.blockSet v) ≤ ((e v).map c.codim).getD 0 + 1
    · exact hfull c arr h hc fun v => ⟨e v, he v, hall v⟩
    push Not at hall
    obtain ⟨v, hv⟩ := hall
    have ho : c.IsChainEnd v (e v) := (he' v).resolve_left (not_le.2 hv)
    refine h.isMixedHR_of_addHyperplane ho (h.addHyperplane ho) ?_
    let e' : V → Option (Fin (c.numNodes + 1)) := fun w =>
      if w = v then some (Fin.last _) else (e w).map Fin.castSucc
    have hcodim : ∀ w, ((e' w).map (c.addHyperplane v (e v)).codim).getD 0 =
        if w = v then ((e v).map c.codim).getD 0 + 1 else ((e w).map c.codim).getD 0 := fun w => by
      by_cases hw : w = v
      · simp [e', hw]
      · cases hew : e w <;> simp [e', hw, hew]
    refine ih _ ?_ (h.addHyperplane ho) (hP c arr v (e v) h ho hc) e' (fun w s hs => ?_)
      (fun w => ?_) rfl
    · rw [← hn]
      refine sum_lt_sum (fun w _ => ?_) ⟨v, mem_univ v, ?_⟩
      · rw [hcodim]
        show #(c.blockSet w) - _ - 1 ≤ _
        split_ifs with hw
        · subst hw; omega
        · exact le_rfl
      · rw [hcodim, if_pos rfl]
        show #(c.blockSet v) - _ - 1 < _
        omega
    · by_cases hw : w = v
      · subst hw
        simp only [e', if_true] at hs
        obtain rfl := Option.some.inj hs
        simp
      · simp only [e', if_neg hw] at hs
        obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hs
        simpa using he w t ht
    · by_cases hw : w = v
      · subst hw
        rw [hcodim, if_pos rfl]
        simp only [e', if_true]
        rcases Nat.lt_or_ge (((e w).map c.codim).getD 0 + 1) #(c.blockSet w) with hlt | hge
        · exact Or.inr (isChainEnd_addHyperplane_self hlt)
        · exact Or.inl (hge.trans (Nat.le_succ _))
      · rw [hcodim, if_neg hw]
        simp only [e', if_neg hw]
        exact (he' w).imp id fun hh => hh.addHyperplane_of_ne hw

end HodgeRiemann.Configuration
