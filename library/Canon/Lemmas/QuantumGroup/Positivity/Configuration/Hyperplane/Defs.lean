/-
A configuration with a hyperplane appended at the end of a chain.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Configuration.Kernel
import Canon.Lemmas.QuantumGroup.Positivity.Configuration.Ring
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Appending a hyperplane to a chain

If the optional node `o` ends the chain of nodes with zero `low` in the block `v`, a node with
`up = o` and zero `low` can be appended: the projective bundle of hyperplanes of the kernel of
`o`.  Repeating this continues the chains of all blocks to full flags of the frame.

## Main definitions and results

* `HodgeRiemann.Configuration.addHyperplane`, `HodgeRiemann.Configuration.hyperArrow`
* `HodgeRiemann.Configuration.IsChainEnd`: the ends of the chains that can be continued.
* `HodgeRiemann.Configuration.IsValidWith.addHyperplane`: the new configuration is valid.
-/

open Finset

namespace HodgeRiemann.Configuration

variable {X V : Type} [Fintype X] [DecidableEq X] [DecidableEq V] (c : Configuration X V)
  (v : V) (o : Option (Fin c.numNodes))

/-- The configuration with a hyperplane of the kernel of `o` appended in the block `v`. -/
abbrev addHyperplane : Configuration X V where
  block := c.block
  numGroups := c.numGroups
  span := c.span
  numNodes := c.numNodes + 1
  nodeBlock := Fin.snoc c.nodeBlock v
  up := Fin.snoc (fun r => (c.up r).map Fin.castSucc) (o.map Fin.castSucc)
  low := Fin.snoc (fun r => (c.low r).map Fin.castSucc) none
  isDual := c.isDual
  pin g := (c.pin g).map Fin.castSucc
  pinRest g := (c.pinRest g).map Fin.castSucc
  codim := Fin.snoc c.codim ((o.map c.codim).getD 0 + 1)
  up_lt r s h := by
    induction r using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last, Option.map_eq_some_iff] at h
      obtain ⟨t, -, rfl⟩ := h
      exact Fin.castSucc_lt_last t
    | cast r =>
      rw [Fin.snoc_castSucc, Option.map_eq_some_iff] at h
      obtain ⟨t, ht, rfl⟩ := h
      exact Fin.castSucc_lt_castSucc_iff.2 (c.up_lt r t ht)
  low_lt r s h := by
    induction r using Fin.lastCases with
    | last => rw [Fin.snoc_last] at h; cases h
    | cast r =>
      rw [Fin.snoc_castSucc, Option.map_eq_some_iff] at h
      obtain ⟨t, ht, rfl⟩ := h
      exact Fin.castSucc_lt_castSucc_iff.2 (c.low_lt r t ht)

/-- An arrow as an arrow of the configuration with a hyperplane appended. -/
abbrev hyperArrow (a : c.Arrow) : (c.addHyperplane v o).Arrow where
  srcBlock := a.srcBlock
  tgtBlock := a.tgtBlock
  srcLen := a.srcLen
  tgtLen := a.tgtLen
  src r := (a.src r).map Fin.castSucc
  tgt r := (a.tgt r).map Fin.castSucc
  stair := a.stair

/-- The optional node `o` ends the chain of nodes with zero `low` in the block `v` and its kernel
is not zero. -/
structure IsChainEnd : Prop where
  block_eq : ∀ s, o = some s → c.nodeBlock s = v
  low_eq_none : ∀ s, o = some s → c.low s = none
  up_ne : ∀ r, c.nodeBlock r = v → c.low r = none → c.up r ≠ o
  codim_lt : (o.map c.codim).getD 0 < #(c.blockSet v)

theorem kernel_addHyperplane (pick : Fin (c.numNodes + 1) → X) : ∀ r : Fin c.numNodes,
    (c.addHyperplane v o).kernel pick r.castSucc = c.kernel (Fin.init pick) r := by
  intro r
  induction r using WellFoundedLT.induction with
  | _ r ih =>
    rw [kernel_eq, kernel_eq]
    simp only [Fin.snoc_castSucc, Fin.init]
    congr 1
    rcases h : c.up r with _ | s
    · rfl
    · exact ih s (c.up_lt r s h)

theorem upSet_addHyperplane (pick : Fin (c.numNodes + 1) → X) (w : V)
    (p : Option (Fin c.numNodes)) :
    (c.addHyperplane v o).upSet pick w (p.map Fin.castSucc) = c.upSet (Fin.init pick) w p := by
  cases p with
  | none => rfl
  | some s => exact c.kernel_addHyperplane v o pick s

theorem lowSet_addHyperplane (pick : Fin (c.numNodes + 1) → X) (p : Option (Fin c.numNodes)) :
    (c.addHyperplane v o).lowSet pick (p.map Fin.castSucc) = c.lowSet (Fin.init pick) p := by
  cases p with
  | none => rfl
  | some s => exact c.kernel_addHyperplane v o pick s

theorem kernel_addHyperplane_last (pick : Fin (c.numNodes + 1) → X) :
    (c.addHyperplane v o).kernel pick (Fin.last _) =
      (c.upSet (Fin.init pick) v o).erase (pick (Fin.last _)) := by
  rw [kernel_eq]
  simp only [Fin.snoc_last]
  rw [upSet_addHyperplane]

theorem chern_addHyperplane {k : ℕ} (pick : Fin (c.numNodes + 1) → X) (w : V)
    (p : Option (Fin c.numNodes)) :
    (c.addHyperplane v o).chern (k := k) pick w (p.map Fin.castSucc) =
      c.chern (Fin.init pick) w p := by
  rw [chern, chern, upSet_addHyperplane]
  rfl

/-- The choices of the new configuration are those of the old one with a coordinate in the kernel
of `o`. -/
theorem isPick_addHyperplane_iff (pick : Fin (c.numNodes + 1) → X) :
    (c.addHyperplane v o).IsPick pick ↔
      c.IsPick (Fin.init pick) ∧ pick (Fin.last _) ∈ c.upSet (Fin.init pick) v o := by
  constructor
  · refine fun h => ⟨fun r => ?_, ?_⟩
    · have := h r.castSucc
      simp only [Fin.snoc_castSucc] at this
      erw [upSet_addHyperplane, lowSet_addHyperplane] at this
      exact this
    · have := h (Fin.last _)
      simp only [Fin.snoc_last, lowSet, sdiff_empty] at this
      erw [upSet_addHyperplane] at this
      exact this
  · rintro ⟨h, hl⟩ r
    induction r using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last, lowSet, sdiff_empty]
      erw [upSet_addHyperplane]
      exact hl
    | cast r =>
      simp only [Fin.snoc_castSucc]
      erw [upSet_addHyperplane, lowSet_addHyperplane]
      exact h r

variable {c v o}

theorem IsChainEnd.card_upSet (ho : c.IsChainEnd v o) (hc : c.IsValid)
    {pick : Fin c.numNodes → X} (hp : c.IsPick pick) :
    #(c.upSet pick v o) + (o.map c.codim).getD 0 = #(c.blockSet v) := by
  cases o with
  | none => simp [upSet]
  | some s => simpa [upSet, ho.block_eq s rfl] using hc.card_kernel pick s hp

/-- The configuration with a hyperplane appended is valid. -/
theorem IsValid.addHyperplane (hc : c.IsValid) (ho : c.IsChainEnd v o) :
    (c.addHyperplane v o).IsValid := by
  have hcast : ∀ {p : Option (Fin c.numNodes)} {r : Fin c.numNodes},
      p.map Fin.castSucc = some r.castSucc → p = some r := fun {p r} h => by
    obtain ⟨t, ht, e⟩ := Option.map_eq_some_iff.1 h
    rw [ht, Fin.castSucc_inj.1 e]
  have hlast : ∀ {p : Option (Fin c.numNodes)},
      p.map Fin.castSucc ≠ some (Fin.last c.numNodes) := fun {p} h => by
    obtain ⟨t, -, e⟩ := Option.map_eq_some_iff.1 h
    exact Fin.castSucc_ne_last t e
  refine ⟨hc.span_nonempty, hc.span_disjoint, fun g r => ?_, fun g hg => ?_, fun r s => ?_,
    fun r s => ?_, fun r s => ?_, fun r => ?_, fun r s => ?_, fun r s => ?_,
    fun pick r hp => ?_, fun pick r hp => ?_⟩
  · induction r using Fin.lastCases with
    | last => exact fun h => (h.elim (fun h => hlast h) fun h => hlast h).elim
    | cast r =>
      intro h
      simp only [Fin.snoc_castSucc]
      exact hc.span_block g r (h.imp hcast hcast)
  · simp [hc.pinRest_eq_none g hg]
  · induction r using Fin.lastCases with
    | last => simp
    | cast r =>
      simp only [Fin.snoc_castSucc, Option.map_eq_some_iff]
      rintro ⟨t, ht, rfl⟩
      simpa using hc.codim_low r t ht
  · induction r using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last, Option.map_eq_some_iff]
      rintro ⟨t, ht, rfl⟩
      simpa using ho.block_eq t ht
    | cast r =>
      simp only [Fin.snoc_castSucc, Option.map_eq_some_iff]
      rintro ⟨t, ht, rfl⟩
      simpa using hc.up_block r t ht
  · induction r using Fin.lastCases with
    | last => simp
    | cast r =>
      simp only [Fin.snoc_castSucc, Option.map_eq_some_iff]
      rintro ⟨t, ht, rfl⟩
      simpa using hc.low_block r t ht
  · induction r using Fin.lastCases with
    | last => cases o <;> simp
    | cast r =>
      simp only [Fin.snoc_castSucc]
      rw [hc.codim_up r]
      cases c.up r <;> simp
  · induction r using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last, Option.map_eq_some_iff]
      rintro ⟨t, ht, rfl⟩ -
      simpa using ho.low_eq_none t ht
    | cast r =>
      simp only [Fin.snoc_castSucc, Option.map_eq_some_iff, Option.map_eq_none_iff]
      rintro ⟨t, ht, rfl⟩ h
      simpa using hc.low_eq_none r t ht h
  · induction r using Fin.lastCases with
    | last =>
      induction s using Fin.lastCases with
      | last => intros; rfl
      | cast s =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc, Option.map_eq_none_iff]
        intro _ hs hb hu
        exact absurd (Option.map_injective (Fin.castSucc_injective _) hu).symm
          (ho.up_ne s hb.symm hs)
    | cast r =>
      induction s using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc, Option.map_eq_none_iff]
        intro hr _ hb hu
        exact absurd (Option.map_injective (Fin.castSucc_injective _) hu) (ho.up_ne r hb hr)
      | cast s =>
        simp only [Fin.snoc_castSucc, Option.map_eq_none_iff]
        intro hr hs hb hu
        rw [hc.eq_of_low_eq_none r s hr hs hb (Option.map_injective (Fin.castSucc_injective _) hu)]
  · induction r using Fin.lastCases with
    | last => simp [lowSet]
    | cast r =>
      simp only [Fin.snoc_castSucc]
      erw [lowSet_addHyperplane, upSet_addHyperplane]
      exact hc.low_subset_up _ r ((c.isPick_addHyperplane_iff v o pick).1 hp).1
  · obtain ⟨hp₁, hp₂⟩ := (c.isPick_addHyperplane_iff v o pick).1 hp
    induction r using Fin.lastCases with
    | last =>
      rw [kernel_addHyperplane_last, card_erase_of_mem hp₂]
      simp only [Fin.snoc_last]
      have := ho.card_upSet hc hp₁
      have := card_pos.2 ⟨_, hp₂⟩
      change _ = #(c.blockSet v)
      omega
    | cast r =>
      rw [kernel_addHyperplane]
      simp only [Fin.snoc_castSucc]
      exact hc.card_kernel _ r hp₁

/-- The configuration with a hyperplane appended is valid with its arrows. -/
theorem IsValidWith.addHyperplane {k : ℕ} {arr : Fin k → c.Arrow} (h : c.IsValidWith arr)
    (ho : c.IsChainEnd v o) :
    (c.addHyperplane v o).IsValidWith fun a => c.hyperArrow v o (arr a) := by
  refine ⟨h.valid.addHyperplane ho, fun a => ?_⟩
  have ha := h.arrow a
  refine ⟨ha.ne, ha.stair_zero, ha.stair_mono, by simp [ha.src_last], by simp [ha.tgt_last],
    fun r s hs => ?_, fun r s hs => ?_, fun pick hp r => ?_, fun pick hp r => ?_⟩
  · obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hs
    simpa using ha.src_block r t ht
  · obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hs
    simpa using ha.tgt_block r t ht
  · erw [upSet_addHyperplane, upSet_addHyperplane]
    exact ha.src_step _ ((c.isPick_addHyperplane_iff v o pick).1 hp).1 r
  · erw [upSet_addHyperplane, upSet_addHyperplane]
    exact ha.tgt_step _ ((c.isPick_addHyperplane_iff v o pick).1 hp).1 r

end HodgeRiemann.Configuration
