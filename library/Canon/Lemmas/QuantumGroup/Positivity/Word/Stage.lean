/-
Stages of the tower of flags of a weight, and the exchange step between them.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Configuration.Kernel
import Canon.Lemmas.QuantumGroup.Positivity.Operators.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Stages of the tower of flags of a weight

A stage is a configuration without groups with two full chains of nodes above level `0` in every
block, the first one and the current one, and the coordinates gained along them.  An exchange
adds a node between two levels of the current chain; the weighted sum over the choices of the new
stage is the weighted sum over the old one of a divided difference at the two coordinates.

## Main definitions and results

* `QuantumGroup.PositivityRoute.Stage`, `QuantumGroup.PositivityRoute.Stage.IsGood`
* `QuantumGroup.PositivityRoute.Stage.push`, `QuantumGroup.PositivityRoute.Stage.IsGood.push`
* `QuantumGroup.PositivityRoute.Stage.IsGood.total_push`
-/

open Finset HodgeRiemann

namespace QuantumGroup.PositivityRoute

variable {I : Type} [Fintype I] [DecidableEq I] {ν : I → ℕ} {N : ℕ}

/-- A configuration of nodes with two chains in every block and their coordinates. -/
structure Stage (ν : I → ℕ) (N : ℕ) where
  /-- The number of nodes. -/
  numNodes : ℕ
  /-- The block of a node. -/
  nodeBlock : Fin numNodes → I
  /-- The node containing a node. -/
  up : Fin numNodes → Option (Fin numNodes)
  /-- The node contained in a node. -/
  low : Fin numNodes → Option (Fin numNodes)
  /-- The codimension of a node. -/
  codim : Fin numNodes → ℕ
  up_lt : ∀ r s, up r = some s → s < r
  low_lt : ∀ r s, low r = some s → s < r
  /-- The first chain. -/
  first : ∀ i, Fin (ν i + 1) → Option (Fin numNodes)
  /-- The current chain. -/
  chain : ∀ i, Fin (ν i + 1) → Option (Fin numNodes)
  /-- The coordinates gained along the first chain. -/
  start : (Fin numNodes → I × Fin N) → Var ν → Fin N
  /-- The coordinates gained along the current chain. -/
  pos : (Fin numNodes → I × Fin N) → Var ν → Fin N

/-- The coordinates of the block of `i` other than those gained at the level `r` or above. -/
def levelSet (z : Var ν → Fin N) (i : I) (r : ℕ) : Finset (I × Fin N) :=
  univ.filter fun x => x.1 = i ∧ ∀ s : Fin (ν i), r ≤ s → z ⟨i, s⟩ ≠ x.2

/-- The exchange of the coordinates at two levels of a vertex. -/
def exchange (z : Var ν → Fin N) (i : I) (a b : Fin (ν i)) : Var ν → Fin N :=
  z ∘ Equiv.swap ⟨i, a⟩ ⟨i, b⟩

namespace Stage

variable (S : Stage ν N)

/-- The configuration of a stage. -/
@[reducible] def config : Configuration (I × Fin N) I where
  block := Prod.fst
  numGroups := 0
  span := Fin.elim0
  numNodes := S.numNodes
  nodeBlock := S.nodeBlock
  up := S.up
  low := S.low
  isDual := Fin.elim0
  pin := Fin.elim0
  pinRest := Fin.elim0
  codim := S.codim
  up_lt := S.up_lt
  low_lt := S.low_lt

/-- A stage is good: its configuration is valid, the chains are full flags with the stated
coordinates. -/
structure IsGood : Prop where
  valid : S.config.IsValid
  first_last : ∀ i, S.first i (Fin.last _) = none
  chain_last : ∀ i, S.chain i (Fin.last _) = none
  first_block : ∀ i r s, S.first i r = some s → S.nodeBlock s = i
  chain_block : ∀ i r s, S.chain i r = some s → S.nodeBlock s = i
  chain_codim : ∀ i (r : Fin (ν i + 1)), ((S.chain i r).map S.codim).getD 0 = ν i - r
  chain_ne_none : ∀ i (r : Fin (ν i)), S.chain i r.castSucc ≠ none
  upSet_first : ∀ pick, S.config.IsPick pick → ∀ i r,
    S.config.upSet pick i (S.first i r) = levelSet (S.start pick) i r
  upSet_chain : ∀ pick, S.config.IsPick pick → ∀ i r,
    S.config.upSet pick i (S.chain i r) = levelSet (S.pos pick) i r
  start_injective : ∀ pick, S.config.IsPick pick → ∀ i,
    Function.Injective fun s => S.start pick ⟨i, s⟩
  pos_injective : ∀ pick, S.config.IsPick pick → ∀ i, Function.Injective fun s => S.pos pick ⟨i, s⟩

/-- The weight of a node at a choice. -/
def weight {K : Type*} [CommRing K] (u : I × Fin N → K) (pick : Fin S.numNodes → I × Fin N)
    (r : Fin S.numNodes) : K :=
  ∏ a ∈ S.config.kernel pick r \ S.config.lowSet pick (S.config.low r), (u (pick r) - u a)

open Classical in
/-- The weighted sum over the choices at the nodes. -/
noncomputable def total {K : Type*} [Field K] (u : I × Fin N → K)
    (G : (Fin S.numNodes → I × Fin N) → K) : K :=
  ∑ pick ∈ univ.filter S.config.IsPick, G pick / ∏ r, S.weight u pick r

variable (i : I) (a b : Fin (ν i))

/-- The stage with a new node between the levels around `a` and `b = a + 1` of the current chain
in the block of `i`. -/
@[reducible] def push : Stage ν N where
  numNodes := S.numNodes + 1
  nodeBlock := Fin.snoc S.nodeBlock i
  up := Fin.snoc (fun r => (S.up r).map Fin.castSucc) ((S.chain i b.succ).map Fin.castSucc)
  low := Fin.snoc (fun r => (S.low r).map Fin.castSucc) ((S.chain i a.castSucc).map Fin.castSucc)
  codim := Fin.snoc S.codim (ν i - b)
  up_lt r s h := by
    induction r using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last, Option.map_eq_some_iff] at h
      obtain ⟨t, -, rfl⟩ := h
      exact Fin.castSucc_lt_last t
    | cast r =>
      rw [Fin.snoc_castSucc, Option.map_eq_some_iff] at h
      obtain ⟨t, ht, rfl⟩ := h
      exact Fin.castSucc_lt_castSucc_iff.2 (S.up_lt r t ht)
  low_lt r s h := by
    induction r using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last, Option.map_eq_some_iff] at h
      obtain ⟨t, -, rfl⟩ := h
      exact Fin.castSucc_lt_last t
    | cast r =>
      rw [Fin.snoc_castSucc, Option.map_eq_some_iff] at h
      obtain ⟨t, ht, rfl⟩ := h
      exact Fin.castSucc_lt_castSucc_iff.2 (S.low_lt r t ht)
  first j r := (S.first j r).map Fin.castSucc
  chain j := if h : j = i then fun r => if (r : ℕ) = b then some (Fin.last _) else
      (S.chain i (h ▸ r)).map Fin.castSucc
    else fun r => (S.chain j r).map Fin.castSucc
  start pick := S.start (Fin.init pick)
  pos pick :=
    if (pick (Fin.last _)).2 = S.pos (Fin.init pick) ⟨i, b⟩ then S.pos (Fin.init pick)
    else exchange (S.pos (Fin.init pick)) i a b

omit [Fintype I] in
theorem push_chain_self (r : Fin (ν i + 1)) : (S.push i a b).chain i r =
    if (r : ℕ) = b then some (Fin.last _) else (S.chain i r).map Fin.castSucc := by
  simp [push]

omit [Fintype I] in
theorem push_chain_of_ne {j : I} (h : j ≠ i) (r : Fin (ν j + 1)) :
    (S.push i a b).chain j r = (S.chain j r).map Fin.castSucc := by
  simp [push, h]

@[simp] theorem nodeBlock_push_castSucc (r : Fin S.numNodes) :
    (S.push i a b).config.nodeBlock r.castSucc = S.nodeBlock r :=
  by simp

@[simp] theorem nodeBlock_push_last :
    (S.push i a b).config.nodeBlock (Fin.last _) = i :=
  by simp

@[simp] theorem up_push_castSucc (r : Fin S.numNodes) :
    (S.push i a b).config.up r.castSucc = (S.up r).map Fin.castSucc :=
  by simp [Stage.push]

@[simp] theorem up_push_last :
    (S.push i a b).config.up (Fin.last _) = (S.chain i b.succ).map Fin.castSucc :=
  by simp [Stage.push]

@[simp] theorem low_push_castSucc (r : Fin S.numNodes) :
    (S.push i a b).config.low r.castSucc = (S.low r).map Fin.castSucc :=
  by simp [Stage.push]

@[simp] theorem low_push_last :
    (S.push i a b).config.low (Fin.last _) = (S.chain i a.castSucc).map Fin.castSucc :=
  by simp [Stage.push]

@[simp] theorem codim_push_last : (S.push i a b).config.codim (Fin.last _) = ν i - b :=
  by simp

theorem blockSet_push (j : I) : (S.push i a b).config.blockSet j = S.config.blockSet j := rfl

theorem kernel_push (pick : Fin (S.numNodes + 1) → I × Fin N) :
    ∀ r : Fin S.numNodes,
      (S.push i a b).config.kernel pick r.castSucc = S.config.kernel (Fin.init pick) r := by
  intro r
  induction r using WellFoundedLT.induction with
  | _ r ih =>
    rw [Configuration.kernel_eq, Configuration.kernel_eq, nodeBlock_push_castSucc, up_push_castSucc]
    rcases h : S.up r with _ | s
    · simp [config, h, Configuration.upSet, Fin.init]
      rfl
    · simp [config, h, Configuration.upSet, Fin.init]
      exact congrArg (fun t => Finset.erase t (pick r.castSucc)) (ih s (S.up_lt r s h))

theorem upSet_push (pick : Fin (S.numNodes + 1) → I × Fin N) (j : I)
    (o : Option (Fin S.numNodes)) :
    (S.push i a b).config.upSet pick j (o.map Fin.castSucc) =
      S.config.upSet (Fin.init pick) j o := by
  rcases o with _ | s
  · rfl
  · exact S.kernel_push i a b pick s

theorem lowSet_push (pick : Fin (S.numNodes + 1) → I × Fin N) (o : Option (Fin S.numNodes)) :
    (S.push i a b).config.lowSet pick (o.map Fin.castSucc) =
      S.config.lowSet (Fin.init pick) o := by
  rcases o with _ | s
  · rfl
  · exact S.kernel_push i a b pick s

theorem isPick_push (pick : Fin (S.numNodes + 1) → I × Fin N) :
    (S.push i a b).config.IsPick pick ↔ S.config.IsPick (Fin.init pick) ∧
      pick (Fin.last _) ∈ S.config.upSet (Fin.init pick) i (S.chain i b.succ) \
        S.config.lowSet (Fin.init pick) (S.chain i a.castSucc) := by
  refine (Fin.forall_fin_succ').trans (and_congr (forall_congr' fun r => ?_) ?_)
  · rw [nodeBlock_push_castSucc, up_push_castSucc, low_push_castSucc, upSet_push, lowSet_push]
    rfl
  · rw [nodeBlock_push_last, up_push_last, low_push_last, upSet_push, lowSet_push]

variable {S i a b}

theorem mem_levelSet {z : Var ν → Fin N} {j : I} {r : ℕ} {x : I × Fin N} :
    x ∈ levelSet z j r ↔ x.1 = j ∧ ∀ s : Fin (ν j), r ≤ s → z ⟨j, s⟩ ≠ x.2 := by
  simp [levelSet]

theorem levelSet_top (z : Var ν → Fin N) (j : I) :
    levelSet z j (ν j) = S.config.blockSet j := by
  ext x
  simp only [mem_levelSet, Configuration.mem_blockSet, config]
  exact ⟨And.left, fun h => ⟨h, fun s hs => absurd s.2 (not_lt.2 hs)⟩⟩

omit [Fintype I] in
theorem exchange_of_ne {z : Var ν → Fin N} {v : Var ν} (ha : v ≠ ⟨i, a⟩) (hb : v ≠ ⟨i, b⟩) :
    exchange z i a b v = z v := by
  rw [exchange, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne ha hb]

omit [Fintype I] in
theorem exchange_left (z : Var ν → Fin N) : exchange z i a b ⟨i, a⟩ = z ⟨i, b⟩ := by
  rw [exchange, Function.comp_apply, Equiv.swap_apply_left]

omit [Fintype I] in
theorem exchange_right (z : Var ν → Fin N) : exchange z i a b ⟨i, b⟩ = z ⟨i, a⟩ := by
  rw [exchange, Function.comp_apply, Equiv.swap_apply_right]

/-- Exchanging the two levels changes the level set between them only. -/
theorem levelSet_exchange (hab : (b : ℕ) = a + 1) (z : Var ν → Fin N) (j : I) (r : ℕ)
    (hr : j ≠ i ∨ r ≠ b) : levelSet (exchange z i a b) j r = levelSet z j r := by
  ext x
  simp only [mem_levelSet]
  refine and_congr_right fun _ => ?_
  rcases eq_or_ne j i with rfl | hj
  · have hrb : r ≠ b := hr.resolve_left (fun h => h rfl)
    have hne : ∀ {s : Fin (ν j)}, s ≠ a → s ≠ b → exchange z j a b ⟨j, s⟩ = z ⟨j, s⟩ :=
      fun hsa hsb => exchange_of_ne (by simp [hsa]) (by simp [hsb])
    constructor <;> intro h s hs
    · rcases eq_or_ne s a with rfl | hsa
      · exact exchange_right (a := s) (b := b) z ▸ h b (by omega)
      rcases eq_or_ne s b with rfl | hsb
      · exact exchange_left (a := a) (b := s) z ▸ h a (by omega)
      · exact hne hsa hsb ▸ h s hs
    · rcases eq_or_ne s a with rfl | hsa
      · exact (exchange_left z).symm ▸ h b (by omega)
      rcases eq_or_ne s b with rfl | hsb
      · exact (exchange_right z).symm ▸ h a (by omega)
      · exact (hne hsa hsb).symm ▸ h s hs
  · refine forall_congr' fun s => ?_
    rw [exchange_of_ne (fun h => hj (congrArg Sigma.fst h)) fun h => hj (congrArg Sigma.fst h)]

namespace IsGood

variable (hS : S.IsGood) (hab : (b : ℕ) = a + 1)
include hS hab

/-- The room left at the new node: the coordinates at the two levels. -/
theorem room_eq {pick : Fin S.numNodes → I × Fin N} (hp : S.config.IsPick pick) :
    S.config.upSet pick i (S.chain i b.succ) \ S.config.lowSet pick (S.chain i a.castSucc) =
      {(i, S.pos pick ⟨i, a⟩), (i, S.pos pick ⟨i, b⟩)} := by
  obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 (hS.chain_ne_none i a)
  have hlow : S.config.lowSet pick (S.chain i a.castSucc) = levelSet (S.pos pick) i a := by
    have h := hS.upSet_chain pick hp i a.castSucc
    rw [ht] at h ⊢
    simpa [Configuration.upSet, Configuration.lowSet] using h
  rw [hlow, hS.upSet_chain pick hp]
  ext ⟨j, x⟩
  simp only [mem_sdiff, mem_levelSet, Fin.val_succ, mem_insert, mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨rfl, hx⟩, hx'⟩
    have : ¬∀ s : Fin (ν j), (a : ℕ) ≤ s → S.pos pick ⟨j, s⟩ ≠ x := fun h => hx' ⟨rfl, h⟩
    push Not at this
    obtain ⟨s, hs, rfl⟩ := this
    have : (s : ℕ) ≤ b := by
      by_contra h
      exact hx s (by omega) rfl
    rcases Nat.lt_or_ge (s : ℕ) b with h | h
    · left; rw [show s = a from Fin.ext (by omega)]; exact ⟨rfl, rfl⟩
    · right; rw [show s = b from Fin.ext (by omega)]; exact ⟨rfl, rfl⟩
  · have hinj := hS.pos_injective pick hp i
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨⟨rfl, fun s hs h => ?_⟩, fun h => h.2 a le_rfl rfl⟩
      have := congrArg Fin.val (hinj h); omega
    · refine ⟨⟨rfl, fun s hs h => ?_⟩, fun h => h.2 b (by omega) rfl⟩
      have := congrArg Fin.val (hinj h); omega

theorem pos_ne {pick : Fin S.numNodes → I × Fin N} (hp : S.config.IsPick pick) :
    S.pos pick ⟨i, a⟩ ≠ S.pos pick ⟨i, b⟩ := fun h => by
  have := congrArg Fin.val (hS.pos_injective pick hp i h)
  omega

theorem isPick_push_iff (q : Fin (S.numNodes + 1) → I × Fin N) :
    (S.push i a b).config.IsPick q ↔ S.config.IsPick (Fin.init q) ∧
      (q (Fin.last _) = (i, S.pos (Fin.init q) ⟨i, a⟩) ∨
        q (Fin.last _) = (i, S.pos (Fin.init q) ⟨i, b⟩)) := by
  rw [isPick_push]
  refine and_congr_right fun h => ?_
  rw [hS.room_eq hab h, mem_insert, mem_singleton]

/-- The kernel set of the new node. -/
theorem kernel_last {q : Fin (S.numNodes + 1) → I × Fin N}
    (hq : (S.push i a b).config.IsPick q) :
    (S.push i a b).config.kernel q (Fin.last _) = levelSet ((S.push i a b).pos q) i b := by
  obtain ⟨hp, hl⟩ := (hS.isPick_push_iff hab q).1 hq
  have hne := hS.pos_ne hab hp
  have hinj := hS.pos_injective _ hp i
  rw [Configuration.kernel_eq, nodeBlock_push_last, up_push_last, upSet_push, hS.upSet_chain _ hp]
  ext ⟨j, x⟩
  simp only [mem_erase, mem_levelSet, Fin.val_succ]
  rcases hl with hl | hl <;> rw [hl]
  · rw [if_neg hne]
    constructor
    · rintro ⟨hx, rfl, h⟩
      refine ⟨rfl, fun s hs => ?_⟩
      rcases eq_or_ne s b with rfl | hsb
      · rw [exchange_right]; exact fun h' => hx (by rw [h'])
      · have : (b : ℕ) ≠ s := fun h' => hsb (Fin.ext h'.symm)
        rw [exchange_of_ne (by simp [Fin.ext_iff]; omega) (by simp [hsb])]
        exact h s (by omega)
    · rintro ⟨rfl, h⟩
      refine ⟨fun e => h b le_rfl (by rw [exchange_right]; exact (Prod.ext_iff.1 e).2.symm),
        rfl, fun s hs => ?_⟩
      have := h s (by omega)
      rwa [exchange_of_ne (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)] at this
  · rw [if_pos rfl]
    constructor
    · rintro ⟨hx, rfl, h⟩
      refine ⟨rfl, fun s hs => ?_⟩
      rcases eq_or_ne s b with rfl | hsb
      · exact fun h' => hx (by rw [h'])
      · have : (b : ℕ) ≠ s := fun h' => hsb (Fin.ext h'.symm)
        exact h s (by omega)
    · rintro ⟨rfl, h⟩
      exact ⟨fun e => h b le_rfl (Prod.ext_iff.1 e).2.symm, rfl, fun s hs => h s (by omega)⟩

theorem isValid_push : (S.push i a b).config.IsValid := by
  have hv := hS.valid
  obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 (hS.chain_ne_none i a)
  have hlowlast : (S.push i a b).config.low (Fin.last _) = some t.castSucc := by
    simp [push, config, ht]
  refine ⟨fun g => g.elim0, fun g => g.elim0, fun g => g.elim0, fun g => g.elim0, fun r s h => ?_,
    fun r s h => ?_, fun r s h => ?_, fun r => ?_, fun r s h h' => ?_,
    fun r s h h' hb hu => ?_, fun q r hq => ?_, fun q r hq => ?_⟩
  · induction r using Fin.lastCases with
    | last =>
      obtain rfl : s = t.castSucc := (Option.some_inj.1 (hlowlast.symm.trans h)).symm
      have := hS.chain_codim i a.castSucc
      rw [ht] at this
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      simp at this
      omega
    | cast r =>
      simp only [config, Stage.push, Fin.snoc_castSucc, Option.map_eq_some_iff] at h
      obtain ⟨t', h', rfl⟩ := h
      simpa using hv.codim_low r t' h'
  · induction r using Fin.lastCases with
    | last =>
      simp only [config, Stage.push, Fin.snoc_last, Option.map_eq_some_iff] at h
      obtain ⟨t', h', rfl⟩ := h
      simpa using hS.chain_block i _ t' h'
    | cast r =>
      simp only [config, Stage.push, Fin.snoc_castSucc, Option.map_eq_some_iff] at h
      obtain ⟨t', h', rfl⟩ := h
      simpa using hv.up_block r t' h'
  · induction r using Fin.lastCases with
    | last =>
      simp only [config, Stage.push, Fin.snoc_last, Option.map_eq_some_iff] at h
      obtain ⟨t', h', rfl⟩ := h
      simpa using hS.chain_block i _ t' h'
    | cast r =>
      simp only [config, Stage.push, Fin.snoc_castSucc, Option.map_eq_some_iff] at h
      obtain ⟨t', h', rfl⟩ := h
      simpa using hv.low_block r t' h'
  · induction r using Fin.lastCases with
    | last =>
      have hc := hS.chain_codim i b.succ
      simp only [config, Stage.push, Fin.snoc_last]
      rcases h : S.chain i b.succ with _ | t' <;> rw [h] at hc <;> simp at hc ⊢ <;> omega
    | cast r =>
      have hc := hv.codim_up r
      simp only [config, Stage.push, Fin.snoc_castSucc] at hc ⊢
      rcases h : S.up r with _ | t' <;> simp [h] at hc ⊢ <;> omega
  · induction r using Fin.lastCases with
    | last => rw [hlowlast] at h'; simp at h'
    | cast r =>
      simp only [config, Stage.push, Fin.snoc_castSucc, Option.map_eq_some_iff,
        Option.map_eq_none_iff] at h h' ⊢
      obtain ⟨t', h'', rfl⟩ := h
      simpa using hv.low_eq_none r t' h'' h'
  · induction r using Fin.lastCases with
    | last => rw [hlowlast] at h; simp at h
    | cast r =>
      induction s using Fin.lastCases with
      | last => rw [hlowlast] at h'; simp at h'
      | cast s =>
        simp only [config, Stage.push, Fin.snoc_castSucc, Option.map_eq_none_iff]
          at h h' hb hu
        exact congrArg Fin.castSucc (hv.eq_of_low_eq_none r s h h' hb
          (Option.map_injective (Fin.castSucc_injective _) hu))
  · obtain ⟨hp, -⟩ := (hS.isPick_push_iff hab q).1 hq
    induction r using Fin.lastCases with
    | last =>
      rw [nodeBlock_push_last, up_push_last, low_push_last, upSet_push, lowSet_push,
        hS.upSet_chain _ hp, show S.config.lowSet (Fin.init q) (S.chain i a.castSucc) =
          levelSet (S.pos (Fin.init q)) i a by
            have h := hS.upSet_chain _ hp i a.castSucc
            rw [ht] at h ⊢
            simpa [Configuration.upSet, Configuration.lowSet] using h]
      intro x hx
      rw [mem_levelSet] at hx ⊢
      exact ⟨hx.1, fun s hs => hx.2 s (by simp at hs; omega)⟩
    | cast r =>
      rw [nodeBlock_push_castSucc, up_push_castSucc, low_push_castSucc, upSet_push, lowSet_push]
      exact hv.low_subset_up _ r hp
  · obtain ⟨hp, hl⟩ := (hS.isPick_push_iff hab q).1 hq
    induction r using Fin.lastCases with
    | last =>
      rw [hS.kernel_last hab hq]
      rw [codim_push_last, nodeBlock_push_last, blockSet_push]
      have hinj : Function.Injective fun s => (S.push i a b).pos q ⟨i, s⟩ := by
        simp only
        split_ifs
        · exact hS.pos_injective _ hp i
        · have : (fun s => exchange (S.pos (Fin.init q)) i a b ⟨i, s⟩) =
              (fun s => S.pos (Fin.init q) ⟨i, s⟩) ∘ Equiv.swap a b := funext fun s => by
            rcases eq_or_ne s a with rfl | hsa
            · simp [exchange_left]
            rcases eq_or_ne s b with rfl | hsb
            · simp [exchange_right]
            · have he : exchange (S.pos (Fin.init q)) i a b ⟨i, s⟩ = S.pos (Fin.init q) ⟨i, s⟩ :=
                exchange_of_ne (by simp [hsa]) (by simp [hsb])
              simp [he, Equiv.swap_apply_of_ne_of_ne hsa hsb]
          rw [this]
          exact (hS.pos_injective _ hp i).comp (Equiv.swap a b).injective
      have hcompl : S.config.blockSet i \ levelSet ((S.push i a b).pos q) i b =
          (Finset.Ici b).image fun s => (i, (S.push i a b).pos q ⟨i, s⟩) := by
        ext ⟨j, x⟩
        simp only [mem_sdiff, Configuration.mem_blockSet, mem_levelSet, mem_image, mem_Ici,
          Prod.mk.injEq, config]
        constructor
        · rintro ⟨rfl, h⟩
          have : ¬∀ s : Fin (ν j), (b : ℕ) ≤ s → (S.push j a b).pos q ⟨j, s⟩ ≠ x :=
            fun h' => h ⟨rfl, h'⟩
          push Not at this
          obtain ⟨s, hs, rfl⟩ := this
          exact ⟨s, hs, rfl, rfl⟩
        · rintro ⟨s, hs, rfl, rfl⟩
          exact ⟨rfl, fun h => h.2 s hs rfl⟩
      have hsub : levelSet ((S.push i a b).pos q) i b ⊆ S.config.blockSet i := fun x hx =>
        (Configuration.mem_blockSet _).2 (mem_levelSet.1 hx).1
      have := congrArg Finset.card hcompl
      rw [card_sdiff_of_subset hsub, card_image_of_injective _
        fun s s' h => hinj (Prod.ext_iff.1 h).2, Fin.card_Ici] at this
      have := card_le_card hsub
      omega
    | cast r =>
      rw [kernel_push, blockSet_push]
      simpa using hv.card_kernel _ r hp

/-- Pushing keeps a stage good. -/
theorem push : (S.push i a b).IsGood where
  valid := hS.isValid_push hab
  first_last j := by simp [Stage.push, hS.first_last j]
  chain_last j := by
    rcases eq_or_ne j i with rfl | hj
    · rw [push_chain_self, if_neg (by simp; omega), hS.chain_last, Option.map_none]
    · rw [push_chain_of_ne S i a b hj, hS.chain_last, Option.map_none]
  first_block j r s h := by
    simp only [Stage.push, Option.map_eq_some_iff] at h
    obtain ⟨t, ht, rfl⟩ := h
    simpa using hS.first_block j r t ht
  chain_block j r s h := by
    rcases eq_or_ne j i with rfl | hj
    · rw [push_chain_self] at h
      split_ifs at h
      · obtain rfl := Option.some_inj.1 h
        simp
      · obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 h
        simpa using hS.chain_block j r t ht
    · rw [push_chain_of_ne S i a b hj] at h
      obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 h
      simpa using hS.chain_block j r t ht
  chain_codim j r := by
    have hmap : ∀ o : Option (Fin S.numNodes),
        ((o.map Fin.castSucc).map (S.push i a b).codim).getD 0 = (o.map S.codim).getD 0 := by
      rintro (_ | t) <;> simp [Stage.push]
    rcases eq_or_ne j i with rfl | hj
    · rw [push_chain_self]
      split_ifs with h
      · simp [Stage.push, h]
      · rw [hmap, hS.chain_codim]
    · rw [push_chain_of_ne S i a b hj, hmap, hS.chain_codim]
  chain_ne_none j r := by
    rcases eq_or_ne j i with rfl | hj
    · rw [push_chain_self]
      split_ifs
      · simp
      · simpa using hS.chain_ne_none j r
    · rw [push_chain_of_ne S i a b hj]
      simpa using hS.chain_ne_none j r
  upSet_first q hq j r := by
    obtain ⟨hp, -⟩ := (hS.isPick_push_iff hab q).1 hq
    exact (S.upSet_push i a b q j _).trans (hS.upSet_first _ hp j r)
  upSet_chain q hq j r := by
    obtain ⟨hp, -⟩ := (hS.isPick_push_iff hab q).1 hq
    have key : j ≠ i ∨ (r : ℕ) ≠ b → levelSet ((S.push i a b).pos q) j r =
        levelSet (S.pos (Fin.init q)) j r := fun h => by
      simp only
      split_ifs
      · rfl
      · exact levelSet_exchange hab _ j r h
    rcases eq_or_ne j i with rfl | hj
    · rw [push_chain_self]
      split_ifs with h
      · rw [h]; exact hS.kernel_last hab hq
      · rw [key (Or.inr h), upSet_push, hS.upSet_chain _ hp]
    · rw [key (Or.inl hj), push_chain_of_ne S i a b hj, upSet_push, hS.upSet_chain _ hp]
  start_injective q hq := hS.start_injective _ ((hS.isPick_push_iff hab q).1 hq).1
  pos_injective q hq j := by
    obtain ⟨hp, -⟩ := (hS.isPick_push_iff hab q).1 hq
    simp only
    split_ifs
    · exact hS.pos_injective _ hp j
    · intro s s' h
      have h' : S.pos (Fin.init q) ⟨(Equiv.swap (⟨i, a⟩ : Var ν) ⟨i, b⟩ ⟨j, s⟩).1,
          (Equiv.swap (⟨i, a⟩ : Var ν) ⟨i, b⟩ ⟨j, s⟩).2⟩ = S.pos (Fin.init q)
          ⟨(Equiv.swap (⟨i, a⟩ : Var ν) ⟨i, b⟩ ⟨j, s'⟩).1,
          (Equiv.swap (⟨i, a⟩ : Var ν) ⟨i, b⟩ ⟨j, s'⟩).2⟩ := h
      have hfst : ∀ t : Fin (ν j), ∃ t' : Fin (ν j),
          Equiv.swap (⟨i, a⟩ : Var ν) ⟨i, b⟩ ⟨j, t⟩ = ⟨j, t'⟩ := fun t => by
        rw [Equiv.swap_apply_def]
        split_ifs with h1 h2
        · cases h1; exact ⟨b, rfl⟩
        · cases h2; exact ⟨a, rfl⟩
        · exact ⟨t, rfl⟩
      obtain ⟨t, ht⟩ := hfst s
      obtain ⟨t', ht'⟩ := hfst s'
      rw [ht, ht'] at h'
      have := hS.pos_injective _ hp j h'
      subst this
      simpa using (Equiv.swap (⟨i, a⟩ : Var ν) ⟨i, b⟩).injective (ht.trans ht'.symm)

open Classical in
/-- The weighted sum after a push is that of a divided difference before it. -/
theorem total_push {K : Type*} [Field K] (u : I × Fin N → K)
    (G : (Fin (S.numNodes + 1) → I × Fin N) → K) :
    (S.push i a b).total u G = S.total u fun p =>
      (G (Fin.snoc p (i, S.pos p ⟨i, b⟩)) - G (Fin.snoc p (i, S.pos p ⟨i, a⟩))) /
        (u (i, S.pos p ⟨i, b⟩) - u (i, S.pos p ⟨i, a⟩)) := by
  have hsum : ∀ H : (Fin (S.numNodes + 1) → I × Fin N) → K,
      ∑ q ∈ univ.filter (S.push i a b).config.IsPick, H q =
        ∑ p ∈ univ.filter S.config.IsPick,
          ∑ x ∈ ({(i, S.pos p ⟨i, a⟩), (i, S.pos p ⟨i, b⟩)} : Finset _), H (Fin.snoc p x) := by
    intro H
    rw [sum_sigma']
    refine sum_bij' (fun q _ => ⟨Fin.init q, q (Fin.last _)⟩) (fun y _ => Fin.snoc y.1 y.2)
      ?_ ?_ ?_ ?_ ?_
    · intro q hq
      have := (hS.isPick_push_iff hab q).1 (mem_filter.1 hq).2
      simp only [mem_sigma, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      exact this
    · rintro ⟨p, x⟩ hy
      simp only [mem_sigma, mem_filter, mem_univ, true_and, mem_insert, mem_singleton] at hy
      refine mem_filter.2 ⟨mem_univ _, (hS.isPick_push_iff hab _).2 ?_⟩
      rw [Fin.init_snoc, Fin.snoc_last]
      exact hy
    · exact fun q _ => Fin.snoc_init_self q
    · rintro ⟨p, x⟩ _
      rw [Fin.init_snoc, Fin.snoc_last]
    · intro q _
      rw [Fin.snoc_init_self]
  rw [Stage.total, Stage.total, hsum]
  refine sum_congr rfl fun p hp => ?_
  have hp' := (mem_filter.1 hp).2
  have hne := hS.pos_ne hab hp'
  have hw : ∀ x x', ({x, x'} : Finset (I × Fin N)) =
      {(i, S.pos p ⟨i, a⟩), (i, S.pos p ⟨i, b⟩)} → x ≠ x' →
      ∏ r, (S.push i a b).weight u (Fin.snoc p x) r =
        (∏ r, S.weight u p r) * (u x - u x') := by
    intro x x' hset hxx'
    rw [Fin.prod_univ_castSucc]
    congr 1
    · refine prod_congr rfl fun r _ => ?_
      simp only [Stage.weight, kernel_push, Fin.init_snoc, Fin.snoc_castSucc]
      rw [lowSet_push, Fin.init_snoc]
    · simp only [Stage.weight, Fin.snoc_last]
      have hroom : (S.push i a b).config.kernel (Fin.snoc p x) (Fin.last _) \
          (S.push i a b).config.lowSet (Fin.snoc p x)
            ((S.chain i a.castSucc).map Fin.castSucc) = {x'} := by
        rw [Configuration.kernel_eq, nodeBlock_push_last, up_push_last, upSet_push,
          lowSet_push, Fin.init_snoc, Fin.snoc_last, Finset.erase_sdiff_comm, hS.room_eq hab hp',
          ← hset, erase_insert (by simpa using hxx')]
      rw [hroom, prod_singleton]
  have hpair : (i, S.pos p ⟨i, a⟩) ≠ (i, S.pos p ⟨i, b⟩) := fun h => hne (Prod.ext_iff.1 h).2
  rw [sum_pair hpair, hw _ _ rfl hpair, hw _ _ (pair_comm _ _) hpair.symm, sub_div,
    sub_div, div_div, div_div, ← neg_sub (u (i, S.pos p ⟨i, b⟩)) (u (i, S.pos p ⟨i, a⟩)),
    mul_comm (u (i, S.pos p ⟨i, b⟩) - u (i, S.pos p ⟨i, a⟩)), mul_neg, div_neg]
  ring

/-- The coordinates of the current chain after a push, at the two choices. -/
theorem pos_push_snoc {p : Fin S.numNodes → I × Fin N} (hp : S.config.IsPick p) :
    (S.push i a b).pos (Fin.snoc p (i, S.pos p ⟨i, b⟩)) = S.pos p ∧
      (S.push i a b).pos (Fin.snoc p (i, S.pos p ⟨i, a⟩)) = exchange (S.pos p) i a b := by
  simp [Stage.push, hS.pos_ne hab hp]

end IsGood

end Stage

end QuantumGroup.PositivityRoute
