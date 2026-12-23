import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.SquareModel.Code
import Canon.Other.Proofs.LinkHomology.Khovanov.Algebra
import Mathlib.Data.Nat.Bitwise

/-!
# Edges of the cube read on slots and in the model

An edge of the cube of resolutions is described by labellings of the slots that are constant on
circles. Such edges are exactly the steps that the model lists.
-/

namespace Canon

namespace LinkHomology

namespace SquareModel

open UnorientedDiagram

variable {E : UnorientedDiagram}

variable (E) in
open scoped Classical in
/-- An edge of the cube at `a` from the state `B`, on labellings of the slots. -/
structure IsSlotStep (B : Finset (Fin E.numCrossings)) (a : Fin E.numCrossings)
    (L L' : Fin E.numCrossings × Fin 4 → KhovanovLabel) : Prop where
  notMem : a ∉ B
  const : ∀ x y, E.stateSetoid B x y → L x = L y
  const' : ∀ x y, E.stateSetoid (insert a B) x y → L' x = L' y
  agree : ∀ x, ¬ E.stateSetoid B x (a, 0) → ¬ E.stateSetoid B x (a, 2) → L x = L' x
  coeff : (if ¬ E.stateSetoid B (a, 0) (a, 2) then
      frobeniusMul (0 : ℤ) 0 (L (a, 0)) (L (a, 2)) (L' (a, 0))
    else if ¬ E.stateSetoid (insert a B) (a, 0) (a, 2) then
      frobeniusComul (0 : ℤ) 0 (L (a, 0)) (L' (a, 0)) (L' (a, 2))
    else 0) ≠ 0

variable (E) in
/-- The arcs at `a` and `b` form a ladybug over the state `B`, read on slots. -/
def IsSlotLadybug (B : Finset (Fin E.numCrossings)) (a b : Fin E.numCrossings) : Prop :=
  E.stateSetoid B (a, 2) (a, 0) ∧ E.stateSetoid B (b, 0) (a, 0) ∧ E.stateSetoid B (b, 2) (a, 0) ∧
    ¬ E.stateSetoid (insert a B) (b, 0) (b, 2)

variable (E) in
/-- The middle labellings `H` and `K` correspond across the square at `a`, `b` over `B`: on a
ladybug they agree at the slots `0` and `2` of `a`. -/
def IsPair (B : Finset (Fin E.numCrossings)) (a b : Fin E.numCrossings)
    (H K : Fin E.numCrossings × Fin 4 → KhovanovLabel) : Prop :=
  IsSlotLadybug E B a b → H (a, 0) = K (a, 0) ∧ H (a, 2) = K (a, 2)

/-- The number of a labelling: the slots labelled `x`. -/
def labelIndex (L : Fin E.numCrossings × Fin 4 → KhovanovLabel) : ℕ :=
  Nat.ofBits fun i : Fin (4 * E.numCrossings) =>
    decide (L (⟨i / 4, by omega⟩, ⟨i % 4, by omega⟩) = .x)

theorem testBit_labelIndex (L : Fin E.numCrossings × Fin 4 → KhovanovLabel)
    (y : Fin E.numCrossings × Fin 4) :
    (labelIndex L).testBit (slotIndex y) = decide (L y = .x) := by
  rw [labelIndex, Nat.testBit_ofBits_lt _ _ (slotIndex_lt y)]
  congr 2
  exact congrArg L (slotIndex_injective (by simp only [slotIndex]; omega))

theorem testBit_labelIndex_of_le (L : Fin E.numCrossings × Fin 4 → KhovanovLabel) {j : ℕ}
    (hj : 4 * E.numCrossings ≤ j) : (labelIndex L).testBit j = false :=
  Nat.testBit_ofBits_ge _ _ hj

theorem labelIndex_injective : Function.Injective (labelIndex (E := E)) := fun L L' h =>
  funext fun y => by
    have := congrArg (fun n => n.testBit (slotIndex y)) h
    simp only [testBit_labelIndex] at this
    cases hL : L y <;> cases hL' : L' y <;> simp_all

/-- A step of the state table. -/
structure IsCircleTable (E : UnorientedDiagram) (B : Finset (Fin E.numCrossings))
    (a : Fin E.numCrossings) (M M' : ℕ → ℕ) : Prop where
  before : IsClassTable E.edge (E.smoothPartner B) M
  after : IsClassTable E.edge (E.smoothPartner (insert a B)) M'
  saddle : M (4 * a) = M (4 * a + 2) ∨ M' (4 * a) = M' (4 * a + 2)
  union : M' (4 * a) ||| M' (4 * a + 2) = M (4 * a) ||| M (4 * a + 2)
  outside : ∀ i < 4 * E.numCrossings,
    (M (4 * a) ||| M (4 * a + 2)).testBit i = false → M' i = M i

variable {B : Finset (Fin E.numCrossings)} {a : Fin E.numCrossings} {M M' : ℕ → ℕ}

theorem slot_numbers (a : Fin E.numCrossings) :
    slotIndex (a, (0 : Fin 4)) = 4 * a ∧ slotIndex (a, (2 : Fin 4)) = 4 * a + 2 := ⟨rfl, rfl⟩

theorem IsCircleTable.testBit_union (hT : IsCircleTable E B a M M')
    (y : Fin E.numCrossings × Fin 4) :
    (M (4 * a) ||| M (4 * a + 2)).testBit (slotIndex y) = true ↔
      E.stateSetoid B y (a, 0) ∨ E.stateSetoid B y (a, 2) := by
  have key : ∀ x, (M (slotIndex x)).testBit (slotIndex y) = true ↔ E.stateSetoid B y x :=
    fun x => (hT.before.testBit_iff x _).trans
      ⟨fun ⟨z, hz, hxz⟩ => slotIndex_injective hz ▸ Setoid.symm' _ hxz,
        fun h => ⟨y, rfl, Setoid.symm' _ h⟩⟩
  rw [← (slot_numbers a).2, ← (slot_numbers a).1, Nat.testBit_or, Bool.or_eq_true, key, key]

theorem IsCircleTable.testBit_after (hT : IsCircleTable E B a M M')
    (x y : Fin E.numCrossings × Fin 4) :
    (M' (slotIndex x)).testBit (slotIndex y) = true ↔
      E.stateSetoid (insert a B) x y :=
  (hT.after.testBit_iff x _).trans
    ⟨fun ⟨_, hz, hxz⟩ => slotIndex_injective hz ▸ hxz, fun h => ⟨y, rfl, h⟩⟩

/-- The labellings at the far end of a step, from their bits at the slots `0` and `2`. -/
theorem IsCircleTable.eq_glue (hT : IsCircleTable E B a M M')
    {L L' : Fin E.numCrossings × Fin 4 → KhovanovLabel}
    (hconst' : ∀ x y, E.stateSetoid (insert a B) x y → L' x = L' y)
    (hagree : ∀ x, ¬ E.stateSetoid B x (a, 0) → ¬ E.stateSetoid B x (a, 2) → L x = L' x) :
    labelIndex L' =
      (labelIndex L ^^^ (labelIndex L &&& (M (4 * a) ||| M (4 * a + 2)))) |||
        keep (decide (L' (a, 0) = .x)) (M' (4 * a)) |||
          keep (decide (L' (a, 2) = .x)) (M' (4 * a + 2)) := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  rcases Nat.lt_or_ge j (4 * E.numCrossings) with hj | hj
  · obtain ⟨y, rfl⟩ := exists_slot hj
    have hu := hT.union
    have h0 := hT.testBit_after (a, 0) y
    have h2 := hT.testBit_after (a, 2) y
    rw [(slot_numbers a).1] at h0
    rw [(slot_numbers a).2] at h2
    have hC := hT.testBit_union y
    have hkeep : ∀ (b : Bool) (w : ℕ), (keep b w).testBit (slotIndex y) =
        (b && w.testBit (slotIndex y)) := fun b w => by cases b <;> simp [keep]
    rw [testBit_labelIndex, Nat.testBit_or, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and,
      testBit_labelIndex, hkeep, hkeep]
    by_cases hin : (M (4 * a) ||| M (4 * a + 2)).testBit (slotIndex y) = true
    · have hin' := hin
      rw [← hu, Nat.testBit_or, Bool.or_eq_true] at hin'
      rw [hin]
      simp only [Bool.and_true, bne_self_eq_false, Bool.false_or]
      rcases hin' with h | h
      · have e : L' (a, 0) = L' y := hconst' _ _ (h0.1 h)
        by_cases hb : (M' (4 * a + 2)).testBit (slotIndex y) = true
        · simp [h, hb, e, hconst' _ _ (h2.1 hb)]
        · simp [h, hb, e]
      · have e : L' (a, 2) = L' y := hconst' _ _ (h2.1 h)
        by_cases hb : (M' (4 * a)).testBit (slotIndex y) = true
        · simp [h, hb, e, hconst' _ _ (h0.1 hb)]
        · simp [h, hb, e]
    · have hin' := hin
      rw [← hu, Nat.testBit_or, Bool.or_eq_true, not_or] at hin'
      rw [hC, not_or] at hin
      have hf : (M (4 * a) ||| M (4 * a + 2)).testBit (slotIndex y) = false := by
        rw [Bool.eq_false_iff, Ne, hC]; exact fun h => h.elim hin.1 hin.2
      simp [hf, hin'.1, hin'.2, hagree y hin.1 hin.2]
  · have hz : ∀ x, (M' (slotIndex x)).testBit j = false := fun x => by
      rw [Bool.eq_false_iff, Ne, hT.after.testBit_iff]
      rintro ⟨z, rfl, -⟩
      exact absurd (slotIndex_lt z) (by omega)
    rw [← (slot_numbers a).2, ← (slot_numbers a).1, Nat.testBit_or, Nat.testBit_or,
      Nat.testBit_xor, Nat.testBit_and, testBit_labelIndex_of_le L' hj,
      testBit_labelIndex_of_le L hj]
    cases decide (L' (a, 0) = .x) <;> cases decide (L' (a, 2) = .x) <;> simp [keep, hz]

/-- The model lists every edge of the cube. -/
theorem IsCircleTable.mem_next (hT : IsCircleTable E B a M M')
    {L L' : Fin E.numCrossings × Fin 4 → KhovanovLabel} (h : IsSlotStep E B a L L') :
    labelIndex L' ∈ next M M' a (labelIndex L) := by
  classical
  obtain ⟨s0, s2⟩ := slot_numbers a
  have e := hT.eq_glue h.const' h.agree
  have hM := hT.before.eq_iff (a, 0) (a, 2)
  have hM' := hT.after.eq_iff (a, 0) (a, 2)
  rw [s0, s2] at hM hM'
  have hp := testBit_labelIndex L (a, 0)
  have hq := testBit_labelIndex L (a, 2)
  rw [s0] at hp
  rw [s2] at hq
  have hne : ∀ {u v : ℕ}, ¬ u = v → Nat.beq u v = false := fun {u v} huv =>
    Bool.eq_false_iff.2 fun hb => huv (Nat.eq_of_beq_eq_true hb)
  have heq : ∀ {u v : ℕ}, u = v → Nat.beq u v = true := fun {u v} huv => huv ▸ Nat.beq_refl u
  have hc := h.coeff
  simp only [next, hasBit_eq, hp, hq]
  by_cases hB : E.stateSetoid B (a, 0) (a, 2)
  · rw [if_neg (not_not_intro hB)] at hc
    have hB' : ¬ E.stateSetoid (insert a B) (a, 0) (a, 2) := fun hb => by
      rw [if_neg (not_not_intro hb)] at hc; exact hc rfl
    rw [if_pos hB'] at hc
    rw [heq (hM.2 hB), hne fun he => hB' (hM'.1 he)]
    simp only [Bool.not_true, Bool.not_false, cond_false, cond_true]
    rw [e]
    revert hc
    cases L (a, 0) <;> cases L' (a, 0) <;> cases L' (a, 2) <;>
      simp [frobeniusComul, keep]
  · rw [if_pos hB] at hc
    have hB' : M' (4 * a) = M' (4 * a + 2) :=
      hT.saddle.resolve_left fun he => hB (hM.1 he)
    rw [hne fun he => hB (hM.1 he), heq hB']
    simp only [Bool.not_true, Bool.not_false, cond_true, Bool.false_or]
    rw [e, h.const' _ _ ((hM'.1 hB'))]
    revert hc
    rw [← h.const' _ _ ((hM'.1 hB'))]
    cases L (a, 0) <;> cases L (a, 2) <;> cases L' (a, 0) <;>
      simp [frobeniusMul, keep, ← hB']

/-- Labels at the arcs of `a` extend to a labelling of the circles after the change. -/
theorem IsCircleTable.exists_glue (hT : IsCircleTable E B a M M')
    {L : Fin E.numCrossings × Fin 4 → KhovanovLabel}
    (hconst : ∀ x y, E.stateSetoid B x y → L x = L y) (l₀ l₂ : KhovanovLabel)
    (hl : E.stateSetoid (insert a B) (a, 0) (a, 2) → l₀ = l₂) :
    ∃ L' : Fin E.numCrossings × Fin 4 → KhovanovLabel,
      (∀ x y, E.stateSetoid (insert a B) x y → L' x = L' y) ∧
      (∀ x, ¬ E.stateSetoid B x (a, 0) → ¬ E.stateSetoid B x (a, 2) → L x = L' x) ∧
      L' (a, 0) = l₀ ∧ L' (a, 2) = l₂ := by
  classical
  let inC := fun y => E.stateSetoid B y (a, 0) ∨ E.stateSetoid B y (a, 2)
  let L' := fun y => if inC y then (if E.stateSetoid (insert a B) (a, 0) y then l₀ else l₂) else L y
  have hin : ∀ y, inC y ↔
      E.stateSetoid (insert a B) (a, 0) y ∨ E.stateSetoid (insert a B) (a, 2) y := fun y => by
    have h := hT.testBit_union y
    rw [← hT.union, Nat.testBit_or, Bool.or_eq_true, ← (slot_numbers a).2, ← (slot_numbers a).1,
      hT.testBit_after, hT.testBit_after] at h
    exact h.symm
  refine ⟨L', fun x y hxy => ?_, fun x h₀ h₂ => (if_neg fun h => h.elim h₀ h₂).symm, ?_, ?_⟩
  · have hr : ∀ s, E.stateSetoid (insert a B) s x ↔ E.stateSetoid (insert a B) s y := fun s =>
      ⟨fun h => Setoid.trans' _ h hxy, fun h => Setoid.trans' _ h (Setoid.symm' _ hxy)⟩
    simp only [L', hr]
    by_cases hx : inC x
    · have hy : inC y := by
        rw [hin] at hx ⊢
        rwa [hr, hr] at hx
      simp only [hx, hy, if_true]
    · have hy : ¬ inC y := by
        rw [hin] at hx ⊢
        rwa [hr, hr] at hx
      simp only [hx, hy, if_false]
      refine hconst x y ((hT.before.eq_iff x y).1 ?_)
      have hout : ∀ z, ¬ inC z → M' (slotIndex z) = M (slotIndex z) := fun z hz =>
        hT.outside _ (slotIndex_lt z) (Bool.eq_false_iff.2 fun h => hz ((hT.testBit_union z).1 h))
      rw [← hout x hx, ← hout y hy]
      exact (hT.after.eq_iff x y).2 hxy
  · simp [L', inC]
  · simp only [L', inC, Setoid.refl' _ (a, (2 : Fin 4)), or_true, if_true]
    split_ifs with h
    exacts [hl h, rfl]

/-- Every step of the model is an edge of the cube. -/
theorem IsCircleTable.exists_isSlotStep (hT : IsCircleTable E B a M M') (ha : a ∉ B)
    {L : Fin E.numCrossings × Fin 4 → KhovanovLabel}
    (hconst : ∀ x y, E.stateSetoid B x y → L x = L y) {k : ℕ}
    (hk : k ∈ next M M' a (labelIndex L)) :
    ∃ L', IsSlotStep E B a L L' ∧ labelIndex L' = k := by
  classical
  obtain ⟨s0, s2⟩ := slot_numbers a
  have hM := hT.before.eq_iff (a, 0) (a, 2)
  have hM' := hT.after.eq_iff (a, 0) (a, 2)
  rw [s0, s2] at hM hM'
  have hp := testBit_labelIndex L (a, 0)
  have hq := testBit_labelIndex L (a, 2)
  rw [s0] at hp
  rw [s2] at hq
  have hne : ∀ {u v : ℕ}, ¬ u = v → Nat.beq u v = false := fun {u v} huv =>
    Bool.eq_false_iff.2 fun hb => huv (Nat.eq_of_beq_eq_true hb)
  have heq : ∀ {u v : ℕ}, u = v → Nat.beq u v = true := fun {u v} huv => huv ▸ Nat.beq_refl u
  simp only [next, hasBit_eq, hp, hq] at hk
  by_cases hB : E.stateSetoid B (a, 0) (a, 2)
  · rw [heq (hM.2 hB)] at hk
    simp only [Bool.not_true, cond_false] at hk
    by_cases hB' : E.stateSetoid (insert a B) (a, 0) (a, 2)
    · simp [heq (hM'.2 hB')] at hk
    · rw [hne fun he => hB' (hM'.1 he)] at hk
      simp only [Bool.not_false, cond_true] at hk
      have key : ∀ l₀ l₂, frobeniusComul (0 : ℤ) 0 (L (a, 0)) l₀ l₂ ≠ 0 →
          ∃ L', IsSlotStep E B a L L' ∧ labelIndex L' =
            (labelIndex L ^^^ (labelIndex L &&& (M (4 * a) ||| M (4 * a + 2)))) |||
              keep (decide (l₀ = .x)) (M' (4 * a)) |||
              keep (decide (l₂ = .x)) (M' (4 * a + 2)) := fun l₀ l₂ hc => by
        obtain ⟨L', h1, h2, rfl, rfl⟩ := hT.exists_glue hconst l₀ l₂ fun h => absurd h hB'
        exact ⟨L', ⟨ha, hconst, h1, h2, by rwa [if_neg (not_not_intro hB), if_pos hB']⟩,
          hT.eq_glue h1 h2⟩
      cases hl : L (a, 0)
      · simp only [hl, reduceCtorEq, decide_false, cond_false, List.mem_cons, List.not_mem_nil,
          or_false] at hk
        rcases hk with rfl | rfl
        · obtain ⟨L', h, e⟩ := key .x .one (by simp [hl, frobeniusComul])
          exact ⟨L', h, by simpa [keep] using e⟩
        · obtain ⟨L', h, e⟩ := key .one .x (by simp [hl, frobeniusComul])
          exact ⟨L', h, by simpa [keep] using e⟩
      · simp only [hl, decide_true, cond_true, List.mem_singleton] at hk
        obtain ⟨L', h, e⟩ := key .x .x (by simp [hl, frobeniusComul])
        exact ⟨L', h, by simpa [hk, keep] using e⟩
  · have hB' : M' (4 * a) = M' (4 * a + 2) :=
      hT.saddle.resolve_left fun he => hB (hM.1 he)
    rw [hne fun he => hB (hM.1 he), heq hB'] at hk
    simp only [Bool.not_false, Bool.not_true, cond_true, Bool.false_or] at hk
    have key : ∀ l, frobeniusMul (0 : ℤ) 0 (L (a, 0)) (L (a, 2)) l ≠ 0 →
        ∃ L', IsSlotStep E B a L L' ∧ labelIndex L' =
          (labelIndex L ^^^ (labelIndex L &&& (M (4 * a) ||| M (4 * a + 2)))) |||
            keep (decide (l = .x)) (M' (4 * a)) := fun l hc => by
      obtain ⟨L', h1, h2, rfl, e₂⟩ := hT.exists_glue hconst l l fun _ => rfl
      refine ⟨L', ⟨ha, hconst, h1, h2, by rwa [if_pos hB]⟩, (hT.eq_glue h1 h2).trans ?_⟩
      rw [e₂, ← hB', Nat.or_assoc, Nat.or_self]
    cases h₀ : L (a, 0) <;> cases h₂ : L (a, 2) <;>
      simp only [h₀, h₂, reduceCtorEq, decide_false, decide_true, Bool.or_false, Bool.or_true,
        Bool.and_false, Bool.and_true, cond_true, cond_false,
        List.mem_singleton, List.not_mem_nil] at hk
    · obtain ⟨L', h, e⟩ := key .one (by simp [h₀, h₂, frobeniusMul])
      exact ⟨L', h, by simpa [hk] using e⟩
    · obtain ⟨L', h, e⟩ := key .x (by simp [h₀, h₂, frobeniusMul])
      exact ⟨L', h, by simpa [hk] using e⟩
    · obtain ⟨L', h, e⟩ := key .x (by simp [h₀, h₂, frobeniusMul])
      exact ⟨L', h, by simpa [hk] using e⟩

theorem mem_unions : ∀ (ms : List ℕ) (q : ℕ → Bool),
    (ms.filter q).foldr (· ||| ·) 0 ∈ unions ms
  | [], q => by simp [unions]
  | m :: ms, q => by
    simp only [unions, List.mem_append, List.mem_map]
    cases hq : q m
    · exact .inl (by simpa [List.filter_cons, hq] using mem_unions ms q)
    · exact .inr ⟨_, mem_unions ms q, by simp [hq]⟩

theorem testBit_foldr_or : ∀ (ms : List ℕ) (j : ℕ),
    (ms.foldr (· ||| ·) 0).testBit j = ms.any fun m => m.testBit j
  | [], j => by simp
  | m :: ms, j => by simp [testBit_foldr_or ms j]

/-- A labelling constant on circles is a union of circles. -/
theorem labelIndex_mem_unions {B : Finset (Fin E.numCrossings)} {M : ℕ → ℕ}
    (hM : IsClassTable E.edge (E.smoothPartner B) M)
    {L : Fin E.numCrossings × Fin 4 → KhovanovLabel}
    (hL : ∀ x y, E.stateSetoid B x y → L x = L y) :
    labelIndex L ∈ unions ((List.range (4 * E.numCrossings)).map M).dedup := by
  have h := mem_unions ((List.range (4 * E.numCrossings)).map M).dedup
    fun m => decide (m &&& labelIndex L ≠ 0)
  convert h
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [testBit_foldr_or, Bool.eq_iff_iff]
  simp only [List.any_eq_true, List.mem_filter, List.mem_dedup, List.mem_map, List.mem_range,
    decide_eq_true_eq]
  constructor
  · intro hj
    have hlt : j < 4 * E.numCrossings := by
      by_contra hge
      rw [testBit_labelIndex_of_le L (by omega)] at hj
      exact Bool.noConfusion hj
    obtain ⟨y, rfl⟩ := exists_slot hlt
    have hy := (hM.testBit_iff y (slotIndex y)).2 ⟨y, rfl, Setoid.refl' _ y⟩
    refine ⟨M (slotIndex y), ⟨⟨_, hlt, rfl⟩, fun h0 => ?_⟩, hy⟩
    have := congrArg (fun n => n.testBit (slotIndex y)) h0
    simp [hy, hj] at this
  · rintro ⟨_, ⟨⟨i, hi, rfl⟩, hne⟩, hj⟩
    obtain ⟨x, rfl⟩ := exists_slot hi
    obtain ⟨b, hb⟩ := Nat.exists_testBit_of_ne_zero hne
    simp only [Nat.testBit_and, Bool.and_eq_true] at hb
    obtain ⟨z, rfl, hxz⟩ := (hM.testBit_iff x b).1 hb.1
    obtain ⟨y, rfl, hxy⟩ := (hM.testBit_iff x j).1 hj
    have hz := hb.2
    rw [testBit_labelIndex, decide_eq_true_eq] at hz ⊢
    rw [← hL x y hxy, hL x z hxz, hz]

end SquareModel

end LinkHomology

end Canon
