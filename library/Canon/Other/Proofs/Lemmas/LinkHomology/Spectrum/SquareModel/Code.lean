import Canon.Other.Proofs.Lemmas.Knot.StateCircles
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.SquareModel.Basic
import Mathlib.Data.List.Perm.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The table of a diagram code in the computable model

The closure tests of the model show that a table lists the classes of the equivalence generated
by two maps of the slots: the circles of a state, the faces and the pieces of a code.
-/

namespace Canon

namespace LinkHomology

namespace SquareModel

theorem hasBit_eq (m i : ℕ) : hasBit m i = m.testBit i := by
  rw [Bool.eq_iff_iff, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq,
    ← Nat.shiftRight_eq_div_pow]
  exact Iff.of_eq (Nat.beq_eq ..)

theorem forced_eq {α : Type} (n : ℕ) (k : ℕ → α) : forced n k = k n := by
  cases n <;> rfl

theorem testBit_two_pow_iff {i j : ℕ} : (2 ^ i).testBit j = true ↔ i = j := by
  simp [Nat.testBit_two_pow]

theorem entry_pack {f : ℕ → ℕ} : ∀ {N i : ℕ}, (∀ j < N, f j < 65536) → i < N →
    pack f N < 2 ^ (16 * N) ∧ entry (pack f N) i = f i := by
  have lt : ∀ N, (∀ j < N, f j < 65536) → pack f N < 2 ^ (16 * N) := by
    intro N hN
    induction N with
    | zero => simp [pack]
    | succ N ih =>
      have h₁ := ih fun j hj => hN j (by omega)
      have h₂ := hN N (by omega)
      rw [pack, show 2 ^ (16 * (N + 1)) = 65536 * 2 ^ (16 * N) by rw [Nat.mul_succ, pow_add]; ring]
      nlinarith [Nat.two_pow_pos (16 * N)]
  intro N i hN hi
  refine ⟨lt N hN, ?_⟩
  induction N with
  | zero => omega
  | succ N ih =>
    have hlt := lt N fun j hj => hN j (by omega)
    rw [pack, entry, Nat.shiftRight_eq_div_pow]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
    · have := ih (fun j hj => hN j (by omega)) hi'
      rw [entry, Nat.shiftRight_eq_div_pow] at this
      rw [show f N * 2 ^ (16 * N) = f N * (2 ^ (16 * (N - i - 1)) * 65536) * 2 ^ (16 * i) by
          rw [mul_assoc, show (65536 : ℕ) = 2 ^ 16 by norm_num, mul_assoc, ← pow_add, ← pow_add]
          congr 2; omega,
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), ← mul_assoc, Nat.add_mul_mod_self_right,
        this]
    · rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt, zero_add,
        Nat.mod_eq_of_lt (hN i (by omega))]

section Closure

variable {m : ℕ} {f g : Fin m × Fin 4 → Fin m × Fin 4} {f' g' : ℕ → ℕ}

/-- The number of a slot. -/
def slotIndex (x : Fin m × Fin 4) : ℕ := 4 * x.1 + x.2

theorem slotIndex_lt (x : Fin m × Fin 4) : slotIndex x < 4 * m := by
  obtain ⟨c, s⟩ := x; simp only [slotIndex]; omega

theorem slotIndex_injective : Function.Injective (slotIndex (m := m)) := by
  rintro ⟨c, s⟩ ⟨c', s'⟩ h
  simp only [slotIndex] at h
  exact Prod.ext (Fin.ext (by simp only; omega)) (Fin.ext (by simp only; omega))

theorem exists_slot {i : ℕ} (hi : i < 4 * m) : ∃ x : Fin m × Fin 4, slotIndex x = i :=
  ⟨(⟨i / 4, by omega⟩, ⟨i % 4, by omega⟩), by simp only [slotIndex]; omega⟩

/-- A set of slot numbers all of which are related to `x`. -/
def RelatedBits (f g : Fin m × Fin 4 → Fin m × Fin 4) (x : Fin m × Fin 4) (w : ℕ) : Prop :=
  ∀ j, w.testBit j = true → ∃ y, slotIndex y = j ∧ generatedSetoid f g x y

theorem relatedBits_walk (hf : ∀ x, slotIndex (f x) = f' (slotIndex x))
    (hg : ∀ x, slotIndex (g x) = g' (slotIndex x)) (x : Fin m × Fin 4) :
    ∀ (k : ℕ) (y : Fin m × Fin 4) (w : ℕ), generatedSetoid f g x y → RelatedBits f g x w →
      RelatedBits f g x (walk f' g' k (slotIndex y) w)
  | 0, _, _, _, hw => hw
  | k + 1, y, w, hy, hw => by
    rw [walk]
    cases hasBit w (slotIndex y)
    · have hgy : generatedSetoid f g x (g y) := .trans _ _ _ hy (.rel _ _ (Or.inr rfl))
      simp only [cond_false]
      rw [← hg y, ← hf (g y)]
      refine relatedBits_walk hf hg x k _ _ (.trans _ _ _ hgy (.rel _ _ (Or.inl rfl)))
        fun j hj => ?_
      simp only [Nat.testBit_or, Bool.or_eq_true, testBit_two_pow_iff] at hj
      rcases hj with (hj | rfl) | rfl
      exacts [hw j hj, ⟨y, rfl, hy⟩, ⟨g y, rfl, hgy⟩]
    · exact hw

theorem relatedBits_search (hf : ∀ x, slotIndex (f x) = f' (slotIndex x))
    (hg : ∀ x, slotIndex (g x) = g' (slotIndex x)) (x : Fin m × Fin 4) (N : ℕ) :
    ∀ (k w : ℕ), RelatedBits f g x w → RelatedBits f g x (search f' g' N k w)
  | 0, _, hw => hw
  | k + 1, w, hw => by
    rw [search]
    cases Nat.beq (grow f' g' N w) w
    · refine relatedBits_search hf hg x N k _ ?_
      unfold grow
      induction List.range N generalizing w with
      | nil => exact hw
      | cons i l ih =>
        rw [List.foldl_cons]
        refine ih _ ?_
        cases hi : hasBit w i
        · exact hw
        · obtain ⟨y, rfl, hy⟩ := hw i (hasBit_eq w i ▸ hi)
          intro j hj
          simp only [cond_true, Nat.testBit_or, Bool.or_eq_true, testBit_two_pow_iff] at hj
          rcases hj with (hj | rfl) | rfl
          exacts [hw j hj, ⟨f y, hf y, .trans _ _ _ hy (.rel _ _ (Or.inl rfl))⟩,
            ⟨g y, hg y, .trans _ _ _ hy (.rel _ _ (Or.inr rfl))⟩]
    · exact hw

/-- A closed table of sets of related slots is the table of classes. -/
structure IsClassTable (f g : Fin m × Fin 4 → Fin m × Fin 4) (M : ℕ → ℕ) : Prop where
  testBit_iff : ∀ x j, (M (slotIndex x)).testBit j = true ↔
    ∃ y, slotIndex y = j ∧ generatedSetoid f g x y
  eq_iff : ∀ x y, M (slotIndex x) = M (slotIndex y) ↔ generatedSetoid f g x y

theorem isClassTable (hf : ∀ x, slotIndex (f x) = f' (slotIndex x))
    (hg : ∀ x, slotIndex (g x) = g' (slotIndex x)) {M : ℕ → ℕ}
    (hM : ∀ x : Fin m × Fin 4, RelatedBits f g x (M (slotIndex x)))
    (hc : isClosed f' g' (4 * m) M = true) : IsClassTable f g M := by
  simp only [isClosed, List.all_eq_true, List.mem_range, Bool.and_eq_true, Nat.beq_eq,
    hasBit_eq] at hc
  have hsame : ∀ x y, generatedSetoid f g x y →
      M (slotIndex x) = M (slotIndex y) := by
    intro x y h
    induction h with
    | rel a b r =>
      rcases r with rfl | rfl
      · rw [hf]; exact (hc _ (slotIndex_lt a)).1.2.symm
      · rw [hg]; exact (hc _ (slotIndex_lt a)).2.symm
    | refl a => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  refine ⟨fun x j => ⟨hM x j, ?_⟩, fun x y => ⟨fun h => ?_, hsame x y⟩⟩
  · rintro ⟨y, rfl, hy⟩
    rw [hsame x y hy]
    exact (hc _ (slotIndex_lt y)).1.1
  · obtain ⟨z, hz, hxz⟩ := hM x (slotIndex y) (h ▸ (hc _ (slotIndex_lt y)).1.1)
    exact slotIndex_injective hz ▸ hxz

theorem RelatedBits.lt {x : Fin m × Fin 4} {w : ℕ} (h : RelatedBits f g x w) :
    w < 2 ^ (4 * m) := by
  refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
  by_contra hb
  obtain ⟨y, rfl, -⟩ := h i (by simpa using hb)
  exact absurd (slotIndex_lt y) (by omega)

theorem IsClassTable.numClassesUnder_eq {M : ℕ → ℕ} (h : IsClassTable f g M) (hf : f.Injective)
    (hg : g.Injective) :
    numClassesUnder f g = ((List.range (4 * m)).map M).dedup.length := by
  have hker : ∀ x y, closureUnder f g x = closureUnder f g y ↔
      M (slotIndex x) = M (slotIndex y) := fun x y => by
    rw [h.eq_iff]
    constructor
    · intro he
      rw [← mem_closureUnder_iff hf hg, he, mem_closureUnder_iff hf hg]
    · intro he
      ext z
      simp only [mem_closureUnder_iff hf hg]
      exact ⟨fun hz => .trans _ _ _ (.symm _ _ he) hz, fun hz => .trans _ _ _ he hz⟩
  rw [← List.card_toFinset, numClassesUnder,
    show ((List.range (4 * m)).map M).toFinset =
      Finset.univ.image fun x : Fin m × Fin 4 => M (slotIndex x) from ?_]
  · refine Finset.card_bij (fun C hC => M (slotIndex (Finset.mem_image.1 hC).choose))
      (fun C hC => Finset.mem_image_of_mem _ (Finset.mem_univ _)) (fun C hC C' hC' he => ?_) ?_
    · rw [← (Finset.mem_image.1 hC).choose_spec.2, ← (Finset.mem_image.1 hC').choose_spec.2]
      exact (hker _ _).2 he
    · intro v hv
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hv
      exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ x),
        (hker _ _).1 (Finset.mem_image.1
          (Finset.mem_image_of_mem (closureUnder f g) (Finset.mem_univ x))).choose_spec.2⟩
  · ext v
    simp only [List.mem_toFinset, List.mem_map, List.mem_range, Finset.mem_image, Finset.mem_univ,
      true_and]
    exact ⟨fun ⟨i, hi, hv⟩ => by obtain ⟨x, rfl⟩ := exists_slot hi; exact ⟨x, hv⟩,
      fun ⟨x, hv⟩ => ⟨_, slotIndex_lt x, hv⟩⟩

end Closure

section Diagram

open UnorientedDiagram

variable (E : UnorientedDiagram)

/-- The slot with a given number, or `i` itself outside the range. -/
def edgeIndex (i : ℕ) : ℕ :=
  if h : i < 4 * E.numCrossings then slotIndex (E.edge (⟨i / 4, by omega⟩, ⟨i % 4, by omega⟩))
  else i

/-- The table of the edges of a code. -/
def edgeCode : ℕ := pack (edgeIndex E) (4 * E.numCrossings)

variable {E}

theorem entry_edgeCode (hE : E.numCrossings ≤ 4000) (x : Fin E.numCrossings × Fin 4) :
    entry (edgeCode E) (slotIndex x) = slotIndex (E.edge x) := by
  have hval : ∀ j < 4 * E.numCrossings, edgeIndex E j < 65536 := fun j hj => by
    have := slotIndex_lt (E.edge (⟨j / 4, by omega⟩, ⟨j % 4, by omega⟩))
    simp only [edgeIndex, dif_pos hj]
    omega
  rw [edgeCode, (entry_pack hval (slotIndex_lt x)).2, edgeIndex, dif_pos (slotIndex_lt x)]
  obtain ⟨c, s⟩ := x
  congr 2
  exact Prod.ext (Fin.ext (by simp only [slotIndex]; omega))
    (Fin.ext (by simp only [slotIndex]; omega))

/-- The number of a state. -/
def stateIndex {m : ℕ} (B : Finset (Fin m)) : ℕ := Nat.ofBits fun c => decide (c ∈ B)

theorem testBit_stateIndex {m : ℕ} (B : Finset (Fin m)) (c : Fin m) :
    (stateIndex B).testBit c = decide (c ∈ B) :=
  Nat.testBit_ofBits_lt _ _ c.isLt

theorem stateIndex_insert {m : ℕ} (B : Finset (Fin m)) (a : Fin m) :
    stateIndex (insert a B) = stateIndex B ||| 2 ^ (a : ℕ) := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_or, Nat.testBit_two_pow, stateIndex, stateIndex]
  by_cases hi : i < m
  · rw [Nat.testBit_ofBits_lt _ _ hi, Nat.testBit_ofBits_lt _ _ hi]
    by_cases h : (⟨i, hi⟩ : Fin m) = a
    · subst h; simp
    · have : (a : ℕ) ≠ i := fun e => h (Fin.ext e.symm)
      simp [h, this]
  · rw [Nat.testBit_ofBits_ge _ _ (by omega), Nat.testBit_ofBits_ge _ _ (by omega)]
    have := a.isLt
    simp only [Bool.false_or]
    symm
    simp only [decide_eq_false_iff_not]
    omega

theorem smoothed_slotIndex (B : Finset (Fin E.numCrossings)) (x : Fin E.numCrossings × Fin 4) :
    slotIndex (E.smoothPartner B x) = smoothed (stateIndex B) (slotIndex x) := by
  obtain ⟨c, s⟩ := x
  rw [smoothed, hasBit_eq, show slotIndex (c, s) / 4 = c from by simp only [slotIndex]; omega,
    testBit_stateIndex]
  by_cases hc : c ∈ B <;> simp only [smoothPartner, hc, if_true, if_false, decide_true,
    decide_false, cond_true, cond_false, slotIndex]
  · fin_cases s <;> simp <;> omega
  · fin_cases s <;>
      simp [Nat.add_mod, Nat.mul_mod, show Nat.beq 1 0 = false from rfl]

theorem relatedBits_circles (hE : E.numCrossings ≤ 4)
    (B : Finset (Fin E.numCrossings)) (x : Fin E.numCrossings × Fin 4) :
    RelatedBits E.edge (E.smoothPartner B) x
      (entry (circles (edgeCode E) E.numCrossings (stateIndex B)) (slotIndex x)) := by
  have hw : ∀ y : Fin E.numCrossings × Fin 4, RelatedBits E.edge (E.smoothPartner B) y
      (walk (entry (edgeCode E)) (smoothed (stateIndex B)) (4 * E.numCrossings) (slotIndex y) 0) :=
    fun y => relatedBits_walk (fun z => (entry_edgeCode (by omega) z).symm)
      (fun z => smoothed_slotIndex B z) y _ y 0 (.refl _) fun j hj => by simp at hj
  rw [circles, (entry_pack (fun j hj => ?_) (slotIndex_lt x)).2]
  · exact hw x
  · obtain ⟨y, rfl⟩ := exists_slot hj
    exact (hw y).lt.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega) |>.trans
      (le_of_eq (by norm_num : 2 ^ 16 = 65536)))

theorem not_isPlanar_of_isNotPlanar (hE : E.numCrossings ≤ 3)
    (h : isNotPlanar (edgeCode E) E.numCrossings = true) : ¬ E.IsPlanar := by
  simp only [isNotPlanar, forced_eq, Bool.and_eq_true, bne_iff_ne] at h
  obtain ⟨⟨hF, hK⟩, hne⟩ := h
  have hedge := fun z : Fin E.numCrossings × Fin 4 => (entry_edgeCode (by omega) z).symm
  have hturn : ∀ z : Fin E.numCrossings × Fin 4, slotIndex (E.turn z) = turned (slotIndex z) := by
    rintro ⟨c, s⟩
    simp only [turn, turned, slotIndex]
    fin_cases s <;> simp <;> omega
  have hsmall : ∀ {w : ℕ}, w < 2 ^ (4 * E.numCrossings) → w < 65536 := fun hw =>
    hw.trans_le (Nat.pow_le_pow_right (by norm_num) (show 4 * E.numCrossings ≤ 16 by omega) |>.trans
      (le_of_eq (by norm_num)))
  have hf : ∀ z, slotIndex (E.turn (E.edge z)) =
      turned (entry (edgeCode E) (slotIndex z)) := fun z => by rw [hturn, hedge]
  have hFb : ∀ y : Fin E.numCrossings × Fin 4, RelatedBits (fun z => E.turn (E.edge z)) id y
      (walk (fun j => turned (entry (edgeCode E) j)) id (4 * E.numCrossings + 1) (slotIndex y) 0) :=
    fun y => relatedBits_walk (f := fun z => E.turn (E.edge z)) (g := id) hf (fun _ => rfl) y _ y 0
      (.refl _) fun j hj => by simp at hj
  have hKb : ∀ y : Fin E.numCrossings × Fin 4, RelatedBits E.edge E.turn y
      (search (entry (edgeCode E)) turned (4 * E.numCrossings) (4 * E.numCrossings)
        (2 ^ slotIndex y)) := fun y =>
    relatedBits_search hedge hturn y _ _ _ fun j hj => ⟨y, testBit_two_pow_iff.1 hj, .refl _⟩
  have hFt := isClassTable (f := fun z => E.turn (E.edge z)) (g := id) hf (fun _ => rfl)
    (fun y => by
      rw [faces, (entry_pack (fun j hj => ?_) (slotIndex_lt y)).2]
      · exact hFb y
      · obtain ⟨z, rfl⟩ := exists_slot hj
        exact hsmall (hFb z).lt) hF
  have hKt := isClassTable (f := E.edge) (g := E.turn) hedge hturn (fun y => by
      rw [pieces, (entry_pack (fun j hj => ?_) (slotIndex_lt y)).2]
      · exact hKb y
      · obtain ⟨z, rfl⟩ := exists_slot hj
        exact hsmall (hKb z).lt) hK
  have hti : Function.Injective E.turn := fun z z' he =>
    Prod.ext (congrArg Prod.fst he :) (add_right_cancel (congrArg Prod.snd he :))
  intro hD
  refine hne ?_
  rw [← hFt.numClassesUnder_eq (hti.comp E.edge.injective) Function.injective_id,
    ← hKt.numClassesUnder_eq E.edge.injective hti]
  exact hD

end Diagram

end SquareModel

end LinkHomology

end Canon
