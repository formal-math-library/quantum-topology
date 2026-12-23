import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.SquareModel.Enumeration
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.SquareModel.Steps

/-!
# Squares and hexagons of small planar codes

The checks of the model say that on a planar code with two crossings the right pair rule pairs
the middle labellings of the paths across the square one to one, and that on a planar code with
three crossings the six pairings round the hexagon compose to the identity.
-/

namespace Canon

namespace LinkHomology

namespace SquareModel

open UnorientedDiagram

variable {E : UnorientedDiagram}

variable (E) in
/-- Two paths across a square with corresponding middle labellings. -/
def IsSlotPartner (B : Finset (Fin E.numCrossings)) (a b : Fin E.numCrossings)
    (G H Y K : Fin E.numCrossings × Fin 4 → KhovanovLabel) : Prop :=
  IsSlotStep E B a G H ∧ IsSlotStep E (insert a B) b H Y ∧ IsSlotStep E B b G K ∧
    IsSlotStep E (insert b B) a K Y ∧ IsPair E B a b H K

variable (E) in
/-- The circles of all states of a code in the model. -/
def circleTables : ℕ := allCircles (edgeCode E) E.numCrossings (2 ^ E.numCrossings)

theorem atState_allCircles {P n : ℕ} : ∀ {N T : ℕ}, (∀ T' < N, circles P n T' < 2 ^ 200) → T < N →
    allCircles P n N < 2 ^ (200 * N) ∧ atState (allCircles P n N) T = circles P n T := by
  have lt : ∀ N, (∀ T' < N, circles P n T' < 2 ^ 200) → allCircles P n N < 2 ^ (200 * N) := by
    intro N hN
    induction N with
    | zero => simp [allCircles]
    | succ N ih =>
      have h₁ := ih fun j hj => hN j (by omega)
      have h₂ := hN N (by omega)
      have hpow : (2 : ℕ) ^ (200 * (N + 1)) = 2 ^ 200 * 2 ^ (200 * N) := by
        rw [Nat.mul_succ, pow_add, mul_comm]
      rw [allCircles, hpow]
      nlinarith [Nat.two_pow_pos (200 * N)]
  intro N T hN hT
  refine ⟨lt N hN, ?_⟩
  induction N with
  | zero => omega
  | succ N ih =>
    have hlt := lt N fun j hj => hN j (by omega)
    rw [allCircles, atState, Nat.shiftRight_eq_div_pow]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hT with hT' | rfl
    · have := ih (fun j hj => hN j (by omega)) hT'
      rw [atState, Nat.shiftRight_eq_div_pow] at this
      rw [show circles P n N * 2 ^ (200 * N) =
          circles P n N * (2 ^ (200 * (N - T - 1)) * 2 ^ 200) * 2 ^ (200 * T) by
            rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add]
            congr 2
            omega,
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), ← mul_assoc, Nat.add_mul_mod_self_right,
        this]
    · rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt, zero_add,
        Nat.mod_eq_of_lt (hN _ (by omega))]

theorem circles_lt (hE : E.numCrossings ≤ 3) (B : Finset (Fin E.numCrossings)) :
    circles (edgeCode E) E.numCrossings (stateIndex B) < 2 ^ 200 := by
  by_cases h0 : E.numCrossings = 0
  · rw [circles, show 4 * E.numCrossings = 0 by omega]; norm_num [pack]
  refine ((entry_pack (i := 0) (fun j hj => ?_) (by omega)).1).trans_le
    (Nat.pow_le_pow_right (by norm_num) (by omega))
  obtain ⟨y, rfl⟩ := exists_slot hj
  have hw : RelatedBits E.edge (E.smoothPartner B) y
      (walk (entry (edgeCode E)) (smoothed (stateIndex B)) (4 * E.numCrossings) (slotIndex y) 0) :=
    relatedBits_walk (fun z => (entry_edgeCode (by omega) z).symm) (fun z => smoothed_slotIndex B z)
      y _ y 0 (.refl _) fun j hj => by simp at hj
  exact hw.lt.trans_le ((Nat.pow_le_pow_right (by norm_num) (by omega)).trans
    (le_of_eq (by norm_num : 2 ^ 16 = 65536)))

theorem stateIndex_lt (B : Finset (Fin E.numCrossings)) : stateIndex B < 2 ^ E.numCrossings :=
  Nat.ofBits_lt_two_pow _

theorem atState_circleTables (hE : E.numCrossings ≤ 3) (B : Finset (Fin E.numCrossings)) :
    atState (circleTables E) (stateIndex B) =
      circles (edgeCode E) E.numCrossings (stateIndex B) := by
  refine (atState_allCircles (fun T hT => ?_) (stateIndex_lt B)).2
  have hB : T = stateIndex (Finset.univ.filter fun c : Fin E.numCrossings => T.testBit c) := by
    refine Nat.eq_of_testBit_eq fun i => ?_
    by_cases hi : i < E.numCrossings
    · have := testBit_stateIndex
        (Finset.univ.filter fun c : Fin E.numCrossings => T.testBit c) ⟨i, hi⟩
      simpa using this.symm
    · rw [stateIndex, Nat.testBit_ofBits_ge _ _ (by omega), Nat.testBit_lt_two_pow
        (hT.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]
  exact hB ▸ circles_lt hE _

theorem isCircleTable (hE : E.numCrossings ≤ 3)
    (hv : isValid (edgeCode E) E.numCrossings (circleTables E) = true)
    {B : Finset (Fin E.numCrossings)} {a : Fin E.numCrossings} (ha : a ∉ B) :
    IsCircleTable E B a (entry (atState (circleTables E) (stateIndex B)))
      (entry (atState (circleTables E) (stateIndex (insert a B)))) := by
  have hedge := fun z : Fin E.numCrossings × Fin 4 =>
    (entry_edgeCode (by omega : E.numCrossings ≤ 4000) z).symm
  simp only [isValid, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    Nat.beq_eq, hasBit_eq] at hv
  have htable : ∀ B', IsClassTable E.edge (E.smoothPartner B')
      (entry (atState (circleTables E) (stateIndex B'))) := fun B' => by
    refine isClassTable hedge (fun z => smoothed_slotIndex B' z) (fun x => ?_)
      (hv _ (stateIndex_lt B')).1
    rw [atState_circleTables hE]
    exact relatedBits_circles (by omega) B' x
  obtain ⟨-, hall⟩ := hv _ (stateIndex_lt B)
  have h := (hall a a.isLt).resolve_left (by simp [testBit_stateIndex, ha])
  rw [← stateIndex_insert] at h
  refine ⟨htable B, htable _, h.1.1, h.1.2, fun i hi hC => ?_⟩
  exact (h.2 i hi).resolve_left (by simp [hC])

theorem isLadybug_iff {B : Finset (Fin E.numCrossings)} {a b : Fin E.numCrossings} {M M' : ℕ}
    (hT : IsCircleTable E B a (entry M) (entry M')) :
    isLadybug M M' a b = true ↔ IsSlotLadybug E B a b := by
  obtain ⟨a0, a2⟩ := slot_numbers a
  obtain ⟨b0, b2⟩ := slot_numbers b
  simp only [isLadybug, Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, IsSlotLadybug]
  rw [← a2, ← b2, ← a0, ← b0, hT.before.eq_iff, hT.before.eq_iff, hT.before.eq_iff]
  rw [Bool.eq_false_iff, Ne, Nat.beq_eq, hT.after.eq_iff]
  tauto

/-- Membership in the list of partners of the model. -/
theorem mem_partners_iff (hE : E.numCrossings ≤ 3)
    (hv : isValid (edgeCode E) E.numCrossings (circleTables E) = true)
    {B : Finset (Fin E.numCrossings)} {a b : Fin E.numCrossings}
    {G H Y : Fin E.numCrossings × Fin 4 → KhovanovLabel} (hH : IsSlotStep E B a G H)
    (hY : IsSlotStep E (insert a B) b H Y) {k : ℕ} :
    k ∈ partners (circleTables E) (stateIndex B) a b (labelIndex G) (labelIndex H) (labelIndex Y) ↔
      ∃ K, IsSlotPartner E B a b G H Y K ∧ labelIndex K = k := by
  have hab : a ≠ b := fun h => hY.notMem (h ▸ Finset.mem_insert_self _ _)
  have hb : b ∉ B := fun h => hY.notMem (Finset.mem_insert_of_mem h)
  have ha : a ∉ insert b B := by simp [hab, hH.notMem]
  have Tb := isCircleTable hE hv hb
  have Tba := isCircleTable hE hv ha
  have Ta := isCircleTable hE hv hH.notMem
  have hswap :
      stateIndex (insert a (insert b B)) = stateIndex B ||| 2 ^ (a : ℕ) ||| 2 ^ (b : ℕ) := by
    rw [stateIndex_insert, stateIndex_insert, Nat.or_assoc, Nat.or_assoc, Nat.or_comm (2 ^ (b : ℕ))]
  have hlady : ∀ K : Fin E.numCrossings × Fin 4 → KhovanovLabel,
      ((!isLadybug (atState (circleTables E) (stateIndex B))
          (atState (circleTables E) (stateIndex B ||| 2 ^ (a : ℕ))) a b) ||
        ((labelIndex K).testBit (4 * a) == (labelIndex H).testBit (4 * a) &&
          (labelIndex K).testBit (4 * a + 2) == (labelIndex H).testBit (4 * a + 2))) = true ↔
        IsPair E B a b H K := fun K => by
    rw [← stateIndex_insert, ← (slot_numbers a).2, ← (slot_numbers a).1, testBit_labelIndex,
      testBit_labelIndex, testBit_labelIndex, testBit_labelIndex]
    have hl : ∀ u v : KhovanovLabel, (decide (u = .x) == decide (v = .x)) = true ↔ v = u := by
      decide
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, hl, IsPair]
    cases hlb : isLadybug (atState (circleTables E) (stateIndex B))
          (atState (circleTables E) (stateIndex (insert a B))) a b
    · simp only [true_or, true_iff]
      intro h
      rw [← isLadybug_iff Ta, hlb] at h
      exact Bool.noConfusion h
    · simp [(isLadybug_iff Ta).1 hlb]
  simp only [partners, List.mem_filter, Bool.and_eq_true, List.any_eq_true, Nat.beq_eq,
    exists_eq_right', hasBit_eq]
  rw [← hswap, ← stateIndex_insert B b]
  constructor
  · rintro ⟨hk, hky, hl⟩
    obtain ⟨K, hK, rfl⟩ := Tb.exists_isSlotStep hb hH.const hk
    obtain ⟨Y', hY', he⟩ := Tba.exists_isSlotStep ha hK.const' hky
    obtain rfl := labelIndex_injective he
    exact ⟨K, ⟨hH, hY, hK, hY', (hlady K).1 hl⟩, rfl⟩
  · rintro ⟨K, ⟨-, -, hK, hKY, hp⟩, rfl⟩
    exact ⟨Tb.mem_next hK, Tba.mem_next hKY, (hlady K).2 hp⟩

theorem circleTables_two (hn : E.numCrossings = 2) :
    circleTables E = allCircles (edgeCode E) 2 4 := by
  rw [circleTables, hn]; norm_num

/-- On a planar code with two crossings each path across the square has exactly one partner,
whose partner it is. -/
theorem existsUnique_slotPartner (hD : E.IsPlanar) (hn : E.numCrossings = 2)
    {a b : Fin E.numCrossings} {G H Y : Fin E.numCrossings × Fin 4 → KhovanovLabel}
    (hH : IsSlotStep E ∅ a G H) (hY : IsSlotStep E (insert a ∅) b H Y) :
    ∃ K, IsSlotPartner E ∅ a b G H Y K ∧ IsSlotPartner E ∅ b a G K Y H ∧
      ∀ K', IsSlotPartner E ∅ a b G H Y K' → K' = K := by
  have hab : a ≠ b := fun h => hY.notMem (h ▸ Finset.mem_insert_self _ _)
  have hOK := squareOK_edgeCode hD hn
  rw [squareOK, forced_eq, forced_eq, ← circleTables_two hn] at hOK
  simp only [Bool.and_eq_true, List.all_eq_true] at hOK
  obtain ⟨hv, hall⟩ := hOK
  have hv' : isValid (edgeCode E) E.numCrossings (circleTables E) = true := by rw [hn]; exact hv
  have hEn : E.numCrossings ≤ 3 := by omega
  have h0 : stateIndex (∅ : Finset (Fin E.numCrossings)) = 0 :=
    Nat.eq_of_testBit_eq fun i => by
      by_cases hi : i < E.numCrossings
      · rw [stateIndex, Nat.testBit_ofBits_lt _ _ hi]; simp
      · rw [stateIndex, Nat.testBit_ofBits_ge _ _ (by omega)]; simp
  have Ta := isCircleTable hEn hv' hH.notMem
  have Tab := isCircleTable hEn hv' hY.notMem
  have hg := labelIndex_mem_unions Ta.before hH.const
  rw [h0, hn] at hg
  have hg' := hall (labelIndex G) hg
  have hh := Ta.mem_next hH
  have hy := Tab.mem_next hY
  rw [stateIndex_insert, h0, Nat.zero_or] at hh
  rw [stateIndex_insert (insert a ∅), stateIndex_insert, h0, Nat.zero_or] at hy
  have main : ∀ (l : List ℕ), partners (circleTables E) 0 a b (labelIndex G) (labelIndex H)
      (labelIndex Y) = l → (∃ k, l = [k] ∧ (partners (circleTables E) 0 b a (labelIndex G) k
        (labelIndex Y)).any (Nat.beq (labelIndex H)) = true) →
      ∃ K, IsSlotPartner E ∅ a b G H Y K ∧ IsSlotPartner E ∅ b a G K Y H ∧
        ∀ K', IsSlotPartner E ∅ a b G H Y K' → K' = K := by
    rintro l hl ⟨k, rfl, hback⟩
    have hiff : ∀ k', k' ∈ partners (circleTables E) (stateIndex (∅ : Finset (Fin E.numCrossings)))
        a b (labelIndex G) (labelIndex H) (labelIndex Y) ↔ k' = k := fun k' => by
      rw [h0, hl, List.mem_singleton]
    obtain ⟨K, hK, rfl⟩ := (mem_partners_iff hEn hv' hH hY).1 ((hiff k).2 rfl)
    refine ⟨K, hK, ?_, fun K' hK' => labelIndex_injective
      ((hiff _).1 ((mem_partners_iff hEn hv' hH hY).2 ⟨K', hK', rfl⟩))⟩
    simp only [List.any_eq_true, Nat.beq_eq, exists_eq_right'] at hback
    rw [← h0] at hback
    obtain ⟨H', hH', he⟩ := (mem_partners_iff hEn hv' hK.2.2.1 hK.2.2.2.1).1 hback
    exact labelIndex_injective he ▸ hH'
  refine main _ rfl ?_
  rcases (show (a : ℕ) = 0 ∧ (b : ℕ) = 1 ∨ (a : ℕ) = 1 ∧ (b : ℕ) = 0 by
    have := a.isLt; have := b.isLt; have := fun e => hab (Fin.ext e)
    omega) with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [ha] at hh
    rw [ha, hb] at hy
    have := hg'.1 _ hh _ hy
    rw [ha, hb]
    split at this
    · rename_i k heq; exact ⟨k, heq, this⟩
    · exact Bool.noConfusion this
  · rw [ha] at hh
    rw [ha, hb] at hy
    have := hg'.2 _ hh _ hy
    rw [ha, hb]
    split at this
    · rename_i k heq; exact ⟨k, heq, this⟩
    · exact Bool.noConfusion this

/-- On a planar code with three crossings the six moves round the hexagon bring a path back. -/
theorem slotHexagon (hD : E.IsPlanar) (hn : E.numCrossings = 3) {a b c : Fin E.numCrossings}
    (ha : (a : ℕ) = 0) (hb : (b : ℕ) = 1) (hc : (c : ℕ) = 2)
    {g h y z k m k' m' h' y' : Fin E.numCrossings × Fin 4 → KhovanovLabel}
    (h₁ : IsSlotPartner E ∅ a b g h y k) (h₂ : IsSlotPartner E (insert b ∅) a c k y z m)
    (h₃ : IsSlotPartner E ∅ b c g k m k') (h₄ : IsSlotPartner E (insert c ∅) b a k' m z m')
    (h₅ : IsSlotPartner E ∅ c a g k' m' h') (h₆ : IsSlotPartner E (insert a ∅) c b h' m' z y') :
    h' = h ∧ y' = y := by
  have hOK := hexagonOK_edgeCode hD hn
  have hCT : circleTables E = allCircles (edgeCode E) 3 8 := by rw [circleTables, hn]; norm_num
  rw [hexagonOK, forced_eq, forced_eq, ← hCT] at hOK
  simp only [Bool.and_eq_true, List.all_eq_true] at hOK
  obtain ⟨hv, hall⟩ := hOK
  have hv' : isValid (edgeCode E) E.numCrossings (circleTables E) = true := by rw [hn]; exact hv
  have hEn : E.numCrossings ≤ 3 := by omega
  have s0 : stateIndex (∅ : Finset (Fin E.numCrossings)) = 0 :=
    Nat.eq_of_testBit_eq fun i => by
      by_cases hi : i < E.numCrossings
      · rw [stateIndex, Nat.testBit_ofBits_lt _ _ hi]; simp
      · rw [stateIndex, Nat.testBit_ofBits_ge _ _ (by omega)]; simp
  have sa : stateIndex (insert a ∅) = 1 := by rw [stateIndex_insert, s0, ha]; rfl
  have sb : stateIndex (insert b ∅) = 2 := by rw [stateIndex_insert, s0, hb]; rfl
  have sc : stateIndex (insert c ∅) = 4 := by rw [stateIndex_insert, s0, hc]; rfl
  have sab : stateIndex (insert b (insert a ∅)) = 3 := by rw [stateIndex_insert, sa, hb]; rfl
  -- the third step of the path through `h` and `y`
  have hz : IsSlotStep E (insert b (insert a ∅)) c y z :=
    Finset.insert_comm a b ∅ ▸ h₂.2.1
  have Ta := isCircleTable hEn hv' h₁.1.notMem
  have Tab := isCircleTable hEn hv' h₁.2.1.notMem
  have Tabc := isCircleTable hEn hv' hz.notMem
  have hg := labelIndex_mem_unions Ta.before h₁.1.const
  rw [s0, hn] at hg
  have hh := Ta.mem_next h₁.1
  rw [s0, sa, ha] at hh
  have hy := Tab.mem_next h₁.2.1
  rw [sa, sab, hb] at hy
  have hz' := Tabc.mem_next hz
  rw [sab, stateIndex_insert, sab, hc] at hz'
  have hall' := hall _ hg _ hh _ hy _ hz'
  have mem : ∀ {B a b G H Y K}, IsSlotPartner E B a b G H Y K →
      labelIndex K ∈ partners (circleTables E) (stateIndex B) a b (labelIndex G) (labelIndex H)
        (labelIndex Y) := fun hp => (mem_partners_iff hEn hv' hp.1 hp.2.1).2 ⟨_, hp, rfl⟩
  have m₁ := mem h₁
  have m₂ := mem h₂
  have m₃ := mem h₃
  have m₄ := mem h₄
  have m₅ := mem h₅
  have m₆ := mem h₆
  simp only [s0, sa, sb, sc, ha, hb, hc] at m₁ m₂ m₃ m₄ m₅ m₆
  have hend : (labelIndex h', labelIndex y') ∈ hexagonEnds (circleTables E) (labelIndex g)
      (labelIndex h) (labelIndex y) (labelIndex z) := by
    simp only [hexagonEnds, List.mem_flatMap, List.mem_map]
    exact ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, m₁, rfl⟩, _, m₂, rfl⟩, _, m₃, rfl⟩, _, m₄, rfl⟩, _, m₅, rfl⟩,
      _, m₆, rfl⟩
  have := hall' _ hend
  simp only [Nat.beq_eq] at this
  exact ⟨labelIndex_injective this.1, labelIndex_injective this.2⟩

end SquareModel

end LinkHomology

end Canon
