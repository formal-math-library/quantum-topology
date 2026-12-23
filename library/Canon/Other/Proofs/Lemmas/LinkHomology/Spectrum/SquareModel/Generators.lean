import Canon.Other.Proofs.Lemmas.LinkHomology.ReidemeisterTwo.Identify
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.SquareModel.Steps
import Canon.Other.Proofs.Lemmas.LinkHomology.Transport

/-!
# Generators and differentials read in the computable model

A generator of a code without free circles is the number of its state with the number of the set
of its slots labelled `x`. The tables of circles of the states, computed by walks, give from such
a pair its quantum degree and the pairs joined to it by the differential.
-/

namespace Canon

namespace LinkHomology

namespace SquareModel

open UnorientedDiagram KhovanovGenerator

variable {E : UnorientedDiagram}

/-- The label of a generator at each slot. -/
def slotLabels (g : KhovanovGenerator E) (x : Fin E.numCrossings × Fin 4) : KhovanovLabel :=
  g.label (E.circleThrough g.state x)

/-- The numbers of the state and of the labels of a generator. -/
def generatorCode (g : KhovanovGenerator E) : ℕ × ℕ :=
  (stateIndex g.state, labelIndex (slotLabels g))

theorem slotLabels_congr (g : KhovanovGenerator E) {x y : Fin E.numCrossings × Fin 4}
    (h : E.stateSetoid g.state x y) : slotLabels g x = slotLabels g y :=
  congrArg g.label ((E.circleThrough_eq_iff _).2 h)

theorem stateIndex_injective {m : ℕ} :
    Function.Injective (stateIndex : Finset (Fin m) → ℕ) := fun B B' h => by
  ext c
  have := congrArg (fun k => k.testBit c) h
  simpa [testBit_stateIndex] using this

theorem generatorCode_injective (h0 : E.numFreeCircles = 0) :
    Function.Injective (generatorCode (E := E)) := by
  intro g k h
  obtain ⟨hB, hL⟩ := Prod.mk.inj h
  refine generator_ext (stateIndex_injective hB) fun p => ?_
  rcases p with x | i
  · exact congrFun (labelIndex_injective hL) x
  · exact (Fin.cast h0 i).elim0

/-- A labelling of the slots that is constant on circles is that of a generator. -/
theorem exists_slotLabels (h0 : E.numFreeCircles = 0) {B : Finset (Fin E.numCrossings)}
    {L : Fin E.numCrossings × Fin 4 → KhovanovLabel}
    (hL : ∀ x y, E.stateSetoid B x y → L x = L y) :
    ∃ g : KhovanovGenerator E, generatorCode g = (stateIndex B, labelIndex L) := by
  obtain ⟨g, hg, hgl⟩ := exists_generator B (Sum.elim L fun _ => .one) fun p q hpq => by
    rcases p with x | i
    · rcases q with y | i
      · exact hL x y ((markedCircle_inl_eq_iff B).1 hpq)
      · exact (Fin.cast h0 i).elim0
    · exact (Fin.cast h0 i).elim0
  refine ⟨g, Prod.ext (congrArg stateIndex hg) (congrArg labelIndex (funext fun x => ?_))⟩
  exact hgl (.inl x)

open scoped Classical in
/-- A nonzero edge is a step on slots. -/
theorem edgeCoeff_ne_zero_iff_isSlotStep (h0 : E.numFreeCircles = 0) {a : Fin E.numCrossings}
    {g k : KhovanovGenerator E} (ha : a ∉ g.state) (hk : k.state = insert a g.state) :
    edgeCoeff (0 : ℤ) 0 a g k ≠ 0 ↔ IsSlotStep E g.state a (slotLabels g) (slotLabels k) := by
  have hA : AgreeAwayFrom a g k ↔ ∀ x, ¬ E.stateSetoid g.state x (a, 0) →
      ¬ E.stateSetoid g.state x (a, 2) → slotLabels g x = slotLabels k x := by
    simp only [AgreeAwayFrom, Ne, E.circleThrough_eq_iff, slotLabels]
    exact and_iff_left fun i => (Fin.cast h0 i).elim0
  have h02 : E.circleThrough g.state (a, 0) = E.circleThrough g.state (a, 2) ↔
      E.stateSetoid g.state (a, 0) (a, 2) := E.circleThrough_eq_iff _
  have h02' : E.circleThrough k.state (a, 0) = E.circleThrough k.state (a, 2) ↔
      E.stateSetoid (insert a g.state) (a, 0) (a, 2) := by rw [E.circleThrough_eq_iff, hk]
  have hc : edgeCoeff (0 : ℤ) 0 a g k = if AgreeAwayFrom a g k then
      (if ¬ E.stateSetoid g.state (a, 0) (a, 2) then
        frobeniusMul (0 : ℤ) 0 (slotLabels g (a, 0)) (slotLabels g (a, 2)) (slotLabels k (a, 0))
      else if ¬ E.stateSetoid (insert a g.state) (a, 0) (a, 2) then
        frobeniusComul (0 : ℤ) 0 (slotLabels g (a, 0)) (slotLabels k (a, 0)) (slotLabels k (a, 2))
      else 0) else 0 := by
    simp only [edgeCoeff, slotLabels, ne_eq, h02, h02']
  rw [hc]
  constructor
  · intro hne
    have hag : AgreeAwayFrom a g k := by
      by_contra h
      exact hne (if_neg h)
    rw [if_pos hag] at hne
    exact ⟨ha, fun x y => slotLabels_congr g, fun x y h => slotLabels_congr k (by rwa [hk]),
      hA.1 hag, hne⟩
  · intro h
    rw [if_pos (hA.2 h.agree)]
    exact h.coeff

/-- The differential joins two generators where some edge does. -/
theorem bracketDifferential_ne_zero_iff (h0 : E.numFreeCircles = 0)
    (g k : KhovanovGenerator E) :
    bracketDifferential ℤ E 0 0 (Pi.single g 1) k ≠ 0 ↔ ∃ a, a ∉ g.state ∧
      k.state = insert a g.state ∧ IsSlotStep E g.state a (slotLabels g) (slotLabels k) := by
  rw [bracketDifferential_single]
  by_cases h : ∃ a, a ∉ g.state ∧ k.state = insert a g.state
  · obtain ⟨a, ha, hk⟩ := h
    rw [differentialCoeff_of_insert ha hk, mul_ne_zero_iff,
      and_iff_right (pow_ne_zero _ (by decide)), edgeCoeff_ne_zero_iff_isSlotStep h0 ha hk]
    refine ⟨fun hs => ⟨a, ha, hk, hs⟩, ?_⟩
    rintro ⟨b, hb, hk', hs⟩
    rw [hk, Finset.insert_inj ha] at hk'
    exact hk' ▸ hs
  · refine iff_of_false (not_not_intro (Finset.sum_eq_zero fun a _ => if_neg fun h' => h ⟨a, h'⟩))
      fun ⟨a, ha, hk, _⟩ => h ⟨a, ha, hk⟩

/-- The circle through the slot number `i` in the state number `T`, by a walk along the edges
`f`. -/
def circleMask (f : Nat → Nat) (n T i : Nat) : Nat := walk f (smoothed T) (4 * n) i 0

/-- Whether the walks give the circles of the state `T` and of its change at `a`, which merges or
splits. -/
def isValidEdge (f : Nat → Nat) (n T a : Nat) : Bool :=
  let M := circleMask f n T
  let M' := circleMask f n (T ||| 2 ^ a)
  isClosed f (smoothed (T ||| 2 ^ a)) (4 * n) M' &&
    (Nat.beq (M (4 * a)) (M (4 * a + 2)) || Nat.beq (M' (4 * a)) (M' (4 * a + 2))) &&
      Nat.beq (M' (4 * a) ||| M' (4 * a + 2)) (M (4 * a) ||| M (4 * a + 2)) &&
        (List.range (4 * n)).all fun i =>
          hasBit (M (4 * a) ||| M (4 * a + 2)) i || Nat.beq (M' i) (M i)

/-- Whether the walks give the circles of the state `T` and all the changes out of it are merges
or splits. -/
def isValidState (f : Nat → Nat) (n T : Nat) : Bool :=
  isClosed f (smoothed T) (4 * n) (circleMask f n T) &&
    (List.range n).all fun a => hasBit T a || isValidEdge f n T a

/-- The pairs joined to a pair by one edge. -/
def successors (f : Nat → Nat) (n : Nat) (c : Nat × Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun a => bif hasBit c.1 a then [] else
    (next (circleMask f n c.1) (circleMask f n (c.1 ||| 2 ^ a)) a c.2).map fun l =>
      (c.1 ||| 2 ^ a, l)

/-- Whether the labels `l` are constant on the circles of the state `T`. -/
def isLabelling (f : Nat → Nat) (n T l : Nat) : Bool :=
  Nat.blt l (2 ^ (4 * n)) && (List.range (4 * n)).all fun i =>
    (hasBit l (f i) == hasBit l i) && (hasBit l (smoothed T i) == hasBit l i)

/-- The height in the model. -/
theorem length_filter_hasBit {m : ℕ} (B : Finset (Fin m)) :
    ((List.range m).filter (hasBit (stateIndex B))).length = B.card := by
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _),
    ← Finset.card_image_of_injective B Fin.val_injective]
  congr 1
  ext i
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, hasBit_eq, Finset.mem_image]
  constructor
  · rintro ⟨hi, hb⟩
    rw [show i = ((⟨i, hi⟩ : Fin m) : ℕ) from rfl, testBit_stateIndex] at hb
    exact ⟨_, of_decide_eq_true hb, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c.isLt, by simp [testBit_stateIndex, hc]⟩

/-- The degree of a pair before normalisation: the height, and one for each circle labelled `1`
less one for each labelled `x`. -/
def codeDegree (f : Nat → Nat) (n : Nat) (c : Nat × Nat) : ℤ :=
  (((List.range (4 * n)).map (circleMask f n c.1)).dedup.map fun w =>
      if w &&& c.2 = 0 then (1 : ℤ) else -1).sum +
    ((List.range n).filter (hasBit c.1)).length

theorem isClosed_of_isValidState {f : ℕ → ℕ} {n T : ℕ} (h : isValidState f n T = true) :
    isClosed f (smoothed T) (4 * n) (circleMask f n T) = true :=
  (Bool.and_eq_true_iff.1 h).1

variable {f : ℕ → ℕ} (hf : ∀ x, slotIndex (E.edge x) = f (slotIndex x))
include hf

theorem relatedBits_circleMask (B : Finset (Fin E.numCrossings))
    (x : Fin E.numCrossings × Fin 4) :
    RelatedBits E.edge (E.smoothPartner B) x
      (circleMask f E.numCrossings (stateIndex B) (slotIndex x)) :=
  relatedBits_walk hf (fun z => smoothed_slotIndex B z) x _ x 0 (.refl _) fun j hj => by simp at hj

theorem isClassTable_circleMask {B : Finset (Fin E.numCrossings)}
    (hc : isClosed f (smoothed (stateIndex B)) (4 * E.numCrossings)
      (circleMask f E.numCrossings (stateIndex B)) = true) :
    IsClassTable E.edge (E.smoothPartner B) (circleMask f E.numCrossings (stateIndex B)) :=
  isClassTable hf (fun z => smoothed_slotIndex B z) (relatedBits_circleMask hf B) hc

theorem isCircleTable_circleMask {B : Finset (Fin E.numCrossings)}
    (hv : isValidState f E.numCrossings (stateIndex B) = true) {a : Fin E.numCrossings}
    (ha : a ∉ B) :
    IsCircleTable E B a (circleMask f E.numCrossings (stateIndex B))
      (circleMask f E.numCrossings (stateIndex (insert a B))) := by
  simp only [isValidState, isValidEdge, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Nat.beq_eq, hasBit_eq] at hv
  obtain ⟨⟨⟨h', hsaddle⟩, hunion⟩, hout⟩ := (hv.2 a a.isLt).resolve_left
    (by simp [testBit_stateIndex, ha])
  rw [← stateIndex_insert] at h' hsaddle hunion hout
  exact ⟨isClassTable_circleMask hf hv.1, isClassTable_circleMask hf h', hsaddle, hunion,
    fun i hi hC => (hout i hi).resolve_left (by simp [hC])⟩

/-- The differential in the model. -/
theorem bracketDifferential_ne_zero_iff_mem_successors (h0 : E.numFreeCircles = 0)
    {g k : KhovanovGenerator E}
    (hv : isValidState f E.numCrossings (stateIndex g.state) = true) :
    bracketDifferential ℤ E 0 0 (Pi.single g 1) k ≠ 0 ↔
      generatorCode k ∈ successors f E.numCrossings (generatorCode g) := by
  rw [bracketDifferential_ne_zero_iff h0]
  simp only [successors, generatorCode, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨a, ha, hk, hs⟩
    refine ⟨a, a.isLt, ?_⟩
    rw [hasBit_eq, testBit_stateIndex, decide_eq_false ha, cond_false, List.mem_map,
      ← stateIndex_insert]
    exact ⟨_, (isCircleTable_circleMask hf hv ha).mem_next hs, by rw [hk]⟩
  · rintro ⟨a, ha, hmem⟩
    rw [hasBit_eq, show a = ((⟨a, ha⟩ : Fin E.numCrossings) : ℕ) from rfl, testBit_stateIndex]
      at hmem
    by_cases hB : (⟨a, ha⟩ : Fin E.numCrossings) ∈ g.state
    · simp [hB] at hmem
    · rw [decide_eq_false hB, cond_false, List.mem_map, ← stateIndex_insert] at hmem
      obtain ⟨l, hl, he⟩ := hmem
      obtain ⟨hs, rfl⟩ := Prod.mk.inj he
      obtain ⟨L', hL', he'⟩ := (isCircleTable_circleMask hf hv hB).exists_isSlotStep hB
        (fun x y => slotLabels_congr g) hl
      exact ⟨_, hB, (stateIndex_injective hs).symm, labelIndex_injective he' ▸ hL'⟩

/-- A state and labels that pass the test are those of a generator. -/
theorem exists_generatorCode (h0 : E.numFreeCircles = 0) {T l : ℕ}
    (hT : T < 2 ^ E.numCrossings) (hl : isLabelling f E.numCrossings T l = true) :
    ∃ g : KhovanovGenerator E, generatorCode g = (T, l) := by
  simp only [isLabelling, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, List.mem_range,
    beq_iff_eq, hasBit_eq] at hl
  let B := Finset.univ.filter fun c : Fin E.numCrossings => T.testBit c
  have hB : stateIndex B = T := Nat.eq_of_testBit_eq fun i => by
    by_cases hi : i < E.numCrossings
    · simpa [B] using testBit_stateIndex B ⟨i, hi⟩
    · rw [stateIndex, Nat.testBit_ofBits_ge _ _ (by omega), Nat.testBit_lt_two_pow
        (hT.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]
  let L : Fin E.numCrossings × Fin 4 → KhovanovLabel := fun x =>
    if l.testBit (slotIndex x) then .x else .one
  have hbit : ∀ x, (labelIndex L).testBit (slotIndex x) = l.testBit (slotIndex x) := fun x => by
    rw [testBit_labelIndex]
    cases h : l.testBit (slotIndex x) <;> simp [L, h]
  have hL : labelIndex L = l := Nat.eq_of_testBit_eq fun i => by
    by_cases hi : i < 4 * E.numCrossings
    · obtain ⟨x, rfl⟩ := exists_slot hi
      exact hbit x
    · rw [testBit_labelIndex_of_le L (by omega), Nat.testBit_lt_two_pow
        (hl.1.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]
  rw [← hB, ← hL]
  refine exists_slotLabels h0 fun x y hxy => ?_
  induction hxy with
  | rel x y r =>
    obtain ⟨h₁, h₂⟩ := hl.2 _ (slotIndex_lt x)
    rcases r with rfl | rfl
    · simp only [L, hf, h₁]
    · simp only [L, smoothed_slotIndex, hB, h₂]
  | refl x => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The degree in the model. -/
theorem bracketDegree_eq_codeDegree (h0 : E.numFreeCircles = 0) (g : KhovanovGenerator E)
    (hc : isClosed f (smoothed (stateIndex g.state)) (4 * E.numCrossings)
      (circleMask f E.numCrossings (stateIndex g.state)) = true) :
    g.bracketDegree = codeDegree f E.numCrossings (generatorCode g) := by
  have hM := isClassTable_circleMask hf hc
  set M := circleMask f E.numCrossings (stateIndex g.state)
  have hdeg : ∀ x, (slotLabels g x).degree =
      if M (slotIndex x) &&& labelIndex (slotLabels g) = 0 then (1 : ℤ) else -1 := fun x => by
    have hx := (hM.testBit_iff x (slotIndex x)).2 ⟨x, rfl, Setoid.refl' _ x⟩
    cases hL : slotLabels g x with
    | one =>
      rw [if_pos]
      · rfl
      · refine Nat.eq_of_testBit_eq fun j => ?_
        rw [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff]
        by_cases hj : (M (slotIndex x)).testBit j = true
        · obtain ⟨y, rfl, hy⟩ := (hM.testBit_iff x j).1 hj
          rw [testBit_labelIndex, ← slotLabels_congr g hy, hL]
          exact Or.inr rfl
        · exact Or.inl (Bool.eq_false_iff.2 hj)
    | x =>
      rw [if_neg]
      · rfl
      · intro h
        have := congrArg (fun k => k.testBit (slotIndex x)) h
        simp [hx, testBit_labelIndex, hL] at this
  simp only [KhovanovGenerator.bracketDegree, codeDegree, generatorCode, length_filter_hasBit]
  congr 1
  rw [← List.sum_toFinset _ (List.nodup_dedup _)]
  have hsurj : ∀ C, ∃ x, E.circleThrough g.state x = C := fun C => by
    obtain ⟨x | i, rfl⟩ := E.circleOf_surjective g.state C
    · exact ⟨x, rfl⟩
    · exact (Fin.cast h0 i).elim0
  choose slot hslot using hsurj
  refine Finset.sum_bij (fun C _ => M (slotIndex (slot C)))
    (fun C _ => List.mem_toFinset.2 (List.mem_dedup.2 (List.mem_map.2
      ⟨_, List.mem_range.2 (slotIndex_lt _), rfl⟩)))
    (fun C _ C' _ h => ?_) (fun w hw => ?_) fun C _ => ?_
  · rw [← hslot C, ← hslot C', E.circleThrough_eq_iff]
    exact (hM.eq_iff _ _).1 h
  · simp only [List.mem_toFinset, List.mem_dedup, List.mem_map, List.mem_range] at hw
    obtain ⟨i, hi, rfl⟩ := hw
    obtain ⟨x, rfl⟩ := exists_slot hi
    exact ⟨E.circleThrough g.state x, Finset.mem_univ _,
      (hM.eq_iff _ _).2 ((E.circleThrough_eq_iff _).1 (hslot _))⟩
  · refine Eq.trans ?_ (hdeg (slot C))
    rw [slotLabels, hslot]

end SquareModel

end LinkHomology

end Canon
