/-
Coloured matchings without three crossing chords and their reductions.
-/
import Canon.Lemmas.Skein.Spider.B2.Matching

/-!
# Coloured chord diagrams

A coloured matching joins equal letters of a word; its double chords cross nothing and no three
chords cross pairwise.  Removing a chord between neighbours, and uncrossing two crossed chords
that end at neighbours, reduce such a matching.

* `Skein.B2.Good`: the coloured matchings.
* `Skein.B2.del`, `Skein.B2.delWord`: removing a chord between neighbours.
* `Skein.B2.ins`: adding a chord between neighbours.
* `Skein.B2.flip`, `Skein.B2.conjFlip`: exchanging the ends at neighbours.
* `Skein.B2.Good.exists_step_inside`: reductions under a chord.
-/

namespace Skein.B2

/-- The point that the point `x` is when two points at `k` are inserted. -/
def lift (k x : ℕ) : ℕ :=
  if x < k then x else x + 2

/-- The point that the point `y` becomes when the two points at `k` are removed. -/
def sink (k y : ℕ) : ℕ :=
  if y < k then y else y - 2

/-- The exchange of the points `k` and `k + 1`. -/
def flip (k x : ℕ) : ℕ :=
  if x = k then k + 1 else if x = k + 1 then k else x

/-- Removing the chord at `k`. -/
def del (k : ℕ) (f : ℕ → ℕ) : ℕ → ℕ := fun x => sink k (f (lift k x))

/-- Adding a chord at `k`. -/
def ins (k : ℕ) (f : ℕ → ℕ) : ℕ → ℕ := fun y =>
  if y = k then k + 1 else if y = k + 1 then k else lift k (f (sink k y))

/-- Exchanging the ends at `k` and `k + 1`. -/
def conjFlip (k : ℕ) (f : ℕ → ℕ) : ℕ → ℕ := fun x => flip k (f (flip k x))

/-- The word without the letters at `k` and `k + 1`. -/
def delWord (k : ℕ) (w : List Strand) : List Strand :=
  w.take k ++ w.drop (k + 2)

/-- Sinking undoes lifting. -/
@[simp] theorem sink_lift (k x : ℕ) : sink k (lift k x) = x := by
  unfold sink lift; split_ifs <;> omega

/-- Lifting undoes sinking away from the two points. -/
theorem lift_sink {k y : ℕ} (h : y ≠ k) (h' : y ≠ k + 1) : lift k (sink k y) = y := by
  unfold sink lift; split_ifs <;> omega

/-- Lifting is strictly monotone. -/
theorem lift_strictMono (k : ℕ) : StrictMono (lift k) := fun a b h => by
  unfold lift; split_ifs <;> omega

/-- Lifting avoids the two points. -/
theorem lift_ne (k x : ℕ) : lift k x ≠ k ∧ lift k x ≠ k + 1 := by
  unfold lift; split_ifs <;> omega

/-- The exchange at the first point. -/
@[simp] theorem flip_left (k : ℕ) : flip k k = k + 1 := by simp [flip]

/-- The exchange at the second point. -/
@[simp] theorem flip_right (k : ℕ) : flip k (k + 1) = k := by simp [flip]

/-- The exchange at the other points. -/
theorem flip_of_ne {k x : ℕ} (h : x ≠ k) (h' : x ≠ k + 1) : flip k x = x := by
  simp [flip, h, h']

/-- The exchange is an involution. -/
@[simp] theorem flip_flip (k x : ℕ) : flip k (flip k x) = x := by
  unfold flip; split_ifs <;> omega

/-- The exchange keeps the order of all but the two points. -/
theorem flip_lt_iff {k a b : ℕ} (h : ¬(a = k ∧ b = k + 1)) (h' : ¬(a = k + 1 ∧ b = k)) :
    flip k a < flip k b ↔ a < b := by
  unfold flip; split_ifs <;> omega

/-- The letters of a word without two of them. -/
theorem getElem?_delWord {k : ℕ} {w : List Strand} (hk : k ≤ w.length) (x : ℕ) :
    (delWord k w)[x]? = w[lift k x]? := by
  unfold delWord lift
  split_ifs with h
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt h]
  · rw [List.getElem?_append_right (by simp; omega), List.getElem?_drop, List.length_take,
      Nat.min_eq_left hk, show k + 2 + (x - k) = x + 2 by omega]

/-- The length of a word without two letters. -/
theorem length_delWord {k : ℕ} {w : List Strand} (hk : k + 1 < w.length) :
    (delWord k w).length = w.length - 2 := by
  simp only [delWord, List.length_append, List.length_take, List.length_drop]
  omega

/-- A word is cut at two neighbouring letters. -/
theorem eq_take_append_pair {k : ℕ} {w : List Strand} {a b : Strand} (ha : w[k]? = some a)
    (hb : w[k + 1]? = some b) : w = w.take k ++ [a, b] ++ w.drop (k + 2) := by
  obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.1 hb
  obtain ⟨h', rfl⟩ := List.getElem?_eq_some_iff.1 ha
  conv_lhs => rw [← List.take_append_drop k w, List.drop_eq_getElem_cons h',
    List.drop_eq_getElem_cons h]
  simp

/-- A coloured matching without three chords that cross pairwise, double chords uncrossed. -/
structure Good (w : List Strand) (f : ℕ → ℕ) : Prop where
  matching : IsMatching w.length f
  colour : ∀ i, w[f i]? = w[i]?
  double : ∀ i j, w[i]? = some Strand.double → ¬ Crosses f i j
  threeFree : ThreeFree w.length f

/-- The empty matching. -/
theorem good_nil : Good [] id :=
  ⟨⟨fun _ h => h, fun _ h => absurd h (Nat.not_lt_zero _), fun _ => rfl, fun _ _ => rfl⟩,
    fun _ => rfl, fun _ _ h => by simp at h, fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩

namespace IsMatching

variable {n : ℕ} {f : ℕ → ℕ}

/-- The ends of crossing chords are points. -/
theorem lt_of_crosses (h : IsMatching n f) {i j : ℕ} (hc : Crosses f i j) : i < n ∧ j < n := by
  constructor <;> by_contra hn
  · have := h.outside i (by omega)
    simp only [Crosses, Inside] at hc
    omega
  · have := h.outside j (by omega)
    simp only [Crosses, Inside] at hc
    omega

/-- A chord between neighbours crosses nothing. -/
theorem not_crosses_short (h : IsMatching n f) {k : ℕ} (hk : f k = k + 1) (x : ℕ) :
    ¬ Crosses f k x ∧ ¬ Crosses f (k + 1) x ∧ ¬ Crosses f x k ∧ ¬ Crosses f x (k + 1) := by
  have hk' : f (k + 1) = k := by rw [← hk, h.invol]
  have : f x = k → x = k + 1 := fun e => h.injective (e.trans hk'.symm)
  have : f x = k + 1 → x = k := fun e => h.injective (e.trans hk.symm)
  have : x = k → f x = k + 1 := fun e => e ▸ hk
  have : x = k + 1 → f x = k := fun e => e ▸ hk'
  simp only [Crosses, Inside]
  omega

/-- The ends of chords avoid a removed chord. -/
theorem apply_lift_ne (h : IsMatching n f) {k : ℕ} (hk : f k = k + 1) (x : ℕ) :
    f (lift k x) ≠ k ∧ f (lift k x) ≠ k + 1 := by
  have hk' : f (k + 1) = k := by rw [← hk, h.invol]
  constructor <;> intro e
  · exact (lift_ne k x).2 (h.injective (e.trans hk'.symm))
  · exact (lift_ne k x).1 (h.injective (e.trans hk.symm))

/-- Lifting commutes with removing a chord. -/
theorem lift_del (h : IsMatching n f) {k : ℕ} (hk : f k = k + 1) (x : ℕ) :
    lift k (del k f x) = f (lift k x) :=
  lift_sink (h.apply_lift_ne hk x).1 (h.apply_lift_ne hk x).2

/-- Crossings after removing a chord. -/
theorem crosses_del (h : IsMatching n f) {k : ℕ} (hk : f k = k + 1) (x y : ℕ) :
    Crosses (del k f) x y ↔ Crosses f (lift k x) (lift k y) := by
  simp only [Crosses, Inside, ← h.lift_del hk, (lift_strictMono k).lt_iff_lt, ne_eq,
    (lift_strictMono k).injective.eq_iff]

/-- Removing a chord between neighbours. -/
theorem del (h : IsMatching n f) {k : ℕ} (hk : f k = k + 1) (hn : k + 1 < n) :
    IsMatching (n - 2) (B2.del k f) := by
  have hl : ∀ x, lift k x < n ↔ x < n - 2 := fun x => by unfold lift; split_ifs <;> omega
  refine ⟨fun i hi => ?_, fun i hi e => ?_, fun i => ?_, fun i hi => ?_⟩
  · rw [← hl, h.lift_del hk]; exact h.lt _ ((hl i).2 hi)
  · exact h.ne _ ((hl i).2 hi) (by rw [← h.lift_del hk, e])
  · exact (lift_strictMono k).injective (by rw [h.lift_del hk, h.lift_del hk, h.invol])
  · refine (lift_strictMono k).injective ?_
    rw [h.lift_del hk, h.outside _ (not_lt.1 fun hh => absurd ((hl i).1 hh) (by omega))]

/-- Exchanging the ends at two neighbours. -/
theorem conjFlip (h : IsMatching n f) {k : ℕ} (hn : k + 1 < n) :
    IsMatching n (B2.conjFlip k f) := by
  have hl : ∀ x, flip k x < n ↔ x < n := fun x => by unfold flip; split_ifs <;> omega
  refine ⟨fun i hi => ?_, fun i hi e => ?_, fun i => by simp [B2.conjFlip, h.invol],
    fun i hi => ?_⟩
  · exact (hl _).2 (h.lt _ ((hl i).2 hi))
  · exact h.ne _ ((hl i).2 hi) (by simpa [B2.conjFlip] using congrArg (flip k) e)
  · have e : flip k i = i := by unfold flip; split_ifs <;> omega
    simp [B2.conjFlip, e, h.outside i hi]

/-- An exchange keeps the crossings of all but the exchanged chords. -/
theorem _root_.Skein.B2.crosses_conjFlip {f : ℕ → ℕ} {k x y : ℕ}
    (hxy : ¬((x = k ∨ f x = k) ∧ (y = k + 1 ∨ f y = k + 1)))
    (hyx : ¬((x = k + 1 ∨ f x = k + 1) ∧ (y = k ∨ f y = k))) :
    Crosses (B2.conjFlip k f) (flip k x) (flip k y) ↔ Crosses f x y := by
  have hi : ∀ a b, flip k a = flip k b ↔ a = b := fun a b =>
    ⟨fun e => by simpa using congrArg (flip k) e, fun e => e ▸ rfl⟩
  simp only [Crosses, Inside, B2.conjFlip, flip_flip, ne_eq, hi]
  rw [flip_lt_iff (k := k) (a := x) (b := y) (by omega) (by omega),
    flip_lt_iff (k := k) (a := y) (b := f x) (by omega) (by omega),
    flip_lt_iff (k := k) (a := f x) (b := y) (by omega) (by omega),
    flip_lt_iff (k := k) (a := y) (b := x) (by omega) (by omega),
    flip_lt_iff (k := k) (a := x) (b := f y) (by omega) (by omega),
    flip_lt_iff (k := k) (a := f y) (b := f x) (by omega) (by omega),
    flip_lt_iff (k := k) (a := f x) (b := f y) (by omega) (by omega),
    flip_lt_iff (k := k) (a := f y) (b := x) (by omega) (by omega)]

/-- An exchange of two chords toggles their crossing. -/
theorem crosses_conjFlip_self (h : IsMatching n f) {k : ℕ} (hk : f k ≠ k + 1) (hn : k + 1 < n) :
    Crosses (B2.conjFlip k f) k (k + 1) ↔ ¬ Crosses f k (k + 1) := by
  have := h.ne k (by omega)
  have := h.ne (k + 1) hn
  have := h.invol k
  have := h.invol (k + 1)
  have : f (k + 1) ≠ k := fun e => hk (by simpa [e] using h.invol (k + 1))
  have : f (k + 1) ≠ f k := fun e => by have := h.injective e; omega
  simp only [Crosses, Inside, B2.conjFlip, flip, reduceIte, show k + 1 ≠ k by omega,
    if_neg hk, if_neg (h.ne k (by omega)), if_neg (h.ne (k + 1) hn), if_neg ‹f (k + 1) ≠ k›]
  omega

/-- Exchanged chords that cross have crossed before or are the exchanged ones. -/
theorem crosses_of_conjFlip (h : IsMatching n f) {k x y : ℕ} (hc : Crosses f k (k + 1))
    (hg : Crosses (B2.conjFlip k f) x y) : Crosses f (flip k x) (flip k y) := by
  have hn := (h.lt_of_crosses hc).2
  have hm := h.conjFlip hn
  have hk : f k ≠ k + 1 := fun e => hc.ne.2 e.symm
  have hno : ¬ Crosses (B2.conjFlip k f) k (k + 1) := fun e =>
    (h.crosses_conjFlip_self hk hn).1 e hc
  have e₁ : B2.conjFlip k f x = flip k (f (flip k x)) := rfl
  have e₂ : B2.conjFlip k f y = flip k (f (flip k y)) := rfl
  have hb := hm.lt_of_crosses hg
  by_cases h₁ : (flip k x = k ∨ f (flip k x) = k) ∧ (flip k y = k + 1 ∨ f (flip k y) = k + 1)
  · exfalso
    have hx : Crosses (B2.conjFlip k f) (k + 1) y := by
      rcases h₁.1 with e | e
      · rwa [← flip_flip k x, e, flip, if_pos rfl] at hg
      · rw [← hm.crosses_apply_left, e₁, e, flip, if_pos rfl] at hg
        exact hg
    rw [hm.crosses_comm hn hb.2] at hx
    have hy : Crosses (B2.conjFlip k f) k (k + 1) := by
      rcases h₁.2 with e | e
      · rwa [← flip_flip k y, e, flip, if_neg (by omega), if_pos rfl] at hx
      · rw [← hm.crosses_apply_left, e₂, e, flip, if_neg (by omega), if_pos rfl] at hx
        exact hx
    exact hno hy
  by_cases h₂ : (flip k x = k + 1 ∨ f (flip k x) = k + 1) ∧ (flip k y = k ∨ f (flip k y) = k)
  · exfalso
    have hx : Crosses (B2.conjFlip k f) k y := by
      rcases h₂.1 with e | e
      · rwa [← flip_flip k x, e, flip, if_neg (by omega), if_pos rfl] at hg
      · rw [← hm.crosses_apply_left, e₁, e, flip, if_neg (by omega), if_pos rfl] at hg
        exact hg
    have hy : Crosses (B2.conjFlip k f) k (k + 1) := by
      rcases h₂.2 with e | e
      · rwa [← flip_flip k y, e, flip, if_pos rfl] at hx
      · rw [← hm.crosses_apply_right, e₂, e, flip, if_pos rfl] at hx
        exact hx
    exact hno hy
  · have e := B2.crosses_conjFlip h₁ h₂
    rw [flip_flip, flip_flip] at e
    exact e.1 hg

/-- Adding a chord between neighbours. -/
theorem ins (h : IsMatching n f) {k : ℕ} (hk : k ≤ n) : IsMatching (n + 2) (B2.ins k f) := by
  have hl : ∀ x, lift k x < n + 2 ↔ x < n := fun x => by unfold lift; split_ifs <;> omega
  have key : ∀ y, y ≠ k → y ≠ k + 1 → B2.ins k f y = lift k (f (sink k y)) := fun y a b => by
    simp [B2.ins, a, b]
  refine ⟨fun i hi => ?_, fun i hi e => ?_, fun i => ?_, fun i hi => ?_⟩
  · by_cases a : i = k
    · simp only [B2.ins, a, reduceIte]; omega
    by_cases b : i = k + 1
    · simp only [B2.ins, b, Nat.succ_ne_self, reduceIte]; omega
    rw [key i a b, hl]
    exact h.lt _ ((hl _).1 (by rwa [lift_sink a b]))
  · by_cases a : i = k
    · simp only [B2.ins, a, reduceIte] at e; omega
    by_cases b : i = k + 1
    · simp only [B2.ins, b, Nat.succ_ne_self, reduceIte] at e; omega
    rw [key i a b] at e
    exact h.ne _ ((hl _).1 (by rwa [lift_sink a b])) (by simpa using congrArg (sink k) e)
  · by_cases a : i = k
    · simp [B2.ins, a]
    by_cases b : i = k + 1
    · simp [B2.ins, b]
    rw [key i a b, key _ (lift_ne k _).1 (lift_ne k _).2, sink_lift, h.invol, lift_sink a b]
  · rw [key i (by omega) (by omega), h.outside _ (by unfold sink; split_ifs <;> omega),
      lift_sink (by omega) (by omega)]

end IsMatching

/-- An added chord joins its two points. -/
theorem ins_self (k : ℕ) (f : ℕ → ℕ) : ins k f k = k + 1 := by simp [ins]

/-- Removing an added chord. -/
@[simp] theorem del_ins (k : ℕ) (f : ℕ → ℕ) : del k (ins k f) = f := by
  funext x
  simp [del, ins, (lift_ne k x).1, (lift_ne k x).2]

/-- Removing two added letters. -/
theorem delWord_append (u v : List Strand) (a b : Strand) :
    delWord u.length (u ++ [a, b] ++ v) = u ++ v := by
  simp [delWord]

namespace Good

variable {w : List Strand} {f : ℕ → ℕ}

/-- The ends of crossing chords are single strands. -/
theorem single_of_crosses (h : Good w f) {i j : ℕ} (hc : Crosses f i j) :
    w[i]? = some Strand.single ∧ w[j]? = some Strand.single := by
  obtain ⟨hi, hj⟩ := h.matching.lt_of_crosses hc
  have key : ∀ {a b}, a < w.length → Crosses f a b → w[a]? = some Strand.single := by
    intro a b ha hc
    obtain ⟨c, hc'⟩ : ∃ c, w[a]? = some c := ⟨_, List.getElem?_eq_getElem ha⟩
    cases c
    · exact hc'
    · exact absurd hc (h.double a b hc')
  exact ⟨key hi hc, key hj ((h.matching.crosses_comm hi hj).1 hc)⟩

/-- The colour of the partner. -/
theorem getElem?_apply (h : Good w f) {i : ℕ} {c : Strand} (hi : w[i]? = some c) :
    w[f i]? = some c :=
  (h.colour i).trans hi

/-- A chord between neighbours is inside the word. -/
theorem succ_lt (h : Good w f) {k : ℕ} (hk : f k = k + 1) : k + 1 < w.length := by
  by_contra hn
  by_cases hk' : k < w.length
  · have := h.matching.lt k hk'
    omega
  · have := h.matching.outside k (by omega)
    omega

/-- Removing a chord between neighbours. -/
theorem del (h : Good w f) {k : ℕ} (hk : f k = k + 1) : Good (delWord k w) (B2.del k f) := by
  have hn := h.succ_lt hk
  refine ⟨by rw [length_delWord hn]; exact h.matching.del hk hn, fun i => ?_, fun i j hi hc => ?_,
    fun a b c ha hb hc h₁ h₂ h₃ => ?_⟩
  · rw [getElem?_delWord (by omega), getElem?_delWord (by omega), h.matching.lift_del hk,
      h.colour]
  · rw [getElem?_delWord (by omega)] at hi
    exact h.double _ _ hi ((h.matching.crosses_del hk _ _).1 hc)
  · rw [h.matching.crosses_del hk] at h₁ h₂ h₃
    exact h.threeFree _ _ _ (h.matching.lt_of_crosses h₁).1 (h.matching.lt_of_crosses h₁).2
      (h.matching.lt_of_crosses h₂).2 h₁ h₂ h₃

/-- Uncrossing two chords that end at neighbours. -/
theorem conjFlip (h : Good w f) {k : ℕ} (hc : Crosses f k (k + 1)) :
    Good w (B2.conjFlip k f) := by
  have hn := (h.matching.lt_of_crosses hc).2
  obtain ⟨hs, hs'⟩ := h.single_of_crosses hc
  have hw : ∀ x, w[flip k x]? = w[x]? := fun x => by
    unfold flip; split_ifs with e e'
    · rw [e, hs', hs]
    · rw [e', hs, hs']
    · rfl
  refine ⟨h.matching.conjFlip hn, fun i => ?_, fun i j hi hg => ?_,
    fun a b c ha hb hd h₁ h₂ h₃ => ?_⟩
  · rw [B2.conjFlip, hw, h.colour, hw]
  · exact h.double _ _ ((hw i).trans hi) (h.matching.crosses_of_conjFlip hc hg)
  · have e₁ := h.matching.crosses_of_conjFlip hc h₁
    have e₂ := h.matching.crosses_of_conjFlip hc h₂
    have e₃ := h.matching.crosses_of_conjFlip hc h₃
    exact h.threeFree _ _ _ (h.matching.lt_of_crosses e₁).1 (h.matching.lt_of_crosses e₁).2
      (h.matching.lt_of_crosses e₂).2 e₁ e₂ e₃

/-- Crossings at two neighbouring places belong to one chord around the middle point. -/
theorem eq_of_crosses_crosses (h : Good w f) {i : ℕ} (hc : Crosses f i (i + 1))
    (hc' : Crosses f (i + 1) (i + 2)) : f i = i + 2 := by
  have hm := h.matching
  have hn := (hm.lt_of_crosses hc').2
  have hno := h.threeFree i (i + 1) (i + 2) (by omega) (by omega) hn hc hc'
  have := hm.ne i (by omega); have := hm.ne (i + 1) (by omega); have := hm.ne _ hn
  have := hm.invol i; have := hm.invol (i + 1); have := hm.invol (i + 2)
  by_contra hne
  have : f i ≠ f (i + 1) := fun e => by have := hm.injective e; omega
  have : f i ≠ f (i + 2) := fun e => by have := hm.injective e; omega
  have : f (i + 1) ≠ f (i + 2) := fun e => by have := hm.injective e; omega
  have : f i ≠ i + 1 := fun e => hc.ne.2 e.symm
  have : f (i + 1) ≠ i + 2 := fun e => hc'.ne.2 e.symm
  have : f (i + 2) ≠ i := fun e => hne ((congrArg f e).symm.trans (hm.invol _))
  have : f (i + 2) ≠ i + 1 := fun e =>
    hc'.ne.2 ((hm.invol _).symm.trans (congrArg f e))
  have : f (i + 1) ≠ i := fun e =>
    hc.ne.2 ((hm.invol _).symm.trans (congrArg f e))
  simp only [Crosses, Inside] at hc hc' hno
  omega

/-- Under a chord there is a chord between neighbours or a crossing at neighbours, unless all
chords from there cross it. -/
theorem exists_step_inside (h : Good w f) {i : ℕ} (hi : i < f i) :
    (∃ k, i < k ∧ k + 1 < f i ∧ (f k = k + 1 ∨ Crosses f k (k + 1))) ∨
      ∀ x, i < x → x < f i → Crosses f i x := by
  induction hd : f i - i using Nat.strong_induction_on generalizing i with
  | _ d ih =>
    by_cases hx : ∀ x, i < x → x < f i → Crosses f i x
    · exact .inr hx
    push Not at hx
    obtain ⟨x, h₁, h₂, h₃⟩ := hx
    have hn : x < w.length := by
      by_cases hfi : i < w.length
      · have := h.matching.lt i hfi; omega
      · have := h.matching.outside i (by omega); omega
    have := h.matching.ne x hn
    have := h.matching.invol x
    have := h.matching.invol i
    have hne : f x ≠ i := fun e => by have := h.matching.invol x; rw [e] at this; omega
    have hne' : f x ≠ f i := fun e => by have := h.matching.injective e; omega
    have hin : i < f x ∧ f x < f i := by
      simp only [Crosses, Inside] at h₃
      omega
    refine .inl ?_
    obtain ⟨y, hy, hy₁, hy₂⟩ : ∃ y, y < f y ∧ i < y ∧ f y < f i := by
      rcases Nat.lt_or_gt_of_ne ‹f x ≠ x› with e | e
      · exact ⟨f x, by rw [h.matching.invol]; exact e, hin.1, by rw [h.matching.invol]; exact h₂⟩
      · exact ⟨x, e, h₁, hin.2⟩
    rcases ih (f y - y) (by omega) hy rfl with ⟨k, a, b, c⟩ | hall
    · exact ⟨k, by omega, by omega, c⟩
    · refine ⟨y, hy₁, by omega, ?_⟩
      by_cases hs : f y = y + 1
      · exact .inl hs
      · exact .inr (hall _ (by omega) (by omega))

/-- Adding a chord between neighbours. -/
theorem ins {u v : List Strand} {f : ℕ → ℕ} (h : Good (u ++ v) f) (c : Strand) :
    Good (u ++ [c, c] ++ v) (B2.ins u.length f) := by
  have hk : u.length ≤ (u ++ v).length := by simp
  have hm : IsMatching (u ++ [c, c] ++ v).length (B2.ins u.length f) := by
    have := h.matching.ins hk
    convert this using 1
    simp
    omega
  have hw : ∀ y, y ≠ u.length → y ≠ u.length + 1 →
      (u ++ [c, c] ++ v)[y]? = (u ++ v)[sink u.length y]? := fun y a b => by
    have e := getElem?_delWord (w := u ++ [c, c] ++ v) (k := u.length) (by simp)
      (sink u.length y)
    rwa [delWord_append, lift_sink a b, eq_comm] at e
  have hp : ∀ {x}, x ≠ u.length → x ≠ u.length + 1 →
      B2.ins u.length f x = lift u.length (f (sink u.length x)) := fun a b => by
    simp [B2.ins, a, b]
  have hc : ∀ {x y}, Crosses (B2.ins u.length f) x y →
      Crosses f (sink u.length x) (sink u.length y) := fun {x y} hx => by
    obtain ⟨-, -, a', b'⟩ := hm.not_crosses_short (ins_self u.length f) x
    obtain ⟨c₁, d, -, -⟩ := hm.not_crosses_short (ins_self u.length f) y
    have e := hm.crosses_del (ins_self u.length f) (sink u.length x) (sink u.length y)
    have x₁ : x ≠ u.length := fun e => c₁ (e ▸ hx)
    have x₂ : x ≠ u.length + 1 := fun e => d (e ▸ hx)
    have y₁ : y ≠ u.length := fun e => a' (e ▸ hx)
    have y₂ : y ≠ u.length + 1 := fun e => b' (e ▸ hx)
    rw [del_ins, lift_sink x₁ x₂, lift_sink y₁ y₂] at e
    exact e.2 hx
  refine ⟨hm, fun i => ?_, fun i j hi hx => ?_, fun a b d ha hb hd h₁ h₂ h₃ => ?_⟩
  · by_cases a : i = u.length
    · subst a; simp [ins_self]
    by_cases b : i = u.length + 1
    · subst b; simp [B2.ins]
    rw [hp a b, hw _ (lift_ne _ _).1 (lift_ne _ _).2, sink_lift, h.colour, hw i a b]
  · obtain ⟨a, b, -, -⟩ := hm.not_crosses_short (ins_self u.length f) j
    rw [hw i (fun e => a (e ▸ hx)) (fun e => b (e ▸ hx))] at hi
    exact h.double _ _ hi (hc hx)
  · exact h.threeFree _ _ _ (h.matching.lt_of_crosses (hc h₁)).1
      (h.matching.lt_of_crosses (hc h₁)).2 (h.matching.lt_of_crosses (hc h₂)).2 (hc h₁) (hc h₂)
      (hc h₃)

end Good

end Skein.B2
