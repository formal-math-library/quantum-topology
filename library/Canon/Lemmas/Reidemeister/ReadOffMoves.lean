/-
From the positions of the passages before and after an event to the relation between the two
signed Gauss codes read off.
-/
import Canon.Lemmas.Reidemeister.ReadOff
import Canon.Lemmas.Reidemeister.GaussMoves

/-!
# Gauss data before and after an event

When a family of closed curves is deformed, the signed Gauss data read off its projection
(`Reidemeister.GaussReadOff`) change only at isolated events: a crossing appears or disappears, or
two passages that are neighbours on a circle change places.  This file turns what is known about
the positions of the passages before and after such an event into a relation between the two
signed Gauss codes (`Reidemeister.GaussCode`).

* `Reidemeister.IsNextPassageOn`: the next passage among those of a given set.
* `Reidemeister.IsNextPassageOn.skip`: when one passage is removed from the set, the successor
  permutation of the remaining ones is `Reidemeister.skipPoint`.
* `Reidemeister.GaussCode.isNextPassageOn_killList`: the code with the crossings of a list removed
  records the order of the passages of the other crossings.
* `Reidemeister.GaussCode.killList_nxt_map_of_pos`: if the passages of a first code correspond
  to the passages of a second code through the crossings outside a list, in the same order along
  the circles, then the correspondence carries the successor map of the first code to that of
  the second code with the crossings of the list removed.
* `Reidemeister.GaussReadOff.toGaussCode`: the signed Gauss code of data read off.
* `Reidemeister.GaussReadOff.killList_nxt_map`: the same for data read off two families of
  curves.
-/

open Set

namespace Reidemeister

variable {κ : Type*} {Q : Type*}

/-- For a positive period `T`, every real number `y` has a translate by a multiple of `T` in the
interval from `x`, excluded, to `x + T`, included. -/
theorem exists_int_lt_add_mul_le {T : ℝ} (hT : 0 < T) (x y : ℝ) :
    ∃ l : ℤ, x < y + l * T ∧ y + l * T ≤ x + T := by
  refine ⟨⌊(x - y) / T⌋ + 1, ?_, ?_⟩
  · have h := Int.lt_floor_add_one ((x - y) / T)
    rw [div_lt_iff₀ hT] at h
    push_cast
    linarith
  · have h := Int.floor_le ((x - y) / T)
    rw [le_div_iff₀ hT] at h
    push_cast
    linarith

/-- Among the parameter points `p q` with `q` in the set `S`, the point `p b` is the first one met
after `p a` when the parameter increases along the circle of `p a`.  This is
`Reidemeister.IsNextPassage` for the passages of `S` only. -/
def IsNextPassageOn (S : Set Q) (T : κ → ℝ) (p : Q → κ × ℝ) (a b : Q) : Prop :=
  b ∈ S ∧ (p b).1 = (p a).1 ∧ ∃ k : ℤ, (p a).2 < (p b).2 + k * T (p a).1 ∧
    (p b).2 + k * T (p a).1 ≤ (p a).2 + T (p a).1 ∧
    ∀ (c : Q) (l : ℤ), c ∈ S → (p c).1 = (p a).1 →
      ¬ ((p a).2 < (p c).2 + l * T (p a).1 ∧ (p c).2 + l * T (p a).1 < (p b).2 + k * T (p a).1)

/-- For the set of all passages, `IsNextPassageOn` is `IsNextPassage`. -/
theorem isNextPassageOn_univ {T : κ → ℝ} {p : Q → κ × ℝ} {a b : Q} :
    IsNextPassageOn univ T p a b ↔ IsNextPassage T p a b := by
  constructor
  · rintro ⟨-, h1, k, h2, h3, h4⟩
    exact ⟨h1, k, h2, h3, fun c l hc => h4 c l (mem_univ c) hc⟩
  · rintro ⟨h1, k, h2, h3, h4⟩
    exact ⟨mem_univ b, h1, k, h2, h3, fun c l _ hc => h4 c l hc⟩

/-- A passage with a next passage lies on a circle of positive period. -/
theorem IsNextPassageOn.period_pos {S : Set Q} {T : κ → ℝ} {p : Q → κ × ℝ} {a b : Q}
    (h : IsNextPassageOn S T p a b) : 0 < T (p a).1 := by
  obtain ⟨-, -, k, h2, h3, -⟩ := h
  by_contra hT
  push Not at hT
  have h5 : 0 < (k : ℝ) * T (p a).1 := by linarith
  linarith

/-- A passage has at most one next passage in `S`, provided different passages of `S` are
different points of the circles. -/
theorem IsNextPassageOn.unique {S : Set Q} {T : κ → ℝ} {p : Q → κ × ℝ}
    (hinj : ∀ q ∈ S, ∀ q' ∈ S, SamePoint T (p q) (p q') → q = q') {a b b' : Q}
    (h : IsNextPassageOn S T p a b) (h' : IsNextPassageOn S T p a b') : b = b' := by
  obtain ⟨hb, h1, k, h2, h3, h4⟩ := h
  obtain ⟨hb', h1', k', h2', h3', h4'⟩ := h'
  apply hinj b hb b' hb'
  refine ⟨h1.trans h1'.symm, k - k', ?_⟩
  have e1 : ¬ (p b').2 + k' * T (p a).1 < (p b).2 + k * T (p a).1 :=
    fun hlt => h4 b' k' hb' h1' ⟨h2', hlt⟩
  have e2 : ¬ (p b).2 + k * T (p a).1 < (p b').2 + k' * T (p a).1 :=
    fun hlt => h4' b k hb h1 ⟨h2, hlt⟩
  rw [h1]
  push_cast
  linarith [not_lt.1 e1, not_lt.1 e2]

/-- **Removing a passage.**  Let `σ` send every passage of `S` to the next passage of `S`.  When
the passage `q₀` is removed from `S`, the next passage among the remaining ones is given by the
permutation `skipPoint σ q₀`, in which `q₀` has been taken out of its cycle. -/
theorem IsNextPassageOn.skip [DecidableEq Q] {S : Set Q} {T : κ → ℝ} {p : Q → κ × ℝ}
    (hinj : ∀ q ∈ S, ∀ q' ∈ S, SamePoint T (p q) (p q') → q = q') {σ : Equiv.Perm Q}
    (hσ : ∀ q ∈ S, IsNextPassageOn S T p q (σ q)) {q₀ : Q} (hq₀ : q₀ ∈ S) {q : Q} (hq : q ∈ S)
    (hne : q ≠ q₀) : IsNextPassageOn (S \ {q₀}) T p q (skipPoint σ q₀ q) := by
  by_cases h1 : σ q = q₀
  · rw [skipPoint_apply_of_eq σ h1]
    obtain ⟨-, a1, k, a2, a3, a4⟩ := hσ q hq
    obtain ⟨b0, b1, k', b2, b3, b4⟩ := hσ q₀ hq₀
    rw [h1] at a1 a2 a3 a4
    have hT : T (p q₀).1 = T (p q).1 := by rw [a1]
    rw [hT] at b2 b3 b4
    have hσne : σ q₀ ≠ q₀ := fun h' => hne (σ.injective (h1.trans h'.symm))
    have hstrict : (p q₀).2 + k * T (p q).1 < (p q).2 + T (p q).1 := by
      rcases lt_or_eq_of_le a3 with h | h
      · exact h
      · exfalso
        refine hne (hinj q hq q₀ hq₀ ⟨a1.symm, 1 - k, ?_⟩)
        push_cast
        linarith
    refine ⟨⟨b0, hσne⟩, b1.trans a1, k + k', ?_, ?_, ?_⟩
    · push_cast
      linarith
    · have h5 := b4 q (1 - k) hq a1.symm
      push_cast at h5 ⊢
      by_contra hcon
      push Not at hcon
      exact h5 ⟨by linarith, by linarith⟩
    · rintro c l ⟨hc, hcne⟩ hc1 ⟨hc2, hc3⟩
      rcases lt_trichotomy ((p c).2 + l * T (p q).1) ((p q₀).2 + k * T (p q).1) with h | h | h
      · exact a4 c l hc hc1 ⟨hc2, h⟩
      · refine hcne (hinj c hc q₀ hq₀ ⟨hc1.trans a1.symm, l - k, ?_⟩)
        rw [hc1]
        push_cast
        linarith
      · refine b4 c (l - k) hc (hc1.trans a1.symm) ⟨?_, ?_⟩
        · push_cast
          linarith
        · push_cast at hc3 ⊢
          linarith
  · rw [skipPoint_apply_of_ne σ h1 hne]
    obtain ⟨a0, a1, k, a2, a3, a4⟩ := hσ q hq
    exact ⟨⟨a0, h1⟩, a1, k, a2, a3, fun c l hc hc1 => a4 c l hc.1 hc1⟩

/-- A passage of `S` is its own next passage exactly when it is the only passage of `S` on its
circle. -/
theorem IsNextPassageOn.eq_self_iff {S : Set Q} {T : κ → ℝ} {p : Q → κ × ℝ}
    (hinj : ∀ q ∈ S, ∀ q' ∈ S, SamePoint T (p q) (p q') → q = q') {a b : Q} (ha : a ∈ S)
    (h : IsNextPassageOn S T p a b) : b = a ↔ ∀ c ∈ S, (p c).1 = (p a).1 → c = a := by
  constructor
  · rintro rfl c hc hc1
    have hT := h.period_pos
    obtain ⟨-, -, k, h2, h3, h4⟩ := h
    have hk : k = 1 := by
      have h5 : 0 < (k : ℝ) * T (p b).1 := by linarith
      have h6 : (0 : ℝ) < k := pos_of_mul_pos_left h5 hT.le
      have h7 : (k : ℝ) ≤ 1 := by
        by_contra hcon
        push Not at hcon
        nlinarith
      have h8 : 0 < k := by exact_mod_cast h6
      have h9 : k ≤ 1 := by exact_mod_cast h7
      omega
    subst hk
    obtain ⟨l, hl1, hl2⟩ := exists_int_lt_add_mul_le hT (p b).2 (p c).2
    rcases lt_or_eq_of_le hl2 with hlt | heq
    · exfalso
      refine h4 c l hc hc1 ⟨hl1, ?_⟩
      push_cast
      linarith
    · refine hinj c hc b ha ⟨hc1, l - 1, ?_⟩
      rw [hc1]
      push_cast
      linarith
  · intro hall
    exact hall b h.1 h.2.1

/-- **Removing a passage: the circles without passages.**  When the passage `q₀` is removed from
`S`, the number of circles without passages grows by one exactly when `q₀` is its own next
passage, that is, when it was alone on its circle. -/
theorem IsNextPassageOn.card_sdiff [Finite κ] [DecidableEq Q] {S : Set Q} {T : κ → ℝ}
    {p : Q → κ × ℝ} (hinj : ∀ q ∈ S, ∀ q' ∈ S, SamePoint T (p q) (p q') → q = q') {q₀ b : Q}
    (hq₀ : q₀ ∈ S) (h : IsNextPassageOn S T p q₀ b) :
    Nat.card {i : κ // ∀ q ∈ S \ {q₀}, (p q).1 ≠ i} =
      Nat.card {i : κ // ∀ q ∈ S, (p q).1 ≠ i} + if b = q₀ then 1 else 0 := by
  have e1 : Nat.card {i : κ // ∀ q ∈ S \ {q₀}, (p q).1 ≠ i} =
      ({i : κ | ∀ q ∈ S \ {q₀}, (p q).1 ≠ i} : Set κ).ncard := Nat.card_coe_set_eq _
  have e2 : Nat.card {i : κ // ∀ q ∈ S, (p q).1 ≠ i} =
      ({i : κ | ∀ q ∈ S, (p q).1 ≠ i} : Set κ).ncard := Nat.card_coe_set_eq _
  rw [e1, e2]
  by_cases hb : b = q₀
  · rw [if_pos hb]
    have halone := (h.eq_self_iff hinj hq₀).1 hb
    have hset : {i : κ | ∀ q ∈ S \ {q₀}, (p q).1 ≠ i} =
        insert (p q₀).1 {i : κ | ∀ q ∈ S, (p q).1 ≠ i} := by
      ext i
      simp only [mem_ofPred_eq, mem_insert_iff]
      constructor
      · intro hi
        by_cases hi0 : i = (p q₀).1
        · exact Or.inl hi0
        · refine Or.inr fun q hq => ?_
          by_cases hq0 : q = q₀
          · rw [hq0]
            exact fun h' => hi0 h'.symm
          · exact hi q ⟨hq, hq0⟩
      · rintro (hi | hi) q ⟨hq, hq0⟩
        · rw [hi]
          exact fun h' => hq0 (halone q hq h')
        · exact hi q hq
    rw [hset, ncard_insert_of_notMem _ (toFinite _)]
    intro hmem
    exact hmem q₀ hq₀ rfl
  · rw [if_neg hb, add_zero]
    congr 1
    ext i
    simp only [mem_ofPred_eq]
    constructor
    · intro hi q hq
      by_cases hq0 : q = q₀
      · rw [hq0, ← h.2.1]
        exact hi b ⟨h.1, hb⟩
      · exact hi q ⟨hq, hq0⟩
    · intro hi q hq
      exact hi q hq.1

/-- The product of three transpositions of six different points is an involution. -/
theorem swap_mul_swap_mul_swap_mul_self {α : Type*} [DecidableEq α] {a b c d e f : α}
    (h1 : [a, b, c, d].Nodup) (h2 : [a, b, e, f].Nodup) (h3 : [c, d, e, f].Nodup) :
    Equiv.swap a b * Equiv.swap c d * Equiv.swap e f *
      (Equiv.swap a b * Equiv.swap c d * Equiv.swap e f) = 1 := by
  have c12 : Equiv.swap c d * Equiv.swap a b = Equiv.swap a b * Equiv.swap c d :=
    (Equiv.Perm.disjoint_swap_swap h1).commute.eq.symm
  have c13 : Equiv.swap e f * Equiv.swap a b = Equiv.swap a b * Equiv.swap e f :=
    (Equiv.Perm.disjoint_swap_swap h2).commute.eq.symm
  have c23 : Equiv.swap e f * Equiv.swap c d = Equiv.swap c d * Equiv.swap e f :=
    (Equiv.Perm.disjoint_swap_swap h3).commute.eq.symm
  calc Equiv.swap a b * Equiv.swap c d * Equiv.swap e f *
        (Equiv.swap a b * Equiv.swap c d * Equiv.swap e f)
      = Equiv.swap a b * Equiv.swap c d * (Equiv.swap e f * Equiv.swap a b) *
          Equiv.swap c d * Equiv.swap e f := by simp only [mul_assoc]
    _ = Equiv.swap a b * (Equiv.swap c d * Equiv.swap a b) *
          (Equiv.swap e f * Equiv.swap c d) * Equiv.swap e f := by
        rw [c13]
        simp only [mul_assoc]
    _ = Equiv.swap a b * Equiv.swap a b * (Equiv.swap c d * Equiv.swap c d) *
          (Equiv.swap e f * Equiv.swap e f) := by
        rw [c12, c23]
        simp only [mul_assoc]
    _ = 1 := by simp

namespace GaussCode

variable {C C₀ : Type*}

/-- The passages of the crossings that are not in the list `cs`. -/
def survivors (cs : List C) : Set (C × Bool) := {q | q.1 ∉ cs}

theorem survivors_cons (x : C) (cs : List C) :
    survivors (x :: cs) = (survivors cs \ {(x, false)}) \ {(x, true)} := by
  ext ⟨c, b⟩
  simp only [survivors, mem_ofPred_eq, List.mem_cons, not_or, mem_sdiff, mem_singleton_iff,
    Prod.mk.injEq, not_and]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h2, fun h => absurd h h1⟩, fun h => absurd h h1⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun h => ?_, h1⟩
    cases b
    · exact h2 h rfl
    · exact h3 h rfl

/-- **The code with crossings removed records the order of the remaining passages.**  Let the
successor permutation of the signed Gauss code `G` send every passage to the next passage along
its circle, for passages placed at the parameter points `p q`, and let `G.loops` count the circles
without passages.  Then, for a list `cs` of different crossings, the successor permutation of
`G.killList cs` sends every passage of a crossing outside `cs` to the next such passage, and its
number of loops counts the circles without such passages. -/
theorem isNextPassageOn_killList [Finite κ] [DecidableEq C] {T : κ → ℝ} {p : C × Bool → κ × ℝ}
    (G : GaussCode C) (hinj : ∀ q q', SamePoint T (p q) (p q') → q = q')
    (hnext : ∀ q, IsNextPassage T p q (G.nxt q))
    (hloops : G.loops = Nat.card {i : κ // ∀ q : C × Bool, (p q).1 ≠ i}) (cs : List C)
    (hcs : cs.Nodup) :
    (∀ q ∈ survivors cs, IsNextPassageOn (survivors cs) T p q ((G.killList cs).nxt q)) ∧
      (G.killList cs).loops = Nat.card {i : κ // ∀ q ∈ survivors cs, (p q).1 ≠ i} := by
  induction cs with
  | nil =>
    have hS : survivors ([] : List C) = univ := by
      ext q
      simp [survivors]
    rw [hS]
    refine ⟨fun q _ => isNextPassageOn_univ.2 (hnext q), ?_⟩
    rw [killList_nil, hloops]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun i =>
      ⟨fun hi q _ => hi q, fun hi q => hi q (mem_univ q)⟩)
  | cons x cs ih =>
    obtain ⟨hx, hcs'⟩ := List.nodup_cons.1 hcs
    obtain ⟨ih1, ih2⟩ := ih hcs'
    set σ₀ := (G.killList cs).nxt with hσ₀
    set S₀ := survivors cs with hS₀
    have hinj₀ : ∀ q ∈ S₀, ∀ q' ∈ S₀, SamePoint T (p q) (p q') → q = q' :=
      fun q _ q' _ => hinj q q'
    have hf0 : ((x, false) : C × Bool) ∈ S₀ := hx
    have hinj₁ : ∀ q ∈ S₀ \ {(x, false)}, ∀ q' ∈ S₀ \ {(x, false)},
        SamePoint T (p q) (p q') → q = q' := fun q _ q' _ => hinj q q'
    have step1 : ∀ q ∈ S₀ \ {(x, false)},
        IsNextPassageOn (S₀ \ {(x, false)}) T p q (skipPoint σ₀ (x, false) q) :=
      fun q hq => IsNextPassageOn.skip hinj₀ ih1 hf0 hq.1 hq.2
    have ht1 : ((x, true) : C × Bool) ∈ S₀ \ {(x, false)} := ⟨hx, by simp⟩
    have step2 : ∀ q ∈ (S₀ \ {(x, false)}) \ {(x, true)},
        IsNextPassageOn ((S₀ \ {(x, false)}) \ {(x, true)}) T p q
          (skipPoint (skipPoint σ₀ (x, false)) (x, true) q) :=
      fun q hq => IsNextPassageOn.skip hinj₁ step1 ht1 hq.1 hq.2
    have c1 := IsNextPassageOn.card_sdiff hinj₀ hf0 (ih1 _ hf0)
    have c2 := IsNextPassageOn.card_sdiff hinj₁ ht1 (step1 _ ht1)
    rw [survivors_cons]
    refine ⟨step2, ?_⟩
    rw [c2, c1, ← ih2]
    rfl

/-- **Codes before and after an event, from the positions of the passages.**  Let the successor
map `nxt₀` send every passage `q` of a first set of crossings to the next passage along its
circle, for passages placed at the parameter points `p₀ q`, and let the signed Gauss code `G` do
the same for a second set of crossings, placed at the points `p q`; let `loops₀` and `G.loops`
count the circles without passages.  Let `cs` be a list of different crossings of the second set,
and let `r` be a map from the passages of the first set onto the passages of the second set
through crossings outside `cs`, such that a passage and its image lie on the same circle, and such
that the order of all copies of the passages along the circles is the same on both sides under
this correspondence.  Then `r` carries `nxt₀` to the successor map of `G` with the crossings of
`cs` removed, and the numbers of circles without passages agree. -/
theorem killList_nxt_map_of_pos [Finite κ] [DecidableEq C] {T₀ T : κ → ℝ}
    {p₀ : C₀ × Bool → κ × ℝ} {p : C × Bool → κ × ℝ} {nxt₀ : C₀ × Bool → C₀ × Bool} {loops₀ : ℕ}
    (G : GaussCode C) (hnext₀ : ∀ q, IsNextPassage T₀ p₀ q (nxt₀ q))
    (hloops₀ : loops₀ = Nat.card {i : κ // ∀ q : C₀ × Bool, (p₀ q).1 ≠ i})
    (hinj : ∀ q q', SamePoint T (p q) (p q') → q = q')
    (hnext : ∀ q, IsNextPassage T p q (G.nxt q))
    (hloops : G.loops = Nat.card {i : κ // ∀ q : C × Bool, (p q).1 ≠ i})
    {cs : List C} (hcs : cs.Nodup) (r : C₀ × Bool → C × Bool) (hr : ∀ q, (r q).1 ∉ cs)
    (hsurj : ∀ c : C × Bool, c.1 ∉ cs → ∃ q, r q = c)
    (hcomp : ∀ q : C₀ × Bool, (p (r q)).1 = (p₀ q).1)
    (hord : ∀ (q q' : C₀ × Bool) (k : ℤ), (p₀ q').1 = (p₀ q).1 →
      ((p₀ q).2 < (p₀ q').2 + k * T₀ (p₀ q).1 ↔
        (p (r q)).2 < (p (r q')).2 + k * T (p₀ q).1)) :
    (∀ q : C₀ × Bool, (G.killList cs).nxt (r q) = r (nxt₀ q)) ∧
      loops₀ = (G.killList cs).loops := by
  obtain ⟨inv1, inv2⟩ := isNextPassageOn_killList (T := T) (p := p) G hinj hnext hloops cs hcs
  have hmem : ∀ q : C₀ × Bool, r q ∈ survivors cs := hr
  have hsurv : ∀ c ∈ survivors cs, ∃ q : C₀ × Bool, r q = c := hsurj
  have hinjS : ∀ q ∈ survivors cs, ∀ q' ∈ survivors cs, SamePoint T (p q) (p q') → q = q' :=
    fun q _ q' _ => hinj q q'
  constructor
  · intro q
    refine IsNextPassageOn.unique hinjS (inv1 _ (hmem q)) ?_
    obtain ⟨a1, k, a2, a3, a4⟩ := hnext₀ q
    refine ⟨hmem (nxt₀ q), ?_, k, ?_, ?_, ?_⟩
    · simp only [hcomp]
      exact a1
    · simp only [hcomp]
      exact (hord q (nxt₀ q) k a1).1 a2
    · simp only [hcomp]
      have e := hord q (nxt₀ q) (k - 1) a1
      have n : ¬ (p₀ q).2 < (p₀ (nxt₀ q)).2 + ((k - 1 : ℤ) : ℝ) * T₀ (p₀ q).1 := by
        push_cast
        linarith
      have := not_lt.1 (mt e.2 n)
      push_cast at this
      linarith
    · intro c l hc hc1 hcon
      obtain ⟨c₀, rfl⟩ := hsurv c hc
      simp only [hcomp] at hc1 hcon
      refine a4 c₀ l hc1 ⟨(hord q c₀ l hc1).2 hcon.1, ?_⟩
      have e := hord c₀ (nxt₀ q) (k - l) (a1.trans hc1.symm)
      rw [hc1] at e
      have : (p₀ c₀).2 < (p₀ (nxt₀ q)).2 + ((k - l : ℤ) : ℝ) * T₀ (p₀ q).1 := by
        refine e.2 ?_
        push_cast
        linarith [hcon.2]
      push_cast at this
      linarith
  · rw [inv2, hloops₀]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun i => ⟨fun hi c hc => ?_, fun hi c => ?_⟩)
    · obtain ⟨c₀, rfl⟩ := hsurv c hc
      simp only [hcomp]
      exact hi c₀
    · have := hi _ (hmem c)
      simp only [hcomp] at this
      exact this

end GaussCode

namespace GaussReadOff

variable {T T' : κ → ℝ} {γ γ' : κ → ℝ → EuclideanSpace ℝ (Fin 3)} {C C₀ : Type*}
  {pt : C → Bool → κ × ℝ} {sgn : C → Bool} {nxt : C × Bool → C × Bool} {loops : ℕ}

/-- The signed Gauss code of data read off a family of closed curves, for finitely many
crossings: the successor map of the passages, as a permutation, with the signs and the number of
circles without passages. -/
noncomputable def toGaussCode [Finite C] (h : GaussReadOff T γ pt sgn nxt loops) : GaussCode C where
  nxt := Equiv.ofBijective nxt h.nxt_bijective
  sgn := sgn
  loops := loops

@[simp] theorem toGaussCode_nxt [Finite C] (h : GaussReadOff T γ pt sgn nxt loops)
    (q : C × Bool) : h.toGaussCode.nxt q = nxt q := rfl

@[simp] theorem toGaussCode_sgn [Finite C] (h : GaussReadOff T γ pt sgn nxt loops) :
    h.toGaussCode.sgn = sgn := rfl

@[simp] theorem toGaussCode_loops [Finite C] (h : GaussReadOff T γ pt sgn nxt loops) :
    h.toGaussCode.loops = loops := rfl

variable {T₀ : κ → ℝ} {γ₀ : κ → ℝ → EuclideanSpace ℝ (Fin 3)} {pt₀ : C₀ → Bool → κ × ℝ}
  {sgn₀ : C₀ → Bool} {nxt₀ : C₀ × Bool → C₀ × Bool} {loops₀ : ℕ}

/-- **Gauss data before and after an event.**  Let the data `(C₀, pt₀, sgn₀, nxt₀, loops₀)` be
read off the curves `γ₀` and the data `(C, pt, sgn, nxt, loops)` off the curves `γ`.  Let `cs` be
a list of different crossings of the second family, and let `r` be a map from the passages of the
first family onto the passages of the second family through crossings outside `cs`, such that a
passage and its image lie on the same circle, and such that the order of all copies of the
passages along the circles is the same for the two families under this correspondence.  Then `r`
carries the successor map of the first code to the successor map of the second code with the
crossings of `cs` removed, and the two codes have the same number of loops.  The map `r` need not
come from a map of crossings: the two passages of a crossing may go to passages of different
crossings. -/
theorem killList_nxt_map [Finite κ] [DecidableEq C] [Finite C]
    (h₀ : GaussReadOff T₀ γ₀ pt₀ sgn₀ nxt₀ loops₀) (h : GaussReadOff T γ pt sgn nxt loops)
    {cs : List C} (hcs : cs.Nodup) (r : C₀ × Bool → C × Bool) (hr : ∀ q, (r q).1 ∉ cs)
    (hsurj : ∀ c : C × Bool, c.1 ∉ cs → ∃ q, r q = c)
    (hcomp : ∀ q : C₀ × Bool, (pt (r q).1 (r q).2).1 = (pt₀ q.1 q.2).1)
    (hord : ∀ (q q' : C₀ × Bool) (k : ℤ), (pt₀ q'.1 q'.2).1 = (pt₀ q.1 q.2).1 →
      ((pt₀ q.1 q.2).2 < (pt₀ q'.1 q'.2).2 + k * T₀ (pt₀ q.1 q.2).1 ↔
        (pt (r q).1 (r q).2).2 < (pt (r q').1 (r q').2).2 + k * T (pt₀ q.1 q.2).1)) :
    (∀ q : C₀ × Bool, (h.toGaussCode.killList cs).nxt (r q) = r (nxt₀ q)) ∧
      loops₀ = (h.toGaussCode.killList cs).loops :=
  GaussCode.killList_nxt_map_of_pos (p₀ := fun q : C₀ × Bool => pt₀ q.1 q.2)
    (p := fun q : C × Bool => pt q.1 q.2) h.toGaussCode h₀.next
    (h₀.loops_eq.trans (Nat.card_congr (Equiv.subtypeEquivRight fun _ =>
      ⟨fun hi q => hi q.1 q.2, fun hi c b => hi (c, b)⟩)))
    h.inj' h.next
    (h.loops_eq.trans (Nat.card_congr (Equiv.subtypeEquivRight fun _ =>
      ⟨fun hi q => hi q.1 q.2, fun hi c b => hi (c, b)⟩)))
    hcs r hr hsurj hcomp hord

end GaussReadOff

end Reidemeister
