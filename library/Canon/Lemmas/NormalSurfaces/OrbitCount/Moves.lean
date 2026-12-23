/-
Counting the orbits of interval pairings: the moves on pairings.
-/
import Canon.Lemmas.NormalSurfaces.OrbitCount.Basic
import Canon.Lemmas.NormalSurfaces.OrbitCount.Classes

/-!
# The moves on pairings keep the orbits

Normal form, moving one pairing down by another, and cutting a pairing: in each case the old
edges are joined by the new ones and conversely.
-/

namespace NormalSurfaces.OrbitCount

open Relation

/-- A marked point joins its two lifts. -/
def Loop (L : List (ℕ × ℕ)) (u v : ℕ × Bool) : Prop :=
  ∃ l ∈ L, l.1 ≤ u.1 ∧ u.1 < l.2 ∧ v.1 = u.1 ∧ v.2 = !u.2

/-- The edges of a list of pairings, with marked intervals. -/
def ListEdge (ps : List Pairing) (L : List (ℕ × ℕ)) (u v : ℕ × Bool) : Prop :=
  (∃ p ∈ ps, p.Edge u v) ∨ Loop L u v

namespace Pairing

variable {p g : Pairing}

/-- Exchanging the lifts keeps the edges. -/
theorem isEven_edge : IsEven p.Edge := by
  rintro u v ⟨x, hx, h₁, h₂, h₃⟩
  refine ⟨x, hx, h₁, h₂, ?_⟩
  simp [h₃, Bool.not_bne]

/-- The edge from the lift `s` of the point `p.low + x`. -/
theorem edge_mk {x : ℕ} (hx : x < p.width) (s : Bool) :
    p.Edge (p.low + x, s) (p.image x, Bool.xor s p.odd) :=
  ⟨x, hx, rfl, rfl, rfl⟩

/-- The lower interval starts first. -/
theorem IsNormal.low_lt_high (h : p.IsNormal) : p.low < p.high := by
  obtain ⟨hw, h⟩ := h
  split at h <;> omega

/-- The partner lies in the higher interval. -/
theorem image_lt_top {x : ℕ} (hx : x < p.width) : p.high ≤ p.image x ∧ p.image x < p.top := by
  unfold image top
  split <;> omega

/-- Where the point `i` of the higher interval of `g` goes when moved down `n` times. -/
theorem joined_shift (hg : g.rev = false) (hlt : g.low < g.high) {i : ℕ} :
    ∀ n : ℕ, g.low + n * g.shift ≤ i → i < g.top → ∀ s,
      EqvGen g.Edge (i, s) (i - n * g.shift, Bool.xor s ((n % 2 == 1) && g.odd)) := by
  intro n
  induction n with
  | zero => intro _ _ s; simpa using EqvGen.refl _
  | succ n ih =>
    intro hlow htop s
    have ht : g.shift = g.high - g.low := rfl
    rw [Nat.add_mul, Nat.one_mul] at hlow
    refine .trans _ _ _ (ih (by omega) htop s) (.symm _ _ (.rel _ _ ?_))
    refine ⟨i - (n + 1) * g.shift - g.low, ?_, ?_, ?_, ?_⟩
    · simp only [top, Nat.add_mul, Nat.one_mul] at *; omega
    · simp only [Nat.add_mul, Nat.one_mul]; omega
    · simp only [image, hg, top, Nat.add_mul, Nat.one_mul, Bool.false_eq_true, if_false] at *; omega
    · rcases Nat.mod_two_eq_zero_or_one n with h | h <;>
        cases g.odd <;> cases s <;> simp [h, Nat.add_mod]

/-- What moving an interval down does. -/
theorem pull_spec (hg : g.IsNormal) {a w : ℕ} (ha : g.high ≤ a) (hw : a + w ≤ g.top)
    (hwpos : 0 < w) :
    (g.pull a w).1 < g.high ∧ (g.pull a w).1 + w ≤ g.top ∧
      ∀ x < w, ∀ s, EqvGen g.Edge (a + x, s)
        ((g.pull a w).1 + (if (g.pull a w).2.1 then w - 1 - x else x),
          Bool.xor s (g.pull a w).2.2) := by
  obtain ⟨hwd, hn⟩ := hg
  unfold pull
  cases hrev : g.rev
  · simp only [hrev, Bool.false_eq_true, if_false] at hn ⊢
    have ht : g.shift = g.high - g.low := rfl
    have h₁ := Nat.div_mul_le_self (a - g.low) g.shift
    have h₂ : a - g.low < ((a - g.low) / g.shift + 1) * g.shift :=
      Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h₂
    refine ⟨by omega, by omega, fun x hx s => ?_⟩
    have := joined_shift hrev hn (i := a + x) ((a - g.low) / g.shift) (by omega) (by omega) s
    convert this using 2
    omega
  · simp only [hrev, if_true] at hn ⊢
    simp only [top] at hw ⊢
    refine ⟨by omega, by omega, fun x hx s => .symm _ _ (.rel _ _ ?_)⟩
    refine ⟨g.high + g.width - 1 - (a + x), ?_, ?_, ?_, ?_⟩
    · omega
    · simp only; omega
    · simp only [image, hrev, if_true]; omega
    · cases g.odd <;> cases s <;> rfl

/-- The normal form lies in the same interval. -/
theorem normalise_valid {N : ℕ} (h₁ : p.low + p.width ≤ N) (h₂ : p.high + p.width ≤ N) :
    (∀ q ∈ p.normalise.1, q.IsNormal ∧ q.top ≤ N) ∧
      ∀ l ∈ p.normalise.2, l.1 ≤ l.2 ∧ l.2 ≤ N := by
  unfold normalise
  simp only
  split_ifs <;> simp_all [IsNormal, top] <;> omega

/-- The edges of a pairing with its intervals exchanged. -/
theorem edge_swap {u v : ℕ × Bool} :
    p.Edge u v ↔ (⟨p.high, p.low, p.width, p.rev, p.odd⟩ : Pairing).Edge v u := by
  suffices h : ∀ (p : Pairing) (u v : ℕ × Bool),
      p.Edge u v → (⟨p.high, p.low, p.width, p.rev, p.odd⟩ : Pairing).Edge v u by
    exact ⟨h p u v, h ⟨p.high, p.low, p.width, p.rev, p.odd⟩ v u⟩
  rintro p u v ⟨x, hx, h₁, h₂, h₃⟩
  cases hrev : p.rev
  · refine ⟨x, hx, ?_, ?_, ?_⟩
    · simpa [image, hrev] using h₂
    · simpa [image, hrev] using h₁
    · rw [h₃]; cases u.2 <;> cases p.odd <;> rfl
  · refine ⟨p.width - 1 - x, (by omega : p.width - 1 - x < p.width), ?_, ?_, ?_⟩
    · simp only [image, hrev, if_true] at h₂; simp only; omega
    · simp only [image, if_true]; omega
    · rw [h₃]; cases u.2 <;> cases p.odd <;> rfl

/-- The normal form has the same orbits. -/
theorem normalise_eqv (u v : ℕ × Bool) :
    EqvGen p.Edge u v ↔ EqvGen (ListEdge p.normalise.1.toList p.normalise.2) u v := by
  suffices main : ∀ p : Pairing, p.low ≤ p.high → ∀ u v,
      EqvGen p.Edge u v ↔ EqvGen (ListEdge p.normalise.1.toList p.normalise.2) u v by
    rcases le_total p.low p.high with h | h
    · exact main p h u v
    · have hswap : ∀ u v, EqvGen p.Edge u v ↔
          EqvGen (⟨p.high, p.low, p.width, p.rev, p.odd⟩ : Pairing).Edge u v :=
        eqvGen_congr (fun a b hab => .symm _ _ (.rel _ _ (edge_swap.1 hab)))
          (fun a b hab => .symm _ _ (.rel _ _ (edge_swap.1 hab)))
      rw [hswap, main ⟨p.high, p.low, p.width, p.rev, p.odd⟩ h]
      have e : (⟨p.high, p.low, p.width, p.rev, p.odd⟩ : Pairing).normalise = p.normalise := by
        simp [normalise, min_comm, max_comm]
      rw [e]
  intro p hle
  refine eqvGen_congr ?_ ?_
  · rintro u v ⟨x, hx, h₁, h₂, h₃⟩
    obtain ⟨i, s⟩ := u
    obtain ⟨j, r⟩ := v
    simp only at h₁ h₂ h₃
    subst h₁ h₂ h₃
    unfold normalise image
    simp only [min_eq_left hle, max_eq_right hle]
    cases hrev : p.rev <;> simp only [Bool.false_eq_true, if_false, if_true]
    · split_ifs with heq hodd hw
      · refine .rel _ _ (.inr ⟨_, List.mem_singleton_self _, ?_⟩)
        simp [hodd, heq, hx]
      · simp only [Bool.not_eq_true] at hodd
        simp only [hodd, heq, Bool.bne_false]
        exact .refl _
      · omega
      · refine .rel _ _ (.inl ⟨_, List.mem_singleton_self _, x, hx, rfl, ?_, rfl⟩)
        simp [image]
    · split_ifs with hsep hw
      · omega
      · refine .rel _ _ (.inl ⟨_, List.mem_singleton_self _, x, hx, rfl, ?_, rfl⟩)
        simp [image]
      all_goals
        set l := p.high + p.width - p.low with hl
        rcases lt_trichotomy (p.low + x) (p.high + p.width - 1 - x) with hlt | heq | hgt
        · first
          | omega
          | (refine .rel _ _ (.inl ⟨_, List.mem_singleton_self _, x, ?_, rfl, ?_, rfl⟩)
             · show x < l / 2; omega
             · show _ = p.high + p.width - l / 2 + l / 2 - 1 - x; omega)
        · cases hodd : p.odd
          · simp only [Bool.bne_false, ← heq]
            exact .refl _
          · simp_all only [Bool.and_true]
            first
            | omega
            | (rename_i hpar
               simp only [beq_iff_eq] at hpar
               first
               | omega
               | (refine .rel _ _ (.inr ⟨_, List.mem_singleton_self _, ?_⟩)
                  refine ⟨?_, ?_, ?_, ?_⟩ <;> first | (simp; done) | (simp only; omega)))
        · first
          | omega
          | (refine .symm _ _ (.rel _ _ (.inl
              ⟨_, List.mem_singleton_self _, p.high + p.width - 1 - x - p.low, ?_, ?_, ?_, ?_⟩))
             · show _ < l / 2; omega
             · simp only; omega
             · show _ = p.high + p.width - l / 2 + l / 2 - 1 - _; omega
             · cases p.odd <;> cases s <;> rfl)
  · rintro ⟨i, s⟩ ⟨j, r⟩ (⟨q, hq, x, hx, h₁, h₂, h₃⟩ | ⟨l, hl, h₀, h₁, h₂, h₃⟩)
    · simp only at h₁ h₂ h₃
      subst h₁ h₂ h₃
      revert hq hx
      unfold normalise
      simp only [min_eq_left hle, max_eq_right hle]
      split_ifs <;> simp <;> intro hq <;> subst hq <;> intro hx <;> simp only at hx
      all_goals
        refine .rel _ _ ⟨x, by omega, rfl, ?_, rfl⟩
        simp_all [image]
        try omega
    · simp only at h₀ h₁ h₂ h₃
      subst h₂ h₃
      revert hl
      unfold normalise
      simp only [min_eq_left hle, max_eq_right hle]
      split_ifs <;> simp <;> intro hl <;> subst hl <;> simp only at h₀ h₁
      all_goals
        refine .rel _ _ ⟨j - p.low, by omega, ?_, ?_, ?_⟩
        · simp only; omega
        · simp_all [image]; try omega
        · simp_all

/-- A move down replaces `p` by a pairing that gives the same orbits together with `g`. -/
theorem transmit_spec (hg : g.IsNormal) (hp : p.IsNormal) (htop : p.top ≤ g.top) :
    (∀ q ∈ (transmit g p).1, q.IsNormal ∧ q.top ≤ g.top) ∧
      (∀ l ∈ (transmit g p).2, l.1 ≤ l.2 ∧ l.2 ≤ g.top) ∧
      ∀ u v, EqvGen (ListEdge [g, p] []) u v ↔
        EqvGen (ListEdge (g :: (transmit g p).1.toList) (transmit g p).2) u v := by
  by_cases hin : g.high ≤ p.high
  swap
  · simp only [transmit, hin, if_false]
    exact ⟨fun q hq => by cases hq; exact ⟨hp, htop⟩, fun l hl => by simp at hl,
      fun u v => Iff.rfl⟩
  have hlt := hp.low_lt_high
  obtain ⟨hu₁, hu₂, hu₃⟩ := pull_spec hg hin htop hp.1
  set u := g.pull p.high p.width with hu
  have hlow : ∃ v : ℕ × Bool × Bool,
      (if g.high ≤ p.low then g.pull p.low p.width else (p.low, false, false)) = v ∧
      v.1 + p.width ≤ g.top ∧
      ∀ x < p.width, ∀ s, EqvGen g.Edge (p.low + x, s)
        (v.1 + (if v.2.1 then p.width - 1 - x else x), Bool.xor s v.2.2) := by
    refine ⟨_, rfl, ?_⟩
    split
    · rename_i h
      obtain ⟨-, h₂, h₃⟩ := pull_spec hg h (by simp only [top] at htop ⊢; omega) hp.1
      exact ⟨h₂, h₃⟩
    · refine ⟨?_, fun x _ s => ?_⟩
      · simp only [top] at htop ⊢; omega
      · simpa using EqvGen.refl _
  obtain ⟨w, hw, hw₁, hw₂⟩ := hlow
  simp only [transmit, hin, if_true, ← hu, hw]
  set r : Pairing := ⟨w.1, u.1, p.width, Bool.xor p.rev (Bool.xor u.2.1 w.2.1),
      Bool.xor p.odd (Bool.xor u.2.2 w.2.2)⟩ with hr
  have hv := normalise_valid (p := r) (N := g.top) hw₁ hu₂
  refine ⟨hv.1, hv.2, fun a b => ?_⟩
  have hpath : ∀ {L ps} (x : ℕ) (s : Bool), x < p.width → g ∈ ps →
      EqvGen (ListEdge ps L) (p.low + x, s)
          (w.1 + (if w.2.1 then p.width - 1 - x else x), Bool.xor s w.2.2) ∧
      EqvGen (ListEdge ps L) (p.image x, Bool.xor s p.odd)
          (r.image (if w.2.1 then p.width - 1 - x else x),
            Bool.xor (Bool.xor s w.2.2) r.odd) := by
    intro L ps x s hx hps
    have mono : ∀ {a b}, EqvGen g.Edge a b → EqvGen (ListEdge ps L) a b :=
      fun h => EqvGen.eqvGen_le (fun a b h => .rel _ _ (.inl ⟨g, hps, h⟩)) _ _ h
    refine ⟨mono (hw₂ x hx s), mono ?_⟩
    have := hu₃ (if p.rev then p.width - 1 - x else x) (by split <;> omega) (Bool.xor s p.odd)
    convert this using 2
    · simp only [image]; cases p.rev <;> simp; omega
    · simp only [image, hr]
      rcases p.rev <;> rcases w.2.1 <;> rcases u.2.1 <;> simp <;> omega
    · simp only [hr]
      cases s <;> cases p.odd <;> cases w.2.2 <;> cases u.2.2 <;> rfl
  have hnorm : ∀ {a b}, r.Edge a b →
      EqvGen (ListEdge (g :: r.normalise.1.toList) r.normalise.2) a b := by
    intro a b h
    refine EqvGen.eqvGen_le ?_ _ _ ((normalise_eqv a b).1 (.rel _ _ h))
    rintro a b (⟨q, hq, h⟩ | h)
    · exact .rel _ _ (.inl ⟨q, List.mem_cons_of_mem _ hq, h⟩)
    · exact .rel _ _ (.inr h)
  refine eqvGen_congr ?_ ?_ a b
  · rintro a b (⟨q, hq, h⟩ | ⟨l, hl, -⟩)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact .rel _ _ (.inl ⟨_, List.mem_cons_self, h⟩)
      · obtain ⟨x, hx, h₁, h₂, h₃⟩ := h
        obtain ⟨i, s⟩ := a
        obtain ⟨j, t⟩ := b
        simp only at h₁ h₂ h₃
        subst h₁ h₂ h₃
        obtain ⟨e₁, e₂⟩ := hpath (L := r.normalise.2) (ps := g :: r.normalise.1.toList) x s hx
          List.mem_cons_self
        exact .trans _ _ _ e₁ (.trans _ _ _ (hnorm (edge_mk (p := r)
          (x := if w.2.1 then q.width - 1 - x else x) (by simp only [hr]; split <;> omega) _))
          (.symm _ _ e₂))
    · simp at hl
  · intro a b h
    have h' : EqvGen (fun a b => g.Edge a b ∨ r.Edge a b) a b := by
      rcases h with ⟨q, hq, h⟩ | h
      · rcases List.mem_cons.1 hq with rfl | hq
        · exact .rel _ _ (.inl h)
        · exact EqvGen.eqvGen_le (fun a b h => .rel _ _ (.inr h)) _ _
            ((normalise_eqv a b).2 (.rel _ _ (.inl ⟨q, hq, h⟩)))
      · exact EqvGen.eqvGen_le (fun a b h => .rel _ _ (.inr h)) _ _
          ((normalise_eqv a b).2 (.rel _ _ (.inr h)))
    refine EqvGen.eqvGen_le ?_ _ _ h'
    rintro ⟨i, s⟩ ⟨j, t⟩ (h | ⟨x, hx, h₁, h₂, h₃⟩)
    · exact .rel _ _ (.inl ⟨g, by simp, h⟩)
    · simp only [hr] at hx
      simp only at h₁ h₂ h₃
      obtain ⟨y, hy, hyx⟩ : ∃ y < p.width, (if w.2.1 then p.width - 1 - y else y) = x :=
        ⟨if w.2.1 then p.width - 1 - x else x, by split <;> omega, by split <;> omega⟩
      obtain ⟨e₁, e₂⟩ := hpath (L := []) (ps := [g, p]) y (Bool.xor s w.2.2) hy (by simp)
      rw [hyx] at e₁ e₂
      have hs : Bool.xor (Bool.xor s w.2.2) w.2.2 = s := by cases s <;> cases w.2.2 <;> rfl
      rw [hs] at e₁ e₂
      subst h₁ h₂ h₃
      exact .trans _ _ _ (.symm _ _ e₁)
        (.trans _ _ _ (.rel _ _ (.inl ⟨p, by simp, edge_mk hy _⟩)) e₂)

/-- The point to which `i` is folded and the parity of the move. -/
def foldTo (g : Pairing) (e i : ℕ) : ℕ × Bool :=
  if i < e then (i, false)
  else if g.rev then (g.low + (g.top - 1 - i), g.odd)
  else (i - ((i - e) / g.shift + 1) * g.shift,
    (((i - e) / g.shift + 1) % 2 == 1) && g.odd)

/-- A point is folded below the cut. -/
theorem foldTo_lt (hg : g.IsNormal) {e i : ℕ} (he : g.high ≤ e) (hi : i < g.top) :
    (foldTo g e i).1 < e := by
  obtain ⟨hw, hn⟩ := hg
  unfold foldTo
  split
  · assumption
  cases hrev : g.rev
  · simp only [hrev, Bool.false_eq_true, if_false] at hn ⊢
    have ht : g.shift = g.high - g.low := rfl
    have h₁ := Nat.div_mul_le_self (i - e) g.shift
    have h₂ : i - e < ((i - e) / g.shift + 1) * g.shift :=
      Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) (by omega)
    simp only [Nat.add_mul, Nat.one_mul] at h₂ ⊢
    omega
  · simp only [hrev, if_true] at hn ⊢
    simp only [top] at hi ⊢
    omega

/-- A point is joined to the point it is folded to. -/
theorem foldTo_joined (hg : g.IsNormal) {e i : ℕ} (he : g.high ≤ e) (hi : i < g.top) (s : Bool) :
    EqvGen g.Edge (i, s) ((foldTo g e i).1, Bool.xor s (foldTo g e i).2) := by
  obtain ⟨hw, hn⟩ := hg
  unfold foldTo
  split
  · simpa using EqvGen.refl _
  cases hrev : g.rev
  · simp only [hrev, Bool.false_eq_true, if_false] at hn ⊢
    have ht : g.shift = g.high - g.low := rfl
    have h₁ := Nat.div_mul_le_self (i - e) g.shift
    exact joined_shift hrev hn _ (by simp only [Nat.add_mul, Nat.one_mul]; omega) hi s
  · simp only [hrev, if_true] at hn ⊢
    simp only [top] at hi ⊢
    refine .symm _ _ (.rel _ _ ⟨g.high + g.width - 1 - i, ?_, ?_, ?_, ?_⟩)
    · omega
    · simp only
    · simp only [image, hrev, if_true]; omega
    · cases g.odd <;> cases s <;> rfl

/-- The cut pairing is normal below the cut and no wider. -/
theorem cut_valid (hg : g.IsNormal) {e : ℕ} (he : e ≤ g.top) :
    ∀ q ∈ g.cut e, q.IsNormal ∧ q.top ≤ e ∧ q.width ≤ g.width := by
  obtain ⟨hw, hn⟩ := hg
  unfold cut
  intro q hq
  cases hrev : g.rev <;> simp_all [IsNormal, top] <;> obtain ⟨h, rfl⟩ := hq <;> simp <;> omega

/-- An edge of the cut pairing is an old one. -/
theorem cut_edge {e : ℕ} (he : e ≤ g.top) {q : Pairing} (hq : q ∈ g.cut e) {u v : ℕ × Bool}
    (h : q.Edge u v) : g.Edge u v := by
  unfold cut at hq
  split at hq
  · simp at hq
  · cases hq
    obtain ⟨x, hx, h₁, h₂, h₃⟩ := h
    cases hrev : g.rev <;> simp only [image, hrev, if_true, if_false, top,
      Bool.false_eq_true] at hx h₁ h₂ h₃ he ⊢
    · exact ⟨x, by omega, h₁, by simp [image, hrev, h₂], h₃⟩
    · exact ⟨g.high + g.width - e + x, by omega, by omega,
        by simp only [image, hrev, if_true]; omega, h₃⟩

/-- An old edge is, after folding, an edge of the cut pairing or trivial. -/
theorem fold_edge (hg : g.IsNormal) {e : ℕ} (he : g.high ≤ e) (hetop : e ≤ g.top)
    {u v : ℕ × Bool} (h : g.Edge u v) :
    EqvGen (ListEdge (g.cut e).toList [])
      ((foldTo g e u.1).1, Bool.xor u.2 (foldTo g e u.1).2)
      ((foldTo g e v.1).1, Bool.xor v.2 (foldTo g e v.1).2) := by
  obtain ⟨x, hx, h₁, h₂, h₃⟩ := h
  obtain ⟨i, s⟩ := u
  obtain ⟨j, t⟩ := v
  obtain ⟨hw, hn⟩ := hg
  simp only at h₁ h₂ h₃ ⊢
  subst h₃
  have ht : g.shift = g.high - g.low := rfl
  by_cases hj : j < e
  · have hi : i < e := by
      cases hrev : g.rev <;>
        simp only [image, hrev, if_true, if_false, Bool.false_eq_true, top] at * <;> omega
    simp only [foldTo, hi, hj, if_true, Bool.bne_false]
    refine .rel _ _ (.inl ?_)
    cases hrev : g.rev <;>
      simp only [image, hrev, if_true, if_false, Bool.false_eq_true, top] at hn h₂ hx hetop ⊢
    · refine ⟨⟨g.low, g.high, e - g.high, false, g.odd⟩, ?_, x, ?_, h₁, ?_, rfl⟩
      · simp [cut, hrev]; omega
      · simp only; omega
      · simp only [image]; simp; omega
    · refine ⟨⟨g.low + (g.high + g.width - e), g.high, e - g.high, true, g.odd⟩, ?_,
        x - (g.high + g.width - e), ?_, ?_, ?_, rfl⟩
      · simp [cut, hrev, top]; omega
      · simp only; omega
      · simp only; omega
      · simp only [image, if_true]; omega
  · suffices heq : foldTo g e i = ((foldTo g e j).1, Bool.xor g.odd (foldTo g e j).2) by
      rw [heq]
      cases s <;> cases g.odd <;> cases (foldTo g e j).2 <;> exact .refl _
    cases hrev : g.rev <;>
      simp only [foldTo, image, hrev, if_true, if_false, Bool.false_eq_true, top, hj] at *
    · by_cases hi : i < e
      · have : (j - e) / g.shift = 0 := Nat.div_eq_of_lt (by omega)
        simp only [hi, if_true, this]
        refine Prod.ext ?_ ?_
        · simp only [Nat.zero_add, Nat.one_mul]; omega
        · cases g.odd <;> rfl
      · have : (j - e) / g.shift = (i - e) / g.shift + 1 := by
          rw [← Nat.add_div_right _ (by omega)]
          congr 1
          omega
        simp only [hi, if_false, this]
        refine Prod.ext ?_ ?_
        · simp only [Nat.add_mul, Nat.one_mul]; omega
        · rcases Nat.mod_two_eq_zero_or_one ((i - e) / g.shift) with h | h <;>
            cases g.odd <;> simp [h, Nat.add_mod]
    · have hi : i < e := by omega
      simp only [hi, if_true]
      refine Prod.ext ?_ ?_
      · simp only; omega
      · cases g.odd <;> rfl

end Pairing

end NormalSurfaces.OrbitCount
