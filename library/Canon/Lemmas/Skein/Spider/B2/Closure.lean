/-
Crossings and caps on grown B2 webs.
-/
import Canon.Lemmas.Skein.Spider.B2.Growth

/-!
# Closure of grown webs under crossings and caps

A further crossing on a grown web gives a grown web or a web with a monogon, bigon or triangle;
the same holds for a cap, which is pushed down through the reductions until it straightens a cup.
A join on two chords with a common crossing chord always makes a triangle.

* `Skein.B2.Reduces`: an elliptic picture or a grown web.
* `Skein.B2.Built.isRed_join`: joins on two chords with a common crosser.
* `Skein.B2.Built.cross_closure`, `Skein.B2.Built.cap_closure`: the closure.
-/

namespace Skein.B2

open PlanarWebSignature Strand

/-- The slices have an elliptic picture or are a grown web with at most `n` slices. -/
def Reduces (w : List Strand) (l : Slices) (n : ℕ) : Prop :=
  IsRed [] l ∨ ∃ f l', Built w f l' ∧ SliceIso [] l l' ∧ l'.length ≤ n

/-- The outcome depends on the class only. -/
theorem Reduces.of_iso {w : List Strand} {l l' : Slices} {n : ℕ} (h : Reduces w l' n)
    (hi : SliceIso [] l l') : Reduces w l n := by
  rcases h with h | ⟨f, m, hm, hi', hn⟩
  · exact .inl (h.of_iso hi)
  · exact .inr ⟨f, m, hm, hi.trans hi', hn⟩

/-- A larger bound is weaker. -/
theorem Reduces.mono {w : List Strand} {l : Slices} {n n' : ℕ} (h : Reduces w l n)
    (hn : n ≤ n') : Reduces w l n' := by
  rcases h with h | ⟨f, m, hm, hi, hm'⟩
  · exact .inl h
  · exact .inr ⟨f, m, hm, hi, hm'.trans hn⟩

variable {w : List Strand} {f : ℕ → ℕ} {l : Slices}

/-- A cup on a grown web gives a grown web. -/
theorem Built.cup {u v : List Strand} (h : Built (u ++ v) f l) (c : Strand) :
    Built (u ++ [c, c] ++ v) (ins u.length f) (l ++ [(u.length, .cup c)]) := by
  have hp := Peel.cup (w := u ++ [c, c] ++ v) (c := c) (ins_self u.length f) (by simp)
  rw [delWord_append, del_ins] at hp
  exact .step (h.good.ins c) hp h

/-- A local picture over a part of the word is a picture of the whole web. -/
theorem Built.isRed_local {u a v : List Strand} {o : Slices} {k : ℕ}
    (h : Built (u ++ a ++ v) f l) (hk : u.length = k) (ho : IsRed a o) :
    IsRed [] (l ++ shift k o) :=
  hk ▸ (ho.shift u v).append_left h.runs_eq

namespace Peel

variable {k : ℕ} {w₁ : List Strand} {f₁ : ℕ → ℕ} {q : Slices}

/-- A reduction at a given pair of letters. -/
theorem exists_local (h : Peel w f k w₁ f₁ q) (hg : Good w f) {u v : List Strand} {c : Strand}
    (hw : w = u ++ [c, c] ++ v) (hu : u.length = k) :
    ∃ a q₀, w₁ = u ++ a ++ v ∧ run (S := extendedSignature) a q₀ = some [c, c] ∧
      q = shift k q₀ ∧
      ((a = [] ∧ q₀ = [(0, .cup c)] ∧ f k = k + 1 ∧ f₁ = del k f) ∨
        (a = [c, c] ∧ c = single ∧ q₀ = crossOp 0 ∧ Crosses f k (k + 1) ∧
          f₁ = conjFlip k f)) := by
  obtain ⟨u', v', a, c', q₀, hu', hw', hw₁, hr, hq, hkind⟩ := h.exists_pair hg
  obtain ⟨h₁, rfl⟩ := List.append_inj (hw'.symm.trans hw) (by simp [hu, hu'])
  obtain ⟨rfl, h₂⟩ := List.append_inj h₁ (hu'.trans hu.symm)
  obtain rfl : c' = c := by simpa using h₂
  refine ⟨a, q₀, hw₁, hr, hq, ?_⟩
  cases h with
  | cup hk hc =>
    rcases hkind with ⟨rfl, rfl⟩ | ⟨-, -, rfl⟩
    · exact .inl ⟨rfl, rfl, hk, rfl⟩
    · simp [shift, joinOp] at hq
  | cross hc =>
    rcases hkind with ⟨-, rfl⟩ | ⟨rfl, hs, rfl⟩
    · simp [shift, joinOp] at hq
    · exact .inr ⟨rfl, hs, rfl, hc, rfl⟩

end Peel

/-- A chord crossed by the one at `c` is longer than one step. -/
theorem Good.ne_succ_of_crosses (hg : Good w f) {i c : ℕ} (hc : Crosses f i c) : f i ≠ i + 1 :=
  fun e => (hg.matching.not_crosses_short e c).1 hc

/-- Crossings that a reduction away from both chords keeps. -/
theorem Crosses.conjFlip {k x y : ℕ} (h : Crosses f x y)
    (hx : x ≠ k ∧ x ≠ k + 1 ∧ f x ≠ k ∧ f x ≠ k + 1) :
    Crosses (B2.conjFlip k f) x (flip k y) := by
  have e := crosses_conjFlip (f := f) (k := k) (x := x) (y := y) (by omega) (by omega)
  rw [flip_of_ne hx.1 hx.2.1] at e
  exact e.2 h

/-- Of two chords with a common crosser, the one at the left crosses whatever crosses the right
one next to it. -/
theorem Good.crosses_right (hg : Good w f) {i c : ℕ} (hno : ¬ Crosses f i (i + 1))
    (hca : Crosses f i c) (hcb : Crosses f (i + 1) c) (hb : i + 1 < f (i + 1))
    (hd : Crosses f (i + 1) (i + 2)) : Crosses f i (i + 2) := by
  have hm := hg.matching
  have sw : ∀ {x y}, f x ≠ y → f y ≠ x := fun h e => h (by rw [← e, hm.invol])
  obtain ⟨hi, hcn⟩ := hm.lt_of_crosses hca
  obtain ⟨hi', hn₂⟩ := hm.lt_of_crosses hd
  -- The end of the crosser under the right chord.
  obtain ⟨x, hx, hxa, hxb, hxn⟩ : ∃ x, (i + 1 < x ∧ x < f (i + 1)) ∧ Crosses f i x ∧
      Crosses f (i + 1) x ∧ x < w.length := by
    by_cases hin : i + 1 < c ∧ c < f (i + 1)
    · exact ⟨c, hin, hca, hcb, hcn⟩
    · refine ⟨f c, ?_, hm.crosses_apply_right.2 hca, hm.crosses_apply_right.2 hcb, hm.lt c hcn⟩
      simp only [Crosses, Inside] at hcb
      omega
  clear hca hcb hcn c
  by_cases h₁ : x = i + 2
  · exact h₁ ▸ hxa
  have t := hg.threeFree (i + 1) x (i + 2) hi' hxn hn₂ hxb
  have t' : ¬ Crosses f x (i + 2) := fun e => t e hd
  clear t
  have := hm.invol i; have := hm.invol (i + 1)
  have : f i ≠ i + 1 := hg.ne_succ_of_crosses hxa
  have : f (i + 1) ≠ i := sw this
  have : f i ≠ f (i + 1) := fun e => by have := hm.injective e; omega
  have : f (i + 2) ≠ f i := fun e => by have := hm.injective e; omega
  have : f (i + 2) ≠ f x := fun e => h₁ (hm.injective e).symm
  have : f (i + 2) = i → f i = i + 2 := fun e => (congrArg f e).symm.trans (hm.invol _)
  have : f (i + 2) ≠ f (i + 1) := fun e => by have := hm.injective e; omega
  have : f (i + 2) ≠ i + 1 := sw hd.ne.2.symm
  have hd₂ : f (i + 2) < i + 1 ∨ f (i + 1) < f (i + 2) := by
    have := hd.ne
    simp only [Crosses, Inside] at hd
    omega
  have : f x ≠ f (i + 1) := fun e => hxb.ne.1 (hm.injective e)
  have : f x ≠ i + 1 := sw hxb.ne.2.symm
  have : f x ≠ i := sw hxa.ne.2.symm
  have hx₂ : f x < i + 1 ∨ f (i + 1) < f x := by
    simp only [Crosses, Inside] at hxb
    omega
  have hab : f i < i ∨ f (i + 1) < f i := by
    have := hm.ne i hi
    simp only [Crosses, Inside] at hno
    omega
  simp only [Crosses, Inside] at hxa t' ⊢
  omega

/-- Of two chords with a common crosser, the one at the right crosses whatever crosses the left
one next to it. -/
theorem Good.crosses_left (hg : Good w f) {j c : ℕ} (hno : ¬ Crosses f (j + 1) (j + 1 + 1))
    (hca : Crosses f (j + 1) c) (hcb : Crosses f (j + 1 + 1) c) (hb : f (j + 1) < j + 1)
    (hd : Crosses f j (j + 1)) : Crosses f j (j + 1 + 1) := by
  have hm := hg.matching
  by_cases h₁ : c = j
  · subst h₁
    exact (hm.crosses_comm (hm.lt_of_crosses hcb).1 (hm.lt_of_crosses hcb).2).1 hcb
  obtain ⟨hn₂, hcn⟩ := hm.lt_of_crosses hcb
  obtain ⟨hj, hi⟩ := hm.lt_of_crosses hd
  by_cases h₂ : f c = j
  · subst h₂
    exact hm.crosses_apply_left.2 ((hm.crosses_comm hn₂ hcn).1 hcb)
  have t := hg.threeFree j (j + 1) c hj hi hcn hd hca
  have := hm.ne j hj; have := hm.ne _ hi; have := hm.ne _ hn₂; have := hm.ne c hcn
  have := hm.invol j; have := hm.invol (j + 1); have := hm.invol (j + 1 + 1); have := hm.invol c
  have inj : ∀ {x y}, x ≠ y → f x ≠ f y := fun h e => h (hm.injective e)
  have : f j ≠ f (j + 1) := inj (by omega)
  have : f j ≠ f (j + 1 + 1) := inj (by omega)
  have : f (j + 1) ≠ f (j + 1 + 1) := inj (by omega)
  have : f c ≠ f (j + 1) := inj hca.ne.1
  have : f c ≠ f (j + 1 + 1) := inj hcb.ne.1
  have : f c ≠ f j := inj h₁
  have sw : ∀ {x y}, f x ≠ y → f y ≠ x := fun h e => h (by rw [← e, hm.invol])
  have : f c ≠ j + 1 := sw hca.ne.2.symm
  have : f c ≠ j + 1 + 1 := sw hcb.ne.2.symm
  have : f j ≠ c := sw h₂
  have : f j ≠ j + 1 := hd.ne.2.symm
  have : f (j + 1) ≠ j := sw this
  have : f (j + 1) ≠ j + 1 + 1 := hg.ne_succ_of_crosses hca
  have : f (j + 1 + 1) ≠ j + 1 := sw this
  by_cases h₃ : f j = j + 1 + 1
  · have : f (j + 1 + 1) = j := by rw [← h₃, hm.invol]
    simp only [Crosses, Inside] at hno hd
    omega
  have : f (j + 1 + 1) ≠ j := sw h₃
  simp only [Crosses, Inside] at hd hca hcb hno t ⊢
  omega

/-- A join on two chords with a common crosser is a triangle or hides one. -/
theorem Built.isRed_join {i c : ℕ} (h : Built w f l) (b : Bool)
    (hno : ¬ Crosses f i (i + 1)) (hca : Crosses f i c) (hcb : Crosses f (i + 1) c) :
    IsRed [] (l ++ joinOp (cornerVertex b 0) i) := by
  induction hn : l.length using Nat.strong_induction_on generalizing w f l i c with
  | _ n ih =>
    have hg := h.good
    have hm := hg.matching
    obtain ⟨hi, hcn⟩ := hm.lt_of_crosses hca
    obtain ⟨hi', -⟩ := hm.lt_of_crosses hcb
    obtain ⟨hs, -⟩ := hg.single_of_crosses hca
    obtain ⟨hs', -⟩ := hg.single_of_crosses hcb
    have hab := hg.ne_succ_of_crosses hca
    have hb2 := hg.ne_succ_of_crosses hcb
    have := hm.ne i hi
    have := hm.ne (i + 1) hi'
    have := hm.invol i
    have := hm.invol (i + 1)
    have : f (i + 1) ≠ i := fun e => hab (by have := congrArg f e; rw [hm.invol] at this; omega)
    have : f i ≠ f (i + 1) := fun e => by have := hm.injective e; omega
    -- A reduction apart from the two points.
    have apart : ∀ k, (f k = k + 1 ∨ Crosses f k (k + 1)) → (k + 2 ≤ i ∨ i + 2 ≤ k) →
        (f i ≠ k ∧ f i ≠ k + 1 ∧ f (i + 1) ≠ k ∧ f (i + 1) ≠ k + 1) →
        IsRed [] (l ++ joinOp (cornerVertex b 0) i) := by
      intro k hk hki hne
      obtain ⟨w₁, f₁, q, hp⟩ := hg.exists_peel hk
      obtain ⟨l₁, hl₁, hiso, hlen⟩ := h.exists_iso_of_peel hp
      refine IsRed.of_iso ?_ (hiso.append_right _)
      have hq := hp.length_pos
      obtain ⟨r, hr⟩ : ∃ r, run [single, single] (joinOp (cornerVertex b 0) 0) = some r := by
        cases b
        · exact ⟨_, runs_mergeOp⟩
        · exact ⟨_, runs_crossOp⟩
      obtain ⟨d, hd, hd'⟩ : ∃ d, w[k]? = some d ∧ w[k + 1]? = some d := by
        obtain ⟨u, v, a, d, q₀, rfl, rfl, -⟩ := hp.exists_pair hg
        exact ⟨d, by simp, by simp⟩
      rcases hki with hki | hki
      · obtain ⟨u, m, v, hu, hum, hw⟩ := exists_cut hki hd hd' hs hs'
        subst hu
        obtain ⟨a, q₀, rfl, hrq, rfl, hkind⟩ := hp.exists_local hg
          (v := m ++ [single, single] ++ v) (by simpa using hw) rfl
        obtain rfl : i = u.length + 2 + m.length := hum.symm
        have IH : IsRed [] (l₁ ++ joinOp (cornerVertex b 0) (u.length + a.length + m.length)) := by
          refine ih l₁.length (by omega) (i := u.length + a.length + m.length)
            (c := if a = [] then sink u.length c else flip u.length c) hl₁ ?_ ?_ ?_ rfl
          all_goals
            rcases hkind with ⟨rfl, -, hk', rfl⟩ | ⟨rfl, -, -, hk', rfl⟩
            · have hl : ∀ e, lift u.length (u.length + 0 + m.length + e) =
                  u.length + 2 + m.length + e := fun e => by unfold lift; split_ifs <;> omega
              have hlc : lift u.length (sink u.length c) = c := lift_sink
                (fun e => (hm.not_crosses_short hk' _).2.2.1 (e ▸ hca))
                (fun e => (hm.not_crosses_short hk' _).2.2.2 (e ▸ hca))
              simp only [List.length_nil, if_true, hm.crosses_del hk', hlc]
              have h0 := hl 0
              have h1 := hl 1
              simp only [Nat.add_zero] at h0 h1 ⊢
              simp only [h0, h1, hno, hca, hcb, not_false_eq_true]
            · simp only [List.length_cons, List.length_nil, List.cons_ne_nil, if_false]
              first
              | exact fun e => hno (by
                  have := hm.crosses_of_conjFlip hk' e
                  rwa [flip_of_ne (by omega) (by omega), flip_of_ne (by omega) (by omega)]
                    at this)
              | exact hca.conjFlip (by omega)
              | exact hcb.conjFlip (by omega)
        have e := SliceIso.exchange_apart u m v hrq hr
        simp only [shift_joinOp, Nat.add_zero, List.length_cons, List.length_nil, Nat.zero_add]
          at e
        have e' := e.append_left (p := l₁) (by simpa using hl₁.runs_eq)
        refine IsRed.of_iso (IH.append_right (shift u.length q₀)) ?_
        simpa using e'
      · obtain ⟨u, m, v, hu, hum, hw⟩ := exists_cut hki hs hs' hd hd'
        subst hu
        obtain ⟨a, q₀, rfl, hrq, rfl, hkind⟩ := hp.exists_local hg
          (u := u ++ [single, single] ++ m) hw (by simp; omega)
        obtain rfl : k = u.length + 2 + m.length := hum.symm
        have IH : IsRed [] (l₁ ++ joinOp (cornerVertex b 0) u.length) := by
          refine ih l₁.length (by omega) (i := u.length) (c := if a = [] then
            sink (u.length + 2 + m.length) c else flip (u.length + 2 + m.length) c) hl₁ ?_ ?_ ?_ rfl
          all_goals
            rcases hkind with ⟨rfl, -, hk', rfl⟩ | ⟨rfl, -, -, hk', rfl⟩
            · have hl : ∀ e, e < 2 →
                  lift (u.length + 2 + m.length) (u.length + e) = u.length + e := fun e he => by
                unfold lift; split_ifs <;> omega
              have hlc : lift (u.length + 2 + m.length) (sink (u.length + 2 + m.length) c) = c :=
                lift_sink (fun e => (hm.not_crosses_short hk' _).2.2.1 (e ▸ hca))
                  (fun e => (hm.not_crosses_short hk' _).2.2.2 (e ▸ hca))
              simp only [if_true, hm.crosses_del hk', hlc]
              have h0 := hl 0 (by omega)
              have h1 := hl 1 (by omega)
              simp only [Nat.add_zero] at h0 h1 ⊢
              simp only [h0, h1, hno, hca, hcb, not_false_eq_true]
            · try simp only [List.cons_ne_nil, if_false]
              first
              | exact fun e => hno (by
                  have := hm.crosses_of_conjFlip hk' e
                  rwa [flip_of_ne (by omega) (by omega), flip_of_ne (by omega) (by omega)]
                    at this)
              | exact hca.conjFlip (by omega)
              | exact hcb.conjFlip (by omega)
        have e := SliceIso.exchange_apart u m v hr hrq
        simp only [shift_joinOp, Nat.add_zero, List.length_cons, List.length_nil, Nat.zero_add]
          at e
        have e' := e.symm.append_left (p := l₁) (by simpa using hl₁.runs_eq)
        refine IsRed.of_iso (IH.append_right (shift (u.length + r.length + m.length) q₀)) ?_
        simpa using e'
    by_cases hb : i + 1 < f (i + 1)
    · have hfa : f i < i + 1 ∨ f (i + 1) < f i := by
        simp only [Crosses, Inside] at hno
        omega
      rcases hg.exists_step_inside hb with ⟨k, h₁, h₂, h₃⟩ | hall
      · exact apart k h₃ (by omega) (by omega)
      -- A crossing beside the two points: a triangle.
      have hd := hall (i + 2) (by omega) (by omega)
      obtain ⟨-, hn₂⟩ := hm.lt_of_crosses hd
      have hid : Crosses f i (i + 2) := hg.crosses_right hno hca hcb (by omega) hd
      have hp := Peel.cross (w := w) (f := f) hd
      obtain ⟨l₁, hl₁, hiso, hlen⟩ := h.exists_iso_of_peel hp
      have hid' : Crosses (B2.conjFlip (i + 1) f) i (i + 1) := by
        have e := hid.conjFlip (k := i + 1) (by
          have := hid.ne; omega)
        rwa [show flip (i + 1) (i + 2) = i + 1 from flip_right _] at e
      obtain ⟨l₂, hl₂, hiso₂, -⟩ := hl₁.exists_iso_of_peel (Peel.cross (w := w) hid')
      obtain ⟨hs₂, -⟩ := hg.single_of_crosses hd
      obtain ⟨-, hs₃⟩ := hg.single_of_crosses hd
      obtain ⟨u, v, hu, hw⟩ : ∃ u v, u.length = i ∧ w = u ++ [single, single, single] ++ v := by
        refine ⟨w.take i, w.drop (i + 3), by simp; omega, ?_⟩
        conv_lhs => rw [eq_take_append_pair hs' hs₃, List.take_add_one, hs]
        simp
      subst hw
      refine IsRed.of_iso ?_ ((hiso.trans (hiso₂.append_right _)).append_right _)
      have := hl₂.isRed_local hu (isRed_join_left b)
      simpa [shift_append, shift_joinOp] using this
    · have hfb : f (i + 1) < f i ∧ f i < i := by
        simp only [Crosses, Inside] at hno
        omega
      rcases hg.exists_step_inside (i := f i) (by rw [hm.invol]; omega) with
        ⟨k, h₁, h₂, h₃⟩ | hall
      · rw [hm.invol] at h₂
        exact apart k h₃ (by omega) (by omega)
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [hm.invol] at hall
      have hfa := hg.ne_succ_of_crosses (hm.crosses_apply_left.2 hca)
      rw [hm.invol] at hfa
      have hd := hall j (by omega) (by omega)
      rw [hm.crosses_apply_left] at hd
      obtain ⟨-, hn₂⟩ := hm.lt_of_crosses hd
      have hd' := (hm.crosses_comm (by omega) hn₂).1 hd
      have hid : Crosses f j (j + 1 + 1) := hg.crosses_left hno hca hcb (by omega) hd'
      have hp := Peel.cross (w := w) (f := f) hd'
      obtain ⟨l₁, hl₁, hiso, hlen⟩ := h.exists_iso_of_peel hp
      have hid' : Crosses (B2.conjFlip j f) (j + 1) (j + 1 + 1) := by
        have e := crosses_conjFlip (f := f) (k := j) (x := j) (y := j + 1 + 1)
          (by have := hid.ne; omega) (by have := hid.ne; omega)
        rw [flip_left, flip_of_ne (by omega) (by omega)] at e
        exact e.2 hid
      obtain ⟨l₂, hl₂, hiso₂, -⟩ := hl₁.exists_iso_of_peel (Peel.cross (w := w) hid')
      obtain ⟨-, hs₂⟩ := hg.single_of_crosses hd
      obtain ⟨u, v, hu, hw⟩ : ∃ u v, u.length = j ∧ w = u ++ [single, single, single] ++ v := by
        refine ⟨w.take j, w.drop (j + 3), by simp; omega, ?_⟩
        conv_lhs => rw [eq_take_append_pair hs hs', List.take_add_one, hs₂]
        simp
      subst hw
      refine IsRed.of_iso ?_ ((hiso.trans (hiso₂.append_right _)).append_right _)
      have := hl₂.isRed_local hu (isRed_join_right b)
      simpa [shift_append, shift_joinOp] using this

/-- Crossing two chords at neighbours that neither cross nor have a common crosser. -/
theorem Good.conjFlip_cross (hg : Good w f) {i : ℕ} (hs : w[i]? = some single)
    (hs' : w[i + 1]? = some single) (hk : f i ≠ i + 1) (hno : ¬ Crosses f i (i + 1))
    (hcom : ∀ c, ¬(Crosses f i c ∧ Crosses f (i + 1) c)) :
    Good w (B2.conjFlip i f) ∧ Crosses (B2.conjFlip i f) i (i + 1) := by
  have hm := hg.matching
  obtain ⟨hn, -⟩ := List.getElem?_eq_some_iff.1 hs'
  have hg' := hm.conjFlip hn
  have hnew : Crosses (B2.conjFlip i f) i (i + 1) := (hm.crosses_conjFlip_self hk hn).2 hno
  have hinv : f (i + 1) ≠ i := fun e => hk (by rw [← e, hm.invol, e])
  have hw : ∀ x, w[flip i x]? = w[x]? := fun x => by
    unfold flip; split_ifs with e e'
    · rw [e, hs', hs]
    · rw [e', hs, hs']
    · rfl
  -- A crossing is old or joins the exchanged chords.
  let P : ℕ → ℕ → Prop := fun k x => x = k ∨ f x = k
  have old : ∀ {x y}, Crosses (B2.conjFlip i f) (flip i x) (flip i y) →
      Crosses f x y ∨ (P i x ∧ P (i + 1) y) ∨ (P (i + 1) x ∧ P i y) := fun {x y} h => by
    by_cases h₁ : P i x ∧ P (i + 1) y
    · exact .inr (.inl h₁)
    by_cases h₂ : P (i + 1) x ∧ P i y
    · exact .inr (.inr h₂)
    exact .inl ((crosses_conjFlip h₁ h₂).1 h)
  have single' : ∀ {k x}, w[k]? = some single → P k x → w[x]? = some single := fun {k x} h e => by
    rcases e with rfl | rfl
    · exact h
    · exact (hg.colour x).symm.trans h
  have same : ∀ {k x}, P k x → ∀ z, Crosses f x z → Crosses f k z := fun {k x} e z h => by
    rcases e with rfl | rfl
    · exact h
    · exact hm.crosses_apply_left.2 h
  have disj : ∀ {x}, P i x → P (i + 1) x → False := fun {x} a b => by
    have := hm.invol x
    rcases a with a | a <;> rcases b with b | b
    · omega
    · exact hk (a ▸ b)
    · exact hinv (b ▸ a)
    · omega
  have eqv : ∀ {k x y}, P k x → P k y → y = x ∨ y = f x := fun {k x y} a b => by
    rcases a with a | a <;> rcases b with b | b
    · omega
    · exact .inr (by rw [a, ← b, hm.invol])
    · exact .inr (by omega)
    · exact .inl (hm.injective (b.trans a.symm))
  refine ⟨⟨hg', fun x => ?_, fun x y hx hc => ?_, fun x y z hx hy hz h₁ h₂ h₃ => ?_⟩, hnew⟩
  · rw [B2.conjFlip, hw, hg.colour, hw]
  · rw [← hw] at hx
    rw [← flip_flip i x, ← flip_flip i y] at hc
    rcases old hc with h | ⟨h, -⟩ | ⟨h, -⟩
    · exact hg.double _ _ hx h
    · simp [single' hs h] at hx
    · simp [single' hs' h] at hx
  · rw [← flip_flip i x, ← flip_flip i y] at h₁
    rw [← flip_flip i y, ← flip_flip i z] at h₂
    rw [← flip_flip i x, ← flip_flip i z] at h₃
    generalize flip i x = a at h₁ h₃
    generalize flip i y = b at h₁ h₂
    generalize flip i z = c at h₂ h₃
    have hxn : ∀ {p q}, Crosses f p q → p < w.length ∧ q < w.length := hm.lt_of_crosses
    have comm : ∀ {p q}, Crosses f p q → Crosses f q p := fun h =>
      (hm.crosses_comm (hxn h).1 (hxn h).2).1 h
    have notSame : ∀ {k p q}, P k p → P k q → ¬ Crosses f p q := fun a b h => by
      rcases eqv a b with e | e
      · exact h.ne.1 e
      · exact h.ne.2 e
    have common : ∀ {p q r}, P i p → P (i + 1) q → Crosses f p r → Crosses f q r → False :=
      fun {p q r} a b u v => hcom r ⟨same a _ u, same b _ v⟩
    rcases old h₁ with o₁ | ⟨a₁, b₁⟩ | ⟨a₁, b₁⟩ <;>
      rcases old h₂ with o₂ | ⟨a₂, b₂⟩ | ⟨a₂, b₂⟩ <;>
      rcases old h₃ with o₃ | ⟨a₃, b₃⟩ | ⟨a₃, b₃⟩
    all_goals
      first
      | exact hg.threeFree a b c (hxn o₁).1 (hxn o₁).2 (hxn o₂).2 o₁ o₂ o₃
      | exact common a₁ b₁ o₃ o₂
      | exact common b₁ a₁ o₂ o₃
      | exact common a₂ b₂ (comm o₁) (comm o₃)
      | exact common b₂ a₂ (comm o₃) (comm o₁)
      | exact common a₃ b₃ o₁ (comm o₂)
      | exact common b₃ a₃ (comm o₂) o₁
      | exact disj a₁ a₃
      | exact disj a₃ a₁
      | exact disj b₁ a₂
      | exact disj a₂ b₁
      | exact disj b₂ b₃
      | exact disj b₃ b₂
      | exact notSame a₁ b₂ o₃
      | exact notSame b₁ b₃ o₂
      | exact notSame a₂ a₃ (comm o₁)

/-- A local picture under a reduction is a picture of the whole web. -/
theorem Built.isRed_over {k : ℕ} {w₁ : List Strand} {f₁ : ℕ → ℕ} {q : Slices} (h : Built w f l)
    (hp : Peel w f k w₁ f₁ q) {u v : List Strand} {c : Strand} (hw : w = u ++ [c, c] ++ v)
    (hu : u.length = k) (o : Slices)
    (ho : ∀ a q₀, (a = [] ∧ q₀ = [(0, .cup c)] ∧ f k = k + 1 ∨
      a = [c, c] ∧ c = single ∧ q₀ = crossOp 0 ∧ Crosses f k (k + 1)) → IsRed a (q₀ ++ o)) :
    IsRed [] (l ++ shift k o) := by
  obtain ⟨a, q₀, rfl, hr, rfl, hk⟩ := hp.exists_local h.good hw hu
  obtain ⟨l₁, hl₁, hiso, -⟩ := h.exists_iso_of_peel hp
  refine IsRed.of_iso ?_ (hiso.append_right _)
  rw [List.append_assoc, ← shift_append]
  refine hl₁.isRed_local hu (ho a q₀ ?_)
  rcases hk with ⟨h₁, h₂, h₃, -⟩ | ⟨h₁, h₂, h₃, h₄, -⟩
  · exact .inl ⟨h₁, h₂, h₃⟩
  · exact .inr ⟨h₁, h₂, h₃, h₄⟩

/-- A crossing on a grown web. -/
theorem Built.cross_closure {i : ℕ} (h : Built w f l) (hs : w[i]? = some single)
    (hs' : w[i + 1]? = some single) : Reduces w (l ++ crossOp i) (l.length + 3) := by
  have hg := h.good
  obtain ⟨u, v, hu, hw⟩ : ∃ u v, u.length = i ∧ w = u ++ [single, single] ++ v :=
    ⟨_, _, by simp; have := (List.getElem?_eq_some_iff.1 hs').1; omega,
      eq_take_append_pair hs hs'⟩
  have hi : shift i (crossOp 0) = crossOp i := by simp [shift_joinOp]
  by_cases hk : f i = i + 1
  · obtain ⟨w₁, f₁, q, hp⟩ := hg.exists_peel (k := i) (.inl hk)
    refine .inl (hi ▸ h.isRed_over hp hw hu _ ?_)
    rintro a q₀ (⟨rfl, rfl, -⟩ | ⟨-, -, -, hc⟩)
    · exact isRed_cup_join true
    · exact absurd hk.symm hc.ne.2
  by_cases hc : Crosses f i (i + 1)
  · obtain ⟨w₁, f₁, q, hp⟩ := hg.exists_peel (k := i) (.inr hc)
    refine .inl (hi ▸ h.isRed_over hp hw hu _ ?_)
    rintro a q₀ (⟨-, -, e⟩ | ⟨rfl, -, rfl, -⟩)
    · exact absurd e hk
    · exact isRed_cross_join true
  by_cases hcom : ∃ c, Crosses f i c ∧ Crosses f (i + 1) c
  · obtain ⟨c, h₁, h₂⟩ := hcom
    exact .inl (h.isRed_join true hc h₁ h₂)
  obtain ⟨hg', hnew⟩ := hg.conjFlip_cross hs hs' hk hc (not_exists.1 hcom)
  refine .inr ⟨_, l ++ crossOp i, .step hg' (Peel.cross hnew) ?_, .refl _ _, by simp [joinOp]⟩
  convert h using 2
  funext x
  simp [B2.conjFlip]

/-- Undoing a reduction on a grown web. -/
theorem Built.restore {A B a : List Strand} {d : Strand} {q₀ : Slices}
    (h : Built (A ++ a ++ B) f l)
    (hk : a = [] ∧ q₀ = [(0, .cup d)] ∨ a = [d, d] ∧ d = single ∧ q₀ = crossOp 0) :
    Reduces (A ++ [d, d] ++ B) (l ++ shift A.length q₀) (l.length + q₀.length) := by
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · rw [List.append_nil] at h
    exact .inr ⟨_, _, h.cup d, by simpa [shift] using SliceIso.refl (S := extendedSignature) _ _,
      by simp⟩
  · rw [show shift A.length (crossOp 0) = crossOp A.length by simp [shift_joinOp]]
    exact (h.cross_closure (by simp) (by simp)).mono (by simp [joinOp])

/-- If all reductions of a nonempty matching are at one place, a chord joins the two points
there. -/
theorem Good.eq_succ_of_unique (hg : Good w f) (hn : w ≠ []) {k : ℕ}
    (h : ∀ j, (f j = j + 1 ∨ Crosses f j (j + 1)) → j = k) : f k = k + 1 := by
  have hm := hg.matching
  have h0 : 0 < f 0 := Nat.pos_of_ne_zero (hm.ne 0 (List.length_pos_iff.2 hn))
  obtain ⟨j, hj⟩ : ∃ j, f j = j + 1 ∨ Crosses f j (j + 1) := by
    rcases hg.exists_step_inside h0 with ⟨j, -, -, hj⟩ | hall
    · exact ⟨j, hj⟩
    · refine ⟨0, ?_⟩
      by_cases e : f 0 = 1
      · exact .inl e
      · exact .inr (hall 1 one_pos (by omega))
  obtain rfl := h j hj
  rcases hj with hj | hj
  · exact hj
  obtain ⟨hk, -⟩ := hm.lt_of_crosses hj
  have := hm.ne j hk
  by_contra hne
  by_cases hlt : j < f j
  · rcases hg.exists_step_inside hlt with ⟨k, h₁, -, h₃⟩ | hall
    · have := h k h₃; omega
    · have e := hall (f j - 1) (by omega) (by omega)
      rw [← hm.crosses_apply_left, hm.crosses_comm (hm.lt j hk) (hm.lt_of_crosses e).2] at e
      have := h (f j - 1) (.inr (by rwa [show f j - 1 + 1 = f j by omega]))
      omega
  · rcases hg.exists_step_inside (i := f j) (by rw [hm.invol]; omega) with
      ⟨k, h₁, h₂, h₃⟩ | hall
    · rw [hm.invol] at h₂
      have := h k h₃; omega
    · rw [hm.invol] at hall
      by_cases e : f j + 1 = j
      · exact absurd (h (f j) (.inl (by rw [hm.invol, e]))) (by omega)
      · have := h (f j) (.inr (hall (f j + 1) (by omega) (by omega)))
        omega

/-- A cap on a grown web. -/
theorem Built.cap_closure {u v : List Strand} {c : Strand} {f : ℕ → ℕ} {l : Slices}
    (h : Built (u ++ [c, c] ++ v) f l) :
    Reduces (u ++ v) (l ++ [(u.length, .cap c)]) l.length := by
  induction hn : l.length using Nat.strong_induction_on generalizing u v c f l with | _ n ih => ?_
  induction hu : u.length using Nat.strong_induction_on generalizing u v c f l with | _ k₀ ih' => ?_
  subst hn hu
  have hg := h.good
  have hm := hg.matching
  have hcap : run (S := extendedSignature) [c, c] [(0, .cap c)] = some [] := by
    cases c <;> decide
  have hsc : ∀ k, shift k [(0, Piece.cap c)] = ([(k, .cap c)] : Slices) := fun k => by simp [shift]
  by_cases hfar : ∃ k, (f k = k + 1 ∨ Crosses f k (k + 1)) ∧
      (k + 2 ≤ u.length ∨ u.length + 2 ≤ k)
  · -- A reduction apart from the cap is undone after it.
    obtain ⟨k, hk, hki⟩ := hfar
    obtain ⟨w₁, f₁, q, hp⟩ := hg.exists_peel hk
    obtain ⟨l₁, hl₁, hiso, hlen⟩ := h.exists_iso_of_peel hp
    have hq := hp.length_pos
    obtain ⟨d, hd, hd'⟩ : ∃ d, (u ++ [c, c] ++ v)[k]? = some d ∧
        (u ++ [c, c] ++ v)[k + 1]? = some d := by
      obtain ⟨u', v', a, d, q₀, rfl, e, -⟩ := hp.exists_pair hg
      exact ⟨d, by rw [e]; simp, by rw [e]; simp⟩
    have hu₀ : (u ++ [c, c] ++ v)[u.length]? = some c := by simp
    have hu₁ : (u ++ [c, c] ++ v)[u.length + 1]? = some c := by simp
    have finish : ∀ {A B : List Strand} {a : List Strand} {q₀ l₂ : Slices} {g : ℕ → ℕ},
        Built (A ++ a ++ B) g l₂ → l₂.length ≤ l₁.length →
        (a = [] ∧ q₀ = [(0, .cup d)] ∨ a = [d, d] ∧ d = single ∧ q₀ = crossOp 0) →
        q.length = q₀.length →
        Reduces (A ++ [d, d] ++ B) (l₂ ++ shift A.length q₀) l.length := by
      exact fun hb hle hkind hql => (hb.restore hkind).mono (by omega)
    rcases hki with hki | hki
    · obtain ⟨A, m, B, hA, hm', hw⟩ := exists_cut hki hd hd' hu₀ hu₁
      obtain ⟨e, rfl⟩ := List.append_inj hw (by simp; omega)
      obtain ⟨rfl, -⟩ := List.append_inj e (by simp; omega)
      subst hA
      obtain ⟨a, q₀, rfl, hrq, rfl, hkind⟩ := hp.exists_local hg
        (c := d) (v := m ++ [c, c] ++ v) (by simp) rfl
      have hkind' : a = [] ∧ q₀ = [(0, .cup d)] ∨ a = [d, d] ∧ d = single ∧ q₀ = crossOp 0 :=
        hkind.imp (fun h => ⟨h.1, h.2.1⟩) fun h => ⟨h.1, h.2.1, h.2.2.1⟩
      have e' := (SliceIso.exchange_apart A m v hrq hcap).append_left (p := l₁)
        (by simpa using hl₁.runs_eq)
      rw [hsc, hsc] at e'
      have hl₁' : Built ((A ++ a ++ m) ++ [c, c] ++ v) f₁ l₁ := by simpa using hl₁
      rcases ih _ (by omega) hl₁' rfl with hR | ⟨g, l₂, hb, hi₂, hn₂⟩
      · refine .inl (IsRed.of_iso (hR.append_right (shift A.length q₀)) ?_)
        simpa [List.length_append, Nat.add_assoc, Nat.add_comm m.length 2] using
          (hiso.append_right _).trans (by
            simpa [List.length_append, Nat.add_assoc, Nat.add_comm m.length 2] using e')
      · have hb' : Built (A ++ a ++ (m ++ v)) g l₂ := by simpa using hb
        have := finish hb' hn₂ hkind' (by simp [shift])
        refine ((show Reduces _ (l₂ ++ shift A.length q₀) l.length by simpa using this).of_iso
          (SliceIso.trans ?_ (hi₂.append_right _)))
        simpa [List.length_append, Nat.add_assoc, Nat.add_comm m.length 2] using
          (hiso.append_right _).trans (by
            simpa [List.length_append, Nat.add_assoc, Nat.add_comm m.length 2] using e')
    · obtain ⟨A, m, B, hA, hm', hw⟩ := exists_cut hki hu₀ hu₁ hd hd'
      obtain ⟨rfl, rfl⟩ : A = u ∧ v = m ++ [d, d] ++ B := by
        simp only [List.append_assoc] at hw
        obtain ⟨rfl, e⟩ := List.append_inj hw hA.symm
        exact ⟨rfl, by simpa using e⟩
      obtain ⟨a, q₀, hw₁, hrq, rfl, hkind⟩ := hp.exists_local hg
        (c := d) (u := A ++ [c, c] ++ m) (v := B) (by simp) (by simp; omega)
      subst hw₁
      have hkind' : a = [] ∧ q₀ = [(0, .cup d)] ∨ a = [d, d] ∧ d = single ∧ q₀ = crossOp 0 :=
        hkind.imp (fun h => ⟨h.1, h.2.1⟩) fun h => ⟨h.1, h.2.1, h.2.2.1⟩
      have e' := (SliceIso.exchange_apart A m B hcap hrq).symm.append_left (p := l₁)
        (by simpa using hl₁.runs_eq)
      rw [hsc] at e'
      have hl₁' : Built (A ++ [c, c] ++ (m ++ a ++ B)) f₁ l₁ := by simpa using hl₁
      have hpos : A.length + [c, c].length + m.length = k := by simp; omega
      rw [hpos] at e'
      rcases ih _ (by omega) hl₁' rfl with hR | ⟨g, l₂, hb, hi₂, hn₂⟩
      · refine .inl (IsRed.of_iso (hR.append_right (shift (A.length + m.length) q₀)) ?_)
        simpa [List.length_append] using (hiso.append_right _).trans (by simpa using e')
      · have hb' : Built ((A ++ m) ++ a ++ B) g l₂ := by simpa using hb
        have := finish hb' hn₂ hkind' (by simp [shift])
        refine ((show Reduces _ (l₂ ++ shift (A.length + m.length) q₀) l.length by
          simpa using this).of_iso (SliceIso.trans ?_ (hi₂.append_right _)))
        simpa [List.length_append] using (hiso.append_right _).trans (by simpa using e')
  · -- All reductions meet the cap.
    push Not at hfar
    by_cases h₀ : f u.length = u.length + 1 ∨ Crosses f u.length (u.length + 1)
    · obtain ⟨w₁, f₁, q, hp⟩ := hg.exists_peel h₀
      refine .inl (hsc u.length ▸ h.isRed_over hp rfl rfl _ ?_)
      rintro a q₀ (⟨rfl, rfl, -⟩ | ⟨rfl, rfl, rfl, -⟩)
      · exact isRed_loop c
      · exact isRed_cross_cap
    by_cases h₁ : f (u.length + 1) = u.length + 2
    · have hv := hg.getElem?_apply (show (u ++ [c, c] ++ v)[u.length + 1]? = some c by simp)
      rw [h₁] at hv
      obtain ⟨d, v, rfl⟩ : ∃ d v', v = d :: v' := by
        cases v with
        | nil => simp at hv
        | cons d v' => exact ⟨d, v', rfl⟩
      obtain rfl : d = c := by simpa using hv
      have hp := Peel.cup (w := u ++ [d, d] ++ d :: v) (c := d) h₁ (by simp)
      obtain ⟨l₁, hl₁, hiso, hlen⟩ := h.exists_iso_of_peel hp
      have hw₁ : delWord (u.length + 1) (u ++ [d, d] ++ d :: v) = u ++ [d] ++ v := by
        simpa using delWord_append (u ++ [d]) v d d
      rw [hw₁] at hl₁
      refine .inr ⟨_, l₁, by simpa using hl₁, (hiso.append_right _).trans ?_, by omega⟩
      have z : SliceIso (S := extendedSignature) [d]
          [(1, .cup d), (0, .cap d)] [] :=
        (SliceMove.mk [] [] (IsotopyMove.zigzagRight (S := extendedSignature) d)).iso
      simpa [shift] using (z.shift u v).append_left (p := l₁) (by simpa using hl₁.runs_eq)
    rcases List.eq_nil_or_concat u with rfl | ⟨u, d, rfl⟩
    · refine absurd (hg.eq_succ_of_unique (by simp) (k := 1) fun j hj => ?_) h₁
      have := hfar j hj
      rcases Nat.eq_zero_or_pos j with rfl | hpos
      · exact absurd hj h₀
      · simp at this
        omega
    · rw [List.concat_eq_append] at *
      simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
        at h₀ h₁ hfar ⊢
      have hstep : f u.length = u.length + 1 ∨ Crosses f u.length (u.length + 1) := by
        by_contra hne
        refine h₁ (hg.eq_succ_of_unique (by simp) (k := u.length + 1 + 1) fun j hj => ?_)
        have := hfar j hj
        rcases (show j = u.length ∨ j = u.length + 1 ∨ j = u.length + 1 + 1 by omega)
          with rfl | rfl | rfl
        · exact absurd hj hne
        · exact absurd hj h₀
        · rfl
      rcases hstep with hcup | hcr
      · obtain rfl : d = c := by
          have := hg.getElem?_apply
            (show (u ++ [d] ++ [c, c] ++ v)[u.length]? = some d by simp)
          rw [hcup] at this
          simpa [eq_comm] using this
        have hp := Peel.cup (w := u ++ [d] ++ [d, d] ++ v) (c := d) hcup (by simp)
        obtain ⟨l₁, hl₁, hiso, hlen⟩ := h.exists_iso_of_peel hp
        have hw₁ : delWord u.length (u ++ [d] ++ [d, d] ++ v) = u ++ [d] ++ v := by
          simpa using delWord_append u ([d] ++ v) d d
        rw [hw₁] at hl₁
        refine .inr ⟨_, l₁, hl₁, (hiso.append_right _).trans ?_, by omega⟩
        have z : SliceIso (S := extendedSignature) [d]
            [(0, .cup d), (1, .cap d)] [] :=
          (SliceMove.mk [] [] (IsotopyMove.zigzagLeft (S := extendedSignature) d)).iso
        simpa [shift] using (z.shift u v).append_left (p := l₁) (by simpa using hl₁.runs_eq)
      · obtain ⟨hd, hc⟩ := hg.single_of_crosses hcr
        obtain rfl : d = single := by simpa using hd
        obtain rfl : c = single := by simpa using hc
        obtain ⟨l₁, hl₁, hiso, hlen⟩ := h.exists_iso_of_peel (Peel.cross hcr)
        simp only [joinOp, List.length_cons, List.length_nil] at hlen
        have hw : u ++ [single] ++ [single, single] ++ v =
            u ++ [single, single, single] ++ v := by simp
        have e := (cross_cap.shift u v).append_left (p := l₁) (hw ▸ hl₁.runs_eq)
        simp only [shift_append, shift_joinOp, Nat.add_zero, hsc] at e
        have hi₁ : SliceIso (S := extendedSignature) [] (l ++ [(u.length + 1, .cap single)])
            (l₁ ++ crossOp (u.length + 1) ++ [(u.length, .cap single)]) := by
          refine (hiso.append_right _).trans ?_
          simpa [shift] using e
        rcases hl₁.cross_closure (i := u.length + 1) (by simp)
            (by simp [Nat.add_assoc]) with
          hR | ⟨g, l₂, hb, hi₂, hn₂⟩
        · exact .inl ((hR.append_right _).of_iso hi₁)
        · have : l₂.length ≤ l.length := by omega
          have hb' : Built (u ++ [single, single] ++ ([single] ++ v)) g l₂ := by simpa using hb
          rcases (show Reduces _ (l₂ ++ [(u.length, .cap single)]) l₂.length from
            this.lt_or_eq.elim (fun hlt => ih _ hlt hb' rfl)
              fun heq => heq ▸ ih' u.length (by simp) hb' heq rfl) with
            hR | ⟨g', l₃, hb₃, hi₃, hn₃⟩
          · exact .inl ((hR.of_iso (hi₂.append_right _)).of_iso hi₁)
          · exact .inr ⟨g', l₃, by simpa using hb₃,
              hi₁.trans ((hi₂.append_right _).trans hi₃), by omega⟩

end Skein.B2
