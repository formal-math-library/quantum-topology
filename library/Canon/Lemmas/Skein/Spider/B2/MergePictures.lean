/-
Elliptic pictures under several merges of a grown B2 web.
-/
import Canon.Lemmas.Skein.Spider.B2.Closure

/-!
# Pictures under merges

Merges on a grown web make an elliptic picture when two of them join the same two chords, when two
of them share a chord whose partners cross, and when three of them join three chords in a circle.
Reductions between the merges are removed until one local picture is left.

* `Skein.B2.Built.isRed_merge`: one merge.
* `Skein.B2.Built.isRed_band`: two merges on the same two chords.
* `Skein.B2.Built.isRed_outside`, `Skein.B2.Built.isRed_inside`: two merges and a crossing.
* `Skein.B2.Built.isRed_circle`: three merges.
-/

namespace Skein.B2

open PlanarWebSignature Strand

/-- Two neighbouring single letters. -/
def SinglesAt (w : List Strand) (p : ℕ) : Prop :=
  w[p]? = some single ∧ w[p + 1]? = some single

/-- No chord crosses both chords at `p` and `p + 1`. -/
def NoCommon (f : ℕ → ℕ) (p : ℕ) : Prop :=
  ∀ c, ¬(Crosses f p c ∧ Crosses f (p + 1) c)

/-- The points after a reduction at `k`, and back. -/
structure Moved (f f₁ : ℕ → ℕ) (k : ℕ) (φ ψ : ℕ → ℕ) : Prop where
  back : ∀ x, x ≠ k → x ≠ k + 1 → ψ (φ x) = x
  map : ∀ x, x ≠ k → x ≠ k + 1 → f₁ (φ x) = φ (f x)
  reflect : ∀ a b, Crosses f₁ a b → Crosses f (ψ a) (ψ b)
  push : ∀ x y, Crosses f x y → x ≠ k → x ≠ k + 1 → f x ≠ k → f x ≠ k + 1 →
    Crosses f₁ (φ x) (φ y)

/-- A reduction keeps the absence of common crossers away from it. -/
theorem Moved.noCommon {f f₁ : ℕ → ℕ} {k : ℕ} {φ ψ : ℕ → ℕ} (h : Moved f f₁ k φ ψ) {p : ℕ}
    (hp : NoCommon f p) (hk : p + 2 ≤ k ∨ k + 2 ≤ p) (hφ : φ (p + 1) = φ p + 1) :
    NoCommon f₁ (φ p) := by
  rintro c ⟨h₁, h₂⟩
  have e₁ := h.reflect _ _ h₁
  have e₂ := h.reflect _ _ h₂
  rw [h.back p (by omega) (by omega)] at e₁
  rw [← hφ, h.back (p + 1) (by omega) (by omega)] at e₂
  exact hp _ ⟨e₁, e₂⟩

variable {w : List Strand} {f : ℕ → ℕ} {l : Slices}

/-- One merge on a chord, on crossing chords or on chords with a common crosser. -/
theorem Built.isRed_merge {p : ℕ} (h : Built w f l) (hs : SinglesAt w p)
    (hbad : f p = p + 1 ∨ Crosses f p (p + 1) ∨ ¬ NoCommon f p) :
    IsRed [] (l ++ mergeOp p) := by
  obtain ⟨u, v, hu, hw⟩ : ∃ u v, u.length = p ∧ w = u ++ [single, single] ++ v :=
    ⟨_, _, by simp; have := (List.getElem?_eq_some_iff.1 hs.2).1; omega,
      eq_take_append_pair hs.1 hs.2⟩
  have hp : shift p (mergeOp 0) = mergeOp p := by simp [shift_joinOp]
  by_cases hk : f p = p + 1
  · obtain ⟨w₁, f₁, q, hq⟩ := h.good.exists_peel (k := p) (.inl hk)
    refine hp ▸ h.isRed_over hq hw hu _ ?_
    rintro a q₀ (⟨rfl, rfl, -⟩ | ⟨-, -, -, hc⟩)
    · exact isRed_cup_join false
    · exact absurd hk.symm hc.ne.2
  by_cases hc : Crosses f p (p + 1)
  · obtain ⟨w₁, f₁, q, hq⟩ := h.good.exists_peel (k := p) (.inr hc)
    refine hp ▸ h.isRed_over hq hw hu _ ?_
    rintro a q₀ (⟨-, -, e⟩ | ⟨rfl, -, rfl, -⟩)
    · exact absurd e hk
    · exact isRed_cross_join false
  simp only [NoCommon, not_forall, not_not] at hbad
  obtain ⟨c, h₁, h₂⟩ := (hbad.resolve_left hk).resolve_left hc
  exact h.isRed_join false hc h₁ h₂

/-- A slice list between two merges comes after them. -/
theorem slide_between {u m a n v : List Strand} {c : Strand} {q₀ : Slices}
    (hr : run (S := extendedSignature) a q₀ = some [c, c]) :
    SliceIso (S := extendedSignature) (u ++ [single, single] ++ m ++ a ++ n ++ [single, single]
          ++ v)
      (shift (u.length + 2 + m.length) q₀ ++
        mergeOp (u.length + 2 + m.length + 2 + n.length) ++ mergeOp u.length)
      (mergeOp (u.length + 2 + m.length + a.length + n.length) ++ mergeOp u.length ++
        shift (u.length + 1 + m.length) q₀) := by
  have e₁ := (SliceIso.exchange_apart (u ++ [single, single] ++ m) n v hr
    runs_mergeOp).append_right (mergeOp u.length)
  have hm : run (S := extendedSignature) (u ++ [single, single] ++ m ++ a ++ n ++ [single, single]
        ++ v)
      (mergeOp (u.length + 2 + m.length + a.length + n.length)) =
        some (u ++ [single, single] ++ m ++ a ++ n ++ [double] ++ v) := by
    simpa [shift_joinOp, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      runs_shift runs_mergeOp (u ++ [single, single] ++ m ++ a ++ n) v
  have e₂ := (SliceIso.exchange_apart u m (n ++ [double] ++ v) runs_mergeOp hr).symm.append_left
    (p := mergeOp (u.length + 2 + m.length + a.length + n.length))
    (w := u ++ [single, single] ++ m ++ a ++ n ++ [single, single] ++ v) (by simpa using hm)
  simp only [shift_joinOp, Nat.add_zero, List.length_append, List.length_cons, List.length_nil,
    Nat.zero_add, List.append_assoc, Nat.add_assoc, Nat.reduceAdd] at e₁ e₂ ⊢
  exact e₁.trans e₂

/-- A reduction between two merges is removed. -/
theorem Built.reduce_between {p q k : ℕ} (h : Built w f l) (hp : SinglesAt w p)
    (hq : SinglesAt w q) (hk : f k = k + 1 ∨ Crosses f k (k + 1)) (hpk : p + 2 ≤ k)
    (hkq : k + 2 ≤ q) :
    ∃ w₁ f₁ l₁ φ ψ, Built w₁ f₁ l₁ ∧ l₁.length < l.length ∧ Moved f f₁ k φ ψ ∧
      φ p = p ∧ φ (p + 1) = p + 1 ∧ φ (q + 1) = φ q + 1 ∧ p + 2 ≤ φ q ∧
      SinglesAt w₁ p ∧ SinglesAt w₁ (φ q) ∧
      (IsRed [] (l₁ ++ mergeOp (φ q) ++ mergeOp p) → IsRed [] (l ++ mergeOp q ++ mergeOp p)) ∧
      (∀ o, o + 2 ≤ p → SinglesAt w o → φ o = o ∧ φ (o + 1) = o + 1 ∧ SinglesAt w₁ o ∧
        (IsRed [] (l₁ ++ mergeOp (φ q) ++ mergeOp p ++ mergeOp o) →
          IsRed [] (l ++ mergeOp q ++ mergeOp p ++ mergeOp o))) ∧
      ∀ r, q + 2 ≤ r → SinglesAt w r → φ (r + 1) = φ r + 1 ∧ φ q + 2 ≤ φ r ∧ SinglesAt w₁ (φ r) ∧
        (IsRed [] (l₁ ++ mergeOp (φ r) ++ mergeOp (φ q) ++ mergeOp p) →
          IsRed [] (l ++ mergeOp r ++ mergeOp q ++ mergeOp p)) := by
  have hg := h.good
  have hm := hg.matching
  obtain ⟨w₁, f₁, qs, hs⟩ := hg.exists_peel hk
  obtain ⟨l₁, hl₁, hiso, hlen⟩ := h.exists_iso_of_peel hs
  obtain ⟨c, hc, hc'⟩ : ∃ c, w[k]? = some c ∧ w[k + 1]? = some c := by
    obtain ⟨u, v, a, c, q₀, rfl, rfl, -⟩ := hs.exists_pair hg
    exact ⟨c, by simp, by simp⟩
  obtain ⟨u, m, v', hu, hum, hw⟩ := exists_cut hpk hp.1 hp.2 hc hc'
  subst hu
  obtain rfl : k = u.length + 2 + m.length := hum.symm
  obtain ⟨n, v, hn, rfl⟩ : ∃ n v, u.length + 2 + m.length + 2 + n.length = q ∧
      v' = n ++ [single, single] ++ v := by
    have get : ∀ {x}, w[x]? = some single → u.length + 2 + m.length + 2 ≤ x →
        v'[x - (u.length + 2 + m.length + 2)]? = some single := fun {x} hx hle => by
      rw [hw, List.getElem?_append_right (by simp; omega)] at hx
      rwa [show x - (u ++ [single, single] ++ m ++ [c, c]).length =
        x - (u.length + 2 + m.length + 2) by simp; omega] at hx
    have h₁ := get hq.1 (by omega)
    have h₂ := get hq.2 (by omega)
    rw [show q + 1 - (u.length + 2 + m.length + 2) = q - (u.length + 2 + m.length + 2) + 1 by
      omega] at h₂
    obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.1 h₂
    exact ⟨_, _, by simp; omega, eq_take_append_pair h₁ h₂⟩
  subst hn
  obtain ⟨a, q₀, rfl, hr, rfl, hkind⟩ := hs.exists_local hg (u := u ++ [single, single] ++ m)
    (v := n ++ [single, single] ++ v) (c := c) (by simpa using hw) (by simp; omega)
  have hlt : l₁.length < l.length := by
    have := hs.length_pos
    omega
  obtain ⟨φ, ψ, hφ, hlo, hhi, hw'⟩ : ∃ φ ψ, Moved f f₁ (u.length + 2 + m.length) φ ψ ∧
      (∀ x, x < u.length + 2 + m.length → φ x = x) ∧
      (∀ x, u.length + 2 + m.length + 2 ≤ x → φ x + 2 = x + a.length) ∧
      (∀ x, (x < u.length + 2 + m.length ∨ u.length + 2 + m.length + 2 ≤ x) →
        (u ++ [single, single] ++ m ++ a ++ (n ++ [single, single] ++ v))[φ x]? = w[x]?) := by
    rcases hkind with ⟨rfl, -, hk', rfl⟩ | ⟨rfl, -, -, hk', rfl⟩
    · refine ⟨sink (u.length + 2 + m.length), lift (u.length + 2 + m.length),
        ⟨fun x a b => lift_sink a b, fun x a b => ?_, fun a b e => ?_,
        fun x y e a b _ _ => ?_⟩, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
      · rw [del, lift_sink a b]
      · exact (hm.crosses_del hk' a b).1 e
      · have c₁ : y ≠ u.length + 2 + m.length :=
          fun e' => (hm.not_crosses_short hk' x).2.2.1 (e' ▸ e)
        have c₂ : y ≠ u.length + 2 + m.length + 1 :=
          fun e' => (hm.not_crosses_short hk' x).2.2.2 (e' ▸ e)
        rw [hm.crosses_del hk', lift_sink a b, lift_sink c₁ c₂]
        exact e
      · simp [sink, hx]
      · simp only [sink, List.length_nil, Nat.add_zero]; split_ifs <;> omega
      · have e := getElem?_delWord (w := w) (k := u.length + 2 + m.length)
          (by rw [hw]; simp; omega) (sink (u.length + 2 + m.length) x)
        rw [lift_sink (by omega) (by omega)] at e
        rw [← e, hw]
        congr 1
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          (delWord_append (u ++ [single, single] ++ m) (n ++ [single, single] ++ v) c c).symm
    · refine ⟨flip (u.length + 2 + m.length), flip (u.length + 2 + m.length),
        ⟨fun x _ _ => flip_flip _ _, fun x _ _ => ?_, fun a b e => ?_,
        fun x y e a b a' b' => ?_⟩, fun x hx => flip_of_ne (by omega) (by omega),
        fun x hx => ?_, fun x hx => ?_⟩
      · simp [conjFlip]
      · exact hm.crosses_of_conjFlip hk' e
      · rw [flip_of_ne a b]
        exact e.conjFlip ⟨a, b, a', b'⟩
      · rw [flip_of_ne (by omega) (by omega)]; simp
      · rw [flip_of_ne (by omega) (by omega), hw]
  have single_at : ∀ {x}, SinglesAt w x → (x + 1 < u.length + 2 + m.length ∨
      u.length + 2 + m.length + 2 ≤ x) → φ (x + 1) = φ x + 1 →
      SinglesAt (u ++ [single, single] ++ m ++ a ++ (n ++ [single, single] ++ v)) (φ x) :=
    fun {x} hx hd e => ⟨(hw' x (by omega)).trans hx.1, e ▸ (hw' (x + 1) (by omega)).trans hx.2⟩
  have hq₁ := hhi (u.length + 2 + m.length + 2 + n.length) (by omega)
  have hq₂ := hhi (u.length + 2 + m.length + 2 + n.length + 1) (by omega)
  have e₀ := hlo u.length (by omega)
  have e₁ := hlo (u.length + 1) (by omega)
  have hφq : φ (u.length + 2 + m.length + 2 + n.length) =
      u.length + 2 + m.length + a.length + n.length := by omega
  refine ⟨_, f₁, l₁, φ, ψ, hl₁, hlt, hφ, e₀, e₁, by omega, by omega,
    e₀ ▸ single_at hp (by omega) (by omega), single_at hq (by omega) (by omega), fun hR => ?_,
    fun o ho hos => ⟨hlo o (by omega), hlo (o + 1) (by omega), ?_, fun hR => ?_⟩,
    fun r hqr hrs => ⟨?_, ?_, ?_, fun hR => ?_⟩⟩
  · refine IsRed.of_iso ?_ ((hiso.append_right _).append_right _)
    rw [hφq] at hR
    have e := (slide_between (u := u) (m := m) (n := n) (v := v) hr).append_left (p := l₁)
      (by simpa using hl₁.runs_eq)
    refine IsRed.of_iso (hR.append_right (shift (u.length + 1 + m.length) q₀)) ?_
    simp only [List.append_assoc] at e ⊢
    exact e
  · have := single_at hos (by omega) (by rw [hlo _ (by omega), hlo _ (by omega)])
    rwa [hlo o (by omega)] at this
  · obtain ⟨u₁, u₂, hu₁, rfl⟩ : ∃ u₁ u₂, u₁.length = o ∧ u = u₁ ++ [single, single] ++ u₂ := by
      have get : ∀ {x}, w[x]? = some single → x < u.length → u[x]? = some single :=
        fun {x} hx hle => by
        rwa [hw, List.getElem?_append_left (by simp; omega),
          List.getElem?_append_left (by simp; omega),
          List.getElem?_append_left (by simp; omega), List.getElem?_append_left hle] at hx
      exact ⟨_, _, by simp; omega,
        eq_take_append_pair (get hos.1 (by omega)) (get hos.2 (by omega))⟩
    subst hu₁
    refine IsRed.of_iso ?_ (((hiso.append_right _).append_right _).append_right _)
    rw [hφq] at hR
    have ea := ((slide_between (u := u₁ ++ [single, single] ++ u₂) (m := m) (n := n) (v := v)
      hr).append_right (mergeOp u₁.length)).append_left (p := l₁) (by simpa using hl₁.runs_eq)
    have hrun : run (S := extendedSignature) [] (l₁ ++
        mergeOp ((u₁ ++ [single, single] ++ u₂).length + 2 + m.length + a.length + n.length) ++
          mergeOp (u₁ ++ [single, single] ++ u₂).length) =
        some (u₁ ++ [single, single] ++ (u₂ ++ [double] ++ m) ++ a ++ (n ++ [double] ++ v)) := by
      rw [runs_append (S := extendedSignature), runs_append (S := extendedSignature), hl₁.runs_eq]
      have h₁ := runs_shift runs_mergeOp (u₁ ++ [single, single] ++ u₂ ++ [single, single] ++ m ++
        a ++ n) v
      have h₂ := runs_shift runs_mergeOp (u₁ ++ [single, single] ++ u₂)
          (m ++ a ++ n ++ [double] ++ v)
      simp [shift_joinOp, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] at h₁ h₂ ⊢
      simp [h₁, h₂]
    have eb := (SliceIso.exchange_apart u₁ (u₂ ++ [double] ++ m) (n ++ [double] ++ v) runs_mergeOp
      hr).symm.append_left hrun
    refine IsRed.of_iso (hR.append_right
        (shift (u₁.length + 1 + (u₂ ++ [double] ++ m).length) q₀)) ?_
    simp only [List.append_assoc, List.length_append, List.length_cons, List.length_nil,
      Nat.zero_add, shift_joinOp, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] at ea eb ⊢
    exact ea.trans eb
  · have := hhi r (by omega); have := hhi (r + 1) (by omega); omega
  · have := hhi r (by omega); omega
  · have := hhi r (by omega); have := hhi (r + 1) (by omega)
    exact single_at hrs (by omega) (by omega)
  · have hr₁ := hhi r (by omega)
    obtain ⟨g, v₂, hg', hv⟩ : ∃ g v₂, u.length + 2 + m.length + 2 + n.length + 2 + g.length = r ∧
        v = g ++ [single, single] ++ v₂ := by
      have get : ∀ {x}, w[x]? = some single → r ≤ x →
          v[x - (u.length + 2 + m.length + 2 + n.length + 2)]? = some single :=
        fun {x} hx hle => by
        rw [hw, ← List.append_assoc, List.getElem?_append_right (by simp; omega)] at hx
        rwa [show x - (u ++ [single, single] ++ m ++ [c, c] ++ (n ++ [single, single])).length =
          x - (u.length + 2 + m.length + 2 + n.length + 2) by simp; omega] at hx
      have h₁ := get hrs.1 le_rfl
      have h₂ := get hrs.2 (by omega)
      rw [show r + 1 - (u.length + 2 + m.length + 2 + n.length + 2) =
        r - (u.length + 2 + m.length + 2 + n.length + 2) + 1 by omega] at h₂
      obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.1 h₂
      exact ⟨_, _, by simp; omega, eq_take_append_pair h₁ h₂⟩
    subst hv
    refine IsRed.of_iso ?_ (((hiso.append_right _).append_right _).append_right _)
    rw [hφq, show φ r = u.length + 2 + m.length + a.length + (n ++ [single, single] ++ g).length by
      simp; omega] at hR
    have e₁' := ((SliceIso.exchange_apart (u ++ [single, single] ++ m)
      (n ++ [single, single] ++ g) v₂ hr runs_mergeOp).append_right
        (mergeOp (u.length + 2 + m.length + 2 + n.length) ++ mergeOp u.length)).append_left
            (p := l₁)
      (by simpa using hl₁.runs_eq)
    have hrun : run (S := extendedSignature) [] (l₁ ++
        mergeOp (u.length + 2 + m.length + a.length + (n ++ [single, single] ++ g).length)) =
          some (u ++ [single, single] ++ m ++ a ++ n ++ [single, single] ++
              (g ++ [double] ++ v₂)) := by
      rw [runs_append (S := extendedSignature), hl₁.runs_eq]
      simpa [shift_joinOp, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        runs_shift runs_mergeOp
          (u ++ [single, single] ++ m ++ a ++ n ++ [single, single] ++ g) v₂
    have e₂' := (slide_between (u := u) (m := m) (n := n) (v := g ++ [double] ++ v₂) hr).append_left
      hrun
    refine IsRed.of_iso (hR.append_right (shift (u.length + 1 + m.length) q₀)) ?_
    rw [show r = u.length + 2 + m.length + 2 + (n ++ [single, single] ++ g).length by simp; omega]
    simp only [List.append_assoc, List.length_append, List.length_cons, List.length_nil,
      Nat.zero_add, shift_joinOp, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] at e₁' e₂' ⊢
    exact e₁'.trans e₂'

/-- The gap between two merges on the same two chords. -/
theorem Built.isRed_band {p q : ℕ} (h : Built w f l) (hp : SinglesAt w p) (hq : SinglesAt w q)
    (hpq : p + 2 ≤ q) (hf : f (p + 1) = q) (hf' : f p = q + 1) (hcom : NoCommon f p) :
    IsRed [] (l ++ mergeOp q ++ mergeOp p) := by
  induction hn : l.length using Nat.strong_induction_on generalizing w f l p q with | _ n ih => ?_
  subst hn
  have hg := h.good
  have hm := hg.matching
  rcases Nat.eq_or_lt_of_le hpq with rfl | hlt
  · have hn := (List.getElem?_eq_some_iff.1 hq.2).1
    obtain ⟨l₁, hl₁, hiso, -⟩ := h.exists_iso_of_peel (Peel.cup (k := p + 1) hf hp.2)
    have h0 : del (p + 1) f p = p + 1 := by
      simp only [del, lift, if_pos (show p < p + 1 by omega), hf', sink]
      split_ifs <;> omega
    have hw0 : (delWord (p + 1) w)[p]? = some single := by
      rw [getElem?_delWord (by omega), lift, if_pos (by omega)]; exact hp.1
    obtain ⟨l₂, hl₂, hiso₂, -⟩ := hl₁.exists_iso_of_peel (Peel.cup h0 hw0)
    refine IsRed.of_iso ?_
      (((hiso.trans (hiso₂.append_right _)).append_right _).append_right _)
    have h' : Built ((delWord (p + 1) w).take p ++ [] ++ (delWord (p + 1) w).drop (p + 2))
        (del p (del (p + 1) f)) l₂ := by simpa [delWord] using hl₂
    have := h'.isRed_local (k := p)
        (by simp [length_delWord (show p + 1 + 1 < w.length by omega)]; omega)
      isRed_merge_merge
    simpa [shift, joinOp, Nat.add_assoc] using this
  · obtain ⟨k, h₁, h₂, h₃⟩ : ∃ k, p + 1 < k ∧ k + 1 < q ∧ (f k = k + 1 ∨ Crosses f k (k + 1)) := by
      rcases hg.exists_step_inside (i := p + 1) (by omega) with h' | hall
      · rwa [hf] at h'
      exfalso
      have hx := hall (p + 2) (by omega) (by omega)
      obtain ⟨-, hn⟩ := hm.lt_of_crosses hx
      have t := hcom (p + 2)
      have := hm.ne _ hn
      have := hm.invol (p + 2)
      have : f (p + 2) ≠ q + 1 := fun e => by have := hm.injective (e.trans hf'.symm); omega
      have : f (p + 2) ≠ p + 1 := fun e => by have := congrArg f e; rw [hm.invol, hf] at this; omega
      have : f (p + 2) ≠ q := fun e => by have := hm.injective (e.trans hf.symm); omega
      have : f (p + 2) ≠ p := fun e => by have := congrArg f e; rw [hm.invol, hf'] at this; omega
      simp only [Crosses, Inside, hf, hf'] at hx t
      omega
    obtain ⟨w₁, f₁, l₁, φ, ψ, hl₁, hlt', hM, e₀, e₁, e₂, e₃, hp₁, hq₁, hred, -, -⟩ :=
      h.reduce_between hp hq h₃ (by omega) (by omega)
    have a := hM.map p (by omega) (by omega)
    have b := hM.map (p + 1) (by omega) (by omega)
    rw [e₀, hf', e₂] at a
    rw [e₁, hf] at b
    refine hred (ih _ hlt' hl₁ hp₁ hq₁ e₃ b a ?_ rfl)
    simpa [e₀] using hM.noCommon hcom (.inl (by omega)) (by omega)

/-- Two merges of a chord between chords that cross above it. -/
theorem Built.isRed_outside {p q : ℕ} (h : Built w f l) (hp : SinglesAt w p) (hq : SinglesAt w q)
    (hpq : p + 2 ≤ q) (hf : f (p + 1) = q) (hc : Crosses f p (q + 1))
    (hno : ¬ Crosses f p (p + 1)) (hno' : ¬ Crosses f q (q + 1)) (hcom : NoCommon f p)
    (hcom' : NoCommon f q) : IsRed [] (l ++ mergeOp q ++ mergeOp p) := by
  induction hn : l.length using Nat.strong_induction_on generalizing w f l p q with | _ n ih => ?_
  subst hn
  have hg := h.good
  have hm := hg.matching
  rcases Nat.eq_or_lt_of_le hpq with rfl | hlt
  · have hn := (List.getElem?_eq_some_iff.1 hq.2).1
    obtain ⟨l₁, hl₁, hiso, -⟩ := h.exists_iso_of_peel (Peel.cup (k := p + 1) hf hp.2)
    have hc₁ : Crosses (del (p + 1) f) p (p + 1) := by
      rw [hm.crosses_del hf]
      simpa [lift] using hc
    obtain ⟨l₂, hl₂, hiso₂, -⟩ := hl₁.exists_iso_of_peel (Peel.cross hc₁)
    refine IsRed.of_iso ?_
      (((hiso.trans (hiso₂.append_right _)).append_right _).append_right _)
    obtain ⟨hs, hs'⟩ := hl₁.good.single_of_crosses hc₁
    have h' : Built ((delWord (p + 1) w).take p ++ [single, single] ++
        (delWord (p + 1) w).drop (p + 2)) (conjFlip p (del (p + 1) f)) l₂ :=
      eq_take_append_pair hs hs' ▸ hl₂
    have := h'.isRed_local (k := p)
      (by simp [length_delWord (show p + 1 + 1 < w.length by omega)]; omega) isRed_merges_outside
    simpa [shift, joinOp, Nat.add_assoc] using this
  · obtain ⟨k, h₁, h₂, h₃⟩ : ∃ k, p + 1 < k ∧ k + 1 < q ∧ (f k = k + 1 ∨ Crosses f k (k + 1)) := by
      rcases hg.exists_step_inside (i := p + 1) (by omega) with h' | hall
      · rwa [hf] at h'
      exfalso
      have hx := hall (p + 2) (by omega) (by omega)
      obtain ⟨-, hn⟩ := hm.lt_of_crosses hx
      obtain ⟨hpn, hqn⟩ := hm.lt_of_crosses hc
      have hf₂ : f q = p + 1 := by rw [← hf, hm.invol]
      have t₁ : ¬ Crosses f p (p + 2) := fun e => hcom (p + 2) ⟨e, hx⟩
      have t₂ : ¬ Crosses f (q + 1) (p + 2) := fun e =>
        hcom' (p + 2) ⟨by rw [← hf, hm.crosses_apply_left]; exact hx, e⟩
      have := hm.ne _ hn
      have := hm.invol p; have := hm.invol (q + 1); have := hm.invol (p + 2)
      have inj : ∀ {x y}, x ≠ y → f x ≠ f y := fun h e => h (hm.injective e)
      have : f p ≠ f (q + 1) := inj (by omega)
      have : f (p + 2) ≠ f p := inj (by omega)
      have : f (p + 2) ≠ f (q + 1) := inj (by omega)
      have sw : ∀ {x y}, f x ≠ y → f y ≠ x := fun h e => h (by rw [← e, hm.invol])
      have : f p ≠ p + 1 := sw (by rw [hf]; omega)
      have : f p ≠ q := sw (by rw [hf₂]; omega)
      have : f (q + 1) ≠ p + 1 := sw (by rw [hf]; omega)
      have : f (q + 1) ≠ q := sw (by rw [hf₂]; omega)
      have hz : f (p + 2) < p + 1 ∨ q < f (p + 2) := by
        have : f (p + 2) ≠ p + 1 := sw (by rw [hf]; omega)
        have : f (p + 2) ≠ q := sw (by rw [hf₂]; omega)
        simp only [Crosses, Inside, hf] at hx
        omega
      have hfa : f p < p + 1 ∨ q < f p := by
        simp only [Crosses, Inside, hf] at hno
        omega
      have hfd : f (q + 1) < p + 1 ∨ q < f (q + 1) := by
        simp only [Crosses, Inside, hf₂] at hno'
        omega
      clear inj sw hx hno hno'
      have : f (p + 2) = p → f p = p + 2 := fun e => (congrArg f e).symm.trans (hm.invol _)
      have : f (p + 2) = q + 1 → f (q + 1) = p + 2 := fun e =>
        (congrArg f e).symm.trans (hm.invol _)
      simp only [Crosses, Inside] at hc t₁ t₂
      omega
    obtain ⟨w₁, f₁, l₁, φ, ψ, hl₁, hlt', hM, e₀, e₁, e₂, e₃, hp₁, hq₁, hred, -, -⟩ :=
      h.reduce_between hp hq h₃ (by omega) (by omega)
    have b := hM.map (p + 1) (by omega) (by omega)
    rw [e₁, hf] at b
    have hc₁ := hM.push p (q + 1) hc (by omega) (by omega) ?_ ?_
    · rw [e₀, e₂] at hc₁
      refine hred (ih _ hlt' hl₁ hp₁ hq₁ e₃ b hc₁ (fun e => hno ?_) (fun e => hno' ?_) ?_
        (hM.noCommon hcom' (.inr (by omega)) e₂) rfl)
      · have := hM.reflect _ _ e
        rwa [show ψ p = p by simpa [e₀] using hM.back p (by omega) (by omega),
          show ψ (p + 1) = p + 1 by simpa [e₁] using hM.back (p + 1) (by omega) (by omega)] at this
      · have := hM.reflect _ _ e
        rwa [← e₂, hM.back (q + 1) (by omega) (by omega), hM.back q (by omega) (by omega)]
          at this
      · simpa [e₀] using hM.noCommon hcom (.inl (by omega)) (by omega)
    all_goals
      intro e
      have := hm.invol p
      have : f p ≠ q := fun e' => by
        have := congrArg f e'; rw [hm.invol, ← hf, hm.invol] at this; omega
      simp only [Crosses, Inside, hf] at hno
      omega

/-- Between two merges under one chord only the two crossing chords end, if all chords under each
of them cross it. -/
theorem Good.eq_of_inside (hg : Good w f) {p q : ℕ} (hf : f p = q + 1) (hf₂ : f (q + 1) = p)
    (hc : Crosses f (p + 1) q) (ha : p + 1 < f q) (hd : f (p + 1) < q) (hda : f q < f (p + 1))
    (hcom : NoCommon f p) (hcom' : NoCommon f q)
    (halla : ∀ x, p + 1 < x → x < f (p + 1) → Crosses f (p + 1) x)
    (halld : ∀ x, f q < x → x < f (f q) → Crosses f (f q) x) {x : ℕ} (h₁ : p + 1 < x)
    (h₂ : x < q) : x = f q ∨ x = f (p + 1) := by
  have hm := hg.matching
  obtain ⟨hpn, hqn⟩ := hm.lt_of_crosses hc
  have := hm.invol (p + 1); have := hm.invol q
  have inj : ∀ {x y}, x ≠ y → f x ≠ f y := fun h e => h (hm.injective e)
  have sw : ∀ {x y}, f x ≠ y → f y ≠ x := fun h e => h (by rw [← e, hm.invol])
  by_contra hne
  push Not at hne
  obtain ⟨hne₁, hne₂⟩ := hne
  have hxn : x < w.length := by omega
  have := hm.ne x hxn; have := hm.invol x
  have : f x ≠ f (p + 1) := inj (by omega)
  have : f x ≠ f q := inj (by omega)
  have : f x ≠ p + 1 := sw hne₂.symm
  have : f x ≠ q := sw hne₁.symm
  have : f x ≠ p := sw (by rw [hf]; omega)
  have : f x ≠ q + 1 := sw (by rw [hf₂]; omega)
  have hb : ¬ Crosses f (p + 1) x → ¬ Crosses f q x → False := fun h₃ h₄ => by
    rcases Nat.lt_or_ge x (f (p + 1)) with hx | hx
    · exact h₃ (halla x h₁ hx)
    · have := halld x (by omega) (by rw [hm.invol]; omega)
      rw [hm.crosses_apply_left] at this
      exact h₄ this
  by_cases hxa : Crosses f (p + 1) x
  · have t₁ : ¬ Crosses f p x := fun e => hcom x ⟨e, hxa⟩
    have t₂ : ¬ Crosses f q x := fun e => hg.threeFree (p + 1) q x hpn hqn hxn hc e hxa
    have hlt : x < f q ∨ f q < x := by omega
    rcases hlt with hlt | hlt
    · have := hxa.ne
      simp only [Crosses, Inside] at hxa t₁ t₂
      simp only [hf] at t₁
      omega
    · have := halld x hlt (by rw [hm.invol]; omega)
      rw [hm.crosses_apply_left] at this
      exact t₂ this
  · by_cases hxd : Crosses f q x
    · have t₁ : ¬ Crosses f (q + 1) x := fun e => hcom' x ⟨hxd, e⟩
      have hlt : f (p + 1) ≤ x := not_lt.1 fun e => hxa (halla x h₁ e)
      simp only [Crosses, Inside] at hxd hxa t₁
      simp only [hf₂] at t₁
      omega
    · exact hb hxa hxd

/-- Six points under two merges with two chords crossed below a third. -/
theorem Built.isRed_six {p : ℕ} (h : Built w f l) (hp : SinglesAt w p) (hq : SinglesAt w (p + 4))
    (hf : f p = p + 4 + 1) (hfp : f (p + 1) = p + 3) (hfq : f (p + 4) = p + 2) :
    IsRed [] (l ++ mergeOp (p + 4) ++ mergeOp p) := by
  have hg := h.good
  have hm := hg.matching
  have hcr : Crosses f (p + 2) (p + 2 + 1) := by
    have : f (p + 2) = p + 4 := by rw [← hfq, hm.invol]
    have : f (p + 3) = p + 1 := by rw [← hfp, hm.invol]
    simp only [Crosses, Inside, Nat.add_assoc, Nat.reduceAdd, *]
    omega
  obtain ⟨l₁, hl₁, hiso, -⟩ := h.exists_iso_of_peel (Peel.cross hcr)
  have a₁ : conjFlip (p + 2) f (p + 3) = p + 4 := by
    rw [conjFlip, show flip (p + 2) (p + 3) = p + 2 from flip_right _,
      show f (p + 2) = p + 4 by rw [← hfq, hm.invol], flip_of_ne (by omega) (by omega)]
  have a₂ : conjFlip (p + 2) f (p + 1) = p + 2 := by
    rw [conjFlip, flip_of_ne (x := p + 1) (by omega) (by omega), hfp]
    exact flip_right (p + 2)
  have a₃ : conjFlip (p + 2) f p = p + 5 := by
    rw [conjFlip, flip_of_ne (x := p) (by omega) (by omega), hf, flip_of_ne (by omega) (by omega)]
  have hn := (List.getElem?_eq_some_iff.1 hq.2).1
  obtain ⟨-, hs₃⟩ := hg.single_of_crosses hcr
  obtain ⟨l₂, hl₂, hiso₂, -⟩ := hl₁.exists_iso_of_peel (Peel.cup (k := p + 3) a₁ hs₃)
  have b₂ : del (p + 3) (conjFlip (p + 2) f) (p + 1) = p + 2 := by
    simp only [del, lift, if_pos (show p + 1 < p + 3 by omega), a₂, sink,
      if_pos (show p + 2 < p + 3 by omega)]
  have hw₂ : (delWord (p + 3) w)[p + 1]? = some single := by
    rw [getElem?_delWord (by omega), lift, if_pos (by omega)]; exact hp.2
  obtain ⟨l₃, hl₃, hiso₃, -⟩ := hl₂.exists_iso_of_peel (Peel.cup b₂ hw₂)
  have b₃ : del (p + 1) (del (p + 3) (conjFlip (p + 2) f)) p = p + 1 := by
    simp only [del, lift, if_pos (show p < p + 1 by omega), if_pos (show p < p + 3 by omega), a₃,
      sink]
    split_ifs <;> omega
  have hw₃ : (delWord (p + 1) (delWord (p + 3) w))[p]? = some single := by
    rw [getElem?_delWord (by rw [length_delWord (by omega)]; omega), lift, if_pos (by omega),
      getElem?_delWord (by omega), lift, if_pos (by omega)]
    exact hp.1
  obtain ⟨l₄, hl₄, hiso₄, -⟩ := hl₃.exists_iso_of_peel (Peel.cup b₃ hw₃)
  refine IsRed.of_iso ?_ (((hiso.trans ((hiso₂.trans ((hiso₃.trans
    (hiso₄.append_right _)).append_right _)).append_right _)).append_right _).append_right _)
  generalize hW : delWord (p + 1) (delWord (p + 3) w) = W at hl₄
  have hWl : p + 1 < W.length := by
    rw [← hW, length_delWord (by rw [length_delWord (by omega)]; omega),
      length_delWord (by omega)]
    omega
  have h' : Built (W.take p ++ [] ++ W.drop (p + 2))
      (del p (del (p + 1) (del (p + 3) (conjFlip (p + 2) f)))) l₄ := by
    simpa [delWord] using hl₄
  have := h'.isRed_local (k := p) (by simp; omega) isRed_merges_inside
  simpa [shift, joinOp, Nat.add_assoc] using this

/-- A chord above two merges whose other chords cross under it. -/
theorem Built.isRed_inside {p q : ℕ} (h : Built w f l) (hp : SinglesAt w p) (hq : SinglesAt w q)
    (hpq : p + 2 ≤ q) (hf : f p = q + 1) (hc : Crosses f (p + 1) q)
    (hno : ¬ Crosses f p (p + 1)) (hno' : ¬ Crosses f q (q + 1)) (hcom : NoCommon f p)
    (hcom' : NoCommon f q) : IsRed [] (l ++ mergeOp q ++ mergeOp p) := by
  induction hn : l.length using Nat.strong_induction_on generalizing w f l p q with | _ n ih => ?_
  subst hn
  have hg := h.good
  have hm := hg.matching
  have hf₂ : f (q + 1) = p := by rw [← hf, hm.invol]
  obtain ⟨hpn, hqn⟩ := hm.lt_of_crosses hc
  have := hm.ne _ hpn; have := hm.ne _ hqn
  have := hm.invol (p + 1); have := hm.invol q
  have inj : ∀ {x y}, x ≠ y → f x ≠ f y := fun h e => h (hm.injective e)
  have sw : ∀ {x y}, f x ≠ y → f y ≠ x := fun h e => h (by rw [← e, hm.invol])
  have : f (p + 1) ≠ f q := inj (by omega)
  have : f (p + 1) ≠ p := sw (by rw [hf]; omega)
  have : f (p + 1) ≠ q + 1 := sw (by rw [hf₂]; omega)
  have : f q ≠ p := sw (by rw [hf]; omega)
  have : f q ≠ q + 1 := sw (by rw [hf₂]; omega)
  have : f (p + 1) ≠ q := hc.ne.2.symm
  have : f q ≠ p + 1 := sw this
  obtain ⟨ha, hd, hda⟩ : p + 1 < f q ∧ f (p + 1) < q ∧ f q < f (p + 1) := by
    simp only [Crosses, Inside, hf, hf₂] at hc hno hno'
    omega
  have move : ∀ k, (f k = k + 1 ∨ Crosses f k (k + 1)) → p + 1 < k → k + 1 < q →
      (f (p + 1) ≠ k ∧ f (p + 1) ≠ k + 1 ∨ f q ≠ k ∧ f q ≠ k + 1) →
          IsRed [] (l ++ mergeOp q ++ mergeOp p) := by
    intro k h₃ h₁ h₂ hne
    obtain ⟨w₁, f₁, l₁, φ, ψ, hl₁, hlt', hM, e₀, e₁, e₂, e₃, hp₁, hq₁, hred, -, -⟩ :=
      h.reduce_between hp hq h₃ (by omega) (by omega)
    have a := hM.map p (by omega) (by omega)
    rw [e₀, hf, e₂] at a
    have hc₁ : Crosses f₁ (p + 1) (φ q) := by
      rcases hne with hne | hne
      · have := hM.push (p + 1) q hc (by omega) (by omega) hne.1 hne.2
        rwa [e₁] at this
      · have := hM.push q (p + 1) ((hm.crosses_comm hpn hqn).1 hc) (by omega) (by omega) hne.1 hne.2
        rw [e₁] at this
        obtain ⟨h₄, h₅⟩ := hl₁.good.matching.lt_of_crosses this
        exact (hl₁.good.matching.crosses_comm h₄ h₅).1 this
    refine hred (ih _ hlt' hl₁ hp₁ hq₁ e₃ a hc₁ (fun e => ?_) (fun e => ?_) ?_
      (hM.noCommon hcom' (.inr (by omega)) e₂) rfl)
    · have := hM.reflect _ _ e
      rw [show ψ p = p by simpa [e₀] using hM.back p (by omega) (by omega),
        show ψ (p + 1) = p + 1 by simpa [e₁] using hM.back (p + 1) (by omega) (by omega)] at this
      exact hno this
    · have := hM.reflect _ _ e
      rw [← e₂, hM.back (q + 1) (by omega) (by omega), hM.back q (by omega) (by omega)] at this
      exact hno' this
    · simpa [e₀] using hM.noCommon hcom (.inl (by omega)) (by omega)
  rcases hg.exists_step_inside (i := p + 1) (by omega) with ⟨k, h₁, h₂, h₃⟩ | halla
  · exact move k h₃ h₁ (by omega) (.inl (by omega))
  rcases hg.exists_step_inside (i := f q) (by rw [hm.invol]; omega) with
    ⟨k, h₁, h₂, h₃⟩ | halld
  · rw [hm.invol] at h₂
    exact move k h₃ (by omega) h₂ (.inr (by omega))
  have only : ∀ x, p + 1 < x → x < q → x = f q ∨ x = f (p + 1) := fun x =>
    hg.eq_of_inside hf hf₂ hc ha hd hda hcom hcom' halla halld
  have hfq : f q = p + 2 := by rcases only (p + 2) (by omega) (by omega) <;> omega
  have hfp : f (p + 1) = p + 3 := by
    rcases only (p + 3) (by omega) (by omega) with e | e <;> omega
  obtain rfl : q = p + 4 := by
    by_contra hne
    rcases only (p + 4) (by omega) (by omega) with e | e <;> omega
  exact h.isRed_six hp hq hf hfp hfq

/-- Three merges that join three chords in a circle. -/
theorem Built.isRed_circle {p q r : ℕ} (h : Built w f l) (hp : SinglesAt w p) (hq : SinglesAt w q)
    (hr : SinglesAt w r) (hpq : p + 2 ≤ q) (hqr : q + 2 ≤ r) (h₁ : f (p + 1) = q)
    (h₂ : f (q + 1) = r) (h₃ : f p = r + 1) (hcom : NoCommon f p) (hcom' : NoCommon f q)
    (hcom'' : NoCommon f r) : IsRed [] (l ++ mergeOp r ++ mergeOp q ++ mergeOp p) := by
  induction hn : l.length using Nat.strong_induction_on generalizing w f l p q r with | _ n ih => ?_
  subst hn
  have hg := h.good
  have hm := hg.matching
  have hn := (List.getElem?_eq_some_iff.1 hr.2).1
  have g₁ : f q = p + 1 := by rw [← h₁, hm.invol]
  have g₂ : f r = q + 1 := by rw [← h₂, hm.invol]
  have g₃ : f (r + 1) = p := by rw [← h₃, hm.invol]
  have cases' : (∃ k, p + 1 < k ∧ k + 1 < q ∧ (f k = k + 1 ∨ Crosses f k (k + 1))) ∨
      (∃ k, q + 1 < k ∧ k + 1 < r ∧ (f k = k + 1 ∨ Crosses f k (k + 1))) ∨
        (q = p + 2 ∧ r = q + 2) := by
    by_contra hno
    push Not at hno
    obtain ⟨n₁, n₂, n₃⟩ := hno
    have bad : ∀ x, x ≠ q → x ≠ q + 1 → p + 1 < x → x < r →
        (x < q ∧ Crosses f (p + 1) x ∨ q + 1 < x ∧ Crosses f (q + 1) x) → False := by
      intro x c d a b hx
      have hxn : x < w.length := by omega
      have := hm.ne x hxn; have := hm.invol x
      have sw : ∀ {y z}, f y = z → f x = y → x = z := fun e e' => by rw [← e, ← e', hm.invol]
      have : f x ≠ p + 1 := fun e => c (sw h₁ e)
      have : f x ≠ q := fun e => by have := sw g₁ e; omega
      have : f x ≠ q + 1 := fun e => by have := sw h₂ e; omega
      have : f x ≠ r := fun e => d (sw g₂ e)
      have : f x ≠ p := fun e => by have := sw h₃ e; omega
      have : f x ≠ r + 1 := fun e => by have := sw g₃ e; omega
      rcases hx with ⟨hl, hx⟩ | ⟨hl, hx⟩
      · have t₁ : ¬ Crosses f p x := fun e => hcom x ⟨e, hx⟩
        have t₂ : ¬ Crosses f (q + 1) x := fun e =>
          hcom' x ⟨by rw [← h₁, hm.crosses_apply_left]; exact hx, e⟩
        simp only [Crosses, Inside, h₁, h₂, h₃] at hx t₁ t₂
        omega
      · have t₂ : ¬ Crosses f (p + 1) x := fun e =>
          hcom' x ⟨by rw [← h₁, hm.crosses_apply_left]; exact e, hx⟩
        have t₁ : ¬ Crosses f (r + 1) x := fun e =>
          hcom'' x ⟨by rw [← h₂, hm.crosses_apply_left]; exact hx, e⟩
        simp only [Crosses, Inside, h₁, h₂, g₃] at hx t₁ t₂
        omega
    by_cases e : q = p + 2
    · rcases hg.exists_step_inside (i := q + 1) (by omega) with ⟨k, a, b, c⟩ | hall
      · exact absurd c (by rw [h₂] at b; simpa [not_or] using n₂ k a b)
      · have := n₃ e
        exact bad (q + 2) (by omega) (by omega) (by omega) (by omega)
          (.inr ⟨by omega, hall _ (by omega) (by omega)⟩)
    · rcases hg.exists_step_inside (i := p + 1) (by omega) with ⟨k, a, b, c⟩ | hall
      · exact absurd c (by rw [h₁] at b; simpa [not_or] using n₁ k a b)
      · exact bad (p + 2) (by omega) (by omega) (by omega) (by omega)
          (.inl ⟨by omega, hall _ (by omega) (by omega)⟩)
  rcases cases' with ⟨k, a, b, c⟩ | ⟨k, a, b, c⟩ | ⟨rfl, rfl⟩
  · obtain ⟨w₁, f₁, l₁, φ, ψ, hl₁, hlt, hM, e₀, e₁, e₂, e₃, hp₁, hq₁, -, -, rest⟩ :=
      h.reduce_between hp hq c (by omega) (by omega)
    obtain ⟨e₄, e₅, hr₁, hred⟩ := rest r hqr hr
    have m₁ := hM.map (p + 1) (by omega) (by omega)
    have m₂ := hM.map (q + 1) (by omega) (by omega)
    have m₃ := hM.map p (by omega) (by omega)
    rw [e₁, h₁] at m₁
    rw [e₂, h₂] at m₂
    rw [e₀, h₃, e₄] at m₃
    refine hred (ih _ hlt hl₁ hp₁ hq₁ hr₁ e₃ e₅ m₁ m₂ m₃ ?_
      (hM.noCommon hcom' (.inr (by omega)) e₂) (hM.noCommon hcom'' (.inr (by omega)) e₄) rfl)
    simpa [e₀] using hM.noCommon hcom (.inl (by omega)) (by omega)
  · -- the same three merges read from the second gap
    obtain ⟨w₁, f₁, l₁, φ, ψ, hl₁, hlt, hM, e₀, e₁, e₂, e₃, hq₁, hr₁, -, rest, -⟩ :=
      h.reduce_between hq hr c (by omega) (by omega)
    obtain ⟨e₄, e₅, hp₁, hred⟩ := rest p hpq hp
    have m₁ := hM.map (p + 1) (by omega) (by omega)
    have m₂ := hM.map (q + 1) (by omega) (by omega)
    have m₃ := hM.map p (by omega) (by omega)
    rw [e₅, h₁, e₀] at m₁
    rw [e₁, h₂] at m₂
    rw [e₄, h₃, e₂] at m₃
    refine hred (ih _ hlt hl₁ hp₁ hq₁ hr₁ hpq e₃ m₁ m₂ m₃ ?_ ?_
      (hM.noCommon hcom'' (.inr (by omega)) e₂) rfl)
    · simpa [e₄] using hM.noCommon hcom (.inl (by omega)) (by omega)
    · simpa [e₀] using hM.noCommon hcom' (.inl (by omega)) (by omega)
  · obtain ⟨l₁, hl₁, hiso, -⟩ := h.exists_iso_of_peel (Peel.cup (k := p + 2 + 1) h₂ hq.2)
    have b₂ : del (p + 2 + 1) f (p + 1) = p + 2 := by
      simp only [del, lift, if_pos (show p + 1 < p + 2 + 1 by omega), h₁, sink,
        if_pos (show p + 2 < p + 2 + 1 by omega)]
    have hw₂ : (delWord (p + 2 + 1) w)[p + 1]? = some single := by
      rw [getElem?_delWord (by omega), lift, if_pos (by omega)]; exact hp.2
    obtain ⟨l₂, hl₂, hiso₂, -⟩ := hl₁.exists_iso_of_peel (Peel.cup b₂ hw₂)
    have b₃ : del (p + 1) (del (p + 2 + 1) f) p = p + 1 := by
      simp only [del, lift, if_pos (show p < p + 1 by omega), if_pos (show p < p + 2 + 1 by omega),
        h₃, sink]
      split_ifs <;> omega
    have hw₃ : (delWord (p + 1) (delWord (p + 2 + 1) w))[p]? = some single := by
      rw [getElem?_delWord (by rw [length_delWord (by omega)]; omega), lift, if_pos (by omega),
        getElem?_delWord (by omega), lift, if_pos (by omega)]
      exact hp.1
    obtain ⟨l₃, hl₃, hiso₃, -⟩ := hl₂.exists_iso_of_peel (Peel.cup b₃ hw₃)
    refine IsRed.of_iso ?_ ((((hiso.trans ((hiso₂.trans (hiso₃.append_right _)).append_right
      _)).append_right _).append_right _).append_right _)
    generalize hW : delWord (p + 1) (delWord (p + 2 + 1) w) = W at hl₃
    have hWl : p + 1 < W.length := by
      rw [← hW, length_delWord (by rw [length_delWord (by omega)]; omega),
        length_delWord (by omega)]
      omega
    have h' : Built (W.take p ++ [] ++ W.drop (p + 2)) (del p (del (p + 1) (del (p + 2 + 1) f)))
        l₃ := by
      simpa [delWord] using hl₃
    have := h'.isRed_local (k := p) (by simp; omega) isRed_three_merges
    simpa [shift, joinOp, Nat.add_assoc] using this

end Skein.B2
