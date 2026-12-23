import Canon.Lemmas.WFoam.SKTG.Plane.Pieces

/-!
# Heights around the copies of a crossing

When one or both of the strands through a crossing are doubled, its copies lie at the points of a
grid. The heights of the regions around them are those of the regions of the grid.

## Main definitions

* `WFoamB.SKTG.overSides`, `WFoamB.SKTG.underSides`: heights around a crossing, from those of the
  four regions around it.

## Main results

* `WFoamB.SKTG.exists_grid`: a flow through the copies of a crossing is lifted to heights.
-/

namespace WFoamB.SKTG

/-- The heights on the two sides of the over strand through a crossing of sign `s`. The region on
the right of the over strand and of the under strand has the height `r 0 0` for `t` true; for `t`
false it is the region on the left of both. The first argument of `r` is `1` on the other side of
the over strand, the second one is `1` on the other side of the under strand. -/
def overSides (s t : Bool) (r : ℕ → ℕ → ℚ) (i : Bool) : ℚ × ℚ :=
  let b := if i = (s == t) then 0 else 1
  if t = i then (r 0 b, r 1 b) else (r 1 b, r 0 b)

/-- The heights on the two sides of the under strand. -/
def underSides (s t : Bool) (r : ℕ → ℕ → ℚ) (i : Bool) : ℚ × ℚ :=
  let a := if i = (s == t) then 1 else 0
  if t = i then (r a 0, r a 1) else (r a 1, r a 0)

theorem sideRule_around (s t : Bool) (r : ℕ → ℕ → ℚ) :
    sideRule.crossing s (overSides s t r) (underSides s t r) := by
  cases s <;> cases t <;> simp [sideRule, overSides, underSides]

theorem exists_around {s : Bool} {o u : Bool → ℚ × ℚ} (h : sideRule.crossing s o u) (t : Bool) :
    ∃ r, o = overSides s t r ∧ u = underSides s t r := by
  refine ⟨fun a b => if b = 0 then (if (a = 0 ↔ s) then (o (s == t)).1 else (o (s == t)).2)
    else if (a = 0 ↔ s) then (o !(s == t)).2 else (o !(s == t)).1, ?_, ?_⟩ <;> funext i <;>
    have h0 := h false <;> have h1 := h true <;> cases s <;> cases t <;> cases i <;>
    simp_all [sideRule, overSides, underSides, Prod.ext_iff]

/-- Differences on a grid that add up to zero around every square are the differences of heights. -/
theorem exists_of_squares {p q : ℕ → ℕ → ℚ} {m n : ℕ} (h₀ : ℚ)
    (h : ∀ a < m, ∀ b < n, p a b - p a (b + 1) + q (a + 1) b - q a b = 0) :
    ∃ r : ℕ → ℕ → ℚ, r 0 0 = h₀ ∧ (∀ a < m, ∀ b ≤ n, r a b - r (a + 1) b = p a b) ∧
      ∀ a b, r a b - r a (b + 1) = q a b := by
  refine ⟨fun a b => h₀ - ((List.range a).map fun i => p i 0).sum - ((List.range b).map (q a)).sum,
    by simp, fun a ha b hb => ?_, fun a b => ?_⟩
  · induction b with
    | zero => simp [List.range_succ]
    | succ b ih =>
      have h1 := ih (by omega)
      have h2 := h a ha b (by omega)
      simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil] at h1 ⊢
      linarith
  · simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil]
    ring

/-- A flow through the copies of a crossing, `m` of the over strand and `n` of the under strand, is
lifted to heights of the regions around them. -/
theorem exists_grid {s : Bool} (t : Bool) {m n : ℕ} {o u : ℕ → ℕ → Bool → ℚ} (h₀ : ℚ)
    (h : ∀ a < m, ∀ b < n, flowRule.crossing s (o a b) (u a b))
    (ho : ∀ a < m, ∀ b, b + 1 < n → o a (b + 1) (s == t) = -o a b !(s == t))
    (hu : ∀ b < n, ∀ a, a + 1 < m → u (a + 1) b (!(s == t)) = -u a b (s == t)) :
    ∃ r : ℕ → ℕ → ℚ, r 0 0 = h₀ ∧ ∀ a < m, ∀ b < n, ∀ i,
      (overSides s t (fun k l => r (a + k) (b + l)) i).1 -
        (overSides s t (fun k l => r (a + k) (b + l)) i).2 = o a b i ∧
      (underSides s t (fun k l => r (a + k) (b + l)) i).1 -
        (underSides s t (fun k l => r (a + k) (b + l)) i).2 = u a b i := by
  obtain ⟨ε, hε⟩ : ∃ ε : ℚ, ε = if s then 1 else -1 := ⟨_, rfl⟩
  let p : ℕ → ℕ → ℚ := fun a b => match b with
    | 0 => ε * o a 0 (s == t)
    | b + 1 => -ε * o a b !(s == t)
  let q : ℕ → ℕ → ℚ := fun a b => match a with
    | 0 => -ε * u 0 b !(s == t)
    | a + 1 => ε * u a b (s == t)
  have hp : ∀ a < m, ∀ b < n, p a b = ε * o a b (s == t) := fun a ha b hb => by
    cases b with
    | zero => rfl
    | succ b => rw [ho a ha b hb]; simp [p]
  have hq : ∀ a < m, ∀ b < n, q a b = -ε * u a b !(s == t) := fun a ha b hb => by
    cases a with
    | zero => rfl
    | succ a => rw [hu b hb a ha]; simp [q]
  obtain ⟨r, hr, h1, h2⟩ := exists_of_squares (p := p) (q := q) h₀ fun a ha b hb => by
    have h3 := (flowRule_crossing_iff s (s == t) (s == t) _ _).1 (h a ha b hb)
    rw [hp a ha b hb, hq a ha b hb]
    show ε * o a b (s == t) - -ε * o a b (!(s == t)) + ε * u a b (s == t) - _ = 0
    linear_combination ε * h3
  refine ⟨r, hr, fun a ha b hb i => ?_⟩
  have e1 := h1 a ha b hb.le
  have e2 : r a (b + 1) - r (a + 1) (b + 1) = -ε * o a b !(s == t) := h1 a ha (b + 1) hb
  have e3 := h2 a b
  have e4 : r (a + 1) b - r (a + 1) (b + 1) = ε * u a b (s == t) := h2 (a + 1) b
  rw [hp a ha b hb] at e1
  rw [hq a ha b hb] at e3
  subst hε
  cases s <;> cases t <;> cases i <;> simp [overSides, underSides] at e1 e2 e3 e4 ⊢ <;>
    constructor <;> linarith

/-- The differences of the heights on the two sides of the strands. -/
theorem sides_sub (s t : Bool) : ∃ ε : ℚ, ε ≠ 0 ∧ ∀ r : ℕ → ℕ → ℚ,
    (overSides s t r (s == t)).1 - (overSides s t r (s == t)).2 = ε * (r 0 0 - r 1 0) ∧
    (overSides s t r !(s == t)).1 - (overSides s t r !(s == t)).2 = -ε * (r 0 1 - r 1 1) ∧
    (underSides s t r (s == t)).1 - (underSides s t r (s == t)).2 = ε * (r 1 0 - r 1 1) ∧
    (underSides s t r !(s == t)).1 - (underSides s t r !(s == t)).2 = -ε * (r 0 0 - r 0 1) := by
  refine ⟨if s then 1 else -1, by cases s <;> simp, fun r => ?_⟩
  cases s <;> cases t <;> simp [overSides, underSides]

/-- The heights of the outer regions are those around the crossing before, when the flow through the
copies of a strand adds up to the flow through the strand. -/
theorem exists_grid_of_around {s : Bool} (t : Bool) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {o u : ℕ → ℕ → Bool → ℚ} {R : ℕ → ℕ → ℚ}
    (h : ∀ a < m, ∀ b < n, flowRule.crossing s (o a b) (u a b))
    (ho : ∀ a < m, ∀ b, b + 1 < n → o a (b + 1) (s == t) = -o a b !(s == t))
    (hu : ∀ b < n, ∀ a, a + 1 < m → u (a + 1) b (!(s == t)) = -u a b (s == t))
    (hO : ∀ i, ∑ a ∈ Finset.range m, o a (if i = (s == t) then 0 else n - 1) i =
      (overSides s t R i).1 - (overSides s t R i).2)
    (hU : ∀ i, ∑ b ∈ Finset.range n, u (if i = (s == t) then m - 1 else 0) b i =
      (underSides s t R i).1 - (underSides s t R i).2) :
    ∃ r : ℕ → ℕ → ℚ, (r 0 0 = R 0 0 ∧ r m 0 = R 1 0 ∧ r 0 n = R 0 1 ∧ r m n = R 1 1) ∧
      ∀ a < m, ∀ b < n, ∀ i,
      (overSides s t (fun k l => r (a + k) (b + l)) i).1 -
        (overSides s t (fun k l => r (a + k) (b + l)) i).2 = o a b i ∧
      (underSides s t (fun k l => r (a + k) (b + l)) i).1 -
        (underSides s t (fun k l => r (a + k) (b + l)) i).2 = u a b i := by
  obtain ⟨r, hr, hr'⟩ := exists_grid t (R 0 0) h ho hu
  obtain ⟨ε, hε, hs⟩ := sides_sub s t
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have e1 : ∀ a < m + 1, o a 0 (s == t) = ε * (r a 0 - r (a + 1) 0) := fun a ha =>
    (hr' a ha 0 hn _).1.symm.trans (by simpa using (hs fun k l => r (a + k) (0 + l)).1)
  have e2 : ∀ b < n + 1, u m b (s == t) = ε * (r (m + 1) b - r (m + 1) (b + 1)) := fun b hb =>
    (hr' m (by omega) b hb _).2.symm.trans (by simpa using (hs fun k l => r (m + k) (b + l)).2.2.1)
  have e3 : ∀ b < n + 1, u 0 b (!(s == t)) = -ε * (r 0 b - r 0 (b + 1)) := fun b hb =>
    (hr' 0 hm b hb _).2.symm.trans (by simpa using (hs fun k l => r (0 + k) (b + l)).2.2.2)
  have h1 := hO (s == t)
  have h2 := hU (s == t)
  have h3 := hU !(s == t)
  simp only [if_true, Nat.add_sub_cancel, (hs R).1, (hs R).2.2.1] at h1 h2
  rw [if_neg (Bool.not_ne_self _), (hs R).2.2.2, Finset.sum_congr rfl fun b hb =>
    e3 b (Finset.mem_range.1 hb), ← Finset.mul_sum, Finset.sum_range_sub'] at h3
  rw [Finset.sum_congr rfl fun a ha => e1 a (Finset.mem_range.1 ha), ← Finset.mul_sum,
    Finset.sum_range_sub'] at h1
  rw [Finset.sum_congr rfl fun a ha => e2 a (Finset.mem_range.1 ha), ← Finset.mul_sum,
    Finset.sum_range_sub'] at h2
  have h1 := mul_left_cancel₀ hε h1
  have h2 := mul_left_cancel₀ hε h2
  have h3 := mul_left_cancel₀ (neg_ne_zero.2 hε) h3
  exact ⟨r, ⟨hr, by linarith, by linarith, by linarith⟩, hr'⟩

/-- The heights on the two sides of a copy of a doubled strand with the heights `p` on its two
sides. The copy carries the flow `x`, and it is the left one for `l` true. The strand leaves the
crossing for `i` true. -/
def half (l i : Bool) (p : ℚ × ℚ) (x : ℚ) : ℚ × ℚ :=
  if l = i then (p.2 + x, p.2) else (p.1, p.1 - x)

/-- **The heights around the copies of a crossing.** The over strand has two copies for `m` true,
and the under strand has two copies for `n` true. -/
theorem exists_copies {s : Bool} (t m n : Bool) {o u : ℕ → ℕ → Bool → ℚ} {O U : Bool → ℚ × ℚ}
    (hs : sideRule.crossing s O U)
    (h : ∀ a < m.toNat + 1, ∀ b < n.toNat + 1, flowRule.crossing s (o a b) (u a b))
    (ho : ∀ a < m.toNat + 1, ∀ b, b < n.toNat → o a (b + 1) (s == t) = -o a b !(s == t))
    (hu : ∀ b < n.toNat + 1, ∀ a, a < m.toNat → u (a + 1) b (!(s == t)) = -u a b (s == t))
    (hO : ∀ i, ∑ a ∈ Finset.range (m.toNat + 1), o a (if i = (s == t) then 0 else n.toNat) i =
      (O i).1 - (O i).2)
    (hU : ∀ i, ∑ b ∈ Finset.range (n.toNat + 1), u (if i = (s == t) then m.toNat else 0) b i =
      (U i).1 - (U i).2) :
    ∃ H K : ℕ → ℕ → Bool → ℚ × ℚ, (∀ a < m.toNat + 1, ∀ b < n.toNat + 1,
      sideRule.crossing s (H a b) (K a b) ∧ ∀ i, (H a b i).1 - (H a b i).2 = o a b i ∧
        (K a b i).1 - (K a b i).2 = u a b i) ∧
      (∀ a b, H a (b + 1) (s == t) = (H a b !(s == t)).swap) ∧
      (∀ a b, K (a + 1) b (!(s == t)) = (K a b (s == t)).swap) ∧
      (∀ (f i : Bool), f.toNat < m.toNat + 1 → H f.toNat (if i = (s == t) then 0 else n.toNat) i =
        if m then half (f == t) i (O i)
          (o f.toNat (if i = (s == t) then 0 else n.toNat) i) else O i) ∧
      ∀ (f i : Bool), f.toNat < n.toNat + 1 → K (if i = (s == t) then m.toNat else 0) f.toNat i =
        if n then half (f == t) i (U i) (u (if i = (s == t) then m.toNat else 0) f.toNat i)
          else U i := by
  obtain ⟨R, rfl, rfl⟩ := exists_around hs t
  obtain ⟨r, ⟨r1, r2, r3, r4⟩, hr⟩ := exists_grid_of_around t (Nat.succ_pos _) (Nat.succ_pos _) h
    (fun a ha b hb => ho a ha b (by omega))
      (fun b hb a ha => hu b hb a (by omega)) (by simpa using hO)
    (by simpa using hU)
  refine ⟨fun a b => overSides s t fun k l => r (a + k) (b + l),
    fun a b => underSides s t fun k l => r (a + k) (b + l),
    fun a ha b hb => ⟨sideRule_around _ _ _, hr a ha b hb⟩, fun a b => ?_, fun a b => ?_,
    fun f i hf => ?_, fun f i hf => ?_⟩
  · cases s <;> cases t <;> simp [overSides]
  · cases s <;> cases t <;> simp [underSides]
  · have := (hr f.toNat hf (if i = (s == t) then 0 else n.toNat) (by split_ifs <;> omega) i).1
    clear h ho hu hO hU hr
    cases m <;> cases f <;> simp at hf r2 r4 <;> cases n <;> simp at r3 r4 <;>
      cases s <;> cases t <;> cases i <;> simp [overSides, half, Prod.ext_iff, *] at this ⊢
    all_goals linarith
  · have := (hr (if i = (s == t) then m.toNat else 0) (by split_ifs <;> omega) f.toNat hf i).2
    clear h ho hu hO hU hr
    cases n <;> cases f <;> simp at hf r3 r4 <;> cases m <;> simp at r2 r4 <;>
      cases s <;> cases t <;> cases i <;> simp [underSides, half, Prod.ext_iff, *] at this ⊢
    all_goals linarith

/-- The flow through the copies of a crossing is a flow through the crossing. -/
theorem flowRule_of_copies {s : Bool} (t m n : Bool) {o u : ℕ → ℕ → Bool → ℚ}
    (h : ∀ a < m.toNat + 1, ∀ b < n.toNat + 1, flowRule.crossing s (o a b) (u a b))
    (ho : ∀ a < m.toNat + 1, ∀ b, b < n.toNat → o a (b + 1) (s == t) = -o a b !(s == t))
    (hu : ∀ b < n.toNat + 1, ∀ a, a < m.toNat → u (a + 1) b (!(s == t)) = -u a b (s == t)) :
    flowRule.crossing s
      (fun i => ∑ a ∈ Finset.range (m.toNat + 1), o a (if i = (s == t) then 0 else n.toNat) i)
      (fun i => ∑ b ∈ Finset.range (n.toNat + 1), u (if i = (s == t) then m.toNat else 0) b i) := by
  rw [flowRule_crossing_iff s (s == t) (s == t)]
  have h' := fun a ha b hb => (flowRule_crossing_iff s (s == t) (s == t) _ _).1 (h a ha b hb)
  generalize (s == t) = z at *
  cases m <;> cases n <;>
    simp [Finset.sum_range_succ] at h' ho hu ⊢
  · exact h'
  · linarith [h' 0 (by simp), h' 1 le_rfl]
  · linarith [h' 0 (by simp), h' 1 le_rfl]
  · linarith [h' 0 (by simp) 0 (by simp), h' 0 (by simp) 1 le_rfl, h' 1 le_rfl 0 (by simp),
      h' 1 le_rfl 1 le_rfl, ho 0 (by simp), ho 1 le_rfl, hu 0 (by simp), hu 1 le_rfl]

end WFoamB.SKTG
