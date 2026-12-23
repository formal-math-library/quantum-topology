/-
The real moves of planar diagrams of long virtual knots, read along the arc.
-/
import Canon.Lemmas.WKnot.Planar.Rows

/-!
# Readings of the real moves

The parts of a planar diagram that are changed by the moves R1ˢ, R2, R3 and OC, read along the arc.
-/

namespace WKnot.PlanarSlice

variable {ι : Type*} {g : List ((ι × ℤˣ) ⊕ (ι × ℤˣ))} {S A B : List (ℕ × Bool)}
  {c : List (ι × ℤˣ)} {p : ℕ} {x y z : ℕ × Bool}

/-- The place `s` lies below the place `t` on a strand that runs upwards or downwards, and no other
place lies between them. -/
theorem above_eq_below {s t : ℕ} {u v : Bool} :
    above s u = below t v ↔ u = v ∧ if u then t = s + 1 else s = t + 1 := by
  cases u <;> cases v <;> simp [above, below, eq_comm]

@[simp] theorem above_snd (s : ℕ) (u : Bool) : (above s u).2 = u := rfl

/-- A curl is read. -/
theorem reads_spin (h : A.length = p) {b : Bool}
    (hr : Reads g [min (p + 1), cross p (some b), max (p + 1)] (A ++ x :: B) S c) :
    ∃ s t a, above s x.2 = below t x.2 ∧ c = [a] ∧ g[s]? = some (if b then .inl a else .inr a) ∧
      g[t]? = some (if b then .inr a else .inl a) ∧
      ∀ g' : List ((ι × ℤˣ) ⊕ (ι × ℤˣ)), g'[t]? = some (if b then .inl a else .inr a) →
        g'[s]? = some (if b then .inr a else .inl a) →
          Reads g' [min p, cross (p + 1) (some b), max p] (A ++ x :: B) S [a] := by
  simp only [reads_min_succ h, reads_real h, reads_max_succ h, reads_nil] at hr
  obtain ⟨⟨n, u⟩, s, t, a, _, hx, hy, rfl, hs, ht, ha, hz, rfl, rfl⟩ := hr
  obtain ⟨m, v⟩ := x
  have e : u = v := by
    simpa [above] using (congrArg Prod.snd hz)
  subst e
  refine ⟨s, t, a, ?_, rfl, hs, ht, fun g' ht' hs' => ?_⟩
  · cases u <;> simp_all [above, below]
  simp only [reads_min h, reads_real_succ h, reads_max h, reads_nil]
  refine ⟨((above s u).1, !u), t, s, a, [], ?_, ?_, rfl, ht', hs', ?_, ?_, ?_, rfl⟩
  all_goals cases u <;> simp_all [above, below]

/-- Two strands that cross twice, one of them above the other, are read. -/
theorem reads_cancel_real (h : A.length = p) {b : Bool}
    (hr : Reads g [cross p (some b), cross p (some !b)] (A ++ x :: y :: B) S c) :
    ∃ s s' t t' a a', c = [a, a'] ∧ a'.2 = -a.2 ∧ x = below s x.2 ∧ y = below t y.2 ∧
      above s x.2 = below s' x.2 ∧ above t y.2 = below t' y.2 ∧
      g[s]? = some (if b then .inl a else .inr a) ∧ g[s']? = some (if b then .inl a' else .inr a') ∧
      g[t]? = some (if b then .inr a else .inl a) ∧ g[t']? = some (if b then .inr a' else .inl a') ∧
      S = A ++ above s' x.2 :: above t' y.2 :: B := by
  simp only [reads_real h, reads_nil, above_snd] at hr
  obtain ⟨s, t, a, _, hx, hy, rfl, hs, ht, ha, t', s', a', _, hy', hx', rfl, ht', hs', ha', rfl,
    rfl⟩ := hr
  refine ⟨s, s', t, t', a, a', rfl, ?_, hx, hy, hx', hy', hs, ?_, ht, ?_, rfl⟩
  · rw [ha, ha']
    cases b <;> cases x.2 <;> cases y.2 <;> rfl
  · rw [hs']; cases b <;> rfl
  · rw [ht']; cases b <;> rfl

/-- Three strands that cross each other are read. -/
theorem reads_pass_real (h : A.length = p) {b₁ b₂ b₃ : Bool}
    (hr : Reads g [cross p (some b₁), cross (p + 1) (some b₂), cross p (some b₃)]
      (A ++ x :: y :: z :: B) S c) : ∃ s s' t t' r r' a₁ a₂ a₃, c = [a₁, a₂, a₃] ∧
      above s x.2 = below s' x.2 ∧ above t y.2 = below t' y.2 ∧ above r z.2 = below r' z.2 ∧
      g[s]? = some (if b₁ then .inl a₁ else .inr a₁) ∧
      g[s']? = some (if b₂ then .inl a₂ else .inr a₂) ∧
      g[t]? = some (if b₁ then .inr a₁ else .inl a₁) ∧
      g[t']? = some (if b₃ then .inl a₃ else .inr a₃) ∧
      g[r]? = some (if b₂ then .inr a₂ else .inl a₂) ∧
      g[r']? = some (if b₃ then .inr a₃ else .inl a₃) ∧
      a₁.2 = (if b₁ = (x.2 == y.2) then 1 else -1) ∧
      a₂.2 = (if b₂ = (x.2 == z.2) then 1 else -1) ∧
      a₃.2 = (if b₃ = (y.2 == z.2) then 1 else -1) ∧
      ∀ g' : List ((ι × ℤˣ) ⊕ (ι × ℤˣ)), g'[s]? = g[s']? → g'[s']? = g[s]? → g'[t]? = g[t']? →
        g'[t']? = g[t]? → g'[r]? = g[r']? → g'[r']? = g[r]? →
          Reads g' [cross (p + 1) (some b₃), cross p (some b₂), cross (p + 1) (some b₁)]
            (A ++ x :: y :: z :: B) S [a₃, a₂, a₁] := by
  simp only [reads_real h, reads_real_succ h, reads_nil, above_snd] at hr
  obtain ⟨s, t, a₁, _, hx, hy, rfl, hs, ht, h1, s', r, a₂, _, hx', hz, rfl, hs', hr, h2, t', r', a₃,
    _, hy', hz', rfl, ht', hr', h3, rfl, rfl⟩ := hr
  refine ⟨s, s', t, t', r, r', a₁, a₂, a₃, rfl, hx', hy', hz', hs, hs', ht, ht', hr, hr', h1, h2,
    h3, fun g' k1 k2 k3 k4 k5 k6 => ?_⟩
  simp only [reads_real h, reads_real_succ h, reads_nil, above_snd]
  exact ⟨t, r, a₃, _, hy, hz, rfl, k3.trans ht', k5.trans hr', h3, s, r', a₂, _, hx, hz', rfl,
    k1.trans hs', k6.trans hr, h2, s', t', a₁, _, hx', hy', rfl, k2.trans hs, k4.trans ht, h1, rfl,
    rfl⟩

/-- A strand above two others that cross virtually is read. -/
theorem reads_over (h : A.length = p)
    (hr : Reads g [cross p (some true), cross (p + 1) (some true), cross p none]
      (A ++ x :: y :: z :: B) S c) : ∃ (s s' t r : ℕ) (a a' : ι × ℤˣ), c = [a, a'] ∧
      above s x.2 = below s' x.2 ∧
      g[s]? = some (.inl a) ∧ g[s']? = some (.inl a') ∧ g[t]? = some (.inr a) ∧
      g[r]? = some (.inr a') ∧
      ∀ g' : List ((ι × ℤˣ) ⊕ (ι × ℤˣ)), g'[s]? = g[s']? → g'[s']? = g[s]? → g'[t]? = g[t]? →
        g'[r]? = g[r]? →
          Reads g' [cross (p + 1) none, cross p (some true), cross (p + 1) (some true)]
            (A ++ x :: y :: z :: B) S [a', a] := by
  simp only [reads_real h, reads_real_succ h, reads_virtual h, reads_nil, above_snd] at hr
  obtain ⟨s, t, a, _, hx, hy, rfl, hs, ht, h1, s', r, a', _, hx', hz, rfl, hs', hr, h2, rfl,
    rfl⟩ := hr
  refine ⟨s, s', t, r, a, a', rfl, hx', hs, hs', ht, hr, fun g' k1 k2 k3 k4 => ?_⟩
  simp only [reads_real h, reads_real_succ h, reads_virtual_succ h, reads_nil, above_snd]
  exact ⟨s, r, a', _, hx, hz, rfl, k1.trans hs', k4.trans hr, h2, s', t, a, _, hx', hy, rfl,
    k2.trans hs, k3.trans ht, h1, rfl, rfl⟩

end WKnot.PlanarSlice
