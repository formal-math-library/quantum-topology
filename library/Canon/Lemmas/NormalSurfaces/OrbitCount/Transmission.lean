/-
Bounds on the pairings that one step of orbit counting produces.
-/
import Canon.Lemmas.NormalSurfaces.OrbitCount.Moves

/-!
# Bounds on transmitted pairings

Transmission by the leader moves ends downwards: neither of the two interval ends rises and the
width does not grow.  The only way to stay in the higher interval is to be a trimmed reversal, and
then the part of its lower interval end above the leader's higher start is at most halved.
-/

namespace NormalSurfaces.OrbitCount.Pairing

variable {g p q : Pairing} {x w e : ℕ}

/-- The lower interval of a normal pairing starts one shift before the higher one. -/
theorem IsNormal.low_add_shift (h : p.IsNormal) : p.low + p.shift = p.high := by
  have := h.low_lt_high
  unfold shift
  omega

/-- The lower interval of a normal reversal ends before the higher one starts. -/
theorem IsNormal.low_add_width_le (h : p.IsNormal) (hr : p.rev = true) :
    p.low + p.width ≤ p.high := by
  simpa [hr] using h.2

/-- The normal form has the same least start and the same top, is no wider and, unless it is a
reversal that was cut down to the halves of the union, keeps both starts. -/
theorem normalise_bounds (h : q ∈ p.normalise.1) :
    q.low = min p.low p.high ∧ q.width ≤ p.width ∧ q.rev = p.rev ∧
      q.top = max p.low p.high + p.width ∧
      (q.high = max p.low p.high ∨ p.rev = true ∧ 2 * q.high ≤ p.low + p.high + p.width + 1 ∧
        2 * (q.low + q.width) ≤ p.low + p.high + p.width ∧ q.high ≤ q.low + q.width + 1) := by
  revert h
  unfold normalise
  dsimp only
  split_ifs <;> simp only [Option.mem_def, reduceCtorEq, IsEmpty.forall_iff, Option.some.injEq] <;>
    rintro rfl <;> simp_all [top] <;> omega

/-- An interval in the higher one of a translation is pulled into the first period, at least one
shift further down. -/
theorem pull_translation (hg : g.IsNormal) (hr : g.rev = false) (hx : g.high ≤ x) :
    g.low ≤ (g.pull x w).1 ∧ (g.pull x w).1 < g.high ∧ (g.pull x w).1 + g.shift ≤ x ∧
      (g.pull x w).2.1 = false := by
  have hlt := hg.low_lt_high
  have hs := hg.low_add_shift
  have h1 := Nat.mod_lt (x - g.low) (show g.shift > 0 by omega)
  have h2 := Nat.mod_add_div (x - g.low) g.shift
  have h3 : g.shift ≤ g.shift * ((x - g.low) / g.shift) :=
    Nat.le_mul_of_pos_right _ (Nat.div_pos (by omega) (by omega))
  rw [Nat.mul_comm] at h2 h3
  simp only [pull, hr, Bool.false_eq_true, if_false, and_true]
  omega

/-- An interval in the higher one of a reversal is pulled into the lower one. -/
theorem pull_reversal (hg : g.IsNormal) (hr : g.rev = true) (hx : g.high ≤ x) (hw : 0 < w)
    (htop : x + w ≤ g.top) :
    (g.pull x w).1 + w ≤ g.low + g.width ∧ g.low + g.width ≤ g.high ∧
      (g.pull x w).1 < g.high ∧ (g.pull x w).2.1 = true := by
  have := hg.low_add_width_le hr
  unfold top at htop
  simp only [pull, hr, if_true, and_true]
  omega

/-- A pairing below the higher interval of `g` is left alone. -/
theorem transmit_eq_self (h : p.high < g.high) : (g.transmit p).1 = some p := by
  simp [transmit, Nat.not_le.2 h]

/-- Transmission of the pairing `g` by itself drops it. -/
theorem transmit_self (hg : g.IsNormal) : (g.transmit g).1 = none := by
  have hlt := hg.low_lt_high
  simp only [transmit, if_pos le_rfl, if_neg (Nat.not_le.2 hlt), pull]
  rcases hr : g.rev with _ | _
  · have hs : g.high - g.low = g.shift := rfl
    have : 0 < g.shift := by rw [← hs]; omega
    have he : g.high - g.shift = g.low := by omega
    simp [normalise, hs, Nat.div_self this, he]
  · simp [normalise]

/-- A transmitted pairing is no wider, has no higher ends and starts below the higher interval of
`g`; only a reversal reaches into that interval. -/
theorem transmit_bounds (hg : g.IsNormal) (hp : p.IsNormal) (htop : p.top ≤ g.top)
    (h : q ∈ (g.transmit p).1) :
    q.IsNormal ∧ q.width ≤ p.width ∧ q.low + q.width ≤ p.low + p.width ∧ q.top ≤ p.top ∧
      q.low < g.high ∧ (g.high ≤ q.high → q.rev = true ∧ q.high ≤ q.low + q.width + 1) := by
  have hn := ((transmit_spec hg hp htop).1 q h).1
  have hlt := hp.low_lt_high
  by_cases hc : g.high ≤ p.high
  · simp only [transmit, if_pos hc] at h
    obtain ⟨hl, hw, hr, ht, hh⟩ := normalise_bounds h
    dsimp only at hl hw hr ht hh
    have hwp := hp.1
    have hu : (g.pull p.high p.width).1 ≤ p.high ∧ (g.pull p.high p.width).1 < g.high := by
      rcases hgr : g.rev with _ | _
      · have := pull_translation (w := p.width) hg hgr hc
        omega
      · have := pull_reversal hg hgr hc hwp htop
        omega
    have hv : ∀ v : ℕ × Bool × Bool,
        v = (if g.high ≤ p.low then g.pull p.low p.width else (p.low, false, false)) →
          v.1 ≤ p.low ∧ v.1 < g.high := by
      rintro v rfl
      split_ifs with hlow
      · rcases hgr : g.rev with _ | _
        · have := pull_translation (w := p.width) hg hgr hlow
          omega
        · have := pull_reversal hg hgr hlow hwp (by unfold top at htop ⊢; omega)
          omega
      · dsimp only
        omega
    have hv := hv _ rfl
    refine ⟨hn, hw, by omega, ?_, by omega, fun hq => ?_⟩
    · simp only [top] at ht ⊢
      omega
    · rcases hh with hh | ⟨hh, -, -, hh'⟩
      · omega
      · exact ⟨hr.trans hh, hh'⟩
  · rw [transmit_eq_self (Nat.lt_of_not_le hc), Option.mem_def, Option.some.injEq] at h
    subst h
    exact ⟨hn, le_rfl, le_rfl, le_rfl, by omega, fun hq => absurd hq hc⟩

/-- After transmission of a pairing with an end in the higher interval the lower end is at most the
pulled end, and the top at most the larger of that and the old lower end. -/
theorem transmit_ends (hg : g.IsNormal) (hp : p.IsNormal) (htop : p.top ≤ g.top)
    (hc : g.high ≤ p.high) (h : q ∈ (g.transmit p).1) :
    q.low + q.width ≤ (g.pull p.high p.width).1 + p.width ∧
      q.top ≤ max (p.low + p.width) ((g.pull p.high p.width).1 + p.width) := by
  simp only [transmit, if_pos hc] at h
  obtain ⟨hl, hw, -, ht, -⟩ := normalise_bounds h
  dsimp only at hl hw ht
  have hlt := hp.low_lt_high
  have : (if g.high ≤ p.low then g.pull p.low p.width else (p.low, false, false)).1 ≤ p.low := by
    split_ifs with hlow
    · rcases hgr : g.rev with _ | _
      · have := pull_translation (w := p.width) hg hgr hlow
        omega
      · have := pull_reversal hg hgr hlow hp.1 (by unfold top at htop ⊢; omega)
        omega
    · rfl
  omega

/-- A reversal stays in the higher interval only as a trimmed one, when its lower interval reaches
to the higher start of `g`; the excess of the lower interval over that is then at most halved. -/
theorem transmit_excess (hg : g.IsNormal) (hp : p.IsNormal) (htop : p.top ≤ g.top)
    (hlow : p.low < g.high) (hc : g.high ≤ p.high)
    (h : q ∈ (g.transmit p).1) (hq : g.high ≤ q.high) :
    g.high ≤ p.low + p.width ∧
      2 * (q.low + q.width + 1 - g.high) ≤ p.low + p.width + 1 - g.high := by
  simp only [transmit, if_pos hc, if_neg (Nat.not_le.2 hlow)] at h
  obtain ⟨-, -, -, -, hh⟩ := normalise_bounds h
  dsimp only at hh
  have hu : (g.pull p.high p.width).1 < g.high := by
    rcases hgr : g.rev with _ | _
    · have := pull_translation (w := p.width) hg hgr hc
      omega
    · have := pull_reversal hg hgr hc hp.1 htop
      omega
  rcases hh with hh | ⟨-, hh⟩ <;> omega

/-- The cut leader keeps its higher start and its kind and loses as much width as the top
drops. -/
theorem cut_bounds (hg : g.IsNormal) (he : e ≤ g.top) (h : q ∈ g.cut e) :
    q.IsNormal ∧ q.top = e ∧ q.low + q.width ≤ g.low + g.width ∧ q.high = g.high ∧
      q.rev = g.rev ∧ (g.rev = false → q.shift = g.shift) ∧
        q.width + (g.top - e) = g.width := by
  have hn := (cut_valid hg he q h).1
  have hlt := hg.low_lt_high
  unfold cut at h
  split_ifs at h with hM <;> simp only [Option.mem_def, Option.some.injEq, reduceCtorEq] at h <;>
    subst h <;> refine ⟨hn, ?_, ?_, rfl, rfl, ?_, ?_⟩ <;> simp_all [top, shift] <;> omega

end NormalSurfaces.OrbitCount.Pairing
