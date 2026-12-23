/-
The word of a dip in the bottom collar of a framed tangle: a cup, and the crossings of its right
leg with the strands of the cable.
-/
import Canon.Lemmas.RibbonGraph.TailIndep.LowDip
import Canon.Lemmas.RibbonGraph.TailIndep.TurnGraph
import Canon.Lemmas.Tangle.WordBranches

/-!
# The word of a dip in the bottom collar

A framed tangle with a dip in its bottom collar (`FramedTangleB.IsLowDip`) is read below the
height `dipHeight c₀ r (7 * r / 16)`: the levels below the lowest point of the dip are regular,
the lowest point is a cup, and on its way up the right leg of the dip crosses the strands of the
cable one after the other, in front of them or behind them. The window reads as the word
`TangleB.RibbonCat.dipSlabs` (`FramedTangleB.IsLowDip.isWordIn`).
-/

open Set Autonomous.WordCat
open scoped ContDiff

namespace TangleB

variable {a c : ℕ}

/-- The point `p` of a tangle together with its velocity. -/
noncomputable def jetAt (T : TangleB a c) (p : ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) :=
  (p, Classical.epsilon fun u => (p, u) ∈ T.jets)

@[simp] theorem jetAt_fst (T : TangleB a c) (p : ℝ × ℝ × ℝ) : (T.jetAt p).1 = p := rfl

theorem jetAt_mem_jets (T : TangleB a c) {p u : ℝ × ℝ × ℝ} (h : (p, u) ∈ T.jets) :
    T.jetAt p ∈ T.jets :=
  Classical.epsilon_spec (p := fun u => (p, u) ∈ T.jets) ⟨u, h⟩

/-- Every point of a tangle with its velocity is of the form `TangleB.jetAt`. -/
theorem eq_jetAt (T : TangleB a c) {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ T.jets) :
    j = T.jetAt j.1 :=
  T.jets_ext hj (T.jetAt_mem_jets (u := j.2) hj) rfl

/-- The velocity at a point of the oriented image is a positive multiple of each of its
directions. -/
theorem jetAt_of_mem_orientedCarrier (T : TangleB a c) {p v : ℝ × ℝ × ℝ}
    (h : (p, v) ∈ T.orientedCarrier) :
    T.jetAt p ∈ T.jets ∧ ∃ k : ℝ, 0 < k ∧ (T.jetAt p).2 = k • v := by
  obtain ⟨u, hu, k, hk, rfl⟩ := T.exists_mem_jets_of_mem_orientedCarrier h
  have e := T.eq_jetAt hu
  exact ⟨T.jetAt_mem_jets hu, k, hk, (congrArg Prod.snd e).symm⟩

end TangleB

namespace FramedTangleB

open TangleB

section Curve

variable {x₀ r ρ c₀ σ : ℝ}

@[simp] theorem dipCurve_fst (s : ℝ) : (dipCurve x₀ r ρ c₀ σ s).1 = s := rfl

@[simp] theorem dipCurve_snd_fst (s : ℝ) :
    (dipCurve x₀ r ρ c₀ σ s).2.1 = dipDepth x₀ r ρ σ s := rfl

@[simp] theorem dipCurve_snd_snd (s : ℝ) :
    (dipCurve x₀ r ρ c₀ σ s).2.2 = dipHeight c₀ r (s - (x₀ - r / 4)) := rfl

/-- The velocity of the dip. -/
theorem deriv_dipCurve (hr : 0 < r) (s : ℝ) :
    deriv (dipCurve x₀ r ρ c₀ σ) s =
      (1, deriv (dipDepth x₀ r ρ σ) s, deriv (dipHeight c₀ r) (s - (x₀ - r / 4))) := by
  have h1 := deriv_graphCurve (Y := dipDepth x₀ r ρ σ)
    (Z := fun x => dipHeight c₀ r (x - (x₀ - r / 4))) contDiff_dipDepth
    ((contDiff_dipHeight hr).comp (contDiff_id.sub contDiff_const)) s
  rw [deriv_comp_sub_const] at h1
  exact h1

end Curve

variable {a c : ℕ} {T : FramedTangleB a c} {Lc cable Rc : List (ℝ × Bool)}
  {x₀ r ρ c₀ e σ : ℝ}

namespace IsLowDip

/-- The lowest point of the dip lies below the top of the collar. -/
theorem quarter_lt (h : T.IsLowDip Lc cable Rc x₀ r ρ c₀ e σ) :
    c₀ / 4 < dipHeight c₀ r (15 * r / 32) := by
  have hr := h.r_pos
  rw [← dipHeight_zero (c := c₀) hr, dipHeight_lt_iff h.c₀_pos hr, abs_zero, abs_pos]
  positivity

/-- The points of the dip over `|s - (x₀ - r / 4)| ≤ 15 * r / 32` lie in the collar. -/
theorem dipHeight_le_top (h : T.IsLowDip Lc cable Rc x₀ r ρ c₀ e σ) {s : ℝ}
    (hs : |s - (x₀ - r / 4)| ≤ 15 * r / 32) :
    dipHeight c₀ r (s - (x₀ - r / 4)) ≤ dipHeight c₀ r (15 * r / 32) := by
  have hr := h.r_pos
  rw [dipHeight_le_iff h.c₀_pos hr, abs_of_pos (show (0 : ℝ) < 15 * r / 32 by positivity)]
  exact hs

/-- The vertical strands of the collar belong to the tangle. -/
theorem collar_mem (h : T.IsLowDip Lc cable Rc x₀ r ρ c₀ e σ) {q : ℝ × Bool}
    (hq : q ∈ Lc ++ cable ++ Rc) {z : ℝ} (hz0 : 0 ≤ z) (hz : z ≤ dipHeight c₀ r (15 * r / 32)) :
    ((q.1, (0 : ℝ), z), ((0 : ℝ), (0 : ℝ), if q.2 then (-1 : ℝ) else 1)) ∈
      T.toTangleB.orientedCarrier := by
  refine (h.mem_iff _ _ hz).2 (Or.inl ⟨q, hq, rfl, rfl, hz0, rfl, rfl, ?_⟩)
  cases q.2 <;> simp

/-- The dip belongs to the tangle. -/
theorem dip_mem (h : T.IsLowDip Lc cable Rc x₀ r ρ c₀ e σ) {s : ℝ}
    (hs : |s - (x₀ - r / 4)| ≤ 15 * r / 32) :
    (dipCurve x₀ r ρ c₀ σ s, e • deriv (dipCurve x₀ r ρ c₀ σ) s) ∈
      T.toTangleB.orientedCarrier :=
  (h.mem_iff _ _ (h.dipHeight_le_top hs)).2 (Or.inr ⟨s, hs, 1, one_pos, rfl, (one_smul _ _).symm⟩)

/-- The positions of the strands of the collar, relative to the lowest point of the dip. -/
theorem collar_pos (h : T.IsLowDip Lc cable Rc x₀ r ρ c₀ e σ) {q : ℝ × Bool}
    (hq : q ∈ Lc ++ cable ++ Rc) :
    (q ∈ Lc ∧ q.1 < x₀ - r / 4 - r / 2) ∨
      (q ∈ cable ∧ x₀ - r / 4 + 3 * r / 16 ≤ q.1 ∧ q.1 ≤ x₀ - r / 4 + 5 * r / 16) ∨
      (q ∈ Rc ∧ x₀ - r / 4 + r / 2 < q.1) := by
  have hr := h.r_pos
  rw [List.append_assoc, List.mem_append, List.mem_append] at hq
  rcases hq with hq | hq | hq
  · exact Or.inl ⟨hq, by linarith [h.left_lt q hq]⟩
  · have h1 := abs_le.1 (h.cable_mem q hq)
    exact Or.inr (Or.inl ⟨hq, by linarith [h1.1], by linarith [h1.2]⟩)
  · exact Or.inr (Or.inr ⟨hq, by linarith [h.right_gt q hq]⟩)

/-- The dip does not meet the strands of the collar: over the position of a strand of the collar
the dip lies off the plane `y = 0`. -/
theorem dipDepth_ne_zero (h : T.IsLowDip Lc cable Rc x₀ r ρ c₀ e σ) {q : ℝ × Bool}
    (hq : q ∈ Lc ++ cable ++ Rc) (hs : |q.1 - (x₀ - r / 4)| ≤ 15 * r / 32) :
    dipDepth x₀ r ρ σ q.1 ≠ 0 := by
  have hr := h.r_pos
  have hρ := h.ρ_pos
  have hs' := abs_le.1 hs
  rcases h.collar_pos hq with ⟨-, h1⟩ | ⟨hq, -, -⟩ | ⟨-, h1⟩
  · linarith [hs'.1]
  · rw [dipDepth_of_abs_le hr (h.cable_mem q hq)]
    rcases h.sign with rfl | rfl
    · positivity
    · simp only [neg_mul, one_mul, ne_eq, neg_eq_zero]
      positivity
  · linarith [hs'.2]

/-- The strands of the collar have pairwise different positions. -/
theorem collar_inj (h : T.IsLowDip Lc cable Rc x₀ r ρ c₀ e σ) {q q' : ℝ × Bool}
    (hq : q ∈ Lc ++ cable ++ Rc) (hq' : q' ∈ Lc ++ cable ++ Rc) (hx : q.1 = q'.1) : q = q' := by
  by_contra hne
  have : Std.Symm fun a b : ℝ × Bool => a.1 ≠ b.1 := ⟨fun _ _ h => h.symm⟩
  have h2 : (Lc ++ cable ++ Rc).Pairwise fun a b : ℝ × Bool => a.1 ≠ b.1 :=
    h.sorted.imp fun h => h.ne
  exact h2.forall hq hq' hne hx

end IsLowDip

/-- The point at the height `z` of the vertical line over the position of `q`, with the velocity
of the tangle there. -/
noncomputable def lineJet (T : FramedTangleB a c) (z : ℝ) (q : ℝ × Bool) :
    (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) :=
  T.toTangleB.jetAt (q.1, 0, z)

@[simp] theorem lineJet_fst (T : FramedTangleB a c) (z : ℝ) (q : ℝ × Bool) :
    (T.lineJet z q).1 = (q.1, 0, z) := rfl

namespace IsLowDip

/-- The points of the strands of the collar, with their velocities: vertical, and directed
downwards exactly for the strands of the sign `true`. -/
theorem lineJet_spec (h : T.IsLowDip Lc cable Rc x₀ r ρ c₀ e σ) {q : ℝ × Bool}
    (hq : q ∈ Lc ++ cable ++ Rc) {z : ℝ} (hz0 : 0 ≤ z) (hz : z ≤ dipHeight c₀ r (15 * r / 32)) :
    T.lineJet z q ∈ T.toTangleB.jets ∧ (T.lineJet z q).2.1 = 0 ∧ (T.lineJet z q).2.2.2 ≠ 0 ∧
      (q.2 = true ↔ (T.lineJet z q).2.2.2 < 0) := by
  obtain ⟨h1, k, hk, h2⟩ := T.toTangleB.jetAt_of_mem_orientedCarrier (h.collar_mem hq hz0 hz)
  refine ⟨h1, ?_, ?_, ?_⟩
  · rw [lineJet, h2]
    simp
  · rw [lineJet, h2]
    cases q.2 <;> simp [hk.ne']
  · rw [lineJet, h2]
    cases q.2 <;> simp [hk, hk.le]

/-- The points of the dip, with their velocities. -/
theorem dipJet_spec (h : T.IsLowDip Lc cable Rc x₀ r ρ c₀ e σ) {s : ℝ}
    (hs : |s - (x₀ - r / 4)| ≤ 15 * r / 32) :
    T.toTangleB.jetAt (dipCurve x₀ r ρ c₀ σ s) ∈ T.toTangleB.jets ∧
      ∃ k : ℝ, 0 < k ∧ (T.toTangleB.jetAt (dipCurve x₀ r ρ c₀ σ s)).2 =
        (k * e, k * e * deriv (dipDepth x₀ r ρ σ) s,
          k * e * deriv (dipHeight c₀ r) (s - (x₀ - r / 4))) := by
  obtain ⟨h1, k, hk, h2⟩ := T.toTangleB.jetAt_of_mem_orientedCarrier (h.dip_mem hs)
  refine ⟨h1, k, hk, ?_⟩
  rw [h2, deriv_dipCurve h.r_pos]
  simp [mul_assoc]

/-- Below the top of the collar every point of the tangle lies on a strand of the collar or on
the dip. -/
theorem jets_cases (h : T.IsLowDip Lc cable Rc x₀ r ρ c₀ e σ)
    {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ T.toTangleB.jets)
    (hz : j.1.2.2 ≤ dipHeight c₀ r (15 * r / 32)) :
    (∃ q ∈ Lc ++ cable ++ Rc, j = T.lineJet j.1.2.2 q) ∨
      ∃ s : ℝ, |s - (x₀ - r / 4)| ≤ 15 * r / 32 ∧
        j = T.toTangleB.jetAt (dipCurve x₀ r ρ c₀ σ s) := by
  have hoc : (j.1, j.2) ∈ T.toTangleB.orientedCarrier := T.toTangleB.jets_subset_orientedCarrier hj
  have e1 := T.toTangleB.eq_jetAt hj
  rcases (h.mem_iff j.1 j.2 hz).1 hoc with ⟨q, hq, hx, hy, -, -⟩ | ⟨s, hs, k, hk, hp, -⟩
  · refine Or.inl ⟨q, hq, ?_⟩
    have e2 : j.1 = (q.1, 0, j.1.2.2) := Prod.ext hx (Prod.ext hy rfl)
    rw [lineJet, ← e2]
    exact e1
  · refine Or.inr ⟨s, hs, ?_⟩
    rw [← hp]
    exact e1

/-- The dip reaches a height above its lowest point at exactly two points. -/
theorem eq_or_eq_of_dipHeight_eq (h : T.IsLowDip Lc cable Rc x₀ r ρ c₀ e σ) {s τ : ℝ}
    (hτ : 0 ≤ τ) (hz : dipHeight c₀ r (s - (x₀ - r / 4)) = dipHeight c₀ r τ) :
    s = x₀ - r / 4 - τ ∨ s = x₀ - r / 4 + τ := by
  rw [dipHeight_eq_iff h.c₀_pos h.r_pos, abs_of_nonneg hτ] at hz
  rcases (abs_eq hτ).1 hz with h1 | h1
  · exact Or.inr (by linarith)
  · exact Or.inl (by linarith)

/-- The points of a level of the collar: points of the strands of the collar, and the points of
the two legs of the dip. -/
theorem level_cases (h : T.IsLowDip Lc cable Rc x₀ r ρ c₀ e σ) {τ : ℝ} (hτ : 0 ≤ τ)
    (hτ' : τ ≤ 15 * r / 32) {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ T.toTangleB.jets)
    (hz : j.1.2.2 = dipHeight c₀ r τ) :
    (∃ q ∈ Lc ++ cable ++ Rc, j = T.lineJet (dipHeight c₀ r τ) q) ∨
      j = T.toTangleB.jetAt (dipCurve x₀ r ρ c₀ σ (x₀ - r / 4 - τ)) ∨
      j = T.toTangleB.jetAt (dipCurve x₀ r ρ c₀ σ (x₀ - r / 4 + τ)) := by
  have htop : j.1.2.2 ≤ dipHeight c₀ r (15 * r / 32) := by
    rw [hz, dipHeight_le_iff h.c₀_pos h.r_pos, abs_of_nonneg hτ,
      abs_of_pos (show (0 : ℝ) < 15 * r / 32 by have := h.r_pos; positivity)]
    exact hτ'
  rcases h.jets_cases hj htop with ⟨q, hq, e1⟩ | ⟨s, hs, e1⟩
  · exact Or.inl ⟨q, hq, hz ▸ e1⟩
  · have e2 : dipHeight c₀ r (s - (x₀ - r / 4)) = dipHeight c₀ r τ := by
      rw [← hz, e1]
      rfl
    rcases h.eq_or_eq_of_dipHeight_eq hτ e2 with rfl | rfl
    · exact Or.inr (Or.inl e1)
    · exact Or.inr (Or.inr e1)

end IsLowDip

namespace IsLowDip

/-- The heights of the levels of the collar. -/
theorem level_bounds (h : T.IsLowDip Lc cable Rc x₀ r ρ c₀ e σ) {τ : ℝ} (hτ : 0 ≤ τ)
    (hτ' : τ ≤ 15 * r / 32) :
    0 < dipHeight c₀ r τ ∧ dipHeight c₀ r τ ≤ dipHeight c₀ r (15 * r / 32) := by
  have hr := h.r_pos
  have hc := h.c₀_pos
  refine ⟨lt_of_lt_of_le (by positivity) (le_dipHeight hc hr τ), ?_⟩
  rw [dipHeight_le_iff hc hr, abs_of_nonneg hτ, abs_of_pos (show (0 : ℝ) < 15 * r / 32 by positivity)]
  exact hτ'

/-- The points of the strands of the collar are points of their levels. -/
theorem lineJet_mem_levelJets (h : T.IsLowDip Lc cable Rc x₀ r ρ c₀ e σ) {q : ℝ × Bool}
    (hq : q ∈ Lc ++ cable ++ Rc) {z : ℝ} (hz0 : 0 ≤ z) (hz : z ≤ dipHeight c₀ r (15 * r / 32)) :
    T.lineJet z q ∈ T.toTangleB.levelJets 0 T.width z := by
  have h1 := (h.lineJet_spec hq hz0 hz).1
  exact ⟨h1, rfl, (T.toTangleB.fst_mem_Ioo_of_mem_jets h1).1,
    (T.toTangleB.fst_mem_Ioo_of_mem_jets h1).2⟩

/-- The directions of the points of strands of the collar are the signs of the strands. -/
theorem jetSigns_lineJet (h : T.IsLowDip Lc cable Rc x₀ r ρ c₀ e σ) {z : ℝ} (hz0 : 0 ≤ z)
    (hz : z ≤ dipHeight c₀ r (15 * r / 32)) {l : List (ℝ × Bool)}
    (hl : ∀ q ∈ l, q ∈ Lc ++ cable ++ Rc) :
    jetSigns (l.map (T.lineJet z)) = l.map Prod.snd := by
  unfold jetSigns
  rw [List.map_map]
  refine List.map_congr_left fun q hq => ?_
  have h1 := (h.lineJet_spec (hl q hq) hz0 hz).2.2.2
  simp only [Function.comp]
  cases hq2 : q.2 <;> simp_all

/-- The left leg of the dip at the level of `τ`: it is directed downwards exactly when the dip
is run from left to right. -/
theorem leg_left (h : T.IsLowDip Lc cable Rc x₀ r ρ c₀ e σ) {τ : ℝ} (hτ : 0 < τ)
    (hτ' : τ ≤ 15 * r / 32) :
    T.toTangleB.jetAt (dipCurve x₀ r ρ c₀ σ (x₀ - r / 4 - τ)) ∈ T.toTangleB.jets ∧
      (T.toTangleB.jetAt (dipCurve x₀ r ρ c₀ σ (x₀ - r / 4 - τ))).1.2.2 = dipHeight c₀ r τ ∧
      (T.toTangleB.jetAt (dipCurve x₀ r ρ c₀ σ (x₀ - r / 4 - τ))).2.2.2 ≠ 0 ∧
      decide ((T.toTangleB.jetAt (dipCurve x₀ r ρ c₀ σ (x₀ - r / 4 - τ))).2.2.2 < 0) =
        decide (0 < e) := by
  have hr := h.r_pos
  have hc := h.c₀_pos
  have e1 : x₀ - r / 4 - τ - (x₀ - r / 4) = -τ := by ring
  have hs : |x₀ - r / 4 - τ - (x₀ - r / 4)| ≤ 15 * r / 32 := by
    rw [e1, abs_neg, abs_of_pos hτ]
    exact hτ'
  obtain ⟨h1, k, hk, h2⟩ := h.dipJet_spec hs
  have hd : deriv (dipHeight c₀ r) (x₀ - r / 4 - τ - (x₀ - r / 4)) < 0 := by
    rw [e1]
    exact deriv_dipHeight_neg hc hr (neg_lt_zero.2 hτ)
  have e3 : (T.toTangleB.jetAt (dipCurve x₀ r ρ c₀ σ (x₀ - r / 4 - τ))).2.2.2 =
      k * e * deriv (dipHeight c₀ r) (x₀ - r / 4 - τ - (x₀ - r / 4)) := by
    rw [h2]
  refine ⟨h1, ?_, ?_, ?_⟩
  · rw [jetAt_fst, dipCurve_snd_snd, e1, dipHeight_eq_iff hc hr, abs_neg]
  · rw [e3]
    rcases h.dir with rfl | rfl
    · exact (mul_neg_of_pos_of_neg (by linarith) hd).ne
    · exact (mul_pos_of_neg_of_neg (by linarith) hd).ne'
  · rw [e3, decide_eq_decide]
    rcases h.dir with rfl | rfl
    · have : k * 1 * deriv (dipHeight c₀ r) (x₀ - r / 4 - τ - (x₀ - r / 4)) < 0 :=
        mul_neg_of_pos_of_neg (by linarith) hd
      exact ⟨fun _ => one_pos, fun _ => this⟩
    · have : 0 < k * -1 * deriv (dipHeight c₀ r) (x₀ - r / 4 - τ - (x₀ - r / 4)) :=
        mul_pos_of_neg_of_neg (by linarith) hd
      exact ⟨fun hh => absurd hh (not_lt.2 this.le), fun hh => absurd hh (by norm_num)⟩

/-- The right leg of the dip at the level of `τ`: it is directed downwards exactly when the dip
is run from right to left, and it leans to the right. -/
theorem leg_right (h : T.IsLowDip Lc cable Rc x₀ r ρ c₀ e σ) {τ : ℝ} (hτ : 0 < τ)
    (hτ' : τ ≤ 15 * r / 32) :
    T.toTangleB.jetAt (dipCurve x₀ r ρ c₀ σ (x₀ - r / 4 + τ)) ∈ T.toTangleB.jets ∧
      (T.toTangleB.jetAt (dipCurve x₀ r ρ c₀ σ (x₀ - r / 4 + τ))).1.2.2 = dipHeight c₀ r τ ∧
      (T.toTangleB.jetAt (dipCurve x₀ r ρ c₀ σ (x₀ - r / 4 + τ))).2.2.2 ≠ 0 ∧
      (decide (e < 0) = true ↔
        (T.toTangleB.jetAt (dipCurve x₀ r ρ c₀ σ (x₀ - r / 4 + τ))).2.2.2 < 0) ∧
      0 < (T.toTangleB.jetAt (dipCurve x₀ r ρ c₀ σ (x₀ - r / 4 + τ))).2.1 /
        (T.toTangleB.jetAt (dipCurve x₀ r ρ c₀ σ (x₀ - r / 4 + τ))).2.2.2 := by
  have hr := h.r_pos
  have hc := h.c₀_pos
  have e1 : x₀ - r / 4 + τ - (x₀ - r / 4) = τ := by ring
  have hs : |x₀ - r / 4 + τ - (x₀ - r / 4)| ≤ 15 * r / 32 := by
    rw [e1, abs_of_pos hτ]
    exact hτ'
  obtain ⟨h1, k, hk, h2⟩ := h.dipJet_spec hs
  have hd : 0 < deriv (dipHeight c₀ r) (x₀ - r / 4 + τ - (x₀ - r / 4)) := by
    rw [e1]
    exact deriv_dipHeight_pos hc hr hτ
  have e3 : (T.toTangleB.jetAt (dipCurve x₀ r ρ c₀ σ (x₀ - r / 4 + τ))).2.2.2 =
      k * e * deriv (dipHeight c₀ r) (x₀ - r / 4 + τ - (x₀ - r / 4)) := by
    rw [h2]
  have e4 : (T.toTangleB.jetAt (dipCurve x₀ r ρ c₀ σ (x₀ - r / 4 + τ))).2.1 = k * e := by
    rw [h2]
  refine ⟨h1, ?_, ?_, ?_, ?_⟩
  · rw [jetAt_fst, dipCurve_snd_snd, e1]
  · rw [e3]
    rcases h.dir with rfl | rfl
    · exact (mul_pos (by linarith) hd).ne'
    · exact (mul_neg_of_neg_of_pos (by linarith) hd).ne
  · rw [e3, decide_eq_true_iff]
    rcases h.dir with rfl | rfl
    · have : 0 < k * 1 * deriv (dipHeight c₀ r) (x₀ - r / 4 + τ - (x₀ - r / 4)) :=
        mul_pos (by linarith) hd
      exact ⟨fun hh => absurd hh (by norm_num), fun hh => absurd hh (not_lt.2 this.le)⟩
    · have : k * -1 * deriv (dipHeight c₀ r) (x₀ - r / 4 + τ - (x₀ - r / 4)) < 0 :=
        mul_neg_of_neg_of_pos (by linarith) hd
      exact ⟨fun _ => this, fun _ => by norm_num⟩
  · rw [e3, e4]
    have hke : k * e ≠ 0 := by
      rcases h.dir with rfl | rfl
      · simp [hk.ne']
      · simp [hk.ne']
    rw [mul_comm (k * e), div_mul_cancel_right₀ hke]
    positivity

/-- No strand of the collar lies over a point of the left leg of the dip. -/
theorem line_ne_left (h : T.IsLowDip Lc cable Rc x₀ r ρ c₀ e σ) {q : ℝ × Bool}
    (hq : q ∈ Lc ++ cable ++ Rc) {τ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 15 * r / 32) :
    q.1 ≠ x₀ - r / 4 - τ := by
  have hr := h.r_pos
  rcases h.collar_pos hq with ⟨-, h1⟩ | ⟨-, h1, -⟩ | ⟨-, h1⟩ <;> intro h2 <;> linarith

/-- A strand of the collar over a point of the right leg of the dip is a strand of the cable. -/
theorem mem_cable_of_eq_right (h : T.IsLowDip Lc cable Rc x₀ r ρ c₀ e σ) {q : ℝ × Bool}
    (hq : q ∈ Lc ++ cable ++ Rc) {τ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 15 * r / 32)
    (hx : q.1 = x₀ - r / 4 + τ) : q ∈ cable := by
  have hr := h.r_pos
  rcases h.collar_pos hq with ⟨-, h1⟩ | ⟨h1, -, -⟩ | ⟨-, h1⟩
  · linarith
  · exact h1
  · linarith

/-- Above the lowest point of the dip, a level on which the right leg of the dip does not meet
the cable is regular. -/
theorem exists_isLevelWord_of_pos (h : T.IsLowDip Lc cable Rc x₀ r ρ c₀ e σ) {τ : ℝ}
    (hτ : 0 < τ) (hτ' : τ ≤ 15 * r / 32) (hreg : ∀ q ∈ cable, q.1 ≠ x₀ - r / 4 + τ) :
    ∃ l, T.toTangleB.IsLevelWord 0 T.width (dipHeight c₀ r τ) l := by
  obtain ⟨hz0, hz⟩ := h.level_bounds hτ.le hτ'
  obtain ⟨-, -, hL3, -⟩ := h.leg_left hτ hτ'
  obtain ⟨-, -, hR3, -, -⟩ := h.leg_right hτ hτ'
  refine exists_isLevelWord_of_finite (T.toTangleB.isClearLevel_zero_width _) ?_ ?_ ?_
  · refine ((List.finite_toSet ((Lc ++ cable ++ Rc).map (T.lineJet (dipHeight c₀ r τ)))).union
      ((finite_singleton
        (T.toTangleB.jetAt (dipCurve x₀ r ρ c₀ σ (x₀ - r / 4 + τ)))).insert
        (T.toTangleB.jetAt (dipCurve x₀ r ρ c₀ σ (x₀ - r / 4 - τ))))).subset ?_
    rintro j ⟨hj, hjz, -, -⟩
    rcases h.level_cases hτ.le hτ' hj hjz with ⟨q, hq, rfl⟩ | rfl | rfl
    · exact Or.inl (List.mem_map.2 ⟨q, hq, rfl⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro j ⟨hj, hjz, -, -⟩
    rcases h.level_cases hτ.le hτ' hj hjz with ⟨q, hq, rfl⟩ | rfl | rfl
    · exact (h.lineJet_spec hq hz0.le hz).2.2.1
    · exact hL3
    · exact hR3
  · rintro j ⟨hj, hjz, -, -⟩ j' ⟨hj', hjz', -, -⟩ hx
    rcases h.level_cases hτ.le hτ' hj hjz with ⟨q, hq, rfl⟩ | rfl | rfl <;>
      rcases h.level_cases hτ.le hτ' hj' hjz' with ⟨q', hq', rfl⟩ | rfl | rfl
    · rw [h.collar_inj hq hq' hx]
    · exact absurd hx (h.line_ne_left hq hτ hτ')
    · exact absurd hx (hreg q (h.mem_cable_of_eq_right hq hτ hτ' hx))
    · exact absurd hx.symm (h.line_ne_left hq' hτ hτ')
    · rfl
    · have hx' : x₀ - r / 4 - τ = x₀ - r / 4 + τ := hx
      linarith
    · exact absurd hx.symm (hreg q' (h.mem_cable_of_eq_right hq' hτ hτ' hx.symm))
    · have hx' : x₀ - r / 4 + τ = x₀ - r / 4 - τ := hx
      linarith
    · rfl

/-- The levels below the lowest point of the dip are regular. -/
theorem exists_isLevelWord_of_lt (h : T.IsLowDip Lc cable Rc x₀ r ρ c₀ e σ) {z : ℝ}
    (hz0 : 0 ≤ z) (hz : z < c₀ / 4) : ∃ l, T.toTangleB.IsLevelWord 0 T.width z l := by
  have hr := h.r_pos
  have hc := h.c₀_pos
  have hz' : z ≤ dipHeight c₀ r (15 * r / 32) := hz.le.trans h.quarter_lt.le
  have key : ∀ j ∈ T.toTangleB.levelJets 0 T.width z,
      ∃ q ∈ Lc ++ cable ++ Rc, j = T.lineJet z q := by
    rintro j ⟨hj, hjz, -, -⟩
    rcases h.jets_cases hj (hjz ▸ hz') with ⟨q, hq, e1⟩ | ⟨s, -, e1⟩
    · exact ⟨q, hq, hjz ▸ e1⟩
    · have e2 : dipHeight c₀ r (s - (x₀ - r / 4)) = z := by
        rw [← hjz, e1]
        rfl
      linarith [le_dipHeight hc hr (s - (x₀ - r / 4))]
  refine exists_isLevelWord_of_finite (T.toTangleB.isClearLevel_zero_width _) ?_ ?_ ?_
  · refine (List.finite_toSet ((Lc ++ cable ++ Rc).map (T.lineJet z))).subset fun j hj => ?_
    obtain ⟨q, hq, rfl⟩ := key j hj
    exact List.mem_map.2 ⟨q, hq, rfl⟩
  · intro j hj
    obtain ⟨q, hq, rfl⟩ := key j hj
    exact (h.lineJet_spec hq hz0 hz').2.2.1
  · intro j hj j' hj' hx
    obtain ⟨q, hq, rfl⟩ := key j hj
    obtain ⟨q', hq', rfl⟩ := key j' hj'
    rw [h.collar_inj hq hq' hx]

end IsLowDip

namespace IsLowDip

/-- The points of the level of the lowest point of the dip. -/
theorem level_cases_cup (h : T.IsLowDip Lc cable Rc x₀ r ρ c₀ e σ)
    {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ T.toTangleB.jets) (hz : j.1.2.2 = c₀ / 4) :
    (∃ q ∈ Lc ++ cable ++ Rc, j = T.lineJet (c₀ / 4) q) ∨
      j = T.toTangleB.jetAt (dipCurve x₀ r ρ c₀ σ (x₀ - r / 4)) := by
  rcases h.jets_cases hj (hz ▸ h.quarter_lt.le) with ⟨q, hq, e1⟩ | ⟨s, -, e1⟩
  · exact Or.inl ⟨q, hq, hz ▸ e1⟩
  · right
    have e2 : dipHeight c₀ r (s - (x₀ - r / 4)) = dipHeight c₀ r 0 := by
      rw [dipHeight_zero h.r_pos, ← hz, e1]
      rfl
    rw [dipHeight_eq_iff h.c₀_pos h.r_pos, abs_zero, abs_eq_zero, sub_eq_zero] at e2
    rw [e1, e2]

/-- The level of the lowest point of the dip reads as a cup between the strands on the left of
the dip and the strands of the cable and on its right. -/
theorem isLayerAt_cup (h : T.IsLowDip Lc cable Rc x₀ r ρ c₀ e σ) :
    T.toTangleB.IsLayerAt 0 T.width (c₀ / 4)
      ⟨Lc.map Prod.snd, Gen.cup (S := RibbonCat.sig) (decide (0 < e)),
        cable.map Prod.snd ++ Rc.map Prod.snd⟩ := by
  have hr := h.r_pos
  have hc := h.c₀_pos
  have hz0 : (0 : ℝ) ≤ c₀ / 4 := by positivity
  have hz := h.quarter_lt.le
  have hxm : |x₀ - r / 4 - (x₀ - r / 4)| ≤ 15 * r / 32 := by
    rw [sub_self, abs_zero]
    positivity
  obtain ⟨hm1, -⟩ := h.dipJet_spec hxm
  have hbox := T.toTangleB.fst_mem_Ioo_of_mem_jets hm1
  have hs := h.sorted
  rw [List.pairwise_append, List.pairwise_append] at hs
  obtain ⟨⟨hLc, hcab, -⟩, hRc, hLR⟩ := hs
  have hmemL : ∀ q ∈ Lc, q ∈ Lc ++ cable ++ Rc := fun q hq => by simp [hq]
  have hmemR : ∀ q ∈ cable ++ Rc, q ∈ Lc ++ cable ++ Rc := fun q hq => by
    rcases List.mem_append.1 hq with hq | hq <;> simp [hq]
  refine ⟨T.toTangleB.isClearLevel_zero_width _, x₀ - r / 4, hbox.1, hbox.2, ?_, ?_, ?_⟩
  · -- the cup
    show T.toTangleB.IsTurn (x₀ - r / 4, c₀ / 4) false (decide (0 < e))
    have hV : ContDiff ℝ ∞ fun x : ℝ => dipHeight c₀ r (x - (x₀ - r / 4)) :=
      (contDiff_dipHeight hr).comp (contDiff_id.sub contDiff_const)
    have e0 : dipHeight c₀ r (x₀ - r / 4 - (x₀ - r / 4)) = c₀ / 4 := by
      rw [sub_self, dipHeight_zero hr]
    have hε : 0 < min (r / 8) (dipHeight c₀ r (15 * r / 32) - c₀ / 4) :=
      lt_min (by positivity) (sub_pos.2 h.quarter_lt)
    have hmem : ((x₀ - r / 4, dipDepth x₀ r ρ σ (x₀ - r / 4),
        dipHeight c₀ r (x₀ - r / 4 - (x₀ - r / 4))),
        e • ((1 : ℝ), deriv (dipDepth x₀ r ρ σ) (x₀ - r / 4),
          deriv (fun x : ℝ => dipHeight c₀ r (x - (x₀ - r / 4))) (x₀ - r / 4))) ∈
        T.toTangleB.orientedCarrier := by
      have h1 := h.dip_mem hxm
      rw [deriv_dipCurve hr] at h1
      rw [deriv_comp_sub_const]
      exact h1
    have hgraph : ∀ p ∈ T.toTangleB.carrier,
        |p.1 - (x₀ - r / 4)| < min (r / 8) (dipHeight c₀ r (15 * r / 32) - c₀ / 4) →
        |p.2.2 - dipHeight c₀ r (x₀ - r / 4 - (x₀ - r / 4))| <
          min (r / 8) (dipHeight c₀ r (15 * r / 32) - c₀ / 4) →
        p = (p.1, dipDepth x₀ r ρ σ p.1, dipHeight c₀ r (p.1 - (x₀ - r / 4))) := by
      intro p hp h1 h2
      rw [← T.toTangleB.image_fst_orientedCarrier] at hp
      obtain ⟨⟨p', v⟩, hpv, rfl⟩ := hp
      have hz' : p'.2.2 ≤ dipHeight c₀ r (15 * r / 32) := by
        rw [e0] at h2
        have h3 := (abs_lt.1 h2).2
        have h4 := min_le_right (r / 8) (dipHeight c₀ r (15 * r / 32) - c₀ / 4)
        linarith
      rcases (h.mem_iff p' v hz').1 hpv with ⟨q, hq, hx, -⟩ | ⟨s, -, -, -, rfl, -⟩
      · exfalso
        have h3 := abs_lt.1 (lt_of_lt_of_le h1 (min_le_left _ _))
        have hx' : p'.1 = q.1 := hx
        rw [hx'] at h3
        rcases h.collar_pos hq with ⟨-, h4⟩ | ⟨-, h4, -⟩ | ⟨-, h4⟩ <;> linarith [h3.1, h3.2]
      · rfl
    have hcrit : deriv (fun x : ℝ => dipHeight c₀ r (x - (x₀ - r / 4))) (x₀ - r / 4) = 0 := by
      rw [deriv_comp_sub_const, sub_self, deriv_dipHeight_zero hr]
    have hmin : 0 < iteratedDeriv 2 (fun x : ℝ => dipHeight c₀ r (x - (x₀ - r / 4)))
        (x₀ - r / 4) := by
      have h1 := congrFun (iteratedDeriv_comp_sub_const 2 (dipHeight c₀ r) (x₀ - r / 4))
        (x₀ - r / 4)
      rw [h1, sub_self]
      exact iteratedDeriv_two_dipHeight_zero_pos hc hr
    have key := isTurn_of_graph (S := T.toTangleB) (Y := dipDepth x₀ r ρ σ)
      (V := fun x : ℝ => dipHeight c₀ r (x - (x₀ - r / 4))) hV (x₁ := x₀ - r / 4) (e := e) hε
      hmem hgraph hcrit hmin (by show 0 < dipHeight c₀ r (x₀ - r / 4 - (x₀ - r / 4)); rw [e0]; positivity)
      (by
        show dipHeight c₀ r (x₀ - r / 4 - (x₀ - r / 4)) < T.height
        rw [e0]
        exact h.quarter_lt.trans h.top_lt)
    rw [e0] at key
    exact key
  · -- the strands on the left
    refine ⟨Lc.map (T.lineJet (c₀ / 4)), fun j => ⟨fun hj => ?_, fun hj => ?_⟩, ?_, ?_, ?_⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hj
      obtain ⟨h1, h2, h3, -⟩ := h.lineJet_mem_levelJets (hmemL q hq) hz0 hz
      exact ⟨h1, h2, h3, by
        show q.1 < x₀ - r / 4
        linarith [h.left_lt q hq]⟩
    · obtain ⟨hj, hjz, -, hx1⟩ := hj
      rcases h.level_cases_cup hj hjz with ⟨q, hq, rfl⟩ | rfl
      · have hx1' : q.1 < x₀ - r / 4 := hx1
        rcases h.collar_pos hq with ⟨hq1, -⟩ | ⟨-, h1, -⟩ | ⟨-, h1⟩
        · exact List.mem_map.2 ⟨q, hq1, rfl⟩
        · linarith
        · linarith
      · exact absurd hx1 (lt_irrefl _)
    · exact List.pairwise_map.2 hLc
    · intro j hj
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hj
      exact (h.lineJet_spec (hmemL q hq) hz0 hz).2.2.1
    · exact (h.jetSigns_lineJet hz0 hz hmemL).symm
  · -- the strands on the right
    refine ⟨(cable ++ Rc).map (T.lineJet (c₀ / 4)), fun j => ⟨fun hj => ?_, fun hj => ?_⟩,
      ?_, ?_, ?_⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hj
      obtain ⟨h1, h2, -, h4⟩ := h.lineJet_mem_levelJets (hmemR q hq) hz0 hz
      refine ⟨h1, h2, ?_, h4⟩
      show x₀ - r / 4 < q.1
      rcases List.mem_append.1 hq with hq | hq
      · linarith [(abs_le.1 (h.cable_mem q hq)).1]
      · linarith [h.right_gt q hq]
    · obtain ⟨hj, hjz, hx0, -⟩ := hj
      rcases h.level_cases_cup hj hjz with ⟨q, hq, rfl⟩ | rfl
      · have hx0' : x₀ - r / 4 < q.1 := hx0
        rcases h.collar_pos hq with ⟨-, h1⟩ | ⟨hq1, -, -⟩ | ⟨hq1, -⟩
        · linarith
        · exact List.mem_map.2 ⟨q, List.mem_append_left _ hq1, rfl⟩
        · exact List.mem_map.2 ⟨q, List.mem_append_right _ hq1, rfl⟩
      · exact absurd hx0 (lt_irrefl _)
    · exact List.pairwise_map.2 (List.pairwise_append.2 ⟨hcab, hRc, fun q hq q' hq' =>
        hLR q (List.mem_append_right _ hq) q' hq'⟩)
    · intro j hj
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hj
      exact (h.lineJet_spec (hmemR q hq) hz0 hz).2.2.1
    · rw [h.jetSigns_lineJet hz0 hz hmemR, List.map_append]

end IsLowDip

namespace IsLowDip

/-- The level at which the right leg of the dip passes the strand `b` of the cable reads as a
crossing: on its left the strands on the left of the dip, the left leg of the dip and the
strands of the cable before `b`, on its right the other strands of the cable and the strands on
the right. The right leg is in front exactly when `σ < 0`. -/
theorem isLayerAt_cross (h : T.IsLowDip Lc cable Rc x₀ r ρ c₀ e σ) {done rest : List (ℝ × Bool)}
    {b : ℝ × Bool} (hcab : cable = done ++ b :: rest) :
    T.toTangleB.IsLayerAt 0 T.width (dipHeight c₀ r (b.1 - (x₀ - r / 4)))
      ⟨Lc.map Prod.snd ++ decide (0 < e) :: done.map Prod.snd,
        Gen.box (S := RibbonCat.sig) (decide (σ < 0), decide (e < 0), b.2),
        rest.map Prod.snd ++ Rc.map Prod.snd⟩ := by
  have hr := h.r_pos
  have hc := h.c₀_pos
  have hρ := h.ρ_pos
  have hb : b ∈ cable := by
    rw [hcab]
    simp
  have hbc : b ∈ Lc ++ cable ++ Rc := by simp [hb]
  have hb1 := abs_le.1 (h.cable_mem b hb)
  have hτ : 0 < b.1 - (x₀ - r / 4) := by linarith [hb1.1]
  have hτ' : b.1 - (x₀ - r / 4) ≤ 15 * r / 32 := by linarith [hb1.2]
  have e1 : x₀ - r / 4 + (b.1 - (x₀ - r / 4)) = b.1 := by ring
  obtain ⟨hz0, hz⟩ := h.level_bounds hτ.le hτ'
  obtain ⟨hL1, hL2, hL3, hL4⟩ := h.leg_left hτ hτ'
  obtain ⟨hR1, hR2, hR3, hR4, hR5⟩ := h.leg_right hτ hτ'
  rw [e1] at hR1 hR2 hR3 hR4 hR5
  obtain ⟨hB1, hB2, hB3, hB4⟩ := h.lineJet_spec hbc hz0.le hz
  have hs := h.sorted
  rw [List.pairwise_append, List.pairwise_append] at hs
  obtain ⟨⟨hLc, hcab', -⟩, hRc, -⟩ := hs
  rw [hcab, List.pairwise_append, List.pairwise_cons] at hcab'
  obtain ⟨hdone, ⟨hbrest, hrest⟩, hdb⟩ := hcab'
  have hdc : ∀ q ∈ done, q ∈ cable := fun q hq => by
    rw [hcab]
    exact List.mem_append_left _ hq
  have hrc : ∀ q ∈ rest, q ∈ cable := fun q hq => by
    rw [hcab]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ hq)
  have hmemL : ∀ q ∈ Lc, q ∈ Lc ++ cable ++ Rc := fun q hq => by simp [hq]
  have hmemD : ∀ q ∈ done, q ∈ Lc ++ cable ++ Rc := fun q hq => by simp [hdc q hq]
  have hmemR : ∀ q ∈ rest ++ Rc, q ∈ Lc ++ cable ++ Rc := fun q hq => by
    rcases List.mem_append.1 hq with hq | hq
    · simp [hrc q hq]
    · simp [hq]
  have hmem : ∀ j, j ∈ T.toTangleB.levelJets 0 T.width (dipHeight c₀ r (b.1 - (x₀ - r / 4))) ↔
      j ∈ Lc.map (T.lineJet (dipHeight c₀ r (b.1 - (x₀ - r / 4)))) ++
          T.toTangleB.jetAt (dipCurve x₀ r ρ c₀ σ (x₀ - r / 4 - (b.1 - (x₀ - r / 4)))) ::
            done.map (T.lineJet (dipHeight c₀ r (b.1 - (x₀ - r / 4)))) ∨
        j = T.toTangleB.jetAt (dipCurve x₀ r ρ c₀ σ b.1) ∨
        j = T.lineJet (dipHeight c₀ r (b.1 - (x₀ - r / 4))) b ∨
        j ∈ (rest ++ Rc).map (T.lineJet (dipHeight c₀ r (b.1 - (x₀ - r / 4)))) := by
    intro j
    constructor
    · rintro ⟨hj, hjz, -, -⟩
      rcases h.level_cases hτ.le hτ' hj hjz with ⟨q, hq, rfl⟩ | rfl | rfl
      · rw [hcab] at hq
        simp only [List.mem_append, List.mem_cons] at hq
        rcases hq with (hq | hq | rfl | hq) | hq
        · exact Or.inl (List.mem_append_left _ (List.mem_map.2 ⟨q, hq, rfl⟩))
        · exact Or.inl (List.mem_append_right _
            (List.mem_cons_of_mem _ (List.mem_map.2 ⟨q, hq, rfl⟩)))
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (List.mem_map.2 ⟨q, List.mem_append_left _ hq, rfl⟩)))
        · exact Or.inr (Or.inr (Or.inr (List.mem_map.2 ⟨q, List.mem_append_right _ hq, rfl⟩)))
      · exact Or.inl (List.mem_append_right _ List.mem_cons_self)
      · rw [e1]
        exact Or.inr (Or.inl rfl)
    · rintro (hj | rfl | rfl | hj)
      · rcases List.mem_append.1 hj with hj | hj
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hj
          exact h.lineJet_mem_levelJets (hmemL q hq) hz0.le hz
        · rcases List.mem_cons.1 hj with rfl | hj
          · exact ⟨hL1, hL2, (T.toTangleB.fst_mem_Ioo_of_mem_jets hL1).1,
              (T.toTangleB.fst_mem_Ioo_of_mem_jets hL1).2⟩
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hj
            exact h.lineJet_mem_levelJets (hmemD q hq) hz0.le hz
      · exact ⟨hR1, hR2, (T.toTangleB.fst_mem_Ioo_of_mem_jets hR1).1,
          (T.toTangleB.fst_mem_Ioo_of_mem_jets hR1).2⟩
      · exact h.lineJet_mem_levelJets hbc hz0.le hz
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hj
        exact h.lineJet_mem_levelJets (hmemR q hq) hz0.le hz
  have key := isLayerAt_of_cross (T := T.toTangleB) (p := decide (σ < 0)) (s := decide (e < 0))
    (t := b.2) (T.toTangleB.isClearLevel_zero_width _) hmem rfl ?_ hR3 hB3 ?_ ?_ hR4 hB4 ?_ ?_
    ?_ ?_ ?_ ?_
  · have eL : jetSigns (Lc.map (T.lineJet (dipHeight c₀ r (b.1 - (x₀ - r / 4)))) ++
          T.toTangleB.jetAt (dipCurve x₀ r ρ c₀ σ (x₀ - r / 4 - (b.1 - (x₀ - r / 4)))) ::
            done.map (T.lineJet (dipHeight c₀ r (b.1 - (x₀ - r / 4))))) =
        Lc.map Prod.snd ++ decide (0 < e) :: done.map Prod.snd := by
      have h1 := h.jetSigns_lineJet hz0.le hz hmemL
      have h2 := h.jetSigns_lineJet hz0.le hz hmemD
      unfold jetSigns at h1 h2 ⊢
      rw [List.map_append, List.map_cons, h1, h2, hL4]
    have eR : jetSigns ((rest ++ Rc).map (T.lineJet (dipHeight c₀ r (b.1 - (x₀ - r / 4))))) =
        rest.map Prod.snd ++ Rc.map Prod.snd := by
      rw [h.jetSigns_lineJet hz0.le hz hmemR, List.map_append]
    rw [eL, eR] at key
    exact key
  · -- the two branches have different depths
    show dipDepth x₀ r ρ σ b.1 ≠ 0
    exact h.dipDepth_ne_zero hbc (abs_le.2 ⟨by linarith, by linarith⟩)
  · -- the right leg has the larger slope
    rw [hB2, zero_div]
    exact hR5
  · -- the right leg is in front exactly when `σ < 0`
    show decide (σ < 0) = true ↔ dipDepth x₀ r ρ σ b.1 < 0
    rw [decide_eq_true_iff, dipDepth_of_abs_le hr (h.cable_mem b hb)]
    have hρ4 : 0 < ρ / 4 := by positivity
    rcases h.sign with rfl | rfl
    · exact ⟨fun hh => absurd hh (by norm_num), fun hh => by linarith⟩
    · exact ⟨fun _ => by linarith, fun _ => by norm_num⟩
  · -- the points on the left are ordered
    rw [List.pairwise_append]
    refine ⟨List.pairwise_map.2 hLc, List.pairwise_cons.2 ⟨?_, List.pairwise_map.2 hdone⟩, ?_⟩
    · intro j hj
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hj
      show x₀ - r / 4 - (b.1 - (x₀ - r / 4)) < q.1
      linarith [(abs_le.1 (h.cable_mem q (hdc q hq))).1]
    · intro j hj j' hj'
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hj
      have h1 := h.left_lt q hq
      rcases List.mem_cons.1 hj' with rfl | hj'
      · show q.1 < x₀ - r / 4 - (b.1 - (x₀ - r / 4))
        linarith
      · obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hj'
        show q.1 < q'.1
        linarith [(abs_le.1 (h.cable_mem q' (hdc q' hq'))).1]
  · -- the points on the right are ordered
    refine List.pairwise_map.2 (List.pairwise_append.2 ⟨hrest, hRc, fun q hq q' hq' => ?_⟩)
    show q.1 < q'.1
    linarith [(abs_le.1 (h.cable_mem q (hrc q hq))).2, h.right_gt q' hq']
  · -- the points on the left lie on the left of the crossing
    intro j hj
    rcases List.mem_append.1 hj with hj | hj
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hj
      show q.1 < b.1
      linarith [h.left_lt q hq]
    · rcases List.mem_cons.1 hj with rfl | hj
      · show x₀ - r / 4 - (b.1 - (x₀ - r / 4)) < b.1
        linarith
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hj
        exact hdb q hq b List.mem_cons_self
  · -- the points on the right lie on the right of the crossing
    intro j hj
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hj
    show b.1 < q.1
    rcases List.mem_append.1 hq with hq | hq
    · exact hbrest q hq
    · linarith [h.right_gt q hq]
  · -- the points on the left are regular
    intro j hj
    rcases List.mem_append.1 hj with hj | hj
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hj
      exact (h.lineJet_spec (hmemL q hq) hz0.le hz).2.2.1
    · rcases List.mem_cons.1 hj with rfl | hj
      · exact hL3
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hj
        exact (h.lineJet_spec (hmemD q hq) hz0.le hz).2.2.1
  · -- the points on the right are regular
    intro j hj
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hj
    exact (h.lineJet_spec (hmemR q hq) hz0.le hz).2.2.1

/-- The levels at which the right leg of the dip passes the strands of the cable read as the
word of the passage. -/
theorem forall₂_isLayerAt_cross (h : T.IsLowDip Lc cable Rc x₀ r ρ c₀ e σ) :
    ∀ done rest : List (ℝ × Bool), cable = done ++ rest →
      List.Forall₂ (T.toTangleB.IsLayerAt 0 T.width)
        (rest.map fun b => dipHeight c₀ r (b.1 - (x₀ - r / 4)))
        (RibbonCat.strandPass (decide (σ < 0)) (decide (e < 0))
          (Lc.map Prod.snd ++ decide (0 < e) :: done.map Prod.snd) (rest.map Prod.snd)
          (Rc.map Prod.snd)) := by
  intro done rest
  induction rest generalizing done with
  | nil => intro _; exact List.Forall₂.nil
  | cons b rest ih =>
    intro hcab
    rw [List.map_cons, List.map_cons, RibbonCat.strandPass]
    refine List.Forall₂.cons (h.isLayerAt_cross hcab) ?_
    have h1 := ih (done ++ [b]) (by rw [hcab]; simp)
    simpa [List.append_assoc] using h1

/-- **The word of a dip in the bottom collar.** Below the height `dipHeight c₀ r (7 * r / 16)`
a framed tangle with a dip in its bottom collar reads as a cup followed by the passage of its
right leg across the strands of the cable: in front of them for `σ < 0`, behind them
otherwise. -/
theorem isWordIn (h : T.IsLowDip Lc cable Rc x₀ r ρ c₀ e σ) :
    T.toTangleB.IsWordIn 0 T.width 0 (dipHeight c₀ r (7 * r / 16)) []
      (RibbonCat.dipSlabs (decide (σ < 0)) (decide (0 < e)) (Lc.map Prod.snd)
        (cable.map Prod.snd) (Rc.map Prod.snd)) := by
  have hr := h.r_pos
  have hc := h.c₀_pos
  have hne : (!decide (0 < e)) = decide (e < 0) := by
    rcases h.dir with rfl | rfl <;> simp
  have hs := h.sorted
  rw [List.pairwise_append, List.pairwise_append] at hs
  obtain ⟨⟨-, hcab, -⟩, -, -⟩ := hs
  have hpos : ∀ b ∈ cable, 0 < b.1 - (x₀ - r / 4) ∧ b.1 - (x₀ - r / 4) < 7 * r / 16 :=
    fun b hb => by
      have h1 := abs_le.1 (h.cable_mem b hb)
      exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  unfold RibbonCat.dipSlabs
  rw [hne]
  refine isWordIn_of_forall₂_isLayerAt
    (zs := c₀ / 4 :: cable.map fun b => dipHeight c₀ r (b.1 - (x₀ - r / 4))) ?_ ?_ ?_ ?_
  · -- the levels of the nodes increase
    rw [List.pairwise_cons]
    refine ⟨fun z hz => ?_, ?_⟩
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hz
      rw [← dipHeight_zero (c := c₀) hr, dipHeight_lt_iff hc hr, abs_zero, abs_pos]
      exact (hpos b hb).1.ne'
    · rw [List.pairwise_map]
      refine hcab.imp_of_mem fun {b b'} hb hb' hlt => ?_
      rw [dipHeight_lt_iff hc hr, abs_of_pos (hpos b hb).1, abs_of_pos (hpos b' hb').1]
      linarith
  · -- the nodes lie inside the window
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · refine ⟨by positivity, ?_⟩
      rw [← dipHeight_zero (c := c₀) hr, dipHeight_lt_iff hc hr, abs_zero, abs_pos]
      positivity
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hz
      refine ⟨lt_of_lt_of_le (by positivity) (le_dipHeight hc hr _), ?_⟩
      rw [dipHeight_lt_iff hc hr, abs_of_pos (hpos b hb).1,
        abs_of_pos (show (0 : ℝ) < 7 * r / 16 by positivity)]
      exact (hpos b hb).2
  · -- the layers
    refine List.Forall₂.cons h.isLayerAt_cup ?_
    have h1 := h.forall₂_isLayerAt_cross [] cable rfl
    simpa using h1
  · -- the other levels are regular
    intro z hz hnot
    rcases lt_trichotomy z (c₀ / 4) with hlt | rfl | hgt
    · exact h.exists_isLevelWord_of_lt hz.1 hlt
    · exact absurd List.mem_cons_self hnot
    · obtain ⟨τ, hτ, rfl⟩ : ∃ τ ∈ Icc (0 : ℝ) (7 * r / 16), dipHeight c₀ r τ = z := by
        have h1 := intermediate_value_Icc (show (0 : ℝ) ≤ 7 * r / 16 by positivity)
          (contDiff_dipHeight (c := c₀) hr).continuous.continuousOn
        exact h1 ⟨by rw [dipHeight_zero hr]; exact hgt.le, hz.2⟩
      have hτ0 : 0 < τ := by
        rcases hτ.1.eq_or_lt with rfl | h0
        · rw [dipHeight_zero hr] at hgt
          exact absurd hgt (lt_irrefl _)
        · exact h0
      refine h.exists_isLevelWord_of_pos hτ0 (by linarith [hτ.2]) fun q hq hx => hnot ?_
      refine List.mem_cons_of_mem _ (List.mem_map.2 ⟨q, hq, ?_⟩)
      rw [hx]
      congr 1
      ring

end IsLowDip

end FramedTangleB
