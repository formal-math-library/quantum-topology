import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.Frame

/-!
# Returns and runs

A curve returns to a circle of a necklace when it leaves it, crosses only neighbours of the
circle, no two times in a row the same one, and comes back. Then it runs through the quarters
along one side of the circle, half turn by half turn; in a frame this is a run.

## Main definitions

* `Canon.Necklace.IsReturn`: a return to a circle.
* `Canon.Necklace.Frame.IsRun`: a return between two crossings, read in a frame.

## Main results

* `Canon.Necklace.IsReturn.exists_isRun`: a return between two crossings is a run.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff Real

namespace Canon.Necklace

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {n : ℕ}
  (N : Necklace F n)

/-- The times `t 0 < … < t (m + 1)` are successive meetings of the curve with the necklace, the
first and the last with the circle `i`, the others crossings of its neighbours, of which no two
in a row are of one circle. -/
structure IsReturn (β : ℝ → F) (i : ZMod n) (m : ℕ) (t : ℕ → ℝ) : Prop where
  lt_succ : ∀ k ≤ m, t k < t (k + 1)
  notMem : ∀ k ≤ m, ∀ s ∈ Ioo (t k) (t (k + 1)), β s ∉ N.graph
  mem_first : β (t 0) ∈ N.core i
  mem_last : β (t (m + 1)) ∈ N.core i
  crossing : ∀ k, 1 ≤ k → k ≤ m → ∃ j, (j = i - 1 ∨ j = i + 1) ∧ N.IsCrossing β (t k) j
  alternate : ∀ k, 1 ≤ k → k < m → ∀ j, β (t k) ∈ N.core j → β (t (k + 1)) ∉ N.core j

variable {N}

/-- The times `t 0, …, t (m + 1)`, in either order, are crossings of the curve which goes from the
circle through the pieces `l, …, l + m` of the frame one after the other and back to the circle. -/
structure Frame.IsRun {i : ZMod n} (Φ : N.Frame i) (β : ℝ → F) (l m : ℕ) (t : ℕ → ℝ) : Prop where
  isCrossing : ∀ k ≤ m + 1, ∃ j, N.IsCrossing β (t k) j
  ne : ∀ k ≤ m, t k ≠ t (k + 1)
  mapsTo : ∀ k ≤ m, MapsTo β (uIoo (t k) (t (k + 1))) (N.quarter (Φ.piece (l + k)))
  first : ∃ a ∈ Ioo (((l : ℝ) - 1) / 2) ((l : ℝ) / 2), β (t 0) = Φ.band (a, 0)
  middle : ∀ k, 1 ≤ k → k ≤ m →
    ∃ s ∈ Ioo (0 : ℝ) (1 / 2), β (t k) = Φ.arc (decide (Even (l + k))) (s, 0)
  last : ∃ b ∈ Ioo ((((l + m : ℕ) : ℝ) - 1) / 2) (((l + m : ℕ) : ℝ) / 2),
    β (t (m + 1)) = Φ.band (b, 0)

/-- Between two meetings a curve stays in one quarter. -/
theorem exists_mapsTo_quarter {β : ℝ → F} (hβ : Continuous β) {a b : ℝ}
    (h : ∀ s ∈ Ioo a b, β s ∉ N.graph) :
    ∃ u : Bool → Bool, ∀ s ∈ Ioo a b, ∀ c, N.side c (β s) = u c := by
  refine ⟨fun c => N.side c (β ((a + b) / 2)), fun s hs c => ?_⟩
  refine decide_eq_decide.2 (TwoSidedLift.pos_iff_of_isPreconnected
    ((N.height c).continuous.comp hβ) isPreconnected_Ioo
    (fun z hz h0 => h z hz (N.mem_graph_iff.2 ⟨c, h0⟩)) hs ?_)
  constructor <;> linarith [hs.1, hs.2]

/-- At a crossing between two quarters the other function keeps its side, that of the circle
changes. -/
theorem IsCrossing.side_eq {β : ℝ → F} {a t b : ℝ} {j : ZMod n} (h : N.IsCrossing β t j)
    (hat : a < t) (htb : t < b) {u v : Bool → Bool}
    (hu : ∀ s ∈ Ioo a t, ∀ c, N.side c (β s) = u c)
    (hv : ∀ s ∈ Ioo t b, ∀ c, N.side c (β s) = v c) :
    u (!N.plane j) = N.side (!N.plane j) (β t) ∧ v (!N.plane j) = N.side (!N.plane j) (β t) ∧
      v (N.plane j) = !u (N.plane j) := by
  obtain ⟨-, hsame, c, hl, hr⟩ := h.eventually_side
  obtain ⟨s, hs, h1, h2⟩ := ((Filter.Eventually.filter_mono nhdsWithin_le_nhds hsame).and
    (hl.and (Ioo_mem_nhdsLT hat))).exists
  obtain ⟨s', hs', h1', h2'⟩ := ((Filter.Eventually.filter_mono nhdsWithin_le_nhds hsame).and
    (hr.and (Ioo_mem_nhdsGT htb))).exists
  exact ⟨(hu s h2 _).symm.trans hs, (hv s' h2' _).symm.trans hs',
    by rw [← hu s h2, ← hv s' h2', h1, h1']⟩

/-- In a band of a circle the other function changes its side under the mirror at a vertex. -/
theorem IsCircleBand.side_neg {e : ℝ × ℝ → F} {i : ZMod n} (he : N.IsCircleBand e i) {x : ℝ}
    (hx : Real.sin (2 * π * x) ≠ 0) :
    N.side (!N.plane i) (e (-x, 0)) = !N.side (!N.plane i) (e (x, 0)) := by
  obtain ⟨ε, η, m, hε, -, he⟩ := he
  rw [he, he, N.side_not_band, N.side_not_band, ← decide_not, decide_eq_decide, not_lt]
  rw [show 2 * π * (ε * -x + (m : ℝ) / 2) = -(ε * (2 * π * x)) + m * π by ring,
    show 2 * π * (ε * x + (m : ℝ) / 2) = ε * (2 * π * x) + m * π by ring,
    Real.sin_add_int_mul_pi, Real.sin_add_int_mul_pi, Real.sin_neg]
  have h1 : ((-1 : ℝ) ^ m) = 1 ∨ ((-1 : ℝ) ^ m) = -1 := by
    rw [neg_one_zpow_eq_ite]; split_ifs <;> simp
  have h2 : Real.sin (ε * (2 * π * x)) ≠ 0 := by rcases hε with rfl | rfl <;> simpa
  rcases h1 with h | h <;> rw [h] <;> constructor <;> intro hh
  · linarith
  · linarith [lt_of_le_of_ne (by linarith : Real.sin (ε * (2 * π * x)) ≤ 0) h2]
  · linarith
  · linarith [lt_of_le_of_ne (by linarith : (0 : ℝ) ≤ Real.sin (ε * (2 * π * x))) h2.symm]

/-- A crossing point of a circle has a coordinate at no vertex in each band of the circle. -/
theorem IsCrossing.exists_axis {β : ℝ → F} {t : ℝ} {i : ZMod n} (h : N.IsCrossing β t i)
    {e : ℝ × ℝ → F} (he : N.IsCircleBand e i) :
    ∃ x, β t = e (x, 0) ∧ Real.sin (2 * π * x) ≠ 0 := by
  obtain ⟨γ, -, hu, h0, -, hs⟩ := he.exists_coord_axis h
  exact ⟨(γ t).1, by rw [hu.self_of_nhds, comp_apply, ← h0], hs⟩

/-- A crossing of the circle next to the quarter of the piece `k` lies over its half turn. -/
theorem Frame.exists_band_eq {i : ZMod n} (Φ : N.Frame i) {β : ℝ → F} {t : ℝ}
    (h : N.IsCrossing β t i) {k : ℕ}
    (hk : N.side (!N.plane i) (β t) = bif decide (Even k) then Φ.other else !Φ.other) :
    ∃ x ∈ Ioo (((k : ℝ) - 1) / 2) ((k : ℝ) / 2), β t = Φ.band (x, 0) := by
  obtain ⟨x, hx, hs⟩ := h.exists_axis Φ.isCircleBand
  set l : ℤ := ⌊x - ((k : ℝ) - 1) / 2⌋
  have h1 : ((k : ℝ) - 1) / 2 ≤ x - l := by linarith [Int.floor_le (x - ((k : ℝ) - 1) / 2)]
  have h2 : x - l < ((k : ℝ) + 1) / 2 := by
    linarith [Int.lt_floor_add_one (x - ((k : ℝ) - 1) / 2)]
  have hsl : Real.sin (2 * π * (x - l)) = Real.sin (2 * π * x) := by
    rw [show 2 * π * (x - (l : ℝ)) = 2 * π * x - l * (2 * π) by ring,
      Real.sin_sub_int_mul_two_pi]
  have hb : β t = Φ.band (x - l, 0) := by
    rw [hx, ← Φ.isCircleBand.isAnnularBand.apply_add_int (x - l) 0 l, sub_add_cancel]
  have hz : ∀ p : ℤ, x - (l : ℝ) ≠ (p : ℝ) / 2 := fun p hp => hs (by
    rw [← hsl, hp, show 2 * π * ((p : ℝ) / 2) = p * π by ring, Real.sin_int_mul_pi])
  have hne : ((k : ℝ) - 1) / 2 < x - l :=
    h1.lt_of_ne' (by simpa using hz ((k : ℤ) - 1))
  refine ⟨x - l, ⟨hne, not_le.1 fun hle => ?_⟩, hb⟩
  have h3 : x - l ∈ Ioo ((((k + 1 : ℕ) : ℝ) - 1) / 2) (((k + 1 : ℕ) : ℝ) / 2) :=
    ⟨by push_cast; linarith [hle.lt_of_ne' (by simpa using hz k)], by push_cast; linarith⟩
  obtain ⟨h0, hi⟩ := Frame.sin_neg_iff h3
  rw [hb, Φ.side_other _ _ h0] at hk
  simp only [hi, Nat.even_add_one] at hk
  cases h : decide (Even k) <;> cases ho : Φ.other <;> simp_all [- Nat.not_even_iff_odd]

/-- A crossing of a neighbour on the side above lies on the first half of its arc. -/
theorem Frame.exists_arc_eq {i : ZMod n} (Φ : N.Frame i) {β : ℝ → F} {t : ℝ} {b : Bool}
    (h : N.IsCrossing β t (Φ.nbr b)) (hk : N.side (N.plane i) (β t) = Φ.above) :
    ∃ s ∈ Ioo (0 : ℝ) (1 / 2), β t = Φ.arc b (s, 0) := by
  obtain ⟨x, hx, hs⟩ := h.exists_axis (Φ.isCircleBand_arc b)
  set l : ℤ := ⌊x + 1 / 2⌋
  have h1 : -(1 : ℝ) / 2 ≤ x - l := by linarith [Int.floor_le (x + 1 / 2)]
  have h2 : x - l < 1 / 2 := by linarith [Int.lt_floor_add_one (x + 1 / 2)]
  have hsl : Real.sin (2 * π * (x - l)) ≠ 0 := by
    rwa [show 2 * π * (x - (l : ℝ)) = 2 * π * x - l * (2 * π) by ring,
      Real.sin_sub_int_mul_two_pi]
  have hb : β t = Φ.arc b (x - l, 0) := by
    rw [hx, ← (Φ.isCircleBand_arc b).isAnnularBand.apply_add_int (x - l) 0 l, sub_add_cancel]
  refine ⟨x - l, ⟨not_le.1 fun hle => ?_, h2⟩, hb⟩
  have hne : x - l ≠ 0 := fun h0 => hsl (by simp [h0])
  have hne' : x - l ≠ -(1 : ℝ) / 2 := fun h0 => hsl (by
    rw [h0, show 2 * π * (-(1 : ℝ) / 2) = -π by ring, Real.sin_neg, Real.sin_pi, neg_zero])
  have hpl : (!N.plane (Φ.nbr b)) = N.plane i := by rw [Φ.plane_nbr, Bool.not_not]
  have := (Φ.isCircleBand_arc b).side_neg (x := -(x - l)) (by
    rw [mul_neg, Real.sin_neg]
    exact neg_ne_zero.2 hsl)
  rw [neg_neg, hpl, ← hb, hk, Φ.side_arc b _ ⟨by linarith [hle.lt_of_ne hne],
    by linarith [h1.lt_of_ne' hne']⟩] at this
  simp at this

/-- **A return between two crossings is a run.** -/
theorem IsReturn.exists_isRun [T2Space F] {β : ℝ → F} (hβ : Continuous β) {i : ZMod n} {m : ℕ}
    {t : ℕ → ℝ} (h : N.IsReturn β i m t) (h0 : N.IsCrossing β (t 0) i)
    (h1 : N.IsCrossing β (t (m + 1)) i) : ∃ Φ : N.Frame i, Φ.IsRun β 0 m t := by
  choose! u hu using fun k (hk : k ≤ m) => exists_mapsTo_quarter hβ (h.notMem k hk)
  have hnb : ∀ j, (j = i - 1 ∨ j = i + 1) → N.plane j = !N.plane i := by
    rintro j (rfl | rfl)
    exacts [N.plane_sub_one i, N.plane_add_one i]
  have hstep : ∀ k, 1 ≤ k → k ≤ m →
      N.side (N.plane i) (β (t k)) = u (k - 1) (N.plane i) ∧
        u k (N.plane i) = u (k - 1) (N.plane i) ∧
        u k (!N.plane i) = !u (k - 1) (!N.plane i) := by
    intro k hk1 hkm
    obtain ⟨j, hj, hc⟩ := h.crossing k hk1 hkm
    obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    have h' := hc.side_eq (h.lt_succ k (by omega)) (h.lt_succ (k + 1) hkm) (hu k (by omega))
      (hu (k + 1) hkm)
    rw [hnb j hj, Bool.not_not] at h'
    exact ⟨h'.1.symm, h'.2.1.trans h'.1.symm, h'.2.2⟩
  have hall : ∀ k ≤ m, u k (N.plane i) = u 0 (N.plane i) ∧
      u k (!N.plane i) = bif decide (Even k) then u 0 (!N.plane i) else !u 0 (!N.plane i) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨-, e1, e2⟩ := hstep (k + 1) (by omega) hk
      rw [Nat.add_sub_cancel] at e1 e2
      obtain ⟨i1, i2⟩ := ih (by omega)
      refine ⟨e1.trans i1, ?_⟩
      rw [e2, i2]
      simp only [Nat.even_add_one, decide_not]
      cases decide (Even k) <;> simp
  obtain ⟨j, hj, hj1⟩ : ∃ j, (j = i - 1 ∨ j = i + 1) ∧ (1 ≤ m → N.IsCrossing β (t 1) j) := by
    by_cases hm : 1 ≤ m
    · obtain ⟨j, hj, hc⟩ := h.crossing 1 le_rfl hm
      exact ⟨j, hj, fun _ => hc⟩
    · exact ⟨i - 1, .inl rfl, fun h' => absurd h' hm⟩
  obtain ⟨Φ, hσ, hω, hfst⟩ := exists_frame (N := N) i (u 0 (N.plane i)) (u 0 (!N.plane i)) hj
  have hlab : ∀ k, 1 ≤ k → k ≤ m → N.IsCrossing β (t k) (Φ.nbr (decide (Even k))) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact fun hm => by simpa [hfst] using hj1 hm
    | succ k hk ih =>
      intro hkm
      obtain ⟨j', hj', hc⟩ := h.crossing (k + 1) (by omega) hkm
      have hne : j' ≠ Φ.nbr (decide (Even k)) := fun e => h.alternate k hk (by omega) _
        ((ih (by omega)).mem_core_iff.2 rfl) (hc.mem_core_iff.2 e.symm)
      convert hc using 1
      rw [show decide (Even (k + 1)) = !decide (Even k) by
        rw [← decide_not, decide_eq_decide, Nat.even_add_one]]
      revert hne
      rcases Φ.nbr_eq with ⟨e0, e1⟩ | ⟨e0, e1⟩ <;> cases decide (Even k) <;>
        rcases hj' with rfl | rfl <;> simp [e0, e1]
  refine ⟨Φ, fun k hk => ?_, fun k hk => (h.lt_succ k hk).ne, fun k hk s hs => ?_, ?_,
    fun k hk1 hkm => ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact ⟨i, h0⟩
    rcases hk.eq_or_lt with rfl | hlt
    · exact ⟨i, h1⟩
    obtain ⟨j', -, hc⟩ := h.crossing k hk0 (by omega)
    exact ⟨j', hc⟩
  · rw [uIoo_of_lt (h.lt_succ k hk)] at hs
    rw [Nat.zero_add]
    refine N.mem_quarter_sides (h.notMem k hk s hs) ?_ ?_
    · rw [hu k hk s hs, hσ]; exact (hall k hk).1
    · rw [hu k hk s hs, hω]; exact (hall k hk).2
  · obtain ⟨a, ha, e⟩ := Φ.exists_band_eq h0 (k := 0) (by
      obtain ⟨-, hsame, -⟩ := h0.eventually_side
      obtain ⟨s, hs, hs'⟩ := ((hsame.filter_mono
        (nhdsWithin_le_nhds (s := Ioi (t 0)))).and
          (Ioo_mem_nhdsGT (h.lt_succ 0 (Nat.zero_le _)))).exists
      rw [← hs, hu 0 (Nat.zero_le _) s hs', hω]
      simp)
    exact ⟨a, ha, e⟩
  · rw [Nat.zero_add]
    refine Φ.exists_arc_eq (hlab k hk1 hkm) ?_
    rw [(hstep k hk1 hkm).1, (hall (k - 1) (by omega)).1, hσ]
  · rw [Nat.zero_add]
    refine Φ.exists_band_eq h1 (k := m) ?_
    obtain ⟨-, hsame, -⟩ := h1.eventually_side
    obtain ⟨s, hs, hs'⟩ := ((hsame.filter_mono
      (nhdsWithin_le_nhds (s := Iio (t (m + 1))))).and (Ioo_mem_nhdsLT (h.lt_succ m le_rfl))).exists
    rw [← hs, hu m le_rfl s hs', hω]
    exact (hall m le_rfl).2

end Canon.Necklace

end
