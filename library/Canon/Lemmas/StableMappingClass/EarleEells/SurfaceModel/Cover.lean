/-
The band model is covered by the gate surface and its boundary circles.
-/
import Canon.Lemmas.StableMappingClass.EarleEells.SurfaceModel.Embedding

/-!
# What the gate surface leaves out

A point of the band model is in the image of the gate surface or on one of its boundary chains.

## Main results

* `StableMappingClass.EarleEells.mem_range_roseMap_or_onRim`.
-/

open Set Function
open scoped Real

noncomputable section

namespace StableMappingClass.EarleEells

open Surface.BandModel GateData

variable {g n : ℕ}

variable (g n) in
/-- The point lies on a boundary chain of the band model. -/
def OnRim (y : ℂ × ℝ) : Prop :=
  ∃ l, (l = outerChain g n ∨ ∃ j : Fin n, l = holeChain (g + n) (Fin.natAdd g j)) ∧
    y ∈ ⋃ d ∈ l, range d

/-- Points on the boundary chains are not planar in the model. -/
theorem OnRim.not_isPlanarAt (hG : 0 < g + n) {a : loneCarrier g n}
    (h : OnRim g n (a : ℂ × ℝ)) : ¬ Surface.IsPlanarAt a := by
  obtain ⟨l, rfl | ⟨j, rfl⟩, hy⟩ := h
  · exact (isMarked_loneCarrier_outerChain hG).not_isPlanarAt a hy
  · exact (isMarked_loneCarrier_holeChain j).not_isPlanarAt a hy

/-- A point of an arc of a chain is on the rim. -/
theorem onRim_of_mem_outerChain {d : C(unitInterval, ℂ × ℝ)} (hd : d ∈ outerChain g n)
    (s : unitInterval) : OnRim g n (d s) :=
  ⟨_, Or.inl rfl, mem_iUnion₂.2 ⟨d, hd, s, rfl⟩⟩

/-- A point of an arc of a small chain is on the rim. -/
theorem onRim_of_mem_holeChain {d : C(unitInterval, ℂ × ℝ)} {j : Fin n}
    (hd : d ∈ holeChain (g + n) (Fin.natAdd g j)) (s : unitInterval) : OnRim g n (d s) :=
  ⟨_, Or.inr ⟨j, rfl⟩, mem_iUnion₂.2 ⟨d, hd, s, rfl⟩⟩

/-- The arcs of a full handle in the large chain. -/
theorem mem_outerChain_of_mem_handleChain {d : C(unitInterval, ℂ × ℝ)} {j : Fin g}
    (hd : d ∈ handleChain (g + n) (Fin.castAdd n j)) : d ∈ outerChain g n :=
  List.mem_append_left _ (List.mem_flatMap.2 ⟨j, List.mem_finRange j, hd⟩)

/-- The arcs of a lone handle in the large chain. -/
theorem mem_outerChain_of_mem_loneChain {d : C(unitInterval, ℂ × ℝ)} {j : Fin n}
    (hd : d ∈ loneChain (g + n) (Fin.natAdd g j)) : d ∈ outerChain g n :=
  List.mem_append_right _ (List.mem_flatMap.2 ⟨j, List.mem_finRange j, hd⟩)

/-- The free sides of the bands are on the rim. -/
theorem onRim_side (b : RoseBand g n) {p : unitInterval × unitInterval} (hp : p.1 = 0 ∨ p.1 = 1) :
    OnRim g n (loneBand g n b p) := by
  obtain ⟨s, t⟩ := p
  rcases hp with rfl | rfl
  · rw [show ((0, t) : unitInterval × unitInterval) = Surface.squareLeft (unitInterval.symm t) by
      simp [Surface.squareLeft]]
    rcases b with (j | j) | j
    · exact onRim_of_mem_outerChain (d := (bandV (g + n) (Fin.castAdd n j)).comp Surface.squareLeft)
        (mem_outerChain_of_mem_handleChain (j := j) (by simp [handleChain])) _
    · exact onRim_of_mem_outerChain (d := (bandH (g + n) (Fin.castAdd n j)).comp Surface.squareLeft)
        (mem_outerChain_of_mem_handleChain (j := j) (by simp [handleChain])) _
    · exact onRim_of_mem_holeChain (d := (bandH (g + n) (Fin.natAdd g j)).comp Surface.squareLeft)
        (j := j) (by simp [holeChain]) _
  · rw [show ((1, t) : unitInterval × unitInterval) = Surface.squareRight t from rfl]
    rcases b with (j | j) | j
    · exact onRim_of_mem_outerChain
        (d := (bandV (g + n) (Fin.castAdd n j)).comp Surface.squareRight)
        (mem_outerChain_of_mem_handleChain (j := j) (by simp [handleChain])) _
    · exact onRim_of_mem_outerChain
        (d := (bandH (g + n) (Fin.castAdd n j)).comp Surface.squareRight)
        (mem_outerChain_of_mem_handleChain (j := j) (by simp [handleChain])) _
    · exact onRim_of_mem_outerChain
        (d := (bandH (g + n) (Fin.natAdd g j)).comp Surface.squareRight)
        (mem_outerChain_of_mem_loneChain (j := j) (by simp [loneChain])) _

/-- An arc of the circle with no gate is on the rim. -/
theorem onRim_circlePoint_of_forall_ne {k : ℕ} (hk : k < 8 * (g + n))
    (hq : ∀ q, gateStart g n q ≠ k) (s : unitInterval) : OnRim g n (circlePoint g n (k + s)) := by
  obtain ⟨i, m, hm, rfl⟩ : ∃ i m, m < 8 ∧ k = 8 * i + m :=
    ⟨k / 8, k % 8, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod k 8).symm⟩
  by_cases hi : i < g
  · have h0 := hq (Sum.inl (Sum.inr ⟨i, hi⟩), false)
    have h4 := hq (Sum.inl (Sum.inr ⟨i, hi⟩), true)
    have h2 := hq (Sum.inl (Sum.inl ⟨i, hi⟩), false)
    have h6 := hq (Sum.inl (Sum.inl ⟨i, hi⟩), true)
    simp [gateStart, bandStart] at h0 h4 h2 h6
    have he := arc_eq_circlePoint g n (Fin.castAdd n ⟨i, hi⟩) m s
    rw [Fin.val_castAdd] at he
    rw [← he]
    refine onRim_of_mem_outerChain (mem_outerChain_of_mem_handleChain (j := ⟨i, hi⟩) ?_) s
    obtain rfl | rfl | rfl | rfl : m = 1 ∨ m = 3 ∨ m = 5 ∨ m = 7 := by omega
    all_goals simp [handleChain]
  · obtain ⟨j, rfl⟩ : ∃ j, i = g + j := ⟨i - g, by omega⟩
    have hj : j < n := by omega
    have h0 := hq (Sum.inr ⟨j, hj⟩, false)
    have h4 := hq (Sum.inr ⟨j, hj⟩, true)
    simp [gateStart, bandStart] at h0 h4
    have he := arc_eq_circlePoint g n (Fin.natAdd g ⟨j, hj⟩) m s
    rw [Fin.val_natAdd] at he
    rw [← he]
    obtain (rfl | rfl | rfl) | (rfl | rfl | rfl) :
        (m = 1 ∨ m = 2 ∨ m = 3) ∨ (m = 5 ∨ m = 6 ∨ m = 7) := by omega
    iterate 3 exact onRim_of_mem_holeChain (j := ⟨j, hj⟩) (by simp [holeChain]) s
    all_goals
      exact onRim_of_mem_outerChain
        (mem_outerChain_of_mem_loneChain (j := ⟨j, hj⟩) (by simp [loneChain])) s

/-- No gate starts at an odd place. -/
theorem gateStart_ne_odd (k : ℕ) (q : RoseBand g n × Bool) : gateStart g n q ≠ 2 * k + 1 := by
  rcases q with ⟨(j | j) | j, e⟩ <;> cases e <;> simp [gateStart, bandStart] <;> omega

/-- A whole number on the circle is on the rim. -/
theorem onRim_circlePoint_natCast (hG : 0 < g + n) {k : ℕ} (hk : k < 8 * (g + n)) :
    OnRim g n (circlePoint g n k) := by
  rcases Nat.even_or_odd' k with ⟨l, rfl | rfl⟩
  · rcases l.eq_zero_or_pos with rfl | hl
    · have h := onRim_circlePoint_of_forall_ne (g := g) (n := n) (k := 8 * (g + n) - 1) (by omega)
        (fun q => by
          rw [show 8 * (g + n) - 1 = 2 * (4 * (g + n) - 1) + 1 by omega]
          exact gateStart_ne_odd _ q) 1
      have e : circlePoint g n ((8 * (g + n) - 1 : ℕ) + ((1 : unitInterval) : ℝ)) =
          circlePoint g n ((2 * 0 : ℕ) : ℝ) := by
        rw [Set.Icc.coe_one, mul_zero, Nat.cast_zero,
          Nat.cast_sub (show 1 ≤ 8 * (g + n) by omega), Nat.cast_one, sub_add_cancel,
          Nat.cast_mul, Nat.cast_ofNat, circlePoint, circlePoint, step_mul hG,
          Circle.exp_two_pi, mul_zero, Circle.exp_zero]
      rw [e] at h
      exact h
    · have h := onRim_circlePoint_of_forall_ne (g := g) (n := n) (k := 2 * (l - 1) + 1) (by omega)
        (gateStart_ne_odd _) 1
      have e : ((2 * (l - 1) + 1 : ℕ) : ℝ) + ((1 : unitInterval) : ℝ) = ((2 * l : ℕ) : ℝ) := by
        rw [Set.Icc.coe_one]
        have : 2 * (l - 1) + 1 + 1 = 2 * l := by omega
        exact_mod_cast this
      rwa [e] at h
  · simpa using onRim_circlePoint_of_forall_ne (g := g) (n := n) hk (gateStart_ne_odd _) 0

/-- A point over a pushed height is in the image. -/
theorem exists_sheet_preimage (x v : ℝ) (hv : 0 < v ∨ 0 < depth g n x ∧ -1 < v) :
    ∃ p, roseMap (g := g) (n := n) p = sheetPlace g n ⟨x, pull (depth g n x) v⟩ ∧
      pushedHeight g n ⟨x, pull (depth g n x) v⟩ = v := by
  have hp := pull_pos (depth_nonneg g n x) hv
  refine ⟨_, roseMap_sheetPoint () (z := ⟨x, pull (depth g n x) v⟩) hp, ?_⟩
  simp only [pushedHeight, max_eq_right hp.le]
  exact push_pull (depth_nonneg g n x) (hv.imp le_of_lt fun h => ⟨h.1, h.2.le⟩)

/-- The arcs of the gates are in the image. -/
theorem circlePoint_mem_range (hG : 0 < g + n) {q : (rose g n).Gate} {x : ℝ}
    (hx : x ∈ (rose g n).interval q) : circlePoint g n x ∈ range (roseMap (g := g) (n := n)) := by
  obtain ⟨p, hp, hv⟩ := exists_sheet_preimage (g := g) (n := n) x 0
    (Or.inr ⟨(depth_pos_iff g n).2 ⟨q, hx⟩, by norm_num⟩)
  refine ⟨p, hp.trans ?_⟩
  rw [sheetPlace_eq (q := q) hx, place, hv, if_pos le_rfl, onDisc, hv, max_self]
  exact discPoint_ofReal hG (rose_mem_Icc g n hx)

/-- The inner points of the bands are in the image. -/
theorem bandPoint_mem_range {q : (rose g n).Gate} {x v : ℝ} (hx : x ∈ (rose g n).interval q)
    (hv : v ∈ Ico (-1 : ℝ) 0) : bandPoint q x v ∈ range (roseMap (g := g) (n := n)) := by
  rcases hv.1.eq_or_lt with rfl | hv1
  · refine ⟨(rose g n).linePoint q x, ?_⟩
    rw [roseMap_linePoint hx, place_of_im_eq_zero (by simpa using hx) (by simp), Complex.ofReal_re]
  · obtain ⟨p, hp, hh⟩ := exists_sheet_preimage (g := g) (n := n) x v
      (Or.inr ⟨(depth_pos_iff g n).2 ⟨q, hx⟩, hv1⟩)
    refine ⟨p, hp.trans ?_⟩
    rw [sheetPlace_eq (q := q) hx, place, hh, if_neg (not_le.2 hv.2)]

/-- A point of a band is in the image or on the rim, unless it is on the circle. -/
theorem loneBand_mem_range_or_onRim (b : RoseBand g n) (p : unitInterval × unitInterval)
    (h0 : p.2 ≠ 0) (h1 : p.2 ≠ 1) :
    loneBand g n b p ∈ range (roseMap (g := g) (n := n)) ∨ OnRim g n (loneBand g n b p) := by
  obtain ⟨s, t⟩ := p
  by_cases hs0 : s = 0
  · exact Or.inr (onRim_side b (Or.inl hs0))
  by_cases hs1 : s = 1
  · exact Or.inr (onRim_side b (Or.inr hs1))
  left
  have hs : (s : ℝ) ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne s.2.1 fun e => hs0 (Subtype.ext e.symm),
      lt_of_le_of_ne s.2.2 fun e => hs1 (Subtype.ext e)⟩
  have ht : (t : ℝ) ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne t.2.1 fun e => h0 (Subtype.ext e.symm),
      lt_of_le_of_ne t.2.2 fun e => h1 (Subtype.ext e)⟩
  have key : ∀ (e : Bool) (x v : ℝ), x ∈ (rose g n).interval (b, e) → v ∈ Ico (-1 : ℝ) 0 →
      (if e then x - gateStart g n (b, e) else 1 - (x - gateStart g n (b, e))) = s →
      (if e then 1 + v / 2 else -(v / 2)) = t →
      loneBand g n b (s, t) ∈ range (roseMap (g := g) (n := n)) := by
    intro e x v hx hv h2 h3
    obtain ⟨a1, a2⟩ := coe_bandArgs (Ioo_subset_Icc_self hx) (Ico_subset_Icc_self hv)
    convert bandPoint_mem_range hx hv using 1
    exact congrArg (loneBand g n b)
      (Prod.ext (Subtype.ext (h2.symm.trans a1.symm)) (Subtype.ext (h3.symm.trans a2.symm)))
  obtain ⟨hs', hs''⟩ := hs
  obtain ⟨ht', ht''⟩ := ht
  revert key
  generalize hS : (s : ℝ) = S at hs' hs''
  generalize hT : (t : ℝ) = T at ht' ht''
  intro key
  rcases le_or_gt T (1 / 2) with h | h
  · refine key false (gateStart g n (b, false) + (1 - S)) (-2 * T) ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_ ?_ <;>
      first | linarith | (simp <;> linarith)
  · refine key true (gateStart g n (b, true) + S) (2 * (T - 1)) ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_ ?_ <;>
      first | linarith | simp

/-- A point of the circle is in the image or on the rim. -/
theorem circlePoint_mem_range_or_onRim (hG : 0 < g + n) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) (8 * (g + n) : ℕ)) :
    circlePoint g n t ∈ range (roseMap (g := g) (n := n)) ∨ OnRim g n (circlePoint g n t) := by
  have hk : ⌊t⌋₊ < 8 * (g + n) := (Nat.floor_lt ht.1).2 ht.2
  have h1 := Nat.floor_le ht.1
  have h2 := Nat.lt_floor_add_one t
  rcases h1.eq_or_lt with e | hlt
  · rw [← e]
    exact Or.inr (onRim_circlePoint_natCast hG hk)
  by_cases hq : ∃ q, gateStart g n q = ⌊t⌋₊
  · obtain ⟨q, hq⟩ := hq
    exact Or.inl (circlePoint_mem_range hG (q := q)
      ⟨by simp only [hq]; exact hlt, by simp only [hq]; exact h2⟩)
  · push Not at hq
    have h := onRim_circlePoint_of_forall_ne hk hq ⟨t - ⌊t⌋₊, by linarith, by linarith⟩
    simp only [add_sub_cancel] at h
    exact Or.inr h

/-- **The model is the image and the rim.** -/
theorem mem_range_roseMap_or_onRim (hG : 0 < g + n) {y : ℂ × ℝ} (hy : y ∈ loneCarrier g n) :
    y ∈ range (roseMap (g := g) (n := n)) ∨ OnRim g n y := by
  have hdisc : ∀ w : ℂ, ‖w‖ ≤ 1 →
      (w, (0 : ℝ)) ∈ range (roseMap (g := g) (n := n)) ∨ OnRim g n (w, (0 : ℝ)) := by
    intro w hw
    rcases hw.eq_or_lt with h1 | h1
    · have hs := step_pos hG
      have h8 := step_mul hG
      push_cast at h8
      obtain ⟨θ, hθ, he⟩ : ∃ θ ∈ Ico 0 (2 * π), (Circle.exp θ : ℂ) = w := by
        let z : Circle := ⟨w, mem_sphere_zero_iff_norm.2 h1⟩
        rcases le_or_gt 0 (Complex.arg w) with ha | ha
        · exact ⟨Complex.arg w, ⟨ha, by linarith [Complex.arg_le_pi w, Real.pi_pos]⟩,
            congrArg Subtype.val (Circle.exp_arg z)⟩
        · refine ⟨Complex.arg w + 2 * π, ⟨by linarith [Complex.neg_pi_lt_arg w, Real.pi_pos],
            by linarith⟩, ?_⟩
          rw [Circle.exp_add, Circle.exp_two_pi, mul_one]
          exact congrArg Subtype.val (Circle.exp_arg z)
      have e : circlePoint g n (θ / step (g + n)) = (w, (0 : ℝ)) := by
        rw [circlePoint, mul_div_cancel₀ _ hs.ne', he]
      rw [← e]
      refine circlePoint_mem_range_or_onRim hG ⟨div_nonneg hθ.1 hs.le, ?_⟩
      rw [div_lt_iff₀ hs]
      push_cast
      nlinarith [hθ.2]
    · obtain ⟨x, v, hv, he⟩ := exists_discPoint_eq hG h1
      obtain ⟨p, hp, hh⟩ := exists_sheet_preimage (g := g) (n := n) x v (Or.inl hv)
      refine Or.inl ⟨p, hp.trans ?_⟩
      rcases sheetPlace_cases (g := g) (n := n) (z := ⟨x, pull (depth g n x) v⟩)
        (pull_pos (depth_nonneg g n x) (Or.inl hv)) with ⟨-, h⟩ | ⟨q, -, h, -⟩
      · rw [h, onDisc, hh, max_eq_right hv.le, ← he]
      · rw [hh] at h
        exact absurd h.2 hv.le.not_gt
  rcases hy with ⟨⟨w, hw⟩, rfl⟩ | hy
  · exact hdisc w (mem_closedBall_zero_iff.1 hw)
  obtain ⟨b, p, rfl⟩ := mem_iUnion.1 hy
  by_cases hp : p.2 = 0 ∨ p.2 = 1
  · have h : loneBand g n b p ∈ range (loneBand g n b) ∩ range disc := by
      rw [range_loneBand_inter_range_disc]
      exact mem_image_of_mem _ hp
    obtain ⟨⟨w, hw⟩, he⟩ := h.2
    rw [← he]
    exact hdisc w (mem_closedBall_zero_iff.1 hw)
  · push Not at hp
    exact loneBand_mem_range_or_onRim b p hp.1 hp.2

end StableMappingClass.EarleEells
