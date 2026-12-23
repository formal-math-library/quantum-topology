/-
How the models of the triangle, fork and slide moves lie in their disc.
-/
import Canon.Lemmas.Skein.Web.MoveModels

/-!
# The models of moves in their disc

The two graphs of each pair in `Canon.Lemmas.Skein.Web.MoveModels` coincide off the open disc
of radius `5/2`, and at each point where they meet its rim they go from the inside to the
outside.
-/

open Set Metric Filter Topology

namespace ManifoldGraph.MoveModels

open KinkModel (graphPt)
open ArcModel

/-- The intervals of the edges of the triangle lie between `-3` and `3`, and each strand has a
first edge from `-3` beyond `-1` and a last one from below `1` to `3`. -/
theorem triangle_intervals (σ : Bool) (i : Fin 9) :
    -3 ≤ (triangle σ).lo i ∧ (triangle σ).hi i ≤ 3 ∧
      (∃ j, triStrand j = triStrand i ∧ (triangle σ).lo j = -3 ∧ -1 ≤ (triangle σ).hi j) ∧
      ∃ j, triStrand j = triStrand i ∧ (triangle σ).lo j ≤ 1 ∧ (triangle σ).hi j = 3 := by
  refine ⟨?_, ?_, ⟨![0, 0, 0, 3, 3, 3, 6, 6, 6] i, ?_, ?_, ?_⟩,
    ![2, 2, 2, 5, 5, 5, 8, 8, 8] i, ?_, ?_, ?_⟩ <;>
    cases σ <;> fin_cases i <;>
      simp [triangle, triVtx, triEndIdx, triStrand, lo, hi] <;> norm_num

/-- The six far ends of the triangle. -/
theorem triVtx_eq_of_lt (σ σ' : Bool) {k : Fin 9} (h : (k : ℕ) < 6) :
    triVtx σ k = triVtx σ' k := by
  fin_cases k <;> simp [triVtx] at h ⊢

/-- The six far ends lie outside the disc and the three meetings inside. -/
theorem norm_triVtx (σ : Bool) (k : Fin 9) :
    if (k : ℕ) < 6 then 5 / 2 < ‖triVtx σ k‖ else ‖triVtx σ k‖ < 5 / 2 := by
  have h : ‖triVtx σ k‖ ^ 2 = (triVtx σ k).re ^ 2 + (triVtx σ k).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h0 := norm_nonneg (triVtx σ k)
  have hs : if (k : ℕ) < 6 then 25 / 4 < (triVtx σ k).re ^ 2 + (triVtx σ k).im ^ 2
      else (triVtx σ k).re ^ 2 + (triVtx σ k).im ^ 2 < 25 / 4 := by
    fin_cases k <;> cases σ <;> simp [triVtx] <;> norm_num
  split_ifs with h6
  · rw [if_pos h6] at hs; nlinarith
  · rw [if_neg h6] at hs; nlinarith

/-- Off the disc the triangles with the moving strand above and below coincide. -/
theorem triangle_agreesOff (σ σ' : Bool) :
    LabeledManifoldGraph.AgreesOff (movePhi '' ball 0 1) (triangle σ).toGraph
        (triangle σ').toGraph ∧
      LabeledManifoldGraph.AgreesOff (movePhi '' ball 0 1) (triangle σ').toGraph
        (triangle σ).toGraph := by
  have hV : ∀ τ τ', (triangle τ).toGraph.V \ movePhi '' ball 0 1 ⊆ (triangle τ').toGraph.V := by
    rintro τ τ' _ ⟨⟨k, rfl⟩, hk⟩
    have hn : ¬ ‖triVtx τ k‖ < 5 / 2 := fun h => hk ((mem_movePhi_ball _).2 h)
    have hn' := norm_triVtx τ k
    by_cases h6 : (k : ℕ) < 6
    · exact ⟨k, triVtx_eq_of_lt τ' τ h6⟩
    · rw [if_neg h6] at hn'; exact absurd hn' hn
  have hc : ∀ τ τ', KinkModel.CellsAgreeOff (movePhi '' ball 0 1) (triangle τ).toGraph
      (triangle τ').toGraph := by
    intro τ τ'
    refine (triangle τ).cellsAgree (triangle τ') fun i x hx hS => ?_
    rw [mem_movePhi_ball, not_lt] at hS
    obtain ⟨hlo, hhi, ⟨j, hj, hjl, hjh⟩, j', hj', hjl', hjh'⟩ := triangle_intervals τ i
    obtain ⟨-, -, ⟨a, ha, hal, hah⟩, b, hb, hbl, hbh⟩ := triangle_intervals τ' i
    have hx2 : 2 ≤ |x| ∧ (triStrand i = 2 → 12 / 5 ≤ |x|) := by
      change 5 / 2 ≤ ‖graphPt (triHeight τ (triStrand i)) x‖ at hS
      constructor
      · by_contra hn
        refine absurd hS (not_le.2 ?_)
        fin_cases i <;> simp [triHeight, triStrand] <;>
          first
            | exact (norm_line_cmp true x).1.2 (not_le.1 hn)
            | exact (norm_line_cmp false x).1.2 (not_le.1 hn)
            | exact (norm_bar_cmp τ x).1.2 (by linarith [not_le.1 hn])
      · intro h2
        by_contra hn
        refine absurd hS (not_le.2 ?_)
        simp [triHeight, h2]
        exact (norm_bar_cmp τ x).1.2 (not_le.1 hn)
    have heq : ∀ x', (triStrand i = 2 → 2 ≤ |x'|) →
        triHeight τ (triStrand i) x' = triHeight τ' (triStrand i) x' := by
      intro x' h'
      generalize triStrand i = k at h'
      fin_cases k
      · rfl
      · rfl
      · exact (bar_of_two_le (h' rfl) τ).trans (bar_of_two_le (h' rfl) τ').symm
    rcases le_or_gt 0 x with hx0 | hx0
    · refine ⟨b, ?_⟩
      rw [abs_of_nonneg hx0] at hx2
      have h1 : ∀ᶠ x' in 𝓝 x, 1 < x' := eventually_gt_nhds (by linarith [hx2.1])
      have h2 : ∀ᶠ x' in 𝓝 x, triStrand i = 2 → 2 ≤ |x'| := by
        by_cases h : triStrand i = 2
        · filter_upwards [eventually_gt_nhds (show 2 < x by linarith [hx2.2 h])] with x' h' _
          exact h'.le.trans (le_abs_self x')
        · exact Eventually.of_forall fun _ h' => absurd h' h
      filter_upwards [nhdsWithin_le_nhds (h1.and h2), self_mem_nhdsWithin] with x' h' hm
      refine ⟨⟨by linarith [h'.1], by linarith [hm.2]⟩, ?_⟩
      show triHeight τ (triStrand i) x' = triHeight τ' (triStrand b) x'
      rw [hb]; exact heq x' h'.2
    · refine ⟨a, ?_⟩
      rw [abs_of_neg hx0] at hx2
      have h1 : ∀ᶠ x' in 𝓝 x, x' < -1 := eventually_lt_nhds (by linarith [hx2.1])
      have h2 : ∀ᶠ x' in 𝓝 x, triStrand i = 2 → 2 ≤ |x'| := by
        by_cases h : triStrand i = 2
        · filter_upwards [eventually_lt_nhds (show x < -2 by linarith [hx2.2 h])] with x' h' _
          linarith [neg_le_abs x']
        · exact Eventually.of_forall fun _ h' => absurd h' h
      filter_upwards [nhdsWithin_le_nhds (h1.and h2), self_mem_nhdsWithin] with x' h' hm
      refine ⟨⟨by linarith [hm.1], by linarith [h'.1]⟩, ?_⟩
      show triHeight τ (triStrand i) x' = triHeight τ' (triStrand a) x'
      rw [ha]; exact heq x' h'.2
  exact KinkModel.agreesOff_of
    (Subset.antisymm (fun y hy => ⟨hV σ σ' hy, hy.2⟩) (fun y hy => ⟨hV σ' σ hy, hy.2⟩))
    (hc σ σ') (hc σ' σ)

/-- Off the disc the crossed fork and the plain one coincide. -/
theorem fork_agreesOff :
    LabeledManifoldGraph.AgreesOff (movePhi '' ball 0 1) forkCrossed.toGraph fork.toGraph ∧
      LabeledManifoldGraph.AgreesOff (movePhi '' ball 0 1) fork.toGraph forkCrossed.toGraph := by
  have inner : ∀ f : ℝ → ℝ, ∀ x, x ^ 2 + f x ^ 2 < 25 / 4 →
      graphPt f x ∈ movePhi '' ball 0 1 := fun f x h =>
    (mem_movePhi_ball _).2 ((norm_graphPt_cmp f x).1.2 h)
  refine KinkModel.agreesOff_of (Subset.antisymm ?_ ?_) ?_ ?_
  · rintro _ ⟨⟨k, rfl⟩, hk⟩
    refine ⟨?_, hk⟩
    fin_cases k
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · refine absurd ?_ hk
      rw [mem_movePhi_ball]
      simp [forkCrossed, forkVtx]
      have : ‖(⟨1 / 2, 0⟩ : ℂ)‖ ^ 2 = 1 / 4 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; norm_num
      norm_num at this
      nlinarith [norm_nonneg (⟨1 / 2, 0⟩ : ℂ)]
  · rintro _ ⟨⟨k, rfl⟩, hk⟩
    exact ⟨⟨k.castSucc, by fin_cases k <;> rfl⟩, hk⟩
  · refine forkCrossed.cellsAgree fork fun i x hx hS => ?_
    have hlift : ∀ x', 6 / 5 < x' → x' - 1 / 2 = lift x' := fun x' h => (lift_of_le h.le).symm
    fin_cases i
    · refine ⟨0, eventually_mem_nhdsWithin.mono fun x' h => ⟨?_, rfl⟩⟩
      simpa [forkCrossed, forkVtx, fork, lo, hi] using h
    · simp [forkCrossed, forkVtx, lo, hi] at hx
      have h14 : x ^ 2 ≤ 1 / 4 := by nlinarith [hx.1, hx.2]
      exact absurd (inner _ x (by simp [forkCrossed, arch]; nlinarith [sq_nonneg x])) hS
    · simp [forkCrossed, forkVtx, lo, hi] at hx
      have h14 : x ^ 2 ≤ 1 / 4 := by nlinarith [hx.1, hx.2]
      exact absurd (inner _ x (by simp [forkCrossed, arch]; nlinarith [sq_nonneg x])) hS
    all_goals
      simp [forkCrossed, forkVtx, lo, hi] at hx
      have h2 : 6 / 5 < x := by
        by_contra hn
        refine hS (inner _ x ?_)
        simp [forkCrossed]
        nlinarith [hx.1, not_lt.1 hn]
    · refine ⟨1, ?_⟩
      filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds h2), self_mem_nhdsWithin] with x' h' hm
      simp [forkCrossed, forkVtx, lo, hi] at hm
      simp [forkCrossed, fork, lo, hi, ← hlift x' h']
      exact ⟨by linarith, hm.2⟩
    · refine ⟨2, ?_⟩
      filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds h2), self_mem_nhdsWithin] with x' h' hm
      simp [forkCrossed, forkVtx, lo, hi] at hm
      simp [forkCrossed, forkVtx, fork, lo, hi, ← hlift x' h']
      exact ⟨by linarith, hm.2⟩
  · refine fork.cellsAgree forkCrossed fun i x hx hS => ?_
    fin_cases i
    · refine ⟨0, eventually_mem_nhdsWithin.mono fun x' h => ⟨?_, rfl⟩⟩
      simpa [forkCrossed, forkVtx, fork, lo, hi] using h
    all_goals
      simp [fork, lo, hi] at hx
      have h2 : 6 / 5 < x := by
        by_contra hn
        refine hS (inner _ x ?_)
        have := lift_bounds x
        simp [fork]
        nlinarith [hx.1, not_lt.1 hn]
    · refine ⟨3, ?_⟩
      filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds h2), self_mem_nhdsWithin] with x' h' hm
      simp [fork, lo, hi] at hm
      simp [forkCrossed, forkVtx, fork, lo, hi, lift_of_le h'.le]
      exact ⟨by linarith, hm.2⟩
    · refine ⟨4, ?_⟩
      filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds h2), self_mem_nhdsWithin] with x' h' hm
      simp [fork, lo, hi] at hm
      simp [forkCrossed, forkVtx, fork, lo, hi, lift_of_le h'.le]
      exact ⟨by linarith, hm.2⟩

/-- Off the disc the slide has the same graph before and after. -/
theorem slide_agreesOff :
    LabeledManifoldGraph.AgreesOff (movePhi '' ball 0 1) slideNear.toGraph slideFar.toGraph ∧
      LabeledManifoldGraph.AgreesOff (movePhi '' ball 0 1) slideFar.toGraph slideNear.toGraph := by
  refine KinkModel.agreesOff_of (Subset.antisymm ?_ ?_) ?_ ?_
  · rintro _ ⟨⟨k, rfl⟩, hk⟩
    refine ⟨?_, hk⟩
    fin_cases k
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · refine absurd ?_ hk
      rw [mem_movePhi_ball]
      simp [slideNear]
      have : ‖(⟨14 / 15, 7 / 10⟩ : ℂ)‖ ^ 2 < 25 / 4 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; norm_num
      nlinarith [norm_nonneg (⟨14 / 15, 7 / 10⟩ : ℂ)]
  · rintro _ ⟨⟨k, rfl⟩, hk⟩
    exact ⟨⟨k.castSucc, by fin_cases k <;> rfl⟩, hk⟩
  · refine slideNear.cellsAgree slideFar fun i x hx hS => ?_
    rw [mem_movePhi_ball, not_lt] at hS
    fin_cases i
    · refine ⟨0, eventually_mem_nhdsWithin.mono fun x' h => ⟨?_, rfl⟩⟩
      simp [slideNear, slideFar, lo, hi] at h ⊢
      exact ⟨h.1, by linarith [h.2]⟩
    · refine ⟨0, eventually_mem_nhdsWithin.mono fun x' h => ⟨?_, rfl⟩⟩
      simp [slideNear, slideFar, lo, hi] at h ⊢
      exact ⟨by linarith [h.1], h.2⟩
    all_goals
      have h2 : 2 < |x| := by
        by_contra hn
        exact absurd hS (not_le.2 ((norm_bar_cmp true x).1.2 (by linarith [not_lt.1 hn])))
      refine ⟨1, ?_⟩
      filter_upwards [nhdsWithin_le_nhds ((continuous_abs.tendsto x).eventually
        (eventually_gt_nhds h2)), self_mem_nhdsWithin] with x' h' hm
      simp [slideNear, lo, hi] at hm
      simp [slideNear, slideFar, lo, hi, bar_of_two_le h'.le]
    · exact ⟨hm.1, by linarith [hm.2]⟩
    · exact ⟨by linarith [hm.1], hm.2⟩
  · refine slideFar.cellsAgree slideNear fun i x hx hS => ?_
    rw [mem_movePhi_ball, not_lt] at hS
    fin_cases i
    · have h2 : 14 / 15 < |x| := by
        by_contra hn
        exact absurd hS (not_le.2 ((norm_line_cmp true x).1.2 (by linarith [not_lt.1 hn])))
      simp [slideFar, lo, hi] at hx
      rw [abs_of_nonneg hx.1] at h2
      refine ⟨1, ?_⟩
      filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds h2), self_mem_nhdsWithin] with x' h' hm
      simp [slideFar, lo, hi] at hm
      simp [slideNear, slideFar, lo, hi]
      exact ⟨h'.le, hm.2⟩
    · have h2 : 2 < |x| := by
        by_contra hn
        exact absurd hS (not_le.2 ((norm_bar_cmp false x).1.2 (by linarith [not_lt.1 hn])))
      have hev : ∀ᶠ x' in 𝓝 x, 2 < |x'| :=
        (continuous_abs.tendsto x).eventually (eventually_gt_nhds h2)
      rcases lt_or_ge x 0 with hx0 | hx0
      · refine ⟨2, ?_⟩
        filter_upwards [nhdsWithin_le_nhds (hev.and (eventually_lt_nhds hx0)),
          self_mem_nhdsWithin] with x' h' hm
        simp [slideFar, lo, hi] at hm
        simp [slideNear, slideFar, lo, hi, bar_of_two_le h'.1.le]
        exact ⟨hm.1, by linarith [h'.2]⟩
      · refine ⟨3, ?_⟩
        filter_upwards [nhdsWithin_le_nhds (hev.and (eventually_gt_nhds
          (show -1 < x by linarith))), self_mem_nhdsWithin] with x' h' hm
        simp [slideFar, lo, hi] at hm
        simp [slideNear, slideFar, lo, hi, bar_of_two_le h'.1.le]
        refine ⟨?_, hm.2⟩
        rcases lt_abs.1 h'.1 with h | h <;> linarith [h'.2]

/-! ### The rim -/

/-- The edges of the model `A` enter and leave the disc at the abscissae `±cut`: a point of the
edge `i` is inside, on the rim or outside as the size of its abscissa is below, at or above
`cut i`, and no listed point is on the rim. -/
structure IsCutAt {nV nE : ℕ} (A : ArcModel nV nE) (cut : Fin nE → ℝ) : Prop where
  /-- The cuts are away from the axis of ordinates. -/
  pos : ∀ i, 0 < cut i
  /-- The inside. -/
  lt_iff : ∀ i, ∀ x ∈ Icc (A.lo i) (A.hi i), ‖graphPt (A.height i) x‖ < 5 / 2 ↔ |x| < cut i
  /-- The rim. -/
  eq_iff : ∀ i, ∀ x ∈ Icc (A.lo i) (A.hi i), ‖graphPt (A.height i) x‖ = 5 / 2 ↔ |x| = cut i
  /-- No listed point is on the rim. -/
  vtx : ∀ k, ‖A.vtx k‖ ≠ 5 / 2

namespace IsCutAt

variable {nV nE : ℕ} {A : ArcModel nV nE} {cut : Fin nE → ℝ}

/-- A point of an edge lies in the closed disc exactly when its abscissa is within the cut. -/
theorem le_iff (h : IsCutAt A cut) {i : Fin nE} {x : ℝ} (hx : x ∈ Icc (A.lo i) (A.hi i)) :
    ‖graphPt (A.height i) x‖ ≤ 5 / 2 ↔ |x| ≤ cut i := by
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq, h.lt_iff i x hx, h.eq_iff i x hx]

/-- The points of the graph on the rim. -/
theorem mem_rim_iff (h : IsCutAt A cut) (y : ℂ) :
    y ∈ A.toGraph.support ∩ movePhi '' sphere 0 1 ↔
      ∃ i, ∃ x ∈ Icc (A.lo i) (A.hi i), |x| = cut i ∧ graphPt (A.height i) x = y := by
  rw [mem_inter_iff, A.mem_support_iff, mem_movePhi_sphere]
  constructor
  · rintro ⟨⟨k, rfl⟩ | ⟨i, x, hx, rfl⟩, hy⟩
    · exact absurd hy (h.vtx k)
    · exact ⟨i, x, hx, (h.eq_iff i x hx).1 hy, rfl⟩
  · rintro ⟨i, x, hx, hc, rfl⟩
    exact ⟨Or.inr ⟨i, x, hx, rfl⟩, (h.eq_iff i x hx).2 hc⟩

/-- At every point of the rim the graph goes from the inside to the outside. -/
theorem crosses (h : IsCutAt A cut) : ∀ y ∈ A.toGraph.support ∩ movePhi '' sphere 0 1,
    y ∈ closure (A.toGraph.support ∩ movePhi '' ball 0 1) ∧
      y ∈ closure (A.toGraph.support \ movePhi '' closedBall 0 1) := by
  intro y hy
  obtain ⟨i, x, hx, hc, rfl⟩ := (h.mem_rim_iff y).1 hy
  have hends : ∀ p : Fin nE × Bool, p.1 = i → x ≠ (A.vtx (A.endIdx p)).re := by
    rintro p rfl he
    have := A.height_end p
    refine h.vtx (A.endIdx p) ?_
    rw [← (h.eq_iff _ x hx).2 hc, he]
    exact congrArg _ (Complex.ext rfl this.symm)
  have hxo : x ∈ Ioo (A.lo i) (A.hi i) :=
    ⟨lt_of_le_of_ne hx.1 fun he => hends (i, false) rfl he.symm,
      lt_of_le_of_ne hx.2 fun he => hends (i, true) rfl he⟩
  have hnhds : ∀ᶠ x' in 𝓝 x, x' ∈ Icc (A.lo i) (A.hi i) := Icc_mem_nhds hxo.1 hxo.2
  have hx0 : x ≠ 0 := fun h0 => (h.pos i).ne' (by rw [← hc, h0, abs_zero])
  have hside : (∃ᶠ x' in 𝓝 x, |x'| < |x|) ∧ ∃ᶠ x' in 𝓝 x, |x| < |x'| := by
    rcases lt_or_gt_of_ne hx0 with hn | hp
    · have hev := eventually_lt_nhds hn
      exact ⟨(frequently_gt_nhds x).and_eventually hev |>.mono fun x' h' => by
          rw [abs_of_neg hn, abs_of_neg h'.2]; linarith [h'.1],
        (frequently_lt_nhds x).and_eventually hev |>.mono fun x' h' => by
          rw [abs_of_neg hn, abs_of_neg h'.2]; linarith [h'.1]⟩
    · have hev := eventually_gt_nhds hp
      exact ⟨(frequently_lt_nhds x).and_eventually hev |>.mono fun x' h' => by
          rw [abs_of_pos hp, abs_of_pos h'.2]; exact h'.1,
        (frequently_gt_nhds x).and_eventually hev |>.mono fun x' h' => by
          rw [abs_of_pos hp, abs_of_pos h'.2]; exact h'.1⟩
  have hcont : Continuous (graphPt (A.height i)) :=
    KinkModel.continuous_graphPt (A.contDiff_height i).continuous
  refine ⟨mem_closure_of_frequently_of_tendsto ?_ (hcont.tendsto x),
    mem_closure_of_frequently_of_tendsto ?_ (hcont.tendsto x)⟩
  · refine (hside.1.and_eventually hnhds).mono fun x' h' => ⟨A.graphPt_mem_support h'.2, ?_⟩
    rw [mem_movePhi_ball, h.lt_iff i x' h'.2]
    exact hc ▸ h'.1
  · refine (hside.2.and_eventually hnhds).mono fun x' h' => ⟨A.graphPt_mem_support h'.2, ?_⟩
    rw [mem_movePhi_closedBall, h.le_iff h'.2, not_le]
    exact hc ▸ h'.1

end IsCutAt

/-- The cuts of the triangle. -/
noncomputable def triCut (i : Fin 9) : ℝ := if triStrand i = 2 then 12 / 5 else 2

/-- The triangle in its disc. -/
theorem triangle_isCutAt (σ : Bool) : IsCutAt (triangle σ) triCut where
  pos i := by simp only [triCut]; split_ifs <;> norm_num
  lt_iff i x _ := by
    fin_cases i <;> simp [triangle, triHeight, triStrand, triCut] <;>
      first | exact (norm_line_cmp _ x).1 | exact (norm_bar_cmp σ x).1
  eq_iff i x _ := by
    fin_cases i <;> simp [triangle, triHeight, triStrand, triCut] <;>
      first | exact (norm_line_cmp _ x).2.2 | exact (norm_bar_cmp σ x).2.2
  vtx k := by
    have := norm_triVtx σ k
    split_ifs at this
    · exact this.ne'
    · exact this.ne

/-- The norms of the listed points of the forks and slides are not `5/2`. -/
theorem ne_five_halves {z : ℂ} (h : z.re ^ 2 + z.im ^ 2 ≠ 25 / 4) : ‖z‖ ≠ 5 / 2 := fun he => h <| by
  have : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [← this, he]; norm_num

/-- An edge that leads from the axis outwards crosses the circle of radius `5/2` where the square
of its distance to the origin passes `25/4`, if that happens once. -/
theorem cmp_of_strictMono {f : ℝ → ℝ} {c x : ℝ}
    (hlt : |x| < c → x ^ 2 + f x ^ 2 < 25 / 4) (heq : |x| = c → x ^ 2 + f x ^ 2 = 25 / 4)
    (hgt : c < |x| → 25 / 4 < x ^ 2 + f x ^ 2) :
    (‖graphPt f x‖ < 5 / 2 ↔ |x| < c) ∧ (‖graphPt f x‖ = 5 / 2 ↔ |x| = c) := by
  rw [(norm_graphPt_cmp f x).1, (norm_graphPt_cmp f x).2.2]
  rcases lt_trichotomy |x| c with h | h | h
  · exact ⟨iff_of_true (hlt h) h, iff_of_false (hlt h).ne h.ne⟩
  · exact ⟨iff_of_false (not_lt.2 (heq h).ge) (not_lt.2 h.ge), iff_of_true (heq h) h⟩
  · exact ⟨iff_of_false (not_lt.2 (hgt h).le) (not_lt.2 h.le), iff_of_false (hgt h).ne' h.ne'⟩

/-- The level edge from the far end to the vertex. -/
theorem norm_axis_cmp {x : ℝ} :
    (‖graphPt (fun _ => 0) x‖ < 5 / 2 ↔ |x| < 5 / 2) ∧
      (‖graphPt (fun _ => 0) x‖ = 5 / 2 ↔ |x| = 5 / 2) := by
  have := abs_nonneg x
  refine cmp_of_strictMono ?_ ?_ ?_ <;> intro h <;> rw [← sq_abs x]
  · nlinarith
  · rw [h]; norm_num
  · nlinarith

/-- The small arches lie inside. -/
theorem norm_arch_cmp {f : ℝ → ℝ} {x : ℝ} (hx : x ∈ Icc (-(1 / 2) : ℝ) (1 / 2))
    (hf : f x ^ 2 = arch x ^ 2) :
    (‖graphPt f x‖ < 5 / 2 ↔ |x| < 5 / 2) ∧ (‖graphPt f x‖ = 5 / 2 ↔ |x| = 5 / 2) := by
  have ha : |x| ≤ 1 / 2 := abs_le.2 hx
  have hx2 : x ^ 2 ≤ 1 / 4 := by nlinarith [hx.1, hx.2]
  refine cmp_of_strictMono (fun _ => ?_) (fun h => ?_) (fun h => ?_)
  · rw [hf, arch]; nlinarith [sq_nonneg x]
  · linarith
  · linarith

/-- The edges beyond the crossing. -/
theorem norm_out_cmp {f : ℝ → ℝ} {x : ℝ} (hx : 1 / 2 ≤ x) (hf : f x ^ 2 = (x - 1 / 2) ^ 2) :
    (‖graphPt f x‖ < 5 / 2 ↔ |x| < 2) ∧ (‖graphPt f x‖ = 5 / 2 ↔ |x| = 2) := by
  have ha : |x| = x := abs_of_nonneg (by linarith)
  refine cmp_of_strictMono ?_ ?_ ?_ <;> intro h <;> rw [ha] at h <;> rw [hf]
  · nlinarith
  · subst h; norm_num
  · nlinarith

/-- The rising edges. -/
theorem norm_lift_cmp {f : ℝ → ℝ} {x : ℝ} (hx : -(1 / 2) ≤ x) (hf : f x ^ 2 = lift x ^ 2) :
    (‖graphPt f x‖ < 5 / 2 ↔ |x| < 2) ∧ (‖graphPt f x‖ = 5 / 2 ↔ |x| = 2) := by
  rcases le_or_gt (6 / 5) x with h6 | h6
  · exact norm_out_cmp (by linarith) (by rw [hf, lift_of_le h6])
  · obtain ⟨hl, hl'⟩ := lift_bounds x
    have hpos : 0 ≤ lift x := by
      rcases eq_or_lt_of_le hx with he | hlt
      · rw [lift_of_ge (by linarith)]; linarith
      · exact (lift_pos hlt).le
    have ha : |x| < 6 / 5 := abs_lt.2 ⟨by linarith, h6⟩
    refine cmp_of_strictMono (fun _ => ?_) (fun h => ?_) (fun h => ?_)
    · rw [hf]; nlinarith
    · linarith
    · linarith

/-- The crossed fork in its disc. -/
theorem forkCrossed_isCutAt : IsCutAt forkCrossed ![5 / 2, 5 / 2, 5 / 2, 2, 2] where
  pos i := by fin_cases i <;> norm_num
  lt_iff i x hx := by
    fin_cases i <;> simp [forkCrossed, forkVtx, lo, hi] at hx ⊢
    · exact norm_axis_cmp.1
    · exact (norm_arch_cmp (by simpa using hx) rfl).1
    · exact (norm_arch_cmp (by simpa using hx) (neg_sq _)).1
    · exact (norm_out_cmp (by linarith [hx.1]) (by ring)).1
    · exact (norm_out_cmp (by linarith [hx.1]) (by ring)).1
  eq_iff i x hx := by
    fin_cases i <;> simp [forkCrossed, forkVtx, lo, hi] at hx ⊢
    · exact norm_axis_cmp.2
    · exact (norm_arch_cmp (by simpa using hx) rfl).2
    · exact (norm_arch_cmp (by simpa using hx) (neg_sq _)).2
    · exact (norm_out_cmp (by linarith [hx.1]) (by ring)).2
    · exact (norm_out_cmp (by linarith [hx.1]) (by ring)).2
  vtx k := ne_five_halves (by fin_cases k <;> simp [forkCrossed, forkVtx] <;> norm_num)

/-- The plain fork in its disc. -/
theorem fork_isCutAt : IsCutAt fork ![5 / 2, 2, 2] where
  pos i := by fin_cases i <;> norm_num
  lt_iff i x hx := by
    fin_cases i <;> simp [fork, lo, hi] at hx ⊢
    · exact norm_axis_cmp.1
    · exact (norm_lift_cmp (by linarith [hx.1]) rfl).1
    · exact (norm_lift_cmp (by linarith [hx.1]) (neg_sq _)).1
  eq_iff i x hx := by
    fin_cases i <;> simp [fork, lo, hi] at hx ⊢
    · exact norm_axis_cmp.2
    · exact (norm_lift_cmp (by linarith [hx.1]) rfl).2
    · exact (norm_lift_cmp (by linarith [hx.1]) (neg_sq _)).2
  vtx k := ne_five_halves (by fin_cases k <;> simp [fork] <;> norm_num)

/-- The slide before the push, in its disc. -/
theorem slideNear_isCutAt : IsCutAt slideNear ![2, 2, 12 / 5, 12 / 5] where
  pos i := by fin_cases i <;> norm_num
  lt_iff i x _ := by
    fin_cases i <;> simp [slideNear] <;>
      first | exact (norm_line_cmp _ x).1 | exact (norm_bar_cmp _ x).1
  eq_iff i x _ := by
    fin_cases i <;> simp [slideNear] <;>
      first | exact (norm_line_cmp _ x).2.2 | exact (norm_bar_cmp _ x).2.2
  vtx k := ne_five_halves (by fin_cases k <;> simp [slideNear] <;> norm_num)

/-- The slide after the push, in its disc. -/
theorem slideFar_isCutAt : IsCutAt slideFar ![2, 12 / 5] where
  pos i := by fin_cases i <;> norm_num
  lt_iff i x _ := by
    fin_cases i <;> simp [slideFar] <;>
      first | exact (norm_line_cmp _ x).1 | exact (norm_bar_cmp _ x).1
  eq_iff i x _ := by
    fin_cases i <;> simp [slideFar] <;>
      first | exact (norm_line_cmp _ x).2.2 | exact (norm_bar_cmp _ x).2.2
  vtx k := ne_five_halves (by fin_cases k <;> simp [slideFar] <;> norm_num)

/-! ### The parts in the disc -/

/-- The part of a model in the disc, when every listed point ends some edge. -/
theorem IsCutAt.support_inter_disc {nV nE : ℕ} {A : ArcModel nV nE} {cut : Fin nE → ℝ}
    (h : IsCutAt A cut) (hV : ∀ k, ∃ p, A.endIdx p = k) :
    A.toGraph.support ∩ movePhi '' closedBall 0 1 =
      ⋃ i, graphPt (A.height i) '' (Icc (A.lo i) (A.hi i) ∩ Icc (-cut i) (cut i)) := by
  have key : ∀ i, ∀ x ∈ Icc (A.lo i) (A.hi i), graphPt (A.height i) x ∈ movePhi '' closedBall 0 1 →
      graphPt (A.height i) x ∈
        graphPt (A.height i) '' (Icc (A.lo i) (A.hi i) ∩ Icc (-cut i) (cut i)) :=
    fun i x hx hd => ⟨x, ⟨hx, abs_le.1 ((h.le_iff hx).1 ((mem_movePhi_closedBall _).1 hd))⟩, rfl⟩
  ext y
  constructor
  · rintro ⟨hy, hd⟩
    rcases A.mem_support_iff.1 hy with ⟨k, rfl⟩ | ⟨i, x, hx, rfl⟩
    · obtain ⟨⟨i, b⟩, rfl⟩ := hV k
      have hpt : graphPt (A.height i) (A.vtx (A.endIdx (i, b))).re = A.vtx (A.endIdx (i, b)) :=
        Complex.ext rfl (A.height_end (i, b))
      refine mem_iUnion.2 ⟨i, hpt ▸ key i _ ?_ (hpt.symm ▸ hd)⟩
      have := A.re_lt i
      cases b <;> constructor <;> simp only [lo, hi] <;> linarith
    · exact mem_iUnion.2 ⟨i, key i x hx hd⟩
  · intro hy
    obtain ⟨i, x, ⟨hx, hc⟩, rfl⟩ := mem_iUnion.1 hy
    exact ⟨A.graphPt_mem_support hx,
      (mem_movePhi_closedBall _).2 ((h.le_iff hx).2 (abs_le.2 hc))⟩

/-- The piece of an edge in the disc is preconnected. -/
theorem isPreconnected_piece {nV nE : ℕ} (A : ArcModel nV nE) (cut : Fin nE → ℝ) (i : Fin nE) :
    IsPreconnected (graphPt (A.height i) '' (Icc (A.lo i) (A.hi i) ∩ Icc (-cut i) (cut i))) := by
  rw [Icc_inter_Icc]
  exact isPreconnected_Icc.image _
    (KinkModel.continuous_graphPt (A.contDiff_height i).continuous).continuousOn

/-- The crossed fork in the disc is connected. -/
theorem forkCrossed_isConnected :
    IsConnected (forkCrossed.toGraph.support ∩ movePhi '' closedBall 0 1) := by
  rw [forkCrossed_isCutAt.support_inter_disc (by decide)]
  let S : Fin 5 → Set ℂ := fun i => graphPt (forkCrossed.height i) ''
    (Icc (forkCrossed.lo i) (forkCrossed.hi i) ∩
      Icc (-![5 / 2, 5 / 2, 5 / 2, 2, 2] i) (![5 / 2, 5 / 2, 5 / 2, 2, 2] i))
  change IsConnected (⋃ i, S i)
  have hv : ∀ i : Fin 5, (i : ℕ) < 3 → (⟨-(1 / 2), 0⟩ : ℂ) ∈ S i := by
    intro i hi'
    refine ⟨-(1 / 2), ?_, ?_⟩
    · fin_cases i <;> simp at hi' <;> simp [forkCrossed, forkVtx, lo, hi] <;> norm_num
    · fin_cases i <;> simp at hi' <;> apply Complex.ext <;>
        simp [forkCrossed, graphPt, arch] <;> norm_num
  have hx : ∀ i : Fin 5, 0 < (i : ℕ) → (⟨1 / 2, 0⟩ : ℂ) ∈ S i := by
    intro i hi'
    refine ⟨1 / 2, ?_, ?_⟩
    · fin_cases i <;> simp at hi' <;> simp [forkCrossed, forkVtx, lo, hi] <;> norm_num
    · fin_cases i <;> simp at hi' <;> apply Complex.ext <;>
        simp [forkCrossed, graphPt, arch] <;> norm_num
  refine ⟨⟨_, mem_iUnion.2 ⟨0, hv 0 (by norm_num)⟩⟩, isPreconnected_of_forall
    (⟨-(1 / 2), 0⟩ : ℂ) fun y hy => ?_⟩
  obtain ⟨i, hi'⟩ := mem_iUnion.1 hy
  by_cases h : (i : ℕ) < 3
  · exact ⟨S i, subset_iUnion S i, hv i h, hi', isPreconnected_piece _ _ i⟩
  · exact ⟨S 1 ∪ S i, union_subset (subset_iUnion S 1) (subset_iUnion S i),
      Or.inl (hv 1 (by norm_num)), Or.inr hi', IsPreconnected.union _ (hx 1 (by norm_num))
        (hx i (by omega)) (isPreconnected_piece _ _ 1) (isPreconnected_piece _ _ i)⟩

/-- The plain fork in the disc is connected. -/
theorem fork_isConnected : IsConnected (fork.toGraph.support ∩ movePhi '' closedBall 0 1) := by
  rw [fork_isCutAt.support_inter_disc (by decide)]
  let S : Fin 3 → Set ℂ := fun i => graphPt (fork.height i) ''
    (Icc (fork.lo i) (fork.hi i) ∩ Icc (-![5 / 2, 2, 2] i) (![5 / 2, 2, 2] i))
  change IsConnected (⋃ i, S i)
  have hv : ∀ i : Fin 3, (⟨-(1 / 2), 0⟩ : ℂ) ∈ S i := by
    intro i
    have h₂ : lift (-(1 / 2)) = 0 := by rw [lift_of_ge (by norm_num)]; norm_num
    refine ⟨-(1 / 2), ?_, ?_⟩
    · fin_cases i <;> simp [fork, lo, hi] <;> norm_num
    · fin_cases i <;> apply Complex.ext <;> simp [fork, graphPt] <;> simpa using h₂
  exact ⟨⟨_, mem_iUnion.2 ⟨0, hv 0⟩⟩, isPreconnected_iUnion ⟨_, mem_iInter.2 hv⟩
    fun i => isPreconnected_piece _ _ i⟩

/-- The points of the two forks on the rim. -/
theorem fork_rim :
    forkCrossed.toGraph.support ∩ movePhi '' sphere 0 1 = {⟨-(5 / 2), 0⟩, ⟨2, 3 / 2⟩, ⟨2, -(3 / 2)⟩}
      ∧ fork.toGraph.support ∩ movePhi '' sphere 0 1 =
        {⟨-(5 / 2), 0⟩, ⟨2, 3 / 2⟩, ⟨2, -(3 / 2)⟩} := by
  have hsplit : ∀ {x c : ℝ}, |x| = c → x = c ∨ x = -c := fun {x c} h => by
    rcases abs_choice x with h' | h' <;> rw [h'] at h <;> [left; right] <;> linarith
  have hl : lift 2 = 3 / 2 := by rw [lift_of_le (by norm_num)]; norm_num
  constructor <;> ext y
  · rw [forkCrossed_isCutAt.mem_rim_iff]
    constructor
    · rintro ⟨i, x, hx, hc, rfl⟩
      fin_cases i <;> simp [forkCrossed, forkVtx, lo, hi] at hx hc <;>
        rcases hsplit hc with rfl | rfl <;>
        first
          | (exfalso; linarith [hx.1, hx.2])
          | (simp [forkCrossed, graphPt, Complex.ext_iff, arch] <;> norm_num)
    · rintro (rfl | rfl | rfl)
      · refine ⟨0, -(5 / 2), ?_, ?_, ?_⟩ <;> simp [forkCrossed, forkVtx, lo, hi, graphPt] <;>
          norm_num [abs_of_pos]
      · refine ⟨3, 2, ?_, ?_, ?_⟩ <;> simp [forkCrossed, forkVtx, lo, hi, graphPt] <;>
          norm_num
      · refine ⟨4, 2, ?_, ?_, ?_⟩ <;> simp [forkCrossed, forkVtx, lo, hi, graphPt] <;>
          norm_num
  · rw [fork_isCutAt.mem_rim_iff]
    constructor
    · rintro ⟨i, x, hx, hc, rfl⟩
      fin_cases i <;> simp [fork, lo, hi] at hx hc <;>
        rcases hsplit hc with rfl | rfl <;>
        first
          | (exfalso; linarith [hx.1, hx.2])
          | simp [fork, graphPt, Complex.ext_iff, hl]
    · rintro (rfl | rfl | rfl)
      · refine ⟨0, -(5 / 2), ?_, ?_, ?_⟩ <;> simp [fork, lo, hi, graphPt] <;>
          norm_num [abs_of_pos]
      · refine ⟨1, 2, ?_, ?_, ?_⟩ <;> simp [fork, lo, hi, graphPt, hl]; norm_num
      · refine ⟨2, 2, ?_, ?_, ?_⟩ <;> simp [fork, lo, hi, graphPt, hl]; norm_num

/-! ### The crossings of the models -/

/-- The upper ends in the triangle: the first line is over the second, the moving strand over the
first, and over the second too, unless `cyc`, when the three strands are cyclically over one
another. -/
def triUpper (σ cyc : Bool) (p : Fin 9 × Bool) : Bool :=
  if triEndIdx σ p = 6 then decide (triStrand p.1 = 0)
  else if triEndIdx σ p = 7 then decide (triStrand p.1 = 2)
  else decide (triStrand p.1 = if cyc then 1 else 2)

/-- The slopes at the meetings in the triangle. -/
noncomputable def triSlope (p : Fin 9 × Bool) : ℝ := ![3 / 4, -(3 / 4), 0] (triStrand p.1)

/-- The triangle with its three crossings. -/
noncomputable def triMarking (σ cyc : Bool) : (triangle σ).Marking where
  crossings := {6, 7, 8}
  over := triUpper σ cyc
  slope := triSlope
  card_strand k hk b := by
    change (Finset.univ.filter fun p => triEndIdx σ p = k ∧ triUpper σ cyc p = b).card = 2
    revert hk
    cases σ <;> cases cyc <;> cases b <;> fin_cases k <;> decide
  hasDerivAt := by
    have hb : ∀ x : ℝ, x = 14 / 15 ∨ x = -(14 / 15) → HasDerivAt (bar σ) 0 x := fun x hx =>
      hasDerivAt_bar (by rcases hx with rfl | rfl <;> norm_num [abs_of_pos]) σ
    rintro ⟨i, b⟩ hp
    change HasDerivAt (triHeight σ (triStrand i)) _ (triVtx σ (triEndIdx σ (i, b))).re
    change triEndIdx σ (i, b) ∈ ({6, 7, 8} : Finset (Fin 9)) at hp
    cases σ <;> cases b <;> fin_cases i <;>
      simp [triEndIdx] at hp <;>
      simp [triHeight, triStrand, triSlope, triEndIdx, triVtx] <;>
      first
        | exact hasDerivAt_line true _
        | exact hasDerivAt_line false _
        | exact hb _ (Or.inl rfl)
        | exact hb _ (Or.inr rfl)
  same p q hpq hp hq ho := by
    have key : ∀ p q : Fin 9 × Bool, p ≠ q → triEndIdx σ p ∈ ({6, 7, 8} : Finset (Fin 9)) →
        triEndIdx σ q = triEndIdx σ p → triUpper σ cyc q = triUpper σ cyc p →
        p.2 ≠ q.2 ∧ triStrand q.1 = triStrand p.1 := by
      cases σ <;> cases cyc <;> decide
    exact ⟨(key p q hpq hp hq ho).1, by simp only [triSlope, (key p q hpq hp hq ho).2]⟩
  ne_slope p q hp hq ho := by
    have key : ∀ p q : Fin 9 × Bool, triEndIdx σ p ∈ ({6, 7, 8} : Finset (Fin 9)) →
        triEndIdx σ q = triEndIdx σ p → triUpper σ cyc q ≠ triUpper σ cyc p →
        triStrand q.1 ≠ triStrand p.1 := by
      cases σ <;> cases cyc <;> decide
    have := key p q hp hq ho
    simp only [triSlope]
    generalize triStrand p.1 = a, triStrand q.1 = c at this ⊢
    fin_cases a <;> fin_cases c <;> simp at this ⊢ <;> norm_num

/-- The triangle read as a vertex, the meeting of the two lines, with the moving strand passing by:
it has the mark `b` where it crosses their edges. -/
noncomputable def crossMarking (σ b : Bool) : (triangle σ).Marking where
  crossings := {7, 8}
  over p := if triStrand p.1 = 2 then b else !b
  slope := triSlope
  card_strand k hk c := by
    change (Finset.univ.filter fun p : Fin 9 × Bool =>
      triEndIdx σ p = k ∧ (if triStrand p.1 = 2 then b else !b) = c).card = 2
    revert hk
    cases σ <;> cases b <;> cases c <;> fin_cases k <;> decide
  hasDerivAt p hp := (triMarking σ false).hasDerivAt p <| by
    revert hp
    change triEndIdx σ p ∈ ({7, 8} : Finset (Fin 9)) →
      triEndIdx σ p ∈ ({6, 7, 8} : Finset (Fin 9))
    generalize triEndIdx σ p = k
    revert k
    decide
  same p q hpq hp hq ho := by
    have key : ∀ p q : Fin 9 × Bool, p ≠ q → triEndIdx σ p ∈ ({7, 8} : Finset (Fin 9)) →
        triEndIdx σ q = triEndIdx σ p →
        (if triStrand q.1 = 2 then b else !b) = (if triStrand p.1 = 2 then b else !b) →
        p.2 ≠ q.2 ∧ triStrand q.1 = triStrand p.1 := by
      cases σ <;> cases b <;> decide
    exact ⟨(key p q hpq hp hq ho).1, by simp only [triSlope, (key p q hpq hp hq ho).2]⟩
  ne_slope p q hp hq ho := by
    have key : ∀ p q : Fin 9 × Bool, triEndIdx σ p ∈ ({7, 8} : Finset (Fin 9)) →
        triEndIdx σ q = triEndIdx σ p →
        (if triStrand q.1 = 2 then b else !b) ≠ (if triStrand p.1 = 2 then b else !b) →
        triStrand q.1 ≠ triStrand p.1 := by
      cases σ <;> cases b <;> decide
    have := key p q hp hq ho
    simp only [triSlope]
    generalize triStrand p.1 = a, triStrand q.1 = c at this ⊢
    fin_cases a <;> fin_cases c <;> simp at this ⊢ <;> norm_num

/-- The crossed fork with its crossing, the rising edge over the falling one after it. -/
noncomputable def forkMarking : forkCrossed.Marking where
  crossings := {4}
  over p := decide (p.1 = 2 ∨ p.1 = 3)
  slope p := if p.1 = 2 ∨ p.1 = 3 then 1 else -1
  card_strand k hk b := by
    obtain rfl := Finset.mem_singleton.1 hk
    cases b <;> decide
  hasDerivAt := by
    have h₁ : HasDerivAt arch (-1) (1 / 2 : ℝ) := by
      have h := (hasDerivAt_pow 2 (1 / 2 : ℝ)).const_sub (1 / 4)
      norm_num at h ⊢
      exact h
    have h₂ : HasDerivAt (fun x : ℝ => x - 1 / 2) 1 (1 / 2 : ℝ) :=
      (hasDerivAt_id' _).sub_const _
    rintro ⟨i, b⟩ hp
    rw [Finset.mem_singleton] at hp
    cases b <;> fin_cases i <;> simp [forkCrossed] at hp <;>
      simp [forkCrossed, forkVtx] <;> rw [← one_div] <;>
      first
        | exact h₁
        | exact h₂
        | exact hasDerivAt_id' _
        | exact h₁.neg.congr_deriv (neg_neg _)
        | exact (hasDerivAt_id' _).const_sub _
  same p q hpq hp hq ho := by
    have key : ∀ p q : Fin 5 × Bool, p ≠ q →
        forkCrossed.endIdx p ∈ ({4} : Finset (Fin 5)) → forkCrossed.endIdx q = forkCrossed.endIdx p →
        decide (q.1 = 2 ∨ q.1 = 3) = decide (p.1 = 2 ∨ p.1 = 3) → p.2 ≠ q.2 := by decide
    refine ⟨key p q hpq hp hq ho, ?_⟩
    simp only [decide_eq_decide] at ho
    simp only [ho]
  ne_slope p q hp hq ho := by
    rw [ne_eq, decide_eq_decide] at ho
    by_cases h : p.1 = 2 ∨ p.1 = 3
    · rw [if_pos h, if_neg fun h' => ho (iff_of_true h' h)]; norm_num
    · rw [if_neg h, if_pos (not_not.1 fun h' => ho (iff_of_false h' h))]; norm_num

/-- The slide before the push with its crossing, the moving strand having the mark `b`. -/
noncomputable def slideMarking (b : Bool) : slideNear.Marking where
  crossings := {4}
  over p := if p.1 = 2 ∨ p.1 = 3 then b else !b
  slope p := if p.1 = 2 ∨ p.1 = 3 then 0 else 3 / 4
  card_strand k hk c := by
    obtain rfl := Finset.mem_singleton.1 hk
    cases b <;> cases c <;> decide
  hasDerivAt := by
    rintro ⟨i, c⟩ hp
    rw [Finset.mem_singleton] at hp
    cases c <;> fin_cases i <;> simp [slideNear] at hp <;> simp [slideNear] <;>
      first
        | exact hasDerivAt_line true _
        | exact hasDerivAt_bar (by norm_num [abs_of_pos]) true
  same p q hpq hp hq ho := by
    have key : ∀ p q : Fin 4 × Bool, p ≠ q →
        slideNear.endIdx p ∈ ({4} : Finset (Fin 5)) → slideNear.endIdx q = slideNear.endIdx p →
        (decide (q.1 = 2 ∨ q.1 = 3) = decide (p.1 = 2 ∨ p.1 = 3)) → p.2 ≠ q.2 := by decide
    have hiff : (q.1 = 2 ∨ q.1 = 3) ↔ (p.1 = 2 ∨ p.1 = 3) := by
      by_cases h : p.1 = 2 ∨ p.1 = 3 <;> by_cases h' : q.1 = 2 ∨ q.1 = 3 <;>
        simp [h, h'] at ho ⊢
    exact ⟨key p q hpq hp hq (decide_eq_decide.2 hiff), by simp only [hiff]⟩
  ne_slope p q hp hq ho := by
    by_cases h : p.1 = 2 ∨ p.1 = 3 <;> by_cases h' : q.1 = 2 ∨ q.1 = 3 <;>
      simp [h, h'] at ho ⊢
    all_goals norm_num

/-- A graph without crossings. -/
def noMarking {nV nE : ℕ} (A : ArcModel nV nE) : A.Marking where
  crossings := ∅
  over _ := false
  slope _ := 0
  card_strand _ hk := absurd hk (Finset.notMem_empty _)
  hasDerivAt _ hp := absurd hp (Finset.notMem_empty _)
  same _ _ _ hp := absurd hp (Finset.notMem_empty _)
  ne_slope _ _ hp := absurd hp (Finset.notMem_empty _)

/-! ### The two arcs -/

/-- The parabola in the disc. -/
theorem norm_bowl_cmp (x : ℝ) :
    (‖graphPt bowl x‖ < 5 / 2 ↔ |x| < 2) ∧ (‖graphPt bowl x‖ = 5 / 2 ↔ |x| = 2) := by
  have := abs_nonneg x
  refine cmp_of_strictMono ?_ ?_ ?_ <;> intro h <;> rw [bowl, ← sq_abs x]
  · have h4 : |x| ^ 2 < 4 := by nlinarith
    nlinarith [mul_pos (sub_pos.2 h4) (show (0 : ℝ) < |x| ^ 2 + 6 by positivity)]
  · rw [h]; norm_num
  · have h4 : 4 < |x| ^ 2 := by nlinarith
    nlinarith [mul_pos (sub_pos.2 h4) (show (0 : ℝ) < |x| ^ 2 + 6 by positivity)]

/-- The bent strand in the disc. -/
theorem norm_bent_cmp (x : ℝ) :
    (‖graphPt bent x‖ < 5 / 2 ↔ |x| < 5 / 2) ∧ (‖graphPt bent x‖ = 5 / 2 ↔ |x| = 5 / 2) := by
  have := abs_nonneg x
  have hsq := sq_abs x
  refine cmp_of_strictMono ?_ ?_ ?_ <;> intro h
  · rcases le_or_gt 2 |x| with h2 | h2
    · rw [bent_of_two_le h2]; nlinarith
    · nlinarith [bent_bounds x]
  · rw [bent_of_two_le (by linarith)]; nlinarith
  · rw [bent_of_two_le (by linarith)]; nlinarith

/-- The cuts of the crossed arcs. -/
noncomputable def twoArcsCut (i : Fin 6) : ℝ := if (i : ℕ) < 3 then 5 / 2 else 2

/-- The crossed arcs in their disc. -/
theorem twoArcsCrossed_isCutAt : IsCutAt twoArcsCrossed twoArcsCut where
  pos i := by simp only [twoArcsCut]; split_ifs <;> norm_num
  lt_iff i x _ := by
    fin_cases i <;> simp [twoArcsCrossed, twoArcsCut] <;>
      first | exact norm_axis_cmp.1 | exact (norm_bowl_cmp x).1
  eq_iff i x _ := by
    fin_cases i <;> simp [twoArcsCrossed, twoArcsCut] <;>
      first | exact norm_axis_cmp.2 | exact (norm_bowl_cmp x).2
  vtx k := ne_five_halves (by
    fin_cases k <;> simp [twoArcsCrossed, twoArcsVtx] <;> norm_num)

/-- The arcs apart in their disc. -/
theorem twoArcsApart_isCutAt : IsCutAt twoArcsApart ![5 / 2, 2] where
  pos i := by fin_cases i <;> norm_num
  lt_iff i x _ := by
    fin_cases i <;> simp [twoArcsApart] <;>
      first | exact (norm_bent_cmp x).1 | exact (norm_bowl_cmp x).1
  eq_iff i x _ := by
    fin_cases i <;> simp [twoArcsApart] <;>
      first | exact (norm_bent_cmp x).2 | exact (norm_bowl_cmp x).2
  vtx k := ne_five_halves (by
    fin_cases k <;> simp [twoArcsApart, twoArcsVtx] <;> norm_num)

/-- Off the disc the crossed and the separated arcs coincide. -/
theorem twoArcs_agreesOff :
    LabeledManifoldGraph.AgreesOff (movePhi '' ball 0 1) twoArcsCrossed.toGraph
        twoArcsApart.toGraph ∧
      LabeledManifoldGraph.AgreesOff (movePhi '' ball 0 1) twoArcsApart.toGraph
        twoArcsCrossed.toGraph := by
  refine KinkModel.agreesOff_of (Subset.antisymm ?_ ?_) ?_ ?_
  · rintro _ ⟨⟨k, rfl⟩, hk⟩
    refine ⟨?_, hk⟩
    fin_cases k
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    all_goals
      refine absurd ?_ hk
      rw [mem_movePhi_ball]
      refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
      simp [twoArcsCrossed, twoArcsVtx]
      norm_num
  · rintro _ ⟨⟨k, rfl⟩, hk⟩
    exact ⟨⟨k.castLE (by norm_num), rfl⟩, hk⟩
  · refine twoArcsCrossed.cellsAgree twoArcsApart fun i x hx hS => ?_
    rw [mem_movePhi_ball, not_lt] at hS
    have hc : twoArcsCut i ≤ |x| := by
      by_contra hn
      exact absurd hS (not_le.2 ((twoArcsCrossed_isCutAt.lt_iff i x hx).2 (not_le.1 hn)))
    have hev : (i : ℕ) < 3 → ∀ᶠ x' in 𝓝 x, bent x' = 0 := fun h => by
      rw [twoArcsCut, if_pos h] at hc
      filter_upwards [(continuous_abs.tendsto x).eventually
        (eventually_gt_nhds (show 2 < |x| by linarith))] with x' h'
      exact bent_of_two_le h'.le
    have hsub : ∀ j, ∀ x' ∈ Icc (twoArcsCrossed.lo j) (twoArcsCrossed.hi j),
        x' ∈ Icc (-3 : ℝ) 3 := fun j x' h' => by
      fin_cases j <;> simp [twoArcsCrossed, twoArcsVtx, lo, hi] at h' ⊢ <;>
        exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
    by_cases h3 : (i : ℕ) < 3
    · refine ⟨0, ?_⟩
      filter_upwards [nhdsWithin_le_nhds (hev h3), self_mem_nhdsWithin] with x' h' hm
      refine ⟨?_, ?_⟩
      · simpa [twoArcsApart, twoArcsVtx, lo, hi] using hsub i x' hm
      · show (if (i : ℕ) < 3 then fun _ => (0 : ℝ) else bowl) x' = bent x'
        rw [if_pos h3, h']
    · refine ⟨1, eventually_mem_nhdsWithin.mono fun x' hm => ⟨?_, ?_⟩⟩
      · simpa [twoArcsApart, twoArcsVtx, lo, hi] using hsub i x' hm
      · show (if (i : ℕ) < 3 then fun _ => (0 : ℝ) else bowl) x' = bowl x'
        rw [if_neg h3]
  · refine twoArcsApart.cellsAgree twoArcsCrossed fun i x hx hS => ?_
    rw [mem_movePhi_ball, not_lt] at hS
    fin_cases i
    · have h2 : 5 / 2 ≤ |x| := by
        by_contra hn
        exact absurd hS (not_le.2 ((norm_bent_cmp x).1.2 (not_le.1 hn)))
      have hev : ∀ᶠ x' in 𝓝 x, 2 < |x'| :=
        (continuous_abs.tendsto x).eventually (eventually_gt_nhds (by linarith))
      rcases le_or_gt 0 x with h0 | h0
      · rw [abs_of_nonneg h0] at h2
        refine ⟨2, ?_⟩
        filter_upwards [nhdsWithin_le_nhds (hev.and (eventually_gt_nhds (show 1 < x by linarith))),
          self_mem_nhdsWithin] with x' h' hm
        simp [twoArcsApart, twoArcsVtx, lo, hi] at hm
        simp [twoArcsCrossed, twoArcsApart, twoArcsVtx, lo, hi, bent_of_two_le h'.1.le]
        exact ⟨h'.2.le, hm.2⟩
      · rw [abs_of_neg h0] at h2
        refine ⟨0, ?_⟩
        filter_upwards [nhdsWithin_le_nhds (hev.and (eventually_lt_nhds (show x < -1 by linarith))),
          self_mem_nhdsWithin] with x' h' hm
        simp [twoArcsApart, twoArcsVtx, lo, hi] at hm
        simp [twoArcsCrossed, twoArcsApart, twoArcsVtx, lo, hi, bent_of_two_le h'.1.le]
        exact ⟨hm.1, h'.2.le⟩
    · have h2 : 2 ≤ |x| := by
        by_contra hn
        exact absurd hS (not_le.2 ((norm_bowl_cmp x).1.2 (not_le.1 hn)))
      rcases le_or_gt 0 x with h0 | h0
      · rw [abs_of_nonneg h0] at h2
        refine ⟨5, ?_⟩
        filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds (show 1 < x by linarith)),
          self_mem_nhdsWithin] with x' h' hm
        simp [twoArcsApart, twoArcsVtx, lo, hi] at hm
        simp [twoArcsCrossed, twoArcsApart, twoArcsVtx, lo, hi]
        exact ⟨h'.le, hm.2⟩
      · rw [abs_of_neg h0] at h2
        refine ⟨3, ?_⟩
        filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds (show x < -1 by linarith)),
          self_mem_nhdsWithin] with x' h' hm
        simp [twoArcsApart, twoArcsVtx, lo, hi] at hm
        simp [twoArcsCrossed, twoArcsApart, twoArcsVtx, lo, hi]
        exact ⟨hm.1, h'.le⟩

/-- The crossed arcs with their crossings, the axis having the mark `b`. -/
noncomputable def twoArcsMarking (b : Bool) : twoArcsCrossed.Marking where
  crossings := {4, 5}
  over p := if (p.1 : ℕ) < 3 then b else !b
  slope p := if (p.1 : ℕ) < 3 then 0 else (twoArcsCrossed.vtx (twoArcsCrossed.endIdx p)).re
  card_strand k hk c := by
    revert hk
    cases b <;> cases c <;> fin_cases k <;> decide
  hasDerivAt p _ := by
    show HasDerivAt (if (p.1 : ℕ) < 3 then fun _ => (0 : ℝ) else bowl) _ _
    split_ifs
    exacts [hasDerivAt_const _ _, hasDerivAt_bowl _]
  same p q hpq hp hq ho := by
    have key : ∀ p q : Fin 6 × Bool, p ≠ q →
        twoArcsCrossed.endIdx p ∈ ({4, 5} : Finset (Fin 6)) →
        twoArcsCrossed.endIdx q = twoArcsCrossed.endIdx p →
        decide ((q.1 : ℕ) < 3) = decide ((p.1 : ℕ) < 3) → p.2 ≠ q.2 := by decide
    have hiff : (q.1 : ℕ) < 3 ↔ (p.1 : ℕ) < 3 := by
      by_cases h : (p.1 : ℕ) < 3 <;> by_cases h' : (q.1 : ℕ) < 3 <;> simp [h, h'] at ho ⊢
    exact ⟨key p q hpq hp hq (decide_eq_decide.2 hiff), by simp only [hiff, hq]⟩
  ne_slope p q hp hq ho := by
    have hne : (twoArcsCrossed.vtx (twoArcsCrossed.endIdx p)).re ≠ 0 := by
      generalize twoArcsCrossed.endIdx p = k at hp ⊢
      fin_cases k <;> simp at hp <;> simp [twoArcsCrossed, twoArcsVtx]
    by_cases h : (p.1 : ℕ) < 3 <;> by_cases h' : (q.1 : ℕ) < 3 <;> simp [h, h'] at ho ⊢
    · rw [hq]; exact hne.symm
    · exact hne

end ManifoldGraph.MoveModels
