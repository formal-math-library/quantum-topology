/-
The polyhedron of a fundamental shadow link at the middle of a triple line.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.Shadow.Cells

/-!
# The seams of the polyhedron

Over each edge of the graph a triple line passes from one tetrahedron to the next, through the
middle of a truncation triangle.  There the polyhedron is the model of a triple line: the point at
the place `t` of the line lies at the distance `|t|` from the triangle, on the side that the sign of
`t` tells.

## Main results

* `FundamentalShadowLink.exists_seamChart`: the chart, with the coordinates of its points.
-/

noncomputable section

open Set Topology Filter SimplePolyhedron

namespace FundamentalShadowLink

/-- The point at the distance `τ` from the truncation triangle at the corner `i`, with the distances
`c` from the triple line. -/
def sidePoint (i : Fin 4) (τ : ℝ) (c : Fin 3 → ℝ) : Fin 4 → ℝ :=
  i.insertNth (2 / 3 - τ) fun l => (1 / 3 + τ - ∑ k, c k) / 3 + c l

variable {i : Fin 4} {τ : ℝ} {c : Fin 3 → ℝ}

theorem sidePoint_same (i : Fin 4) (τ : ℝ) (c : Fin 3 → ℝ) : sidePoint i τ c i = 2 / 3 - τ :=
  Fin.insertNth_apply_same _ _ _

theorem sidePoint_succAbove (i : Fin 4) (τ : ℝ) (c : Fin 3 → ℝ) (l : Fin 3) :
    sidePoint i τ c (i.succAbove l) = (1 / 3 + τ - ∑ k, c k) / 3 + c l :=
  Fin.insertNth_apply_succAbove _ _ _ _

theorem continuous_sidePoint (i : Fin 4) :
    Continuous fun x : ℝ × (Fin 3 → ℝ) => sidePoint i x.1 x.2 := by
  have h : ∀ k : Fin 3, Continuous fun x : ℝ × (Fin 3 → ℝ) => x.2 k := fun k =>
    (continuous_apply k).comp continuous_snd
  refine continuous_pi (i.forall_iff_succAbove.2 ⟨?_, fun l => ?_⟩)
  · simp only [sidePoint_same]
    exact continuous_const.sub continuous_fst
  · simp only [sidePoint_succAbove]
    exact (((continuous_const.add continuous_fst).sub
      (continuous_finsetSum _ fun k _ => h k)).div_const _).add (h l)

theorem sum_le_of_isWingVector (hc : IsWingVector c) {ε : ℝ} (h : ∀ k, c k ≤ ε) :
    0 ≤ ∑ k, c k ∧ ∑ k, c k ≤ ε := by
  refine ⟨Finset.sum_nonneg fun k _ => hc.1 k, ?_⟩
  rw [Fin.sum_univ_three]
  have h0 := hc.1 0; have h1 := hc.1 1; have h2 := hc.1 2
  rcases hc.2 0 1 (by decide) with h' | h' <;> rcases hc.2 0 2 (by decide) with h'' | h'' <;>
    rcases hc.2 1 2 (by decide) with h3 | h3 <;> linarith [h 0, h 1, h 2]

/-- Points near the middle of the triangle. -/
theorem sidePoint_mem (hc : IsWingVector c) (h0 : 0 ≤ τ) (h1 : τ ≤ 1 / 18)
    (hc1 : ∀ k, c k ≤ 1 / 9) : sidePoint i τ c ∈ spread ∧ 1 / 2 < sidePoint i τ c i ∧
      ∀ l, sidePoint i τ c (i.succAbove l) < 1 / 2 := by
  obtain ⟨hs0, hs1⟩ := sum_le_of_isWingVector hc hc1
  obtain ⟨k, l, hkl, hk, hl⟩ := hc.exists_zeros
  have hlt : ∀ l, sidePoint i τ c (i.succAbove l) < 1 / 2 := fun l => by
    rw [sidePoint_succAbove]
    linarith [hc1 l]
  refine ⟨⟨⟨i.forall_iff_succAbove.2 ⟨?_, fun l => ⟨?_, ?_⟩⟩, ?_⟩, i.succAbove k, i.succAbove l,
    Fin.succAbove_right_injective.ne hkl, ?_, i.forall_iff_succAbove.2 ⟨?_, fun m => ?_⟩⟩, ?_, hlt⟩
  · rw [sidePoint_same]
    constructor <;> linarith
  · rw [sidePoint_succAbove]
    linarith [hc.1 l]
  · linarith [hlt l]
  · rw [Fin.sum_univ_succAbove _ i, sidePoint_same]
    simp only [sidePoint_succAbove, Finset.sum_add_distrib]
    simp
    ring
  · rw [sidePoint_succAbove, sidePoint_succAbove, hk, hl]
  · rw [sidePoint_same, sidePoint_succAbove, hk]
    linarith
  · rw [sidePoint_succAbove, sidePoint_succAbove, hk]
    linarith [hc.1 m]
  · rw [sidePoint_same]
    linarith

/-- The place and the distances are read off the coordinates. -/
theorem eq_of_sidePoint_eq {τ' : ℝ} {c' : Fin 3 → ℝ} (hc : IsWingVector c) (hc' : IsWingVector c')
    (h : sidePoint i τ c = sidePoint i τ' c') : τ = τ' ∧ c = c' := by
  have h1 := congrFun h i
  rw [sidePoint_same, sidePoint_same] at h1
  obtain rfl : τ = τ' := by linarith
  refine ⟨rfl, ?_⟩
  have h2 : edgePoint 0 c = edgePoint 0 c' := by
    have h3 : ∀ l, (1 / 3 + τ - ∑ k, c k) / 3 + c l = (1 / 3 + τ - ∑ k, c' k) / 3 + c' l :=
      fun l => by rw [← sidePoint_succAbove i, h, sidePoint_succAbove]
    have h0 := h3 0; have h1 := h3 1; have h2 := h3 2
    funext k
    fin_cases k <;> simp [edgePoint] <;> linarith
  rw [← edgeCoord_edgePoint hc 0, h2, edgeCoord_edgePoint hc' 0]

/-- **The points near the triple line**: the corner `i` has the largest coordinate. -/
theorem exists_sidePoint {r : Fin 4 → ℝ} (hr : r ∈ spread)
    (h : ∀ l, r (i.succAbove l) < r i) : ∃ c, IsWingVector c ∧ sidePoint i (2 / 3 - r i) c = r ∧
      ∀ t, edgePoint t c = edgePoint t fun l => r (i.succAbove l) := by
  obtain ⟨⟨-, hsum⟩, a, b, hab, hrab, hmin⟩ := hr
  have hne : ∀ k, r k = r a → k ≠ i := fun k hk hki => by
    have h1 := hmin (i.succAbove 0)
    rw [← hk, hki] at h1
    exact h1.not_gt (h 0)
  obtain ⟨a', ha'⟩ := Fin.exists_succAbove_eq (hne a rfl)
  obtain ⟨b', hb'⟩ := Fin.exists_succAbove_eq (hne b hrab.symm)
  have hab' : a' ≠ b' := fun e => hab (by rw [← ha', ← hb', e])
  rw [Fin.sum_univ_succAbove _ i] at hsum
  refine ⟨fun l => r (i.succAbove l) - r a, ⟨fun l => sub_nonneg.2 (hmin _), fun k l hkl => ?_⟩,
    funext (i.forall_iff_succAbove.2 ⟨?_, fun l => ?_⟩), fun t => ?_⟩
  · have : k = a' ∨ k = b' ∨ l = a' ∨ l = b' := by
      clear ha' hb'
      revert k l a' b'
      decide
    rcases this with rfl | rfl | rfl | rfl
    exacts [Or.inl (sub_eq_zero.2 (congrArg r ha')),
      Or.inl (sub_eq_zero.2 ((congrArg r hb').trans hrab.symm)),
      Or.inr (sub_eq_zero.2 (congrArg r ha')),
      Or.inr (sub_eq_zero.2 ((congrArg r hb').trans hrab.symm))]
  · rw [sidePoint_same]
    ring
  · rw [sidePoint_succAbove, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    linarith
  · funext k
    fin_cases k <;> simp [edgePoint]

theorem edgeCoord_le {y : Fin 3 → ℝ} {ε : ℝ} (h : ‖y‖ ≤ ε) (k : Fin 3) :
    edgeCoord y k ≤ 2 * ε := by
  have h1 := abs_le.1 (abs_coord_le h 1)
  have h2 := abs_le.1 (abs_coord_le h 2)
  have h3 : -ε ≤ min (min (y 1) (y 2)) 0 :=
    le_min (le_min h1.1 h2.1) (by linarith)
  unfold edgeCoord
  fin_cases k <;> simp <;> linarith

variable {g : ℕ} (D : FundamentalShadowLink g)

open Classical in
/-- The point of the polyhedron at the place `y` near the middle of the triple line at the end
`e`. -/
def seam (e : Fin g × Fin 4) (y : Fin 3 → ℝ) : D.polyhedron :=
  if y 0 ≤ 0 then D.cell e.1 (sidePoint e.2 |y 0| (edgeCoord y))
  else D.cell (D.partner e).1 (sidePoint e.2 |y 0| (edgeCoord y) ∘ (D.gluing e).symm)

variable {D} {e : Fin g × Fin 4}

/-- Permuted coordinates. -/
theorem comp_symm_mem {p : Fin 4 → ℝ} (hp : p ∈ spread) (σ : Equiv.Perm (Fin 4)) :
    p ∘ σ.symm ∈ spread := by
  obtain ⟨⟨h0, h1⟩, i, j, hij, h, hi⟩ := hp
  exact ⟨⟨fun k => h0 _, (Equiv.sum_comp σ.symm p).trans h1⟩, σ i, σ j, σ.injective.ne hij,
    by simpa using h, fun k => by simpa using hi _⟩

/-- On the triangle both sides agree. -/
theorem cell_gluing {p : Fin 4 → ℝ} (hp : p ∈ spread) (h : p e.2 = 2 / 3) :
    D.cell e.1 p = D.cell (D.partner e).1 (p ∘ (D.gluing e).symm) :=
  (cell_eq_cell_iff hp (comp_symm_mem hp _)).2 (Or.inr ⟨e.2, h, rfl, rfl⟩)

/-- **The middle of a triple line** has a chart to the model of a triple line. -/
theorem exists_seamChart (e : Fin g × Fin 4) :
    ∃ φ : OpenPartialHomeomorph D.polyhedron LocalModel.edge.carrier,
      IsChartAt φ (D.seam e 0) ∧ ∀ y, φ.symm y = D.seam e y := by
  have hmem : ∀ y : LocalModel.edge.carrier, ‖(y : Fin 3 → ℝ)‖ ≤ 1 / 18 →
      sidePoint e.2 |(y : Fin 3 → ℝ) 0| (edgeCoord y) ∈ spread ∧
        1 / 2 < sidePoint e.2 |(y : Fin 3 → ℝ) 0| (edgeCoord y) e.2 ∧
          ∀ l, sidePoint e.2 |(y : Fin 3 → ℝ) 0| (edgeCoord y) (e.2.succAbove l) < 1 / 2 :=
    fun y hy => sidePoint_mem (mem_edge_iff.1 y.2) (abs_nonneg _) (abs_coord_le hy 0) fun k =>
      (edgeCoord_le hy k).trans_eq (by norm_num)
  have hcont : Continuous fun y : LocalModel.edge.carrier =>
      sidePoint e.2 |(y : Fin 3 → ℝ) 0| (edgeCoord y) :=
    (continuous_sidePoint e.2).comp
      ((continuous_coord_carrier _ 0).abs.prodMk (continuous_edgeCoord_carrier _))
  -- the end and its partner are different corners, also if they belong to the same tetrahedron
  have hloop : (D.partner e).1 = e.1 → D.gluing e e.2 ≠ e.2 := fun h1 h2 =>
    D.partner_ne e (Prod.ext h1 ((D.gluing_apply e).symm.trans h2))
  have hcorner : ∀ y : LocalModel.edge.carrier, ‖(y : Fin 3 → ℝ)‖ ≤ 1 / 18 → ∀ k,
      1 / 2 < sidePoint e.2 |(y : Fin 3 → ℝ) 0| (edgeCoord y) k → k = e.2 := fun y hy k hk => by
    by_contra hne
    obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hne
    exact lt_asymm hk ((hmem y hy).2.2 l)
  have heq : ∀ y z : LocalModel.edge.carrier, ‖(y : Fin 3 → ℝ)‖ ≤ 1 / 18 →
      ‖(z : Fin 3 → ℝ)‖ ≤ 1 / 18 → sidePoint e.2 |(y : Fin 3 → ℝ) 0| (edgeCoord y) =
        sidePoint e.2 |(z : Fin 3 → ℝ) 0| (edgeCoord z) →
      |(y : Fin 3 → ℝ) 0| = |(z : Fin 3 → ℝ) 0| ∧ edgeCoord y = edgeCoord z := fun y z _ _ h =>
    eq_of_sidePoint_eq (mem_edge_iff.1 y.2) (mem_edge_iff.1 z.2) h
  have hext : ∀ y z : LocalModel.edge.carrier, (y : Fin 3 → ℝ) 0 = (z : Fin 3 → ℝ) 0 →
      edgeCoord y = edgeCoord z → y = z := fun y z h0 h1 => Subtype.ext (by
    rw [← edgePoint_edgeCoord y, h0, h1, edgePoint_edgeCoord])
  refine exists_chart (f := fun y : LocalModel.edge.carrier => D.seam e y)
    (by norm_num : (0 : ℝ) < 1 / 18) ?_ ?_ ?_
  · rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.if_le (continuousOn_cell.comp_continuous (hcont.comp continuous_subtype_val)
      fun y => (hmem y y.2).1) (continuousOn_cell.comp_continuous (continuous_pi fun k =>
        (continuous_apply _).comp (hcont.comp continuous_subtype_val))
      fun y => comp_symm_mem (hmem y y.2).1 _)
      ((continuous_coord_carrier _ 0).comp continuous_subtype_val) continuous_const fun y hy => ?_
    refine cell_gluing (hmem y y.2).1 ?_
    rw [sidePoint_same, hy]
    simp
  · have key : ∀ y z : LocalModel.edge.carrier, ‖(y : Fin 3 → ℝ)‖ ≤ 1 / 18 →
        ‖(z : Fin 3 → ℝ)‖ ≤ 1 / 18 → (y : Fin 3 → ℝ) 0 ≤ (z : Fin 3 → ℝ) 0 →
        D.seam e y = D.seam e z → y = z := by
      intro y z hy hz hyz h
      obtain ⟨hys, hy1, hy2⟩ := hmem y hy
      obtain ⟨hzs, hz1, hz2⟩ := hmem z hz
      simp only [seam] at h
      split_ifs at h with h1 h2 h2
      · rcases (cell_eq_cell_iff hys hzs).1 h with ⟨-, h3⟩ | ⟨k, hk, h3, h4⟩
        · obtain ⟨h5, h6⟩ := heq y z hy hz h3
          rw [abs_of_nonpos h1, abs_of_nonpos h2, neg_inj] at h5
          exact hext y z h5 h6
        · obtain rfl := hcorner y hy k (by rw [hk]; norm_num)
          refine absurd (hcorner z hz (D.gluing e e.2) ?_) (hloop h3)
          rw [← h4]
          simpa using hy1
      · rcases (cell_eq_cell_iff hys (comp_symm_mem hzs _)).1 h with ⟨h3, h4⟩ | ⟨k, hk, h3, h4⟩
        · have h5 := hy1
          rw [h4] at h5
          have h6 := hcorner z hz _ h5
          exact absurd ((Equiv.symm_apply_eq _).1 h6).symm (hloop h3.symm)
        · obtain rfl := hcorner y hy k (by rw [hk]; norm_num)
          have h5 := congrArg (fun p => p ∘ D.gluing e) h4
          simp only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] at h5
          obtain ⟨h6, h7⟩ := heq y z hy hz h5
          rw [sidePoint_same] at hk
          have h8 : |(z : Fin 3 → ℝ) 0| = 0 := by linarith
          exact absurd (abs_eq_zero.1 h8).le h2
      · exact absurd (hyz.trans h2) h1
      · rcases (cell_eq_cell_iff (comp_symm_mem hys _) (comp_symm_mem hzs _)).1 h with
          ⟨-, h3⟩ | ⟨k, hk, -, -⟩
        · have h5 := congrArg (fun p => p ∘ D.gluing e) h3
          simp only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] at h5
          obtain ⟨h6, h7⟩ := heq y z hy hz h5
          rw [abs_of_pos (not_le.1 h1), abs_of_pos (not_le.1 h2)] at h6
          exact hext y z h6 h7
        · rw [Function.comp_apply] at hk
          have h5 := hcorner y hy _ (by rw [hk]; norm_num)
          rw [h5, sidePoint_same] at hk
          have h8 : |(y : Fin 3 → ℝ) 0| = 0 := by linarith
          exact absurd (abs_eq_zero.1 h8).le h1
    intro y hy z hz h
    rcases le_total ((y : Fin 3 → ℝ) 0) ((z : Fin 3 → ℝ) 0) with h1 | h1
    exacts [key y z hy hz h1 h, (key z y hz hy h1 h.symm).symm]
  · obtain ⟨h0s, h01, h02⟩ := hmem edgeZero (by simp [edgeZero])
    set P := sidePoint e.2 |(edgeZero : Fin 3 → ℝ) 0| (edgeCoord edgeZero) with hP
    have hz : edgeCoord (edgeZero : Fin 3 → ℝ) = 0 := funext fun k => by
      fin_cases k <;> simp [edgeCoord, edgeZero]
    have hPi : P e.2 = 2 / 3 := by
      rw [hP, sidePoint_same]
      simp [edgeZero]
    have hPl : (fun l => P (e.2.succAbove l)) = fun _ => 1 / 9 := funext fun l => by
      rw [hP, sidePoint_succAbove, hz]
      simp [edgeZero]
      norm_num
    have hseam : D.seam e 0 = D.cell e.1 P := if_pos le_rfl
    -- near the middle of the triangle, from either side
    have hnear : ∀ s : ℝ, ∀ᶠ r in 𝓝[spread] P, ∃ y : LocalModel.edge.carrier,
        ‖(y : Fin 3 → ℝ)‖ ≤ 1 / 18 ∧ (y : Fin 3 → ℝ) 0 = s * (2 / 3 - r e.2) ∧
          sidePoint e.2 (2 / 3 - r e.2) (edgeCoord y) = r := by
      intro s
      have h1 : ∀ᶠ r in 𝓝 P, ∀ l, r (e.2.succAbove l) < r e.2 := by
        refine eventually_all.2 fun l => ((continuous_apply _).continuousAt.eventually_lt
          (continuous_apply _).continuousAt ?_)
        exact (h02 l).trans h01
      have h2 : Continuous fun r : Fin 4 → ℝ =>
          ‖edgePoint (s * (2 / 3 - r e.2)) fun l => r (e.2.succAbove l)‖ := by
        have : Continuous fun r : Fin 4 → ℝ =>
            (s * (2 / 3 - r e.2), fun l : Fin 3 => r (e.2.succAbove l)) :=
          (continuous_const.mul (continuous_const.sub (continuous_apply _))).prodMk
            (continuous_pi fun l => continuous_apply _)
        exact (continuous_edgePoint.comp this).norm
      have h3 : ‖edgePoint (s * (2 / 3 - P e.2)) fun l => P (e.2.succAbove l)‖ < 1 / 18 := by
        have : edgePoint (s * (2 / 3 - P e.2)) (fun l => P (e.2.succAbove l)) = 0 := by
          rw [hPi, hPl]
          funext k
          fin_cases k <;> simp [edgePoint]
        rw [this, norm_zero]
        norm_num
      filter_upwards [self_mem_nhdsWithin, h1.filter_mono nhdsWithin_le_nhds,
        (h2.continuousAt.eventually_lt continuousAt_const h3).filter_mono nhdsWithin_le_nhds]
        with r hr hr1 hr2
      obtain ⟨c, hc, hcr, hce⟩ := exists_sidePoint hr hr1
      refine ⟨⟨edgePoint (s * (2 / 3 - r e.2)) c, edgePoint_mem hc _⟩, ?_, rfl, ?_⟩
      · show ‖edgePoint _ c‖ ≤ _
        rw [hce]
        exact hr2.le
      · show sidePoint _ _ (edgeCoord (edgePoint _ c)) = r
        rw [edgeCoord_edgePoint hc, hcr]
    refine mem_nhds_of_cell fun w p hp h => ?_
    have h' : D.cell e.1 P = D.cell w p := hseam.symm.trans h.symm
    rcases (cell_eq_cell_iff h0s hp).1 h' with ⟨rfl, rfl⟩ | ⟨k, hk, rfl, rfl⟩
    · filter_upwards [hnear (-1), self_mem_nhdsWithin] with r ⟨y, hy, hy0, hyr⟩ hr
      refine ⟨y, hy, ?_⟩
      have h1 : 0 ≤ 2 / 3 - r e.2 := sub_nonneg.2 (hr.1.1 e.2).2
      have h2 : |(y : Fin 3 → ℝ) 0| = 2 / 3 - r e.2 := by
        rw [hy0, neg_one_mul, abs_neg, abs_of_nonneg h1]
      simp only [seam, if_pos (show (y : Fin 3 → ℝ) 0 ≤ 0 by rw [hy0]; linarith), h2, hyr]
    · obtain rfl : k = e.2 := hcorner edgeZero (by simp [edgeZero]) k (by rw [← hP, hk]; norm_num)
      have ht : Tendsto (fun r : Fin 4 → ℝ => r ∘ D.gluing e)
          (𝓝[spread] (P ∘ (D.gluing e).symm)) (𝓝[spread] P) := by
        have hc : Continuous fun r : Fin 4 → ℝ => r ∘ D.gluing e :=
          continuous_pi fun k => continuous_apply _
        refine (hc.continuousWithinAt.tendsto_nhdsWithin fun r hr =>
          comp_symm_mem hr (D.gluing e).symm).trans_eq ?_
        rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
      filter_upwards [ht.eventually (hnear 1), self_mem_nhdsWithin] with r ⟨y, hy, hy0, hyr⟩ hr
      have hr' : r ∘ D.gluing e ∈ spread := comp_symm_mem hr (D.gluing e).symm
      refine ⟨y, hy, ?_⟩
      have h1 : 0 ≤ 2 / 3 - (r ∘ D.gluing e) e.2 := sub_nonneg.2 (hr'.1.1 e.2).2
      have h2 : |(y : Fin 3 → ℝ) 0| = 2 / 3 - (r ∘ D.gluing e) e.2 := by
        rw [hy0, one_mul, abs_of_nonneg h1]
      have h3 : D.cell (D.partner e).1 ((r ∘ D.gluing e) ∘ (D.gluing e).symm) =
          D.cell (D.partner e).1 r := by
        rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
      simp only [seam, h2, hyr]
      split_ifs with h4
      · rw [hy0, one_mul] at h4
        exact (cell_gluing hr' (by linarith)).trans h3
      · exact h3

end FundamentalShadowLink
