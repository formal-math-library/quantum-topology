/-
A rising cut line is carried to the upright lines of a grid.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Pair.Returns
import Canon.Lemmas.Manifold3.SeifertIsotopy.Pair.StripGlue

/-!
# A rising line straightened

A cut line that crosses every level upwards, at two or more points in a period, gives periodic
arcs across a strip. If its quotient is commutative, the two classes of centres are in different
rectangles modulo the periods: else the two boundary arcs of each rectangle would cross the slits
equally often and the word would be a proper power. So a homeomorphism of the plane carries the
grid onto the line and the levels, with the centres at middles of squares.

## Main results

* `Manifold3.SeifertIsotopy.IsGridArcs.disjoint_cell_rim`
* `Manifold3.SeifertIsotopy.CutLine.exists_gridArcs`
* `Manifold3.SeifertIsotopy.CutLine.exists_gridMap`
-/

open Complex Set Filter Topology Jordan ContinuousLog
open scoped Real commutatorElement

noncomputable section

namespace Manifold3.SeifertIsotopy

namespace IsGridArcs

variable {x : ℤ → ℝ} {α : ℤ → ℝ → ℂ} {M d : ℤ} (h : IsGridArcs x α M d)
include h

theorem re_mem_of_im_eq_zero {j : ℤ} {z : ℂ} (hz : z ∈ h.spanning.rim j) (h0 : z.im = 0) :
    z.re ∈ Icc (x j) (x (j + 1)) := by
  have hlt := h.spanning.mono (lt_add_one j)
  have harc : ∀ i, z ∈ α i '' Icc 0 1 → z.re = x i := fun i hi => by
    rcases h.spanning.arc_subset i hi with hs | rfl | rfl
    · exact absurd hs (IsSpanningArcs.not_mem_openStrip_zero (Or.inl h0))
    · rfl
    · simp at h0
  rcases hz with ((e | e) | e) | e
  · exact (mem_levelSegment.1 e).2
  · rw [harc _ e]; exact ⟨le_rfl, hlt.le⟩
  · rw [harc _ e]; exact ⟨hlt.le, le_rfl⟩
  · have := (mem_levelSegment.1 e).1; linarith

theorem re_mem_of_im_eq_one {j : ℤ} {z : ℂ} (hz : z ∈ h.spanning.rim j) (h1 : z.im = 1) :
    z.re ∈ Icc (x (j + d)) (x (j + 1 + d)) := by
  have hlt := h.end_mono (lt_add_one j)
  have harc : ∀ i, z ∈ α i '' Icc 0 1 → z.re = x (i + d) := fun i hi => by
    rcases h.spanning.arc_subset i hi with hs | rfl | rfl
    · exact absurd hs (IsSpanningArcs.not_mem_openStrip_zero (Or.inr h1))
    · simp at h1
    · rfl
  rcases hz with ((e | e) | e) | e
  · have := (mem_levelSegment.1 e).1; linarith
  · rw [harc _ e]; exact ⟨le_rfl, hlt.le⟩
  · rw [harc _ e]; exact ⟨hlt.le, le_rfl⟩
  · exact (mem_levelSegment.1 e).2

/-- Rectangles that are no neighbours have disjoint cells. -/
theorem disjoint_cell_rim {j l : ℤ} (hjl : j + 2 ≤ l) :
    Disjoint (cell (h.spanning.rim j)) (cell (h.spanning.rim l)) := by
  have hA := h.spanning
  have hJ := fun j => (hA.exists_squareMap h.end_mono j).1
  have hd : Disjoint (hA.rim j) (hA.rim l) := by
    refine disjoint_left.2 fun z hz hz' => ?_
    obtain ⟨a, b⟩ := hA.rim_subset j hz
    push_cast at a b
    rcases a.eq_or_lt with e | a'
    · have c := (h.re_mem_of_im_eq_zero hz e.symm).2
      have c' := (h.re_mem_of_im_eq_zero hz' e.symm).1
      linarith [hA.mono (show j + 1 < l by omega)]
    rcases b.eq_or_lt with e | b'
    · have c := (h.re_mem_of_im_eq_one hz (by linarith)).2
      have c' := (h.re_mem_of_im_eq_one hz' (by linarith)).1
      linarith [h.end_mono (show j + 1 < l by omega)]
    have hz2 : ∀ m, z ∈ hA.rim m → z ∈ α m '' Icc 0 1 ∨ z ∈ α (m + 1) '' Icc 0 1 := by
      intro m hm
      rcases hm with ((e | e) | e) | e
      · have := (mem_levelSegment.1 e).1; linarith
      · exact Or.inl e
      · exact Or.inr e
      · have := (mem_levelSegment.1 e).1; linarith
    rcases hz2 j hz with e | e <;> rcases hz2 l hz' with e' | e' <;>
      exact (hA.disjoint _ _ (by omega)).le_bot ⟨e, e'⟩
  have havoid : ∀ a b, Disjoint (inside (hA.rim a)) (hA.rim b) := fun a b => by
    refine disjoint_left.2 fun z hz hzR => ?_
    have hs := inside_subset_openStrip (hJ a) (hA.rim_subset a) hz
    rcases hzR with ((e | e) | e) | e
    · exact IsSpanningArcs.not_mem_openStrip_zero (Or.inl (mem_levelSegment.1 e).1) hs
    · exact (hA.disjoint_inside_arc h.end_mono a b).le_bot ⟨hz, e⟩
    · exact (hA.disjoint_inside_arc h.end_mono a (b + 1)).le_bot ⟨hz, e⟩
    · exact IsSpanningArcs.not_mem_openStrip_zero (Or.inr (mem_levelSegment.1 e).1) hs
  exact (hJ j).disjoint_cell (hJ l) (disjoint_union_right.2 ⟨(havoid l j).symm, hd⟩)
    (disjoint_union_right.2 ⟨(havoid j l).symm, hd.symm⟩)

/-- The cylinder map keeps each cell simple if there are two rectangles in a period. -/
theorem injOn_cylMap_cell_rim (hM : 2 ≤ M) (j : ℤ) :
    InjOn cylMap (cell (h.spanning.rim j)) := by
  intro z hz z' hz' e
  obtain ⟨q, rfl⟩ := cylMap_eq_iff.1 e
  by_contra hne
  have hq : q ≠ 0 := fun h0 => hne (by simp [h0])
  have hmem : z' + 2 * (q : ℂ) ∈ cell (h.spanning.rim (j + q * M)) := by
    rw [h.rim_add, show (fun z => z + gridShift (q, 0)) = Homeomorph.addRight (gridShift (q, 0))
      from rfl, cell, inside_image, ← image_union]
    exact ⟨z', hz', by
      show z' + gridShift (q, 0) = _
      congr 1
      apply Complex.ext <;> simp⟩
  rcases lt_or_gt_of_ne hq with hneg | hpos
  · exact (h.disjoint_cell_rim (show j + q * M + 2 ≤ j by nlinarith)).le_bot ⟨hmem, hz⟩
  · exact (h.disjoint_cell_rim (show j + 2 ≤ j + q * M by nlinarith)).le_bot ⟨hz, hmem⟩

/-- If every rectangle of a row holds both classes or none, continuous logarithms of the function
of the row on the two arcs of each rectangle change by the same. -/
theorem log_change_eq (hM : 2 ≤ M) (j : ℤ)
    (hoff : ∀ z ∈ h.spanning.rim j, ¬ IsCentre z)
    (hboth : (∃ k, rowCentre 0 false k ∈ inside (h.spanning.rim j)) ↔
      ∃ k, rowCentre 0 true k ∈ inside (h.spanning.rim j))
    {L L' : ℝ → ℂ} (hL : ContinuousOn L (Icc 0 1)) (hL' : ContinuousOn L' (Icc 0 1))
    (he : ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (L t) = rowFun 0 (α j t))
    (he' : ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (L' t) = rowFun 0 (α (j + 1) t)) :
    L 1 - L 0 - (Complex.log (rowFun 0 (α j 1)) - Complex.log (rowFun 0 (α j 0))) =
      L' 1 - L' 0 -
        (Complex.log (rowFun 0 (α (j + 1) 1)) - Complex.log (rowFun 0 (α (j + 1) 0))) := by
  have hA := h.spanning
  have hJ := (hA.exists_squareMap h.end_mono j).1
  have hinj := h.injOn_cylMap_cell_rim hM j
  have hJ' := (inside_image_of_injOn continuous_cylMap isOpenMap_cylMap hJ hinj).1
  obtain ⟨Λ, hΛ, hΛe⟩ := hasLogOn_rowRatio hJ' (r := 0)
    (fun c ⟨z, hz, e⟩ => rowPoint_ne_cylMap (hoff z hz) e)
    (by rwa [rowPoint_mem_inside_image_iff hJ hinj, rowPoint_mem_inside_image_iff hJ hinj])
  obtain ⟨μ, hμ, -, hμe⟩ := exists_log_rowFun (X := ℂ) (γ := id) (S := hA.rim j) continuousOn_id
    (r := 0) hoff
  set ψ : ℂ → ℂ := fun z => μ z - Λ (cylMap z)
  have hψ : ContinuousOn ψ (hA.rim j) :=
    hμ.sub (hΛ.comp continuous_cylMap.continuousOn fun z hz => mem_image_of_mem _ hz)
  have hψe : ∀ z ∈ hA.rim j, Complex.exp (ψ z) = rowFun 0 z := fun z hz => by
    rw [Complex.exp_sub, ← hμe z hz, ← hΛe _ (mem_image_of_mem _ hz)]
    exact mul_div_cancel_right₀ _ fun h0 => by
      have := hΛe _ (mem_image_of_mem cylMap hz)
      rw [id_eq] at h0
      rw [h0] at this
      exact Complex.exp_ne_zero _ this.symm
  have key : ∀ {f : ℝ → ℂ} {F : ℝ → ℂ}, ContinuousOn f (Icc 0 1) →
      MapsTo f (Icc 0 1) (hA.rim j) → ContinuousOn F (Icc 0 1) →
      (∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (F t) = rowFun 0 (f t)) →
      ψ (f 1) - ψ (f 0) = F 1 - F 0 := by
    intro f F hf hfm hF hFe
    obtain ⟨n, hn⟩ := exists_int_of_exp_eq isPreconnected_Icc (hψ.comp hf hfm) hF
      (fun t ht => by rw [Function.comp_apply, hψe _ (hfm ht), hFe t ht]) (left_mem_Icc.2 zero_le_one)
    have a := hn 0 (left_mem_Icc.2 zero_le_one)
    have b := hn 1 (right_mem_Icc.2 zero_le_one)
    simp only [Function.comp_apply] at a b
    linear_combination b - a
  have hseg : ∀ (k a b : ℝ), (k = 0 ∨ k = 1) → a ≤ b → levelSegment k a b ⊆ hA.rim j →
      ψ ⟨b, k⟩ - ψ ⟨a, k⟩ = Complex.log (rowFun 0 ⟨b, k⟩) - Complex.log (rowFun 0 ⟨a, k⟩) := by
    intro k a b hk hab hsub
    have hc : Continuous fun t : ℝ => (⟨a + t * (b - a), k⟩ : ℂ) :=
      Complex.equivRealProdCLM.symm.continuous.comp (f := fun t : ℝ => (a + t * (b - a), k))
        (by fun_prop)
    have := key (f := fun t : ℝ => ⟨a + t * (b - a), k⟩)
      (F := fun t => Complex.log (rowFun 0 ⟨a + t * (b - a), k⟩)) hc.continuousOn
      (fun t ht => hsub (mem_levelSegment.2 ⟨rfl, by simp; nlinarith [ht.1],
        by simp; nlinarith [ht.2]⟩))
      (ContinuousOn.clog ((continuous_rowFun 0).comp hc).continuousOn fun t _ =>
        rowFun_mem_slitPlane (by rcases hk with rfl | rfl <;> norm_num))
      (fun t ht => Complex.exp_log (rowFun_ne_zero (hoff _ (hsub (mem_levelSegment.2
        ⟨rfl, by simp; nlinarith [ht.1], by simp; nlinarith [ht.2]⟩)))))
    simpa using this
  have hb := hseg 0 (x j) (x (j + 1)) (Or.inl rfl) (hA.mono (lt_add_one j)).le
    fun z hz => Or.inl (Or.inl (Or.inl hz))
  have ht := hseg 1 (x (j + d)) (x (j + 1 + d)) (Or.inr rfl) (h.end_mono (lt_add_one j)).le
    fun z hz => Or.inr hz
  have hl := key (hA.continuousOn j)
    (fun t ht => Or.inl (Or.inl (Or.inr (mem_image_of_mem _ ht)))) hL he
  have hr := key (hA.continuousOn (j + 1))
    (fun t ht => Or.inl (Or.inr (mem_image_of_mem _ ht))) hL' he'
  simp only [hA.zero, hA.one] at hl hr ⊢
  linear_combination hb - ht - hl + hr

end IsGridArcs

namespace CutLine

variable {ℓ : ℝ → ℂ} {s : ℤ → ℝ} {row : ℤ → ℤ} {N : ℕ} {v : ℤ × ℤ}
variable (h : CutLine ℓ s row N v)

/-- The arc `i` moved into the strip `0` and by `2 * a` along it. -/
def stripArc (_ : CutLine ℓ s row N v) (i a : ℤ) (τ : ℝ) : ℂ :=
  ℓ (s i + τ * (s (i + 1) - s i)) + gridShift (a, -row i)

/-- The abscissa of its start. -/
def stripStart (_ : CutLine ℓ s row N v) (i a : ℤ) : ℝ := (ℓ (s i)).re + 2 * a

variable (hup : ∀ i, rowRises row i = true)
include h hup

theorem row_succ_of_rises (i : ℤ) : row (i + 1) = row i + 1 := by
  rw [h.row_succ_eq, hup, signExp, if_pos rfl]

theorem im_time (i : ℤ) : (ℓ (s i)).im = row i := by
  have e := h.row_succ_of_rises hup (i - 1)
  rcases h.row_succ (i - 1) with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [sub_add_cancel] at a b e
  · rw [b, a]; push_cast; ring
  · omega

theorem stripArc_zero (i a : ℤ) : h.stripArc i a 0 = ⟨h.stripStart i a, 0⟩ := by
  refine Complex.ext ?_ ?_ <;> simp [stripArc, stripStart, h.im_time hup]

theorem stripArc_one (i a : ℤ) : h.stripArc i a 1 = ⟨h.stripStart (i + 1) a, 1⟩ := by
  refine Complex.ext ?_ ?_ <;>
    simp [stripArc, stripStart, h.im_time hup, h.row_succ_of_rises hup i]

omit hup in
theorem stripArc_mem (i a : ℤ) {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    h.stripArc i a τ ∈ openStrip 0 := by
  have hΔ := sub_pos.2 (h.time_lt i)
  obtain ⟨c, d⟩ := h.between i (s i + τ * (s (i + 1) - s i))
    ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩
  constructor <;> simp [stripArc] <;> linarith

theorem stripArc_im (i a : ℤ) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ((h.stripArc i a τ).im = 0 ↔ τ = 0) ∧ ((h.stripArc i a τ).im = 1 ↔ τ = 1) := by
  rcases hτ.1.eq_or_lt with rfl | h0
  · simp [h.stripArc_zero hup]
  rcases hτ.2.eq_or_lt with rfl | h1
  · simp [h.stripArc_one hup]
  obtain ⟨c, d⟩ := h.stripArc_mem i a ⟨h0, h1⟩
  push_cast at c d
  constructor <;> constructor <;> intro e <;> linarith

theorem stripStart_eq {i a i' a' : ℤ} (e : h.stripStart i a = h.stripStart i' a') :
    ∃ n : ℤ, i' = i + n * N ∧ a = a' + n * v.1 := by
  have e' : ℓ (s i') = ℓ (s i) + gridShift (a - a', row i' - row i) := by
    refine Complex.ext ?_ ?_
    · simp only [stripStart] at e
      simp
      linarith
    · simp [h.im_time hup]
  obtain ⟨n, hn⟩ := h.eq_add_shift _ _ _ e'
  have hi : i' = i + n * N := h.strictMono.injective (by rw [h.time_add_mul, hn])
  refine ⟨n, hi, ?_⟩
  rw [hn, h.apply_add_int, add_right_inj] at e'
  have := congrArg Prod.fst (gridShift_injective e')
  simp at this
  omega

omit hup in
theorem stripArc_congr (i a n : ℤ) :
    h.stripArc (i + n * N) (a - n * v.1) = h.stripArc i a := by
  funext τ
  simp only [stripArc, add_right_comm i (n * (N : ℤ)) 1, h.time_add_mul, h.row_add_mul]
  rw [show s i + (n : ℝ) + τ * (s (i + 1) + n - (s i + n)) =
    s i + τ * (s (i + 1) - s i) + n by ring, h.apply_add_int, add_assoc, ← gridShift_add]
  congr 2
  ext <;> simp

theorem stripStart_add_mul (i a n : ℤ) :
    h.stripStart (i + n * N) (a - n * v.1) = h.stripStart i a := by
  have e := congrArg Complex.re (congrFun (h.stripArc_congr i a n) 0)
  simpa [h.stripArc_zero hup] using e

theorem stripArc_eq {i a i' a' : ℤ} (e : h.stripStart i a = h.stripStart i' a') :
    h.stripArc i' a' = h.stripArc i a := by
  obtain ⟨n, rfl, rfl⟩ := h.stripStart_eq hup e
  rw [← h.stripArc_congr i (a' + n * v.1) n, add_sub_cancel_right]

theorem stripArc_inj {i a i' a' : ℤ} {τ τ' : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hτ' : τ' ∈ Icc (0 : ℝ) 1) (e : h.stripArc i a τ = h.stripArc i' a' τ') :
    h.stripStart i a = h.stripStart i' a' ∧ τ = τ' := by
  have him := congrArg Complex.im e
  rcases hτ.1.eq_or_lt with rfl | h0
  · obtain rfl : τ' = 0 := by
      rw [← (h.stripArc_im hup i' a' hτ').1, ← him]
      exact (h.stripArc_im hup i a hτ).1.2 rfl
    exact ⟨by simpa [h.stripArc_zero hup] using congrArg Complex.re e, rfl⟩
  rcases hτ.2.eq_or_lt with rfl | h1
  · obtain rfl : τ' = 1 := by
      rw [← (h.stripArc_im hup i' a' hτ').2, ← him]
      exact (h.stripArc_im hup i a hτ).2.2 rfl
    refine ⟨?_, rfl⟩
    have e1 : h.stripStart (i + 1) a = h.stripStart (i' + 1) a' := by
      simpa [h.stripArc_one hup] using congrArg Complex.re e
    obtain ⟨n, hn, rfl⟩ := h.stripStart_eq hup e1
    obtain rfl : i' = i + n * N := by linarith
    rw [← h.stripStart_add_mul hup i (a' + n * v.1) n, add_sub_cancel_right]
  have hm := h.stripArc_mem i a ⟨h0, h1⟩
  have hτ0 : τ' ≠ 0 := fun e0 => IsSpanningArcs.not_mem_openStrip_zero
    (Or.inl (him.trans ((h.stripArc_im hup i' a' hτ').1.2 e0))) hm
  have hτ1 : τ' ≠ 1 := fun e0 => IsSpanningArcs.not_mem_openStrip_zero
    (Or.inr (him.trans ((h.stripArc_im hup i' a' hτ').2.2 e0))) hm
  have hΔ := sub_pos.2 (h.time_lt i)
  have hΔ' := sub_pos.2 (h.time_lt i')
  have h0' : 0 < τ' := lt_of_le_of_ne hτ'.1 (Ne.symm hτ0)
  have h1' : τ' < 1 := lt_of_le_of_ne hτ'.2 hτ1
  simp only [stripArc] at e
  obtain ⟨n, hn⟩ := h.eq_add_shift (s i' + τ' * (s (i' + 1) - s i'))
    (s i + τ * (s (i + 1) - s i)) ((a, -row i) - (a', -row i')) (by
      have e2 : gridShift (a, -row i) =
          gridShift ((a, -row i) - (a', -row i')) + gridShift (a', -row i') := by
        rw [← gridShift_add, sub_add_cancel]
      linear_combination -e + e2)
  have hlo : s (i + n * N) < s (i' + 1) := by
    rw [h.time_add_mul]; nlinarith
  have hhi : s i' < s (i + 1 + n * N) := by
    rw [h.time_add_mul]; nlinarith
  have a1 := h.strictMono.lt_iff_lt.1 hlo
  have a2 := h.strictMono.lt_iff_lt.1 hhi
  obtain rfl : i' = i + n * N := by omega
  have hτe : τ = τ' := by
    rw [add_right_comm i (n * (N : ℤ)) 1, h.time_add_mul, h.time_add_mul] at hn
    exact mul_right_cancel₀ hΔ.ne' (by linarith : τ * (s (i + 1) - s i) = τ' * (s (i + 1) - s i))
  refine ⟨?_, hτe⟩
  subst hτe
  have e2 := e
  rw [add_right_comm i (n * (N : ℤ)) 1, h.time_add_mul, h.time_add_mul,
    show s i + (n : ℝ) + τ * (s (i + 1) + n - (s i + n)) =
      s i + τ * (s (i + 1) - s i) + n by ring, h.apply_add_int, add_assoc, add_right_inj,
    ← gridShift_add] at e2
  have := congrArg Prod.fst (gridShift_injective e2)
  simp at this
  rw [← h.stripStart_add_mul hup i a n, this]
  congr 1
  ring

/-- **The arcs of a rising line.** -/
theorem exists_gridArcs (hN : 2 ≤ N) : ∃ (M d : ℤ) (x : ℤ → ℝ) (α : ℤ → ℝ → ℂ),
    IsGridArcs x α M d ∧ 2 ≤ M ∧ (∀ j, ∃ i a, α j = h.stripArc i a) ∧
      ∀ i a, ∃ j, α j = h.stripArc i a := by
  classical
  set X := range fun p : ℤ × ℤ => h.stripStart p.1 p.2
  have hNZ : (0 : ℤ) < N := by exact_mod_cast h.pos
  have hfin : (X ∩ Ico 0 2).Finite := by
    refine (Set.finite_Ico (0 : ℤ) N |>.image fun r =>
      (ℓ (s r)).re - 2 * (⌊(ℓ (s r)).re / 2⌋ : ℝ)).subset ?_
    rintro _ ⟨⟨⟨i, a⟩, rfl⟩, hc, hd⟩
    refine ⟨i % N, ⟨Int.emod_nonneg i hNZ.ne', Int.emod_lt_of_pos i hNZ⟩, ?_⟩
    simp only at hc hd ⊢
    have e : h.stripStart i a = h.stripStart (i % N) (a + i / N * v.1) := by
      conv_rhs => rw [← h.stripStart_add_mul hup (i % N) (a + i / N * v.1) (i / N),
        add_sub_cancel_right, Int.emod_add_ediv_mul]
    rw [e] at hc hd ⊢
    simp only [stripStart] at hc hd ⊢
    set r := (ℓ (s (i % N))).re
    set b := a + i / N * v.1
    have hb : ⌊r / 2⌋ = -b := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [hb]
    push_cast
    ring
  obtain ⟨M, x, hM, hx, hrange, hxadd⟩ := exists_periodic_enum hfin (by
    rintro _ c ⟨⟨i, a⟩, rfl⟩
    exact ⟨(i, a + c), by simp [stripStart]; ring⟩) ⟨_, (0, 0), rfl⟩
  have hidx : ∀ j, ∃ p : ℤ × ℤ, h.stripStart p.1 p.2 = x j := fun j =>
    hrange.subset ⟨j, rfl⟩
  choose p hp using hidx
  set α : ℤ → ℝ → ℂ := fun j => h.stripArc (p j).1 (p j).2
  have hkey : ∀ i a, ∃ j, x j = h.stripStart i a ∧ α j = h.stripArc i a := fun i a => by
    obtain ⟨j, hj⟩ := hrange.ge (⟨(i, a), rfl⟩ : h.stripStart i a ∈ X)
    exact ⟨j, hj, (h.stripArc_eq hup ((hj ▸ hp j).symm)).trans rfl⟩
  set y : ℤ → ℝ := fun j => h.stripStart ((p j).1 + 1) (p j).2
  have hspan : IsSpanningArcs x y α := by
    refine ⟨fun j => ?_, fun j τ hτ τ' hτ' e => (h.stripArc_inj hup hτ hτ' e).2, fun j => ?_,
      fun j => h.stripArc_one hup _ _, fun j τ hτ => h.stripArc_mem _ _ hτ,
      fun j l hjl => ?_, hx⟩
    · exact ((h.continuous.comp (f := fun τ : ℝ => s (p j).1 + τ * (s ((p j).1 + 1) - s (p j).1))
        (by fun_prop)).add continuous_const).continuousOn
    · show h.stripArc _ _ 0 = _
      rw [h.stripArc_zero hup, hp]
    · rw [disjoint_left]
      rintro _ ⟨τ, hτ, rfl⟩ ⟨τ', hτ', e⟩
      have := (h.stripArc_inj hup hτ' hτ e).1
      rw [hp, hp] at this
      exact hjl (hx.injective this).symm
  have hyinj : Function.Injective y := by
    intro j l e
    obtain ⟨n, hn, ha⟩ := h.stripStart_eq hup e
    refine hx.injective ?_
    rw [← hp, ← hp, show (p l).1 = (p j).1 + n * N by linarith, ha,
      ← h.stripStart_add_mul hup (p j).1 ((p l).2 + n * v.1) n, add_sub_cancel_right]
  have hy := hspan.end_strictMono hyinj
  have hye : ∀ j, ∃ l, x l = y j := fun j => hrange.ge ⟨((p j).1 + 1, (p j).2), rfl⟩
  choose e he using hye
  have hemono : StrictMono e := fun j l hjl => hx.lt_iff_lt.1 (by rw [he, he]; exact hy hjl)
  have hesurj : Function.Surjective e := fun l => by
    obtain ⟨j, -, hj⟩ := hkey ((p l).1 - 1) (p l).2
    refine ⟨j, hx.injective ?_⟩
    rw [he, ← hp]
    have := congrArg Complex.re (congrFun hj 1)
    simp only [α, h.stripArc_one hup, sub_add_cancel] at this
    exact this
  have hesucc : ∀ j, e (j + 1) = e j + 1 := fun j => by
    obtain ⟨k, hk⟩ := hesurj (e j + 1)
    have h1 : j < k := hemono.lt_iff_lt.1 (by omega)
    have h2 := hemono.monotone (show j + 1 ≤ k by omega)
    have h3 := hemono (lt_add_one j)
    omega
  have headd : ∀ j, e j = j + e 0 := fun j => by
    induction j with
    | zero => simp
    | succ j ih => rw [hesucc, ih]; ring
    | pred j ih =>
      have := hesucc (-(j : ℤ) - 1)
      rw [sub_add_cancel, ih] at this
      omega
  have hy' : y = fun j => x (j + e 0) := funext fun j => by rw [← he, headd]
  have hM2 : 2 ≤ (M : ℤ) := by
    by_contra hlt
    obtain rfl : M = 1 := by omega
    have hall : ∀ j : ℤ, x j = x 0 + 2 * j := fun j => by
      induction j with
      | zero => simp
      | succ j ih => rw [show x ((j : ℤ) + 1) = x j + 2 from hxadd j, ih]; push_cast; ring
      | pred j ih =>
        have := hxadd (-(j : ℤ) - 1)
        push_cast at this
        rw [sub_add_cancel, ih] at this
        push_cast at this ⊢
        linarith
    obtain ⟨j₀, hj0, -⟩ := hkey 0 0
    obtain ⟨j₁, hj1, -⟩ := hkey 1 0
    rw [hall] at hj0 hj1
    have e01 : h.stripStart 0 (j₁ - j₀) = h.stripStart 1 0 := by
      simp only [stripStart] at hj0 hj1 ⊢
      push_cast
      linarith
    obtain ⟨n, hn, -⟩ := h.stripStart_eq hup e01
    have hN2 : (2 : ℤ) ≤ N := by exact_mod_cast hN
    rcases lt_trichotomy n 0 with hl | rfl | hg
    · nlinarith
    · omega
    · nlinarith
  refine ⟨M, e 0, x, α, ⟨hy' ▸ hspan, by exact_mod_cast hM, hxadd, fun j t => ?_⟩, hM2,
    fun j => ⟨_, _, rfl⟩, fun i a => ⟨_, (hkey i a).choose_spec.2⟩⟩
  have e1 : h.stripStart (p j).1 ((p j).2 + 1) = h.stripStart (p (j + M)).1 (p (j + M)).2 := by
    rw [hp, hxadd, ← hp]
    simp only [stripStart]
    push_cast
    ring
  show h.stripArc _ _ t = h.stripArc _ _ t + _
  rw [congrFun (h.stripArc_eq hup e1) t]
  simp only [stripArc, add_assoc, ← gridShift_add]
  congr 2
  ext <;> simp

/-- **A rising line straightened.** -/
theorem exists_gridMap (hN : 2 ≤ N)
    (hcomm : ⁅FreeGroup.of false, FreeGroup.of true⁆ ∈
      Subgroup.normalClosure ({h.word} : Set (FreeGroup Bool))) :
    ∃ (M d : ℤ) (G : ℂ ≃ₜ ℂ) (a b : ℤ), 0 < M ∧
      (∀ z w, G (z + gridPeriod M d w) = G z + gridShift w) ∧
      (∀ z, (∃ n : ℤ, (G z).im = n) ↔ ∃ n : ℤ, z.im = n) ∧
      (∀ z, IsLinePoint ℓ (G z) ↔ ∃ n : ℤ, z.re = n) ∧
      G ⟨a + 1 / 2, 1 / 2⟩ = rowCentre 0 false 0 ∧
      G ⟨b + 1 / 2, 1 / 2⟩ = rowCentre 0 true 0 := by
  classical
  obtain ⟨M, d, x, α, hG, hM2, hαs, hαe⟩ := h.exists_gridArcs hup hN
  have hA := hG.spanning
  have hM := hG.pos
  have hJ := fun j => (hA.exists_squareMap hG.end_mono j).1
  -- the points of the line
  have hline : ∀ p : ℂ,
      (∃ l, ∃ t ∈ Icc (0 : ℝ) 1, ∃ w, p = α l t + gridShift w) ↔ IsLinePoint ℓ p := by
    intro p
    constructor
    · rintro ⟨l, t, ht, w, rfl⟩
      obtain ⟨i, a, e⟩ := hαs l
      exact ⟨s i + t * (s (i + 1) - s i), (a, -row i) + w, by
        rw [e, stripArc, gridShift_add, add_assoc]⟩
    · rintro ⟨t, w, rfl⟩
      obtain ⟨i, h1, h2⟩ := h.exists_mem_arc t
      obtain ⟨l, hl⟩ := hαe i 0
      have hΔ := sub_pos.2 (h.time_lt i)
      refine ⟨l, (t - s i) / (s (i + 1) - s i), ⟨div_nonneg (by linarith) hΔ.le,
        (div_le_one hΔ).2 (by linarith)⟩, (0, row i) + w, ?_⟩
      rw [hl, stripArc, div_mul_cancel₀ _ hΔ.ne', add_sub_cancel, gridShift_add, ← add_assoc,
        add_assoc (ℓ t), ← gridShift_add]
      simp [show ((0 : ℤ), (0 : ℤ)) = 0 from rfl]
  have hcoff : ∀ c k, ¬ IsLinePoint ℓ (rowCentre 0 c k) := fun c k ⟨t, w, e⟩ => by
    have := isCentre_rowCentre 0 c k
    rw [e, isCentre_add_gridShift] at this
    exact h.off t this
  have hrimoff : ∀ j, ∀ z ∈ hA.rim j, ¬ IsCentre z := by
    intro j z hz hc
    rcases hz with ((e | e) | e) | e
    · obtain ⟨n, hn⟩ := hc.2
      rw [(mem_levelSegment.1 e).1] at hn
      have : ((2 * n + 1 : ℤ) : ℝ) = (0 : ℤ) := by push_cast; linarith
      rw [Int.cast_inj] at this
      omega
    · obtain ⟨t, ht, rfl⟩ := e
      obtain ⟨u, w, hu⟩ := (hline (α j t)).1 ⟨j, t, ht, 0, by simp⟩
      rw [hu, isCentre_add_gridShift] at hc
      exact h.off u hc
    · obtain ⟨t, ht, rfl⟩ := e
      obtain ⟨u, w, hu⟩ := (hline (α (j + 1) t)).1 ⟨j + 1, t, ht, 0, by simp⟩
      rw [hu, isCentre_add_gridShift] at hc
      exact h.off u hc
    · obtain ⟨n, hn⟩ := hc.2
      rw [(mem_levelSegment.1 e).1] at hn
      have : ((2 * n + 1 : ℤ) : ℝ) = (2 : ℤ) := by push_cast; linarith
      rw [Int.cast_inj] at this
      omega
  -- where the centres are
  obtain ⟨G₀, hper₀, hint₀, hline₀, hopen₀, -⟩ :=
    hG.exists_gridMap (P := fun j => (hJ j).isConnected_inside.nonempty.some)
      fun j _ => (hJ j).isConnected_inside.nonempty.some_mem
  have htrans : ∀ j q c k, rowCentre 0 c k ∈ inside (hA.rim (j + q * M)) ↔
      rowCentre 0 c (k - q) ∈ inside (hA.rim j) := by
    intro j q c k
    rw [hG.rim_add, show (fun z => z + gridShift (q, 0)) = Homeomorph.addRight (gridShift (q, 0))
      from rfl, inside_image, mem_image]
    have e : rowCentre 0 c (k - q) + gridShift (q, 0) = rowCentre 0 c k := by
      rw [rowCentre_add_gridShift, sub_add_cancel, add_zero]
    constructor
    · rintro ⟨z, hz, hze⟩
      change z + gridShift (q, 0) = _ at hze
      rw [← e, add_left_inj] at hze
      rwa [← hze]
    · exact fun hz => ⟨_, hz, e⟩
  have hex : ∀ c, ∃ j ∈ Ico 0 M, ∃ k, rowCentre 0 c k ∈ inside (hA.rim j) := by
    intro c
    set z := G₀.symm (rowCentre 0 c 0) with hzdef
    have hGz : G₀ z = rowCentre 0 c 0 := G₀.apply_symm_apply _
    have hre : ∀ n : ℤ, z.re ≠ n := fun n e =>
      hcoff c 0 (hGz ▸ (hline _).1 ((hline₀ z).2 ⟨n, e⟩))
    have him : ∀ n : ℤ, z.im ≠ n := fun n e => by
      obtain ⟨m, hm⟩ := (hint₀ z).2 ⟨n, e⟩
      rw [hGz] at hm
      simp only [rowCentre, Int.cast_zero, zero_add] at hm
      have : ((2 * m : ℤ) : ℝ) = (1 : ℤ) := by push_cast; linarith
      rw [Int.cast_inj] at this
      omega
    set n := ⌊z.im⌋
    set k := ⌊z.re + d * n⌋
    have hk : ∀ m : ℤ, z.re + d * n ≠ m := fun m e => hre (m - d * n) (by push_cast; linarith)
    have hin : G₀ ⟨k + (z.re + d * n - k), z.im - n⟩ ∈ inside (hA.rim k) := hopen₀ k _ _
      ⟨sub_pos.2 (lt_of_le_of_ne (Int.floor_le _) fun e => hk k e.symm),
        by linarith [Int.lt_floor_add_one (z.re + d * n)]⟩
      ⟨sub_pos.2 (lt_of_le_of_ne (Int.floor_le _) fun e => him n e.symm),
        by linarith [Int.lt_floor_add_one z.im]⟩
    have hz : z = ⟨(k : ℝ) + (z.re + d * n - k), z.im - n⟩ + gridPeriod M d (0, n) := by
      refine Complex.ext ?_ ?_ <;> simp [gridPeriod]
    have hn : n = 0 := by
      rw [hz, hper₀] at hGz
      have e := congrArg Complex.im hGz
      obtain ⟨a1, a2⟩ := inside_subset_openStrip (hJ k) (hA.rim_subset k) hin
      simp only [add_im, gridShift_im, rowCentre, Int.cast_zero, zero_add] at e a1 a2
      have b1 : ((-1 : ℤ) : ℝ) < n := by push_cast; linarith
      have b2 : (n : ℝ) < (1 : ℤ) := by push_cast; linarith
      rw [Int.cast_lt] at b1 b2
      omega
    rw [hz, hper₀, hn, show ((0 : ℤ), (0 : ℤ)) = 0 from rfl, gridShift_zero, add_zero] at hGz
    rw [hn] at hin
    rw [hGz] at hin
    refine ⟨k % M, ⟨Int.emod_nonneg _ hM.ne', Int.emod_lt_of_pos _ hM⟩, 0 - k / M, ?_⟩
    rw [← htrans, Int.emod_add_ediv_mul]
    exact hin
  have huniq : ∀ {c j l k m}, rowCentre 0 c k ∈ inside (hA.rim j) →
      rowCentre 0 c m ∈ inside (hA.rim l) → l = j + (m - k) * M := by
    intro c j l k m hj hl
    by_contra hne
    have : rowCentre 0 c m ∈ inside (hA.rim (j + (m - k) * M)) := by
      rwa [htrans, sub_sub_cancel]
    exact (hA.disjoint_inside hG.end_mono hne).le_bot ⟨hl, this⟩
  choose j hj k hk using hex
  -- the classes are apart
  have hab : j false ≠ j true := by
    intro hab
    have hboth : ∀ l, (∃ m, rowCentre 0 false m ∈ inside (hA.rim l)) ↔
        ∃ m, rowCentre 0 true m ∈ inside (hA.rim l) := by
      have hgo : ∀ c l, (∃ m, rowCentre 0 c m ∈ inside (hA.rim l)) →
          ∃ m, rowCentre 0 (!c) m ∈ inside (hA.rim l) := by
        rintro c l ⟨m, hm⟩
        refine ⟨k (!c) + (m - k c), ?_⟩
        rw [huniq (hk c) hm, htrans, add_sub_cancel_right]
        cases c
        · exact hab ▸ hk true
        · exact hab ▸ hk false
      exact fun l => ⟨hgo false l, hgo true l⟩
    -- the logarithm along one arc
    have hlogs : ∀ l i a, α l = h.stripArc i a → ∃ L : ℝ → ℂ, ContinuousOn L (Icc 0 1) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (L t) = rowFun 0 (α l t)) ∧
        L 1 - L 0 - (Complex.log (rowFun 0 (α l 1)) - Complex.log (rowFun 0 (α l 0))) =
          -(2 * π * I * (h.count i : ℂ)) := by
      intro l i a e
      have hrf : ∀ t, rowFun 0 (α l t) = rowFun (row i) (ℓ (s i + t * (s (i + 1) - s i))) :=
        fun t => by
        rw [e, stripArc, ← rowFun_add_gridShift (row i) (ℓ _) (a, -row i), add_neg_cancel]
      refine ⟨fun t => Complex.log (rowFun (row i) (ℓ (s i + t * (s (i + 1) - s i)))) -
        2 * π * I * (h.crossings (s i + t * (s (i + 1) - s i)) : ℂ), ?_, fun t ht => ?_, ?_⟩
      · exact (continuousOn_rowLog h.continuous h.crossings_spec (r := row i)
          (fun t ht => h.im_mem i ht) fun t _ => h.off t).comp (by fun_prop) fun t ht =>
            ⟨by nlinarith [ht.1, sub_pos.2 (h.time_lt i)],
              by nlinarith [ht.2, sub_pos.2 (h.time_lt i)]⟩
      · rw [hrf, Complex.exp_sub, Complex.exp_log (rowFun_ne_zero (h.off _)), mul_comm (2 * _ * I),
          Complex.exp_int_mul_two_pi_mul_I, div_one]
      · simp only [hrf, count]
        simp only [one_mul, zero_mul, add_zero, add_sub_cancel]
        push_cast
        ring
    have hstep : ∀ l i i' a a', α l = h.stripArc i a → α (l + 1) = h.stripArc i' a' →
        h.count i = h.count i' := by
      intro l i i' a a' e e'
      obtain ⟨L, hL, hLe, hLc⟩ := hlogs l i a e
      obtain ⟨L', hL', hLe', hLc'⟩ := hlogs (l + 1) i' a' e'
      have := hG.log_change_eq hM2 l (hrimoff l) (hboth l) hL hL' hLe hLe'
      rw [hLc, hLc', neg_inj] at this
      exact_mod_cast mul_left_cancel₀ (by simp [Real.pi_ne_zero]) this
    choose I₀ A₀ hIA using hαs
    have hconst : ∀ l, h.count (I₀ l) = h.count (I₀ 0) := fun l => by
      induction l with
      | zero => rfl
      | succ l ih => exact (hstep (l : ℤ) _ _ _ _ (hIA _) (hIA _)).symm.trans ih
      | pred l ih =>
        exact (hstep (-(l : ℤ) - 1) _ _ _ _ (hIA _)
          (by rw [sub_add_cancel]; exact hIA _)).trans ih
    have hall : ∀ i, h.count i = h.count (I₀ 0) := fun i => by
      obtain ⟨l, hl⟩ := hαe i 0
      rw [← hconst l]
      have e0 := congrFun (hl.symm.trans (hIA l)) 0
      rw [h.stripArc_zero hup, h.stripArc_zero hup] at e0
      obtain ⟨n, hn, -⟩ := h.stripStart_eq hup (congrArg Complex.re e0)
      rw [hn]
      clear hn
      induction n with
      | zero => simp
      | succ n ih => rw [add_mul, one_mul, ← add_assoc, h.count_add]; exact ih
      | pred n ih =>
        have := h.count_add (i + (-(n : ℤ) - 1) * N)
        rw [show i + (-(n : ℤ) - 1) * N + N = i + (-(n : ℤ)) * N by ring] at this
        rw [← this]; exact ih
    refine not_commutator_mem_pow hN (k := h.count (I₀ 0)) (s := true) ?_
    convert hcomm using 3
    simp only [CutLine.word]
    congr 2 <;> funext i
    · exact (hall _).symm
    · exact (hup _).symm
  -- the map with the centres at middles
  let P : ℤ → ℂ := fun l => if l = j false then rowCentre 0 false (k false)
    else if l = j true then rowCentre 0 true (k true)
    else (hJ l).isConnected_inside.nonempty.some
  obtain ⟨G, hper, hint, hlineG, -, hmid⟩ := hG.exists_gridMap (P := P) fun l _ => by
    simp only [P]
    split_ifs with e1 e2
    · exact e1 ▸ hk false
    · exact e2 ▸ hk true
    · exact (hJ l).isConnected_inside.nonempty.some_mem
  have hval : ∀ c, G ⟨((j c + -k c * M : ℤ) : ℝ) + 1 / 2, 1 / 2⟩ = rowCentre 0 c 0 := fun c => by
    have e : (⟨((j c + -k c * M : ℤ) : ℝ) + 1 / 2, 1 / 2⟩ : ℂ) =
        ⟨(j c : ℝ) + 1 / 2, 1 / 2⟩ + gridPeriod M d (-k c, 0) := by
      refine Complex.ext ?_ ?_ <;> simp [gridPeriod]; ring
    have hPc : P (j c) = rowCentre 0 c (k c) := by
      cases c
      · exact if_pos rfl
      · exact (if_neg (Ne.symm hab)).trans (if_pos rfl)
    rw [e, hper, hmid _ (hj c), hPc, rowCentre_add_gridShift, add_neg_cancel, add_zero]
  exact ⟨M, d, G, _, _, hM, hper, hint, fun z => (hline _).symm.trans (hlineG z), hval false,
    hval true⟩

end CutLine

end Manifold3.SeifertIsotopy

end
