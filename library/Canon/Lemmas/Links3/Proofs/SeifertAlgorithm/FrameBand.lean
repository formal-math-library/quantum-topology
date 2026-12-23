import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Published3.SeifertAlgorithm.HalfTwistedBand
import Canon.StandardForms.AlexanderBreadth.Proofs.Existence

/-!
# The bands over a framed projection are half-twisted bands

The proof of Seifert's algorithm puts a copy of one twisted band into the window of every crossing
of a projection.  These copies are half-twisted bands in the official sense.  The band at a crossing
is cut out by an equation, and it is the only half-twisted band between its edges that fulfils this
equation and does not reach above the plane of the diagram.

## Main results

* `Published3.Links.FrameBand.isHalfTwistedBand_band`
* `Published3.Links.FrameBand.isHalfTwistedBand_and_iff_eq_band`
-/

open Set
open Canon.LinkDiagram (ProjectionFrame)
open Canon.SeifertBand (bandEqn bend edgeHeight gap param piece spacePoint width)
open Diagram.PlaneDiagram (lift square)
open StandardForms.AlexanderBreadth
open scoped Manifold

namespace Published3.Links.FrameBand

/-- **The band at a crossing** of a framed projection is a half-twisted band in the window of the
crossing, between the edges of the model band. -/
theorem isHalfTwistedBand_band {C : Canon.LinkDiagram} {L : Canon.Link} (F : ProjectionFrame C L)
    (c : Fin C.numCrossings) :
    IsHalfTwistedBand (fun p => !₂[(F.chart c p).1, (F.chart c p).2]) (edgeHeight 1)
      (edgeHeight (-1)) univ (F.band c) := by
  obtain ⟨n, M, rfl⟩ : ∃ (n : ℕ) (M : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n),
      M.toPeriodOne = L := ⟨_, _, Knot.Link.toPeriodOne_ofPeriodOne L⟩
  obtain ⟨hc, hi, hz, hr, hl, hs⟩ := band_spec F c
  have hsq : ∀ p ∈ square, p ∈ Canon.openSquare 3 := fun p hp => Canon.mem_openSquare.2
    ⟨(abs_le.2 hp.1).trans_lt (by norm_num), (abs_le.2 hp.2).trans_lt (by norm_num)⟩
  have hlift : ∀ (x : ℝ × ℝ) (z : ℝ), spacePoint x z = lift !₂[x.1, x.2] z := fun x z => by
    ext j
    fin_cases j <;> simp [lift, spacePoint]
  have hedge : ∀ y : ℝ, F.bandPoint c (param (1, y)) =
      lift !₂[(F.chart c (y, y)).1, (F.chart c (y, y)).2] (edgeHeight 1 y) ∧
      F.bandPoint c (param (-1, -y)) =
        lift !₂[(F.chart c (-y, y)).1, (F.chart c (-y, y)).2] (edgeHeight (-1) y) := fun y => by
    have h₁ := param_branchSign true y
    have h₂ := param_branchSign false (-y)
    simp only [Canon.LinkDiagram.branchSign, if_true, one_mul, Bool.false_eq_true, if_false,
      neg_one_mul, neg_neg] at h₁ h₂
    exact ⟨by rw [h₁]; exact hlift _ _, by rw [h₂]; exact hlift _ _⟩
  refine ⟨(continuous_pair.comp (F.contDiff_chart c).continuous).continuousOn,
    fun p hp q hq h => F.injOn_window c (hsq p hp) (hsq q hq) (pair_injective h),
    fun p => F.bandPoint c (param p.swap), hc.comp continuous_swap.continuousOn fun p hp =>
      ⟨hp.2, hp.1⟩, fun p hp q hq h => Prod.swap_injective (hi ⟨hp.2, hp.1⟩ ⟨hq.2, hq.1⟩ h), ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · rw [← hs]
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.swap, ⟨hp.2, hp.1⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.swap, ⟨hp.2, hp.1⟩, rfl⟩
  · rw [← hs]
    rintro _ ⟨p, hp, rfl⟩
    exact (hz p hp).1
  · ext x
    constructor
    · rintro ⟨⟨y, s⟩, ⟨hy, hs : s = 1⟩, rfl⟩
      subst hs
      exact ⟨y, hy, (hedge y).1.symm⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(y, 1), ⟨hy, rfl⟩, (hedge y).1⟩
  · ext x
    constructor
    · rintro ⟨⟨y, s⟩, ⟨hy, hs : s = -1⟩, rfl⟩
      subst hs
      exact ⟨-y, ⟨neg_le_neg hy.2, neg_le.2 hy.1⟩, by simpa using (hedge (-y)).2.symm⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(-y, -1), ⟨⟨neg_le_neg hy.2, neg_le.2 hy.1⟩, rfl⟩, (hedge y).2⟩
  · intro y hy
    obtain ⟨z, hz', h⟩ := hr ▸ mem_image_of_mem (fun p => F.bandPoint c (param p))
      (show (y, (1 : ℝ)) ∈ Icc (-1 : ℝ) 1 ×ˢ {1} from ⟨hy, rfl⟩)
    have h₀ := Canon.SeifertBand.width_pos z
    exact ⟨(width z, z), ⟨⟨by linarith, width_le_one (abs_le.2 hz')⟩, hz'⟩, h₀, mem_univ _, h.symm⟩
  · intro y hy
    obtain ⟨z, hz', h⟩ := hl ▸ mem_image_of_mem (fun p => F.bandPoint c (param p))
      (show (y, (-1 : ℝ)) ∈ Icc (-1 : ℝ) 1 ×ˢ {-1} from ⟨hy, rfl⟩)
    have h₀ := Canon.SeifertBand.width_pos z
    exact ⟨(-width z, z), ⟨⟨neg_le_neg (width_le_one (abs_le.2 hz')), by linarith⟩, hz'⟩,
      neg_lt_zero.2 h₀, mem_univ _, h.symm⟩

/-! ### The zero set of the equation -/

/-- A point of the zero set below the plane with the slope of an edge lies on this edge. -/
theorem eq_edge {s p q z : ℝ} (hs : s = 1 ∨ s = -1) (hz : z < 0) (h : bandEqn p q z = 0)
    (hm : Canon.SeifertBand.slope p q z = s) :
    p = s * q ∧ z = edgeHeight s q ∧ q ∈ Icc (-1 : ℝ) 1 := by
  have hb := Canon.SeifertBand.bend_pos hz
  have hq := Canon.SeifertBand.eq_slope_mul hz h
  rw [hm] at hq
  have hp : p = s * q := by rcases hs with rfl | rfl <;> linarith
  have hk : 0 < 1 + s / 2 := by rcases hs with rfl | rfl <;> norm_num
  rw [Canon.SeifertBand.slope, div_eq_iff hb.ne'] at hm
  have hp2 : p ^ 2 = q ^ 2 := by rcases hs with rfl | rfl <;> rw [hp] <;> ring
  have hg : bend z = gap q / (1 + s / 2) := by
    rw [eq_div_iff hk.ne']
    linarith
  refine ⟨hp, ?_, abs_le.1 ?_⟩
  · rw [← Canon.SeifertBand.inv_log_bend hz.le, hg, ← Canon.SeifertBand.bend_edgeHeight hs,
      Canon.SeifertBand.inv_log_bend (Canon.SeifertBand.edgeHeight_nonpos hs q)]
  · by_contra! hlt
    rw [Canon.SeifertBand.gap_eq_zero ((one_lt_sq_iff_one_lt_abs q).2 hlt).le, zero_div] at hg
    exact hb.ne' hg

/-- The piece between the edges lies on the zero set. -/
theorem bandEqn_of_mem_piece {v : ℝ × ℝ × ℝ} (hv : v ∈ piece) : bandEqn v.1 v.2.1 v.2.2 = 0 := by
  rcases hv with hv | hv
  · exact hv.2.1
  · exact (Canon.SeifertBand.bandEqn_eq_zero_iff_of_nonneg hv.1.ge).2 (Or.inr hv.2.1)

/-- Below the plane, the coordinate `p` and the slope determine a point of the zero set. -/
theorem eq_of_slope_eq {v w : ℝ × ℝ × ℝ} (hv : v.2.2 < 0) (hw : w.2.2 < 0)
    (h : bandEqn v.1 v.2.1 v.2.2 = 0) (h' : bandEqn w.1 w.2.1 w.2.2 = 0) (hp : v.1 = w.1)
    (hm : Canon.SeifertBand.slope v.1 v.2.1 v.2.2 = Canon.SeifertBand.slope w.1 w.2.1 w.2.2) :
    v = w := by
  obtain ⟨p, q, z⟩ := v
  obtain ⟨p', q', z'⟩ := w
  obtain rfl : p = p' := hp
  have hq := Canon.SeifertBand.eq_slope_mul hv h
  have hq' := Canon.SeifertBand.eq_slope_mul hw h'
  dsimp only at *
  obtain rfl : q = q' := by rw [hq, hm, ← hq']
  have hb := Canon.SeifertBand.bend_pos hv
  have hb' := Canon.SeifertBand.bend_pos hw
  have e : bend z = bend z' := by
    have h0 : (bend z - bend z') * (q ^ 2 + gap q - p ^ 2) = 0 := by
      rw [Canon.SeifertBand.slope, Canon.SeifertBand.slope, div_eq_div_iff hb.ne' hb'.ne'] at hm
      linarith
    rcases mul_eq_zero.1 h0 with h0 | h0
    · linarith
    · have hs : Canon.SeifertBand.slope p q z = -2 := by
        rw [Canon.SeifertBand.slope, h0, zero_sub]
        field_simp
      rw [hs] at hq
      have hg := Canon.SeifertBand.gap_nonneg q
      have hp : p = 0 := by
        rw [hq] at h0 hg
        nlinarith
      rw [hp, mul_zero] at hq
      rw [hp, hq] at h0
      have := Canon.SeifertBand.gap_pos (q := 0) (by norm_num)
      linarith
  rw [← Canon.SeifertBand.inv_log_bend hv.le, e, Canon.SeifertBand.inv_log_bend hw.le]

/-- Below the plane, the first parameter of a point of the piece is its slope. -/
theorem slope_param {w : ℝ × ℝ} (hw : w ∈ square) (hz : (param w).2.2 < 0) :
    Canon.SeifertBand.slope (param w).1 (param w).2.1 (param w).2.2 = w.1 := by
  have hk := Canon.SeifertBand.one_add_half_pos (abs_le.2 hw.1)
  have hb := Canon.SeifertBand.bend_param_snd (abs_le.2 hw.1) (abs_le.2 hw.2)
  rw [eq_div_iff hk.ne'] at hb
  rw [Canon.SeifertBand.slope, div_eq_iff (Canon.SeifertBand.bend_pos hz).ne']
  change bend (param w).2.2 * _ = _ at hb
  unfold Canon.SeifertBand.excess at hb
  change 2 * ((w.1 * (w.2 * Canon.SeifertBand.extent w.1)) ^ 2 +
    gap (w.1 * (w.2 * Canon.SeifertBand.extent w.1)) - (w.2 * Canon.SeifertBand.extent w.1) ^ 2 -
      bend (param w).2.2) = _
  linear_combination -2 * hb

/-- The inner points of the square. -/
theorem mem_interior_square {u : ℝ × ℝ} :
    u ∈ interior square ↔ u.1 ∈ Ioo (-1 : ℝ) 1 ∧ u.2 ∈ Ioo (-1 : ℝ) 1 := by
  rw [show (square : Set (ℝ × ℝ)) = Icc (-1) 1 ×ˢ Icc (-1) 1 from rfl, interior_prod_eq,
    interior_Icc]
  exact mem_prod

/-- The square is the closure of its interior. -/
theorem closure_interior_square : closure (interior square) = square := by
  rw [show (square : Set (ℝ × ℝ)) = Icc (-1) 1 ×ˢ Icc (-1) 1 from rfl, interior_prod_eq,
    interior_Icc, closure_prod_eq, closure_Ioo (by norm_num)]

section Square

variable {γ : ℝ × ℝ → ℝ × ℝ × ℝ}

/-- The inner points of a square on the zero set, not above the plane, lie below the plane. -/
theorem height_neg (cγ : ContinuousOn γ square) (iγ : InjOn γ square)
    (h : ∀ u ∈ square, (γ u).2.2 ≤ 0 ∧ bandEqn (γ u).1 (γ u).2.1 (γ u).2.2 = 0) {u : ℝ × ℝ}
    (hu : u ∈ interior square) : (γ u).2.2 < 0 := by
  refine (h u (interior_subset hu)).1.lt_of_ne fun hz => ?_
  have cQ := cγ.mono interior_subset
  -- near the point the coordinates `q` and `z` determine a point of the zero set
  let N : (ℝ × ℝ) × ℝ × ℝ → ℝ := fun w => (γ w.1).1 ^ 2 + (γ w.1).1 * (γ w.2).1 + (γ w.2).1 ^ 2 -
    (γ w.1).2.1 ^ 2 - gap (γ w.1).2.1 + bend (γ w.1).2.2
  have hN : N (u, u) ≠ 0 := by
    have h0 := (Canon.SeifertBand.bandEqn_eq_zero_iff_of_nonneg hz.ge).1
      (h u (interior_subset hu)).2
    have hb := Canon.SeifertBand.bend_eq_zero hz.ge
    have hw := Canon.SeifertBand.sq_add_gap_pos (γ u).2.1
    show (γ u).1 ^ 2 + (γ u).1 * (γ u).1 + (γ u).1 ^ 2 - (γ u).2.1 ^ 2 - gap (γ u).2.1 +
      bend (γ u).2.2 ≠ 0
    rcases h0 with h0 | h0
    · rw [h0, hb]
      exact (by linarith : _ < (0 : ℝ)).ne
    · have e := Canon.SeifertBand.sq_width (γ u).2.1
      rw [← h0, sq_abs] at e
      rw [hb]
      exact (by nlinarith : (0 : ℝ) < _).ne'
  have cN : ContinuousAt N (u, u) := by
    have h1 : ContinuousAt γ u := cQ.continuousAt (isOpen_interior.mem_nhds hu)
    have h2 : ContinuousAt (fun w : (ℝ × ℝ) × ℝ × ℝ => γ w.1) (u, u) :=
      ContinuousAt.comp (f := Prod.fst) h1 continuousAt_fst
    have h3 : ContinuousAt (fun w : (ℝ × ℝ) × ℝ × ℝ => γ w.2) (u, u) :=
      ContinuousAt.comp (f := Prod.snd) h1 continuousAt_snd
    have hg := Canon.SeifertBand.contDiff_gap.continuous
    have hb := Canon.SeifertBand.contDiff_bend.continuous
    fun_prop
  obtain ⟨V, hV, hVN⟩ := Filter.mem_prod_same_iff.1
    (nhds_prod_eq (X := ℝ × ℝ) (x := u) (y := u) ▸ cN.eventually_ne hN)
  obtain ⟨W, hWV, oW, hW⟩ := mem_nhds_iff.1 (Filter.inter_mem hV (isOpen_interior.mem_nhds hu))
  have oI : IsOpen ((fun w => (γ w).2) '' W) := by
    refine Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl oW
      (continuous_snd.comp_continuousOn (cQ.mono fun w hw => (hWV hw).2)) fun w hw w' hw' e => ?_
    refine iγ (interior_subset (hWV hw).2) (interior_subset (hWV hw').2) (Prod.ext ?_ e)
    have h1 := (h w (interior_subset (hWV hw).2)).2
    have h2 := (h w' (interior_subset (hWV hw').2)).2
    have h3 : N (w, w') ≠ 0 := hVN (mk_mem_prod (hWV hw).1 (hWV hw').1)
    rw [← show (γ w).2 = (γ w').2 from e] at h2
    rw [← sub_eq_zero]
    refine (mul_eq_zero.1 (?_ : _ * N (w, w') = 0)).resolve_right h3
    show ((γ w).1 - (γ w').1) * ((γ w).1 ^ 2 + (γ w).1 * (γ w').1 + (γ w').1 ^ 2 -
      (γ w).2.1 ^ 2 - gap (γ w).2.1 + bend (γ w).2.2) = 0
    unfold bandEqn at h1 h2
    linear_combination h1 - h2
  -- so the image reaches above the plane
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 oI _ ⟨u, hW, rfl⟩
  obtain ⟨w, hw, e⟩ := hball (show ((γ u).2.1, ε / 2) ∈ _ by
    rw [Metric.mem_ball, Prod.dist_eq, dist_self, hz, dist_zero_right, Real.norm_eq_abs,
      abs_of_pos (half_pos hε)]
    exact max_lt hε (half_lt_self hε))
  have h1 := (h w (interior_subset (hWV hw).2)).1
  rw [show (γ w).2.2 = ε / 2 from congrArg Prod.snd e] at h1
  linarith

/-- **The band is determined by its equation.** A square on the zero set that does not reach above
the plane, has the two edges as opposite sides and has the other two sides in the plane covers the
piece of the zero set between the edges. -/
theorem image_square_eq_piece (cγ : ContinuousOn γ square) (iγ : InjOn γ square)
    (h : ∀ u ∈ square, (γ u).2.2 ≤ 0 ∧ bandEqn (γ u).1 (γ u).2.1 (γ u).2.2 = 0)
    (ht : γ '' (Icc (-1) 1 ×ˢ {1}) = (fun y => (y, y, edgeHeight 1 y)) '' Icc (-1) 1)
    (hb : γ '' (Icc (-1) 1 ×ˢ {-1}) = (fun y => (-y, y, edgeHeight (-1) y)) '' Icc (-1) 1)
    (hr : ∀ y ∈ Icc (-1 : ℝ) 1, (γ (1, y)).2.2 = 0 ∧ (γ (-1, y)).2.2 = 0) :
    γ '' square = piece := by
  let m : ℝ × ℝ × ℝ → ℝ := fun v => Canon.SeifertBand.slope v.1 v.2.1 v.2.2
  have hneg : ∀ {u}, u ∈ interior square → (γ u).2.2 < 0 := height_neg cγ iγ h
  have cm : ContinuousOn m {v | v.2.2 < 0} := by
    have hg := Canon.SeifertBand.contDiff_gap.continuous
    have hb := Canon.SeifertBand.contDiff_bend.continuous
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun v hv =>
      (Canon.SeifertBand.bend_pos hv).ne'
  -- the inner points do not lie on the edges
  have hm : ∀ {u}, u ∈ interior square → m (γ u) ≠ 1 ∧ m (γ u) ≠ -1 := by
    intro u hu
    constructor
    · intro e
      obtain ⟨h1, h2, h3⟩ := eq_edge (Or.inl rfl) (hneg hu) (h u (interior_subset hu)).2 e
      obtain ⟨w, hw, hwu⟩ := ht.ge (mem_image_of_mem _ h3)
      have := iγ ⟨hw.1, by rw [show w.2 = 1 from hw.2]; norm_num⟩ (interior_subset hu)
        (hwu.trans (Prod.ext (by linarith) (Prod.ext rfl h2.symm)))
      exact (mem_interior_square.1 hu).2.2.ne (this ▸ hw.2)
    · intro e
      obtain ⟨h1, h2, h3⟩ := eq_edge (Or.inr rfl) (hneg hu) (h u (interior_subset hu)).2 e
      obtain ⟨w, hw, hwu⟩ := hb.ge (mem_image_of_mem _ h3)
      have := iγ ⟨hw.1, by rw [show w.2 = -1 from hw.2]; norm_num⟩ (interior_subset hu)
        (hwu.trans (Prod.ext (by linarith) (Prod.ext rfl h2.symm)))
      exact (mem_interior_square.1 hu).2.1.ne' (this ▸ hw.2)
  have hedge : ∀ {s : ℝ}, s = 1 ∨ s = -1 → ∃ w ∈ square, (γ w).2.2 < 0 ∧ m (γ w) = s := by
    have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
    rintro s (rfl | rfl)
    · obtain ⟨w, hw, e⟩ := ht.ge (mem_image_of_mem _ h0)
      refine ⟨w, ⟨hw.1, by rw [show w.2 = 1 from hw.2]; norm_num⟩, ?_, ?_⟩ <;> rw [e]
      · exact Canon.SeifertBand.edgeHeight_neg (Or.inl rfl) (by norm_num)
      · simpa using Canon.SeifertBand.slope_edge (s := 1) (Or.inl rfl) (q := 0) (by norm_num)
    · obtain ⟨w, hw, e⟩ := hb.ge (mem_image_of_mem _ h0)
      refine ⟨w, ⟨hw.1, by rw [show w.2 = -1 from hw.2]; norm_num⟩, ?_, ?_⟩ <;> rw [e]
      · exact Canon.SeifertBand.edgeHeight_neg (Or.inr rfl) (by norm_num)
      · simpa using Canon.SeifertBand.slope_edge (s := -1) (Or.inr rfl) (q := 0) (by norm_num)
  -- by connectedness they lie between the edges
  have hlt : ∀ {u}, u ∈ interior square → |m (γ u)| < 1 := by
    intro u hu
    by_contra! hle
    obtain ⟨s, hs, hsu⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ s ∈ uIcc (m (γ u)) (-s) := by
      rcases le_abs'.1 hle with h1 | h1
      · exact ⟨-1, Or.inr rfl, mem_uIcc.2 (Or.inl ⟨h1, by norm_num⟩)⟩
      · exact ⟨1, Or.inl rfl, mem_uIcc.2 (Or.inr ⟨by norm_num, h1⟩)⟩
    obtain ⟨w, hw, hwz, hws⟩ := hedge (s := -s) (by rcases hs with rfl | rfl <;> simp)
    have hT : IsPreconnected (insert w (interior square)) :=
      (convex_Icc _ _ |>.prod (convex_Icc _ _)).interior.isPreconnected.subset_closure
        (subset_insert _ _) (insert_subset (closure_interior_square.ge hw) subset_closure)
    have hI := (hT.image (fun v => m (γ v)) (cm.comp (cγ.mono (insert_subset hw interior_subset))
      fun v hv => by
        rcases hv with rfl | hv
        exacts [hwz, hneg hv])).ordConnected.uIcc_subset
      (mem_image_of_mem _ (mem_insert_of_mem _ hu)) (mem_image_of_mem _ (mem_insert _ _))
    rw [hws] at hI
    obtain ⟨v, rfl | hv, hvs⟩ := hI hsu
    · have : -s = s := hws.symm.trans hvs
      rcases hs with rfl | rfl <;> norm_num at this
    · rcases hs with rfl | rfl
      exacts [(hm hv).1 hvs, (hm hv).2 hvs]
  have hin : ∀ {u}, u ∈ interior square → γ u ∈ piece := fun hu =>
    Or.inl ⟨hneg hu, (h _ (interior_subset hu)).2, (hlt hu).le⟩
  have cl : ∀ {δ : ℝ × ℝ → ℝ × ℝ × ℝ} {S}, ContinuousOn δ square → IsClosed S →
      δ '' interior square ⊆ S → δ '' square ⊆ S := fun {δ S} cδ hS hδ => by
    rw [← closure_interior_square] at cδ ⊢
    exact cδ.image_closure.trans (hS.closure_subset_iff.2 hδ)
  refine subset_antisymm (cl cγ Canon.SeifertBand.isCompact_piece.isClosed
    (image_subset_iff.2 fun u hu => hin hu)) ?_
  have kγ : IsCompact (γ '' square) := (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn cγ
  rw [← Canon.SeifertBand.param_image]
  refine cl Canon.SeifertBand.continuousOn_param kγ.isClosed ?_
  -- the coordinate `p` and the slope cut an open set out of the piece
  have oO : IsOpen ({v | v.2.2 < 0} ∩ (fun v => (v.1, m v)) ⁻¹'
      ((fun u => ((γ u).1, m (γ u))) '' interior square)) := by
    refine (continuousOn_fst.prodMk cm).isOpen_inter_preimage
      (isOpen_lt (by fun_prop) (by fun_prop))
      (Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl isOpen_interior ?_ fun u hu u' hu' e => ?_)
    · have cI := cγ.mono interior_subset
      exact (continuous_fst.comp_continuousOn cI).prodMk (cm.comp cI fun u hu => hneg hu)
    · exact iγ (interior_subset hu) (interior_subset hu') (eq_of_slope_eq (hneg hu) (hneg hu')
        (h u (interior_subset hu)).2 (h u' (interior_subset hu')).2 (Prod.mk.inj e).1
          (Prod.mk.inj e).2)
  have hP : ∀ {w}, w ∈ interior square → (param w).2.2 < 0 ∧
      bandEqn (param w).1 (param w).2.1 (param w).2.2 = 0 := by
    have h0 : ∀ w ∈ square, (param w).2.2 ≤ 0 ∧
        bandEqn (param w).1 (param w).2.1 (param w).2.2 = 0 := fun w hw => by
      have hp : param w ∈ piece := Canon.SeifertBand.param_image ▸ mem_image_of_mem _ hw
      exact ⟨(Canon.SeifertBand.piece_bounds hp).2.2, bandEqn_of_mem_piece hp⟩
    exact fun {w} hw => ⟨height_neg Canon.SeifertBand.continuousOn_param
      Canon.SeifertBand.param_injOn h0 hw, (h0 _ (interior_subset hw)).2⟩
  have hO : ∀ v ∈ param '' interior square, v ∈ {v | v.2.2 < 0} ∩ (fun v => (v.1, m v)) ⁻¹'
      ((fun u => ((γ u).1, m (γ u))) '' interior square) → v ∈ γ '' square := by
    rintro _ ⟨w, hw, rfl⟩ ⟨hz, u, hu, e⟩
    exact ⟨u, interior_subset hu, eq_of_slope_eq (hneg hu) hz (h u (interior_subset hu)).2 (hP hw).2
      (Prod.mk.inj e).1 (Prod.mk.inj e).2⟩
  have hU : param '' interior square ⊆ ({v | v.2.2 < 0} ∩ (fun v => (v.1, m v)) ⁻¹'
      ((fun u => ((γ u).1, m (γ u))) '' interior square)) ∪ (γ '' square)ᶜ := by
    rintro _ ⟨w, hw, rfl⟩
    by_contra hn
    rw [mem_union, not_or, notMem_compl_iff] at hn
    obtain ⟨hn, u, hu, e⟩ := hn
    obtain ⟨hz, -⟩ := hP hw
    have hs := slope_param (interior_subset hw) hz
    obtain ⟨hw1, -⟩ := mem_interior_square.1 hw
    rw [← e] at hn hz hs
    have hu' : u ∉ interior square := fun h => hn ⟨hz, mem_image_of_mem _ h⟩
    obtain ⟨x, y⟩ := u
    rw [mem_interior_square, not_and_or] at hu'
    rcases hu' with h1 | h1
    · obtain ⟨h2, h3⟩ := hr y hu.2
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hu.1 with rfl | rfl | h4
      exacts [hz.ne h3, hz.ne h2, h1 h4]
    · have key : ∀ {s t : ℝ}, (s = 1 ∨ s = -1) → γ (x, y) = (s * t, t, edgeHeight s t) →
          w.1 = s := fun {s t} h2 h3 => by
        rw [h3] at hz hs
        rw [← hs]
        exact Canon.SeifertBand.slope_edge h2 (not_le.1 fun h4 =>
          hz.ne (Canon.SeifertBand.edgeHeight_eq_zero s h4))
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hu.2 with h2 | h2 | h2
      · change y = -1 at h2
        obtain ⟨t, -, e'⟩ := hb.le (mem_image_of_mem γ (show (x, y) ∈ _ from ⟨hu.1, h2⟩))
        exact hw1.1.ne' (key (Or.inr rfl) (e'.symm.trans (by rw [neg_one_mul])))
      · change y = 1 at h2
        obtain ⟨t, -, e'⟩ := ht.le (mem_image_of_mem γ (show (x, y) ∈ _ from ⟨hu.1, h2⟩))
        exact hw1.2.ne (key (Or.inl rfl) (e'.symm.trans (by rw [one_mul])))
      · exact h1 h2
  rcases isPreconnected_iff_subset_of_disjoint.1 (((convex_Icc (-1 : ℝ) 1).prod
      (convex_Icc (-1) 1)).interior.isPreconnected.image param
        (Canon.SeifertBand.continuousOn_param.mono interior_subset)) _ _ oO kγ.isClosed.isOpen_compl
      hU (eq_empty_of_forall_notMem fun v hv => hv.2.2 (hO v hv.1 hv.2.1)) with hs | hs
  · exact fun v hv => hO v hv (hs hv)
  · -- the centre of the square is a common point
    have h0 : (0 : ℝ × ℝ) ∈ interior square := mem_interior_square.2 (by norm_num)
    obtain ⟨w, hw, e⟩ := Canon.SeifertBand.param_image.ge (hin h0)
    have hz := hneg h0
    have hl := hlt h0
    rw [← e] at hz hl
    change |Canon.SeifertBand.slope (param w).1 (param w).2.1 (param w).2.2| < 1 at hl
    rw [slope_param hw hz] at hl
    refine absurd (mem_image_of_mem _ (interior_subset h0)) (hs ⟨w, mem_interior_square.2
      ⟨abs_lt.1 hl, abs_lt.1 ((abs_le.2 hw.2).lt_of_ne fun h1 => hz.ne ?_)⟩, e⟩)
    have h2 : Canon.SeifertBand.excess w.1 (w.2 * Canon.SeifertBand.extent w.1) = 0 := by
      rw [← (Canon.SeifertBand.extent_spec (abs_le.2 hw.1)).2.2]
      rcases eq_or_eq_neg_of_abs_eq h1 with h3 | h3 <;> rw [h3]
      · rw [one_mul]
      · rw [neg_one_mul, Canon.SeifertBand.excess_neg]
    show (Real.log (_ / _))⁻¹ = 0
    rw [h2, zero_div, Real.log_zero, inv_zero]

end Square

/-- **The half-twisted bands that fulfil the equation.**  At a crossing of a framed projection, the
band of the proof is the only half-twisted band between the edges that lies on the zero set of its
equation and does not reach above the plane. -/
theorem isHalfTwistedBand_and_iff_eq_band {C : Canon.LinkDiagram} {L : Canon.Link}
    (F : ProjectionFrame C L) (c : Fin C.numCrossings) {B : Set (EuclideanSpace ℝ (Fin 3))} :
    IsHalfTwistedBand (fun p => !₂[(F.chart c p).1, (F.chart c p).2]) (edgeHeight 1)
        (edgeHeight (-1)) univ B ∧ (∀ x ∈ B, x 2 ≤ 0 ∧ F.bandEqn c x = 0) ↔
      B = F.band c := by
  constructor
  · rintro ⟨⟨-, -, β, cβ, iβ, rfl, hw, ht, hb, hr, hl⟩, hB⟩
    have hsq : ∀ {p}, p ∈ square → p ∈ Canon.openSquare 3 := fun hp => Canon.mem_openSquare.2
      ⟨(abs_le.2 hp.1).trans_lt (by norm_num), (abs_le.2 hp.2).trans_lt (by norm_num)⟩
    have hwin : ∀ u ∈ square, β u ∈ F.windowSpace c := fun u hu => by
      obtain ⟨p, hp, e⟩ := hw _ (mem_image_of_mem β hu)
      exact ⟨p, hsq hp, pair_injective e⟩
    have hlift : ∀ {p} (z : ℝ), p ∈ square →
        F.bandCoord c (lift !₂[(F.chart c p).1, (F.chart c p).2] z) = (p.1, p.2, z) := by
      intro p z hp
      refine (congrArg (F.bandCoord c) ?_).trans (F.bandCoord_bandPoint c (v := (p.1, p.2, z))
        (hsq hp))
      ext j
      fin_cases j <;> simp [lift, ProjectionFrame.bandPoint, spacePoint]
    have h := image_square_eq_piece (γ := fun u => F.bandCoord c (β u))
      ((F.contDiffOn_bandCoord c).continuousOn.comp cβ hwin) (fun u hu u' hu' e => iβ hu hu' ?_)
      (fun u hu => ?_) ?_ ?_ fun y hy => ⟨?_, ?_⟩
    · rw [ProjectionFrame.band, ← h, image_image]
      exact image_congr fun u hu => (F.bandPoint_bandCoord (hwin u hu)).2.symm
    · rw [← (F.bandPoint_bandCoord (hwin u hu)).2, ← (F.bandPoint_bandCoord (hwin u' hu')).2]
      exact congrArg (F.bandPoint c) e
    · obtain ⟨h1, h2⟩ := hB _ (mem_image_of_mem β hu)
      exact ⟨h1, F.bandEqn_eq_zero_iff.1 h2⟩
    · rw [← image_image (F.bandCoord c) β, ht, image_image]
      exact image_congr fun y hy => hlift _ ⟨hy, hy⟩
    · rw [← image_image (F.bandCoord c) β, hb, image_image]
      exact image_congr fun y hy => hlift _ ⟨⟨neg_le_neg hy.2, neg_le.2 hy.1⟩, hy⟩
    · obtain ⟨p, -, -, -, e⟩ := hr y hy
      exact congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) e
    · obtain ⟨p, -, -, -, e⟩ := hl y hy
      exact congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) e
  · rintro rfl
    exact ⟨isHalfTwistedBand_band F c, fun x hx => ⟨F.band_height_nonpos hx,
      F.bandEqn_eq_zero_iff.2 (bandEqn_of_mem_piece
        ((F.mem_band_iff (F.band_subset_windowSpace c hx)).1 hx))⟩⟩

end Published3.Links.FrameBand
