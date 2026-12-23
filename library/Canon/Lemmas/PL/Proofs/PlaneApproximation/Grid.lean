/-
Embeddings of the plane become piecewise affine by small motions.
-/
import Canon.Lemmas.PL.Proofs.PlaneApproximation.Rounds

/-!
# Small piecewise affine changes of plane embeddings

An embedding of an open set of the plane becomes piecewise affine near a compact set after a small
motion, which rests near a closed set where the embedding is piecewise affine already.  On a fine
square grid the images of the edges become straight at the vertices, then the edges and at last the
squares are changed; squares and edges on which the embedding is piecewise affine are kept.

## Main definitions

* `PL.gridPoint`, `PL.gridSquare`: the points and squares of the grid.

## Main results

* `PL.exists_motion_grid`: the changes on the grid.
* `PL.exists_small_motion`: the small motion.
-/

open Set Metric Topology Geometry Canon Jordan Function Complex
open scoped unitInterval

namespace PL

/-- A point of the grid. -/
def gridPoint (c : ℤ × ℤ) : ℂ := ⟨c.1, c.2⟩

/-- The square of side two around a point of the grid. -/
def gridSquare (c : ℤ × ℤ) : Set ℂ :=
  Icc ((c.1 : ℝ) - 1) (c.1 + 1) ×ℂ Icc ((c.2 : ℝ) - 1) (c.2 + 1)

/-- Points of a square in coordinates. -/
theorem mem_gridSquare {c : ℤ × ℤ} {z : ℂ} :
    z ∈ gridSquare c ↔ |z.re - c.1| ≤ 1 ∧ |z.im - c.2| ≤ 1 := by
  simp only [gridSquare, mem_reProdIm, mem_Icc, abs_le]
  constructor <;> rintro ⟨⟨h1, h2⟩, h3, h4⟩ <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- The squares are convex. -/
theorem convex_gridSquare (c : ℤ × ℤ) : Convex ℝ (gridSquare c) := by
  have h := ((convex_Icc ((c.1 : ℝ) - 1) (c.1 + 1)).prod
    (convex_Icc ((c.2 : ℝ) - 1) (c.2 + 1))).linear_preimage equivRealProdLm.toLinearMap
  exact h

/-- The squares are compact. -/
theorem isCompact_gridSquare (c : ℤ × ℤ) : IsCompact (gridSquare c) :=
  isCompact_Icc.reProdIm isCompact_Icc

/-- Inner points of a square in coordinates. -/
theorem mem_interior_gridSquare {c : ℤ × ℤ} {z : ℂ} :
    z ∈ interior (gridSquare c) ↔ |z.re - c.1| < 1 ∧ |z.im - c.2| < 1 := by
  rw [gridSquare, interior_reProdIm, interior_Icc, interior_Icc]
  simp only [mem_reProdIm, mem_Ioo, abs_lt]
  constructor <;> rintro ⟨⟨h1, h2⟩, h3, h4⟩ <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- Points of a horizontal edge in coordinates. -/
theorem mem_horizontal {c : ℤ × ℤ} {z : ℂ} :
    z ∈ segment ℝ (gridPoint c - 1) (gridPoint c + 1) ↔ |z.re - c.1| ≤ 1 ∧ z.im = c.2 := by
  rw [segment_eq_image', abs_le]
  constructor
  · rintro ⟨t, ht, rfl⟩
    simp only [gridPoint, add_re, sub_re, one_re, smul_re, smul_eq_mul, add_im, sub_im, one_im,
      smul_im]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> nlinarith [ht.1, ht.2]
  · rintro ⟨h1, h2⟩
    refine ⟨(z.re - c.1 + 1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    apply Complex.ext <;> simp [gridPoint, h2]

/-- Points of a vertical edge in coordinates. -/
theorem mem_vertical {c : ℤ × ℤ} {z : ℂ} :
    z ∈ segment ℝ (gridPoint c - Complex.I) (gridPoint c + Complex.I) ↔
      z.re = c.1 ∧ |z.im - c.2| ≤ 1 := by
  rw [segment_eq_image', abs_le]
  constructor
  · rintro ⟨t, ht, rfl⟩
    simp only [gridPoint, add_re, sub_re, I_re, smul_re, smul_eq_mul, add_im, sub_im, I_im, smul_im]
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [ht.1, ht.2]
  · rintro ⟨h1, h2⟩
    refine ⟨(z.im - c.2 + 1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    apply Complex.ext <;> simp [gridPoint, h1]

/-- A bounded set meets finitely many squares. -/
theorem finite_gridSquares {B : Set ℂ} (hB : Bornology.IsBounded B) :
    {c : ℤ × ℤ | (gridSquare c ∩ B).Nonempty}.Finite := by
  obtain ⟨R, hR⟩ := hB.subset_closedBall 0
  refine ((finite_Icc (-⌈R + 1⌉) ⌈R + 1⌉).prod (finite_Icc (-⌈R + 1⌉) ⌈R + 1⌉)).subset ?_
  rintro c ⟨z, hz, hzB⟩
  have hz1 := (mem_closedBall_zero_iff.1 (hR hzB))
  obtain ⟨h1, h2⟩ := mem_gridSquare.1 hz
  have key : ∀ (n : ℤ) (x : ℝ), |x| ≤ R → |x - n| ≤ 1 → n ∈ Icc (-⌈R + 1⌉) ⌈R + 1⌉ :=
    fun n x hx h => by
    have h3 := abs_le.1 hx
    have h4 := abs_le.1 h
    have h5 := Int.le_ceil (R + 1)
    constructor
    · have : (-⌈R + 1⌉ : ℝ) ≤ n := by linarith
      exact_mod_cast this
    · have : (n : ℝ) ≤ ⌈R + 1⌉ := by linarith
      exact_mod_cast this
  exact ⟨key _ _ ((abs_re_le_norm z).trans hz1) h1, key _ _ ((abs_im_le_norm z).trans hz1) h2⟩

/-- The frontier of a square consists of its edges. -/
theorem frontier_gridSquare (c : ℤ × ℤ) : frontier (gridSquare c) =
    segment ℝ (gridPoint (c.1, c.2 + 1) - 1) (gridPoint (c.1, c.2 + 1) + 1) ∪
      segment ℝ (gridPoint (c.1, c.2 - 1) - 1) (gridPoint (c.1, c.2 - 1) + 1) ∪
      (segment ℝ (gridPoint (c.1 + 1, c.2) - Complex.I) (gridPoint (c.1 + 1, c.2) + Complex.I) ∪
      segment ℝ (gridPoint (c.1 - 1, c.2) - Complex.I) (gridPoint (c.1 - 1, c.2) + Complex.I)) := by
  ext z
  rw [(isCompact_gridSquare c).isClosed.frontier_eq, mem_sdiff, mem_interior_gridSquare,
    mem_gridSquare, mem_union, mem_union, mem_union, mem_horizontal, mem_horizontal, mem_vertical,
    mem_vertical]
  push_cast
  constructor
  · rintro ⟨⟨h1, h2⟩, h⟩
    rcases h1.lt_or_eq with h1' | h1'
    · have h2' : |z.im - c.2| = 1 := h2.eq_of_not_lt fun h2' => h ⟨h1', h2'⟩
      rcases eq_or_eq_neg_of_abs_eq h2' with h3 | h3
      · exact .inl (.inl ⟨h1, by linarith⟩)
      · exact .inl (.inr ⟨h1, by linarith⟩)
    · rcases eq_or_eq_neg_of_abs_eq h1' with h3 | h3
      · exact .inr (.inl ⟨by linarith, h2⟩)
      · exact .inr (.inr ⟨by linarith, h2⟩)
  · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp [h1, h2]

/-- Two points of a square are at most three apart. -/
theorem dist_le_of_mem_gridSquare {c : ℤ × ℤ} {z w : ℂ} (hz : z ∈ gridSquare c)
    (hw : w ∈ gridSquare c) : dist z w ≤ 3 := by
  obtain ⟨h1, h2⟩ := mem_gridSquare.1 hz
  obtain ⟨h3, h4⟩ := mem_gridSquare.1 hw
  rw [abs_le] at h1 h2 h3 h4
  rw [Complex.dist_eq_re_im, Real.sqrt_le_iff]
  constructor <;> nlinarith

/-- The squares around points with odd coordinates cover the plane. -/
theorem exists_mem_gridSquare (z : ℂ) : ∃ c : ℤ × ℤ, Odd c.1 ∧ Odd c.2 ∧ z ∈ gridSquare c := by
  have key : ∀ x : ℝ, ∃ n : ℤ, Odd n ∧ |x - n| ≤ 1 := fun x => by
    refine ⟨2 * ⌊x / 2⌋ + 1, ⟨_, rfl⟩, abs_le.2 ?_⟩
    have h1 := Int.floor_le (x / 2)
    have h2 := Int.lt_floor_add_one (x / 2)
    push_cast
    constructor <;> linarith
  obtain ⟨a, ha, ha'⟩ := key z.re
  obtain ⟨b, hb, hb'⟩ := key z.im
  exact ⟨(a, b), ha, hb, mem_gridSquare.2 ⟨ha', hb'⟩⟩

/-- Grid points of the same parities are at least two apart. -/
theorem two_le_dist_gridPoint {a b : ℤ × ℤ} (h1 : Even (a.1 - b.1)) (h2 : Even (a.2 - b.2))
    (hab : a ≠ b) : 2 ≤ dist (gridPoint a) (gridPoint b) := by
  have key : ∀ n : ℤ, Even n → n ≠ 0 → (2 : ℝ) ≤ |(n : ℝ)| := fun n hn h0 => by
    have : 2 ≤ |n| := by
      obtain ⟨m, rfl⟩ := hn
      have : 1 ≤ |m| := Int.one_le_abs (by omega)
      rw [← two_mul, abs_mul]
      norm_num
      omega
    exact_mod_cast this
  have hn := Complex.abs_re_le_norm (gridPoint a - gridPoint b)
  have hn' := Complex.abs_im_le_norm (gridPoint a - gridPoint b)
  rw [dist_eq_norm]
  by_cases h : a.1 = b.1
  · have h' : a.2 - b.2 ≠ 0 := fun h' => hab (Prod.ext h (by omega))
    refine (key _ h2 h').trans (le_trans (le_of_eq ?_) hn')
    simp [gridPoint]
  · refine (key _ h1 (sub_ne_zero.2 h)).trans (le_trans (le_of_eq ?_) hn)
    simp [gridPoint]

/-- The coordinates of a point near a grid point. -/
theorem abs_lt_of_mem_ball {c : ℤ × ℤ} {z : ℂ} {r : ℝ} (hz : z ∈ ball (gridPoint c) r) :
    |z.re - c.1| < r ∧ |z.im - c.2| < r := by
  rw [mem_ball, dist_eq_norm] at hz
  exact ⟨(Complex.abs_re_le_norm (z - gridPoint c)).trans_lt hz,
    (Complex.abs_im_le_norm (z - gridPoint c)).trans_lt hz⟩

/-- Integers near one real number are neighbours. -/
theorem near_of_abs_sub {x : ℝ} {a b : ℤ} (ha : |x - a| ≤ 1) (hb : |x - b| < 1) :
    a ≤ b + 1 ∧ b ≤ a + 1 := by
  have h1 := abs_le.1 ha
  have h2 := abs_lt.1 hb
  have h3 : (a : ℝ) < b + 2 := by linarith
  have h4 : (b : ℝ) < a + 2 := by linarith
  have h5 : a < b + 2 := by exact_mod_cast h3
  have h6 : b < a + 2 := by exact_mod_cast h4
  omega

/-- The grid points in a square. -/
theorem gridPoint_mem_gridSquare {e c : ℤ × ℤ} : gridPoint e ∈ gridSquare c ↔
    (c.1 ≤ e.1 + 1 ∧ e.1 ≤ c.1 + 1) ∧ c.2 ≤ e.2 + 1 ∧ e.2 ≤ c.2 + 1 := by
  have key : ∀ a b : ℤ, |(a : ℝ) - b| ≤ 1 ↔ b ≤ a + 1 ∧ a ≤ b + 1 := fun a b => by
    rw [abs_le]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : (b : ℝ) ≤ a + 1 := by linarith
      have h4 : (a : ℝ) ≤ b + 1 := by linarith
      exact ⟨by exact_mod_cast h3, by exact_mod_cast h4⟩
    · rintro ⟨h1, h2⟩
      have h3 : (b : ℝ) ≤ a + 1 := by exact_mod_cast h1
      have h4 : (a : ℝ) ≤ b + 1 := by exact_mod_cast h2
      constructor <;> linarith
  rw [mem_gridSquare]
  exact and_congr (key _ _) (key _ _)

/-- Integers at distance less than one are equal. -/
theorem eq_of_abs_cast_sub_lt {a b : ℤ} (h : |(a : ℝ) - b| < 1) : a = b := by
  have h' : |a - b| < 1 := by exact_mod_cast h
  exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 h')

/-- Integers at distance less than one half from one real number are equal. -/
theorem eq_of_abs_sub_lt {x : ℝ} {a b : ℤ} (ha : |x - a| < 1 / 2) (hb : |x - b| < 1 / 2) :
    a = b := by
  have h1 := abs_lt.1 ha
  have h2 := abs_lt.1 hb
  exact eq_of_abs_cast_sub_lt (abs_lt.2 ⟨by linarith, by linarith⟩)

/-- Pointwise affine selections are piecewise affine. -/
theorem isPiecewiseAffineOn_of_forall {f : ℂ → ℂ} {s : Set ℂ} (hf : ContinuousOn f s)
    (h : ∀ z ∈ s, IsAffineSelectionAt id f z) : IsPiecewiseAffineOn f s := by
  refine ⟨hf, fun z hz => ?_⟩
  obtain ⟨U, hU, A, hA⟩ := h z hz
  refine ⟨U, mem_nhdsWithin_of_mem_nhds hU,
    (fun a : ℂ →ᵃ[ℝ] ℂ => (⟨a, a.continuous_of_finiteDimensional⟩ : ℂ →ᴬ[ℝ] ℂ)) '' A,
    A.finite_toSet.image _, fun y hy => ?_⟩
  obtain ⟨a, ha, h'⟩ := hA y hy
  exact ⟨_, mem_image_of_mem _ ha, h'⟩

/-- Piecewise affine maps are affine selections at inner points. -/
theorem isAffineSelectionAt_of_mem_nhds {f : ℂ → ℂ} {s : Set ℂ} (hf : IsPiecewiseAffineOn f s)
    {z : ℂ} (hz : s ∈ 𝓝 z) : IsAffineSelectionAt id f z := by
  classical
  obtain ⟨U, hU, A, hA, h⟩ := hf.2 z (mem_of_mem_nhds hz)
  refine ⟨U, nhdsWithin_eq_nhds.2 hz ▸ hU, hA.toFinset.image ContinuousAffineMap.toAffineMap,
    fun y hy => ?_⟩
  obtain ⟨a, ha, h'⟩ := h y hy
  exact ⟨_, Finset.mem_image_of_mem _ (hA.mem_toFinset.2 ha), h'⟩

/-- **The grid.** -/
theorem exists_motion_grid {V W O C : Set ℂ} {h : ℂ → ℂ} (hh : ContinuousOn h V) (hi : InjOn h V)
    (hOV : O ⊆ V) (hWV : W ⊆ V) (hO : ∀ z ∈ O, IsAffineSelectionAt id h z)
    (hC : Bornology.IsBounded C) (hW : ∀ w ∈ C, ¬ closedBall w 3 ⊆ O → closedBall w 4 ⊆ W) :
    ∃ τ, IsPlaneMotion W τ ∧ (∀ t z, dist (τ t z) z ≤ 8) ∧
      IsPiecewiseAffineOn (h ∘ τ 1) C := by
  classical
  have hC' := finite_gridSquares hC
  -- the bad squares and the grid points in them
  let Q : Finset (ℤ × ℤ) := hC'.toFinset.filter fun c => Odd c.1 ∧ Odd c.2 ∧ ¬ gridSquare c ⊆ O
  have hQ : ∀ c, c ∈ Q ↔ (gridSquare c ∩ C).Nonempty ∧ Odd c.1 ∧ Odd c.2 ∧ ¬ gridSquare c ⊆ O := by
    simp [Q]
  have hQW : ∀ c ∈ Q, ∀ z, ∀ w ∈ gridSquare c, dist z w ≤ 1 → z ∈ W := fun c hc z w hw hzw => by
    obtain ⟨⟨x, hx, hxC⟩, -, -, hcO⟩ := (hQ c).1 hc
    refine hW x hxC (fun h => hcO fun y hy => h (dist_le_of_mem_gridSquare hy hx))
      (mem_closedBall.2 ?_)
    linarith [dist_triangle z w x, dist_le_of_mem_gridSquare hw hx]
  have hN' : {e : ℤ × ℤ | ∃ c ∈ Q, gridPoint e ∈ gridSquare c}.Finite :=
    (finite_gridSquares (B := ⋃ c ∈ Q, gridSquare c) ((Bornology.isBounded_biUnion_finset Q).2
      fun c _ => (isCompact_gridSquare c).isBounded)).subset fun e ⟨c, hc, he⟩ =>
        ⟨gridPoint e, mem_gridSquare.2 (by simp [gridPoint]), mem_biUnion hc he⟩
  set N := hN'.toFinset
  have hN : ∀ e, e ∈ N ↔ ∃ c ∈ Q, gridPoint e ∈ gridSquare c := by simp [N]
  have hNW : ∀ e ∈ N, closedBall (gridPoint e) 1 ⊆ W := fun e he z hz => by
    obtain ⟨c, hc, hec⟩ := (hN e).1 he
    exact hQW c hc z _ hec (mem_closedBall.1 hz)
  let P := N.filter fun v => Even v.1 ∧ Even v.2 ∧ gridPoint v ∉ O
  let H := N.filter fun e => Odd e.1 ∧ Even e.2 ∧
    ¬ segment ℝ (gridPoint e - 1) (gridPoint e + 1) ⊆ O
  let E := N.filter fun e => Even e.1 ∧ Odd e.2 ∧
    ¬ segment ℝ (gridPoint e - Complex.I) (gridPoint e + Complex.I) ⊆ O
  have hhW := hh.mono hWV
  have hiW := hi.mono hWV
  have hcomp : ∀ {k : ℂ → ℂ} {τ : I → ℂ → ℂ}, ContinuousOn k W → InjOn k W →
      IsPlaneMotion W τ → ContinuousOn (k ∘ τ 1) W ∧ InjOn (k ∘ τ 1) W := fun hk hki hτ =>
    ⟨hk.comp (hτ.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      (hτ.mapsTo 1), hki.comp (hτ.bijective 1).1.injOn (hτ.mapsTo 1)⟩
  -- the round of the vertices
  let D : Set ℂ := {1, -1, Complex.I, -Complex.I}
  have hD : ∀ d ∈ D, ‖d‖ = 1 := by
    rintro d (rfl | rfl | rfl | rfl) <;> simp
  obtain ⟨τ₁, hτ₁, hs₁, hm₁⟩ := exists_motion_corners hhW hiW P (c := gridPoint) (r := 1 / 2)
    (by norm_num) (fun v hv => (closedBall_subset_closedBall (by norm_num)).trans
      (hNW v (Finset.mem_filter.1 hv).1)) (fun v hv w hw hvw => by
        obtain ⟨-, h1, h2, -⟩ := Finset.mem_filter.1 hv
        obtain ⟨-, h3, h4, -⟩ := Finset.mem_filter.1 hw
        have := two_le_dist_gridPoint (h1.sub h3) (h2.sub h4) hvw
        linarith) (κ := D) (u := fun d => (d : ℂ) / 2) (fun d => by simp [hD d d.2])
      fun a b hab => Subtype.ext (by simpa using hab)
  obtain ⟨hc₁, hi₁⟩ := hcomp hhW hiW hτ₁
  have hf₁ : ∀ z : ℂ, (∀ v : ℤ × ℤ, Even v.1 → Even v.2 → |z.re - (v.1 : ℝ)| < 1 / 2 →
      |z.im - (v.2 : ℝ)| < 1 / 2 → gridPoint v ∈ O) → ∀ t, τ₁ t z = z :=
    fun z hz t => (hm₁ t z).resolve_right (by
    rintro ⟨v, hv, hzv, -⟩
    obtain ⟨-, h1, h2, hvO⟩ := Finset.mem_filter.1 hv
    exact hvO (hz v h1 h2 (abs_lt_of_mem_ball hzv).1 (abs_lt_of_mem_ball hzv).2))
  have hS : ∀ v ∈ N, Even v.1 → Even v.2 → ∀ d ∈ D,
      segment ℝ (gridPoint v) (gridPoint v + 2 * d) ⊆ W →
      StartsStraight (h ∘ τ₁ 1) (gridPoint v) (gridPoint v + 2 * d) := fun v hv h1 h2 d hd hdW => by
    by_cases hvO : gridPoint v ∈ O
    · refine IsAffineSelectionAt.startsStraight ?_ (hc₁.mono hdW) (hi₁.mono hdW)
        ((hO _ hvO).congr_of_eventuallyEq ?_)
      · intro h
        have := hD d hd
        rw [left_eq_add, mul_eq_zero] at h
        rcases h with h | h
        · norm_num at h
        · simp [h] at this
      · filter_upwards [ball_mem_nhds (gridPoint v) (by norm_num : (0 : ℝ) < 1 / 2)] with z hz
        refine congrArg h (hf₁ z (fun w _ _ h3 h4 => ?_) 1)
        obtain ⟨h5, h6⟩ := abs_lt_of_mem_ball hz
        rwa [show w = v from Prod.ext (eq_of_abs_sub_lt h3 h5) (eq_of_abs_sub_lt h4 h6)]
    · refine (hs₁ v (Finset.mem_filter.2 ⟨hv, h1, h2, hvO⟩) ⟨d, hd⟩).mono ?_
      refine (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) ?_
      rw [segment_eq_image']
      refine ⟨1 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩
      simp only [add_sub_cancel_left, Complex.real_smul]
      push_cast
      ring
  -- the rounds of the edges
  have hseg : ∀ e ∈ N, ∀ d ∈ D, segment ℝ (gridPoint e - d) (gridPoint e + d) ⊆ W :=
    fun e he d hd => ((convex_closedBall _ _).segment_subset (by simp [hD d hd])
      (by simp [hD d hd])).trans (hNW e he)
  have hS' : ∀ v ∈ N, Even v.1 → Even v.2 → ∀ d ∈ D, ∀ e ∈ N, gridPoint v = gridPoint e - d →
      StartsStraight (h ∘ τ₁ 1) (gridPoint e - d) (gridPoint e + d) :=
    fun v hv h1 h2 d hd e he hve => by
      have h3 : gridPoint v + 2 * d = gridPoint e + d := by
        rw [hve]
        ring
      have := hS v hv h1 h2 d hd
      rw [h3, hve] at this
      exact this (hseg e he d hd)
  obtain ⟨τ₂, hτ₂, hs₂, hm₂⟩ := exists_motion_chords hc₁ hi₁ H (c := gridPoint) (d := 1) one_ne_zero
    (fun e he => by simpa using hNW e (Finset.mem_filter.1 he).1) (fun e he e' he' hne => by
      obtain ⟨-, h1, h2, -⟩ := Finset.mem_filter.1 he
      obtain ⟨-, h3, h4, -⟩ := Finset.mem_filter.1 he'
      have := two_le_dist_gridPoint (h1.sub_odd h3) (h2.sub h4) hne
      rw [norm_one]
      linarith) (fun e he => by
        obtain ⟨heN, h1, h2, -⟩ := Finset.mem_filter.1 he
        refine hS' (e.1 - 1, e.2) ?_ (h1.sub_odd odd_one) h2 1 (by simp [D]) e heN (by
          apply Complex.ext <;> simp [gridPoint])
        obtain ⟨c, hc, hec⟩ := (hN e).1 heN
        refine (hN _).2 ⟨c, hc, ?_⟩
        have := ((hQ c).1 hc).2.1
        rw [gridPoint_mem_gridSquare] at hec ⊢
        rw [Int.odd_iff] at h1 this
        simp only
        omega) (fun e he => by
        obtain ⟨heN, h1, h2, -⟩ := Finset.mem_filter.1 he
        have := hS' (e.1 + 1, e.2) ?_ (h1.add_odd odd_one) h2 (-1) (by simp [D]) e heN (by
          apply Complex.ext <;> simp [gridPoint])
        · rwa [sub_neg_eq_add, ← sub_eq_add_neg] at this
        obtain ⟨c, hc, hec⟩ := (hN e).1 heN
        refine (hN _).2 ⟨c, hc, ?_⟩
        have := ((hQ c).1 hc).2.1
        rw [gridPoint_mem_gridSquare] at hec ⊢
        rw [Int.odd_iff] at h1 this
        simp only
        omega)
  obtain ⟨hc₂, hi₂⟩ := hcomp hc₁ hi₁ hτ₂
  have hf₂ : ∀ z : ℂ, (∀ e : ℤ × ℤ, Odd e.1 → Even e.2 → |z.re - (e.1 : ℝ)| < 1 →
      |z.im - (e.2 : ℝ)| < 1 → segment ℝ (gridPoint e - 1) (gridPoint e + 1) ⊆ O) →
      ∀ t, τ₂ t z = z := fun z hz t => (hm₂ t z).resolve_right (by
    rintro ⟨e, he, hze, -⟩
    obtain ⟨-, h1, h2, heO⟩ := Finset.mem_filter.1 he
    rw [norm_one] at hze
    exact heO (hz e h1 h2 (abs_lt_of_mem_ball hze).1 (abs_lt_of_mem_ball hze).2))
  have hv₂ : ∀ n : ℤ, Even n → ∀ z : ℂ, z.re = n → ∀ t, τ₂ t z = z := fun n hn z hz =>
    hf₂ z fun e h1 _ h3 _ =>
      (Int.not_odd_iff_even.2 hn (eq_of_abs_cast_sub_lt (hz ▸ h3) ▸ h1)).elim
  obtain ⟨τ₃, hτ₃, hs₃, hm₃⟩ := exists_motion_chords hc₂ hi₂ E (c := gridPoint) (d := Complex.I)
    I_ne_zero (fun e he => by simpa using hNW e (Finset.mem_filter.1 he).1)
    (fun e he e' he' hne => by
      obtain ⟨-, h1, h2, -⟩ := Finset.mem_filter.1 he
      obtain ⟨-, h3, h4, -⟩ := Finset.mem_filter.1 he'
      have := two_le_dist_gridPoint (h1.sub h3) (h2.sub_odd h4) hne
      rw [norm_I]
      linarith) (fun e he => by
        obtain ⟨heN, h1, h2, -⟩ := Finset.mem_filter.1 he
        refine (hS' (e.1, e.2 - 1) ?_ h1 (h2.sub_odd odd_one) Complex.I (by simp [D]) e heN (by
          apply Complex.ext <;> simp [gridPoint])).congr fun z hz =>
            congrArg (h ∘ τ₁ 1) (hv₂ e.1 h1 z (mem_vertical.1 hz).1 1)
        obtain ⟨c, hc, hec⟩ := (hN e).1 heN
        refine (hN _).2 ⟨c, hc, ?_⟩
        have := ((hQ c).1 hc).2.2.1
        rw [gridPoint_mem_gridSquare] at hec ⊢
        rw [Int.odd_iff] at h2 this
        simp only
        omega) (fun e he => by
        obtain ⟨heN, h1, h2, -⟩ := Finset.mem_filter.1 he
        have := hS' (e.1, e.2 + 1) ?_ h1 (h2.add_odd odd_one) (-Complex.I) (by simp [D]) e heN (by
          apply Complex.ext <;> simp [gridPoint])
        · rw [sub_neg_eq_add, ← sub_eq_add_neg] at this
          refine this.congr fun z hz => congrArg (h ∘ τ₁ 1) (hv₂ e.1 h1 z ?_ 1)
          rw [segment_symm] at hz
          exact (mem_vertical.1 hz).1
        obtain ⟨c, hc, hec⟩ := (hN e).1 heN
        refine (hN _).2 ⟨c, hc, ?_⟩
        have := ((hQ c).1 hc).2.2.1
        rw [gridPoint_mem_gridSquare] at hec ⊢
        rw [Int.odd_iff] at h2 this
        simp only
        omega)
  obtain ⟨hc₃, hi₃⟩ := hcomp hc₂ hi₂ hτ₃
  have hf₃ : ∀ z : ℂ, (∀ e : ℤ × ℤ, Even e.1 → Odd e.2 → |z.re - (e.1 : ℝ)| < 1 →
      |z.im - (e.2 : ℝ)| < 1 →
      segment ℝ (gridPoint e - Complex.I) (gridPoint e + Complex.I) ⊆ O) →
      ∀ t, τ₃ t z = z := fun z hz t => (hm₃ t z).resolve_right (by
    rintro ⟨e, he, hze, -⟩
    obtain ⟨-, h1, h2, heO⟩ := Finset.mem_filter.1 he
    rw [norm_I] at hze
    exact heO (hz e h1 h2 (abs_lt_of_mem_ball hze).1 (abs_lt_of_mem_ball hze).2))
  have hv₃ : ∀ n : ℤ, Even n → ∀ z : ℂ, z.im = n → ∀ t, τ₃ t z = z := fun n hn z hz =>
    hf₃ z fun e _ h2 _ h4 =>
      (Int.not_odd_iff_even.2 hn (eq_of_abs_cast_sub_lt (hz ▸ h4) ▸ h2)).elim
  -- the edges
  set k := ((h ∘ τ₁ 1) ∘ τ₂ 1) ∘ τ₃ 1
  have hkH : ∀ e ∈ N, Odd e.1 → Even e.2 →
      IsPiecewiseAffineOn k (segment ℝ (gridPoint e - 1) (gridPoint e + 1)) := fun e he h1 h2 => by
    by_cases heO : segment ℝ (gridPoint e - 1) (gridPoint e + 1) ⊆ O
    · refine (isPiecewiseAffineOn_of_forall (hh.mono (heO.trans hOV)) fun z hz =>
        hO z (heO hz)).congr fun z hz => ?_
      obtain ⟨hz1, hz2⟩ := mem_horizontal.1 hz
      show h (τ₁ 1 (τ₂ 1 (τ₃ 1 z))) = h z
      rw [hv₃ e.2 h2 z hz2, hf₂ z (fun e' h3 h4 h5 h6 => ?_), hf₁ z (fun v h3 h4 h5 h6 => ?_)]
      · have h7 := near_of_abs_sub hz1 (h5.trans (by norm_num))
        have h8 := eq_of_abs_cast_sub_lt (a := e.2) (b := v.2) (hz2 ▸ h6.trans (by norm_num))
        exact heO (mem_horizontal.2 ⟨(mem_gridSquare.1 (gridPoint_mem_gridSquare.2
          ⟨h7, by omega, by omega⟩)).1, congrArg Int.cast h8.symm⟩)
      · have h7 := near_of_abs_sub hz1 h5
        have h8 := eq_of_abs_cast_sub_lt (a := e.2) (b := e'.2) (hz2 ▸ h6)
        rw [Int.odd_iff] at h1 h3
        rwa [show e' = e from Prod.ext (by omega) h8.symm]
    · exact (hs₂ e (Finset.mem_filter.2 ⟨he, h1, h2, heO⟩)).congr fun z hz =>
        congrArg ((h ∘ τ₁ 1) ∘ τ₂ 1) (hv₃ e.2 h2 z (mem_horizontal.1 hz).2 1)
  have hkE : ∀ e ∈ N, Even e.1 → Odd e.2 → IsPiecewiseAffineOn k
      (segment ℝ (gridPoint e - Complex.I) (gridPoint e + Complex.I)) := fun e he h1 h2 => by
    by_cases heO : segment ℝ (gridPoint e - Complex.I) (gridPoint e + Complex.I) ⊆ O
    · refine (isPiecewiseAffineOn_of_forall (hh.mono (heO.trans hOV)) fun z hz =>
        hO z (heO hz)).congr fun z hz => ?_
      obtain ⟨hz1, hz2⟩ := mem_vertical.1 hz
      show h (τ₁ 1 (τ₂ 1 (τ₃ 1 z))) = h z
      rw [hf₃ z (fun e' h3 h4 h5 h6 => ?_), hv₂ e.1 h1 z hz1, hf₁ z (fun v h3 h4 h5 h6 => ?_)]
      · have h7 := near_of_abs_sub hz2 (h6.trans (by norm_num))
        have h8 := eq_of_abs_cast_sub_lt (a := e.1) (b := v.1) (hz1 ▸ h5.trans (by norm_num))
        exact heO (mem_vertical.2 ⟨congrArg Int.cast h8.symm, (mem_gridSquare.1
          (gridPoint_mem_gridSquare.2 ⟨⟨by omega, by omega⟩, h7⟩)).2⟩)
      · have h7 := near_of_abs_sub hz2 h6
        have h8 := eq_of_abs_cast_sub_lt (a := e.1) (b := e'.1) (hz1 ▸ h5)
        rw [Int.odd_iff] at h2 h4
        rwa [show e' = e from Prod.ext h8.symm (by omega)]
    · exact hs₃ e (Finset.mem_filter.2 ⟨he, h1, h2, heO⟩)
  -- the round of the squares
  choose! K hK hKs using fun c (hc : c ∈ Q) => exists_cellChange_fill (convex_gridSquare c)
    (isCompact_gridSquare c) ⟨gridPoint c, mem_interior_gridSquare.2 (by simp [gridPoint])⟩
    (S := {(gridPoint (c.1, c.2 + 1) - 1, gridPoint (c.1, c.2 + 1) + 1),
      (gridPoint (c.1, c.2 - 1) - 1, gridPoint (c.1, c.2 - 1) + 1),
      (gridPoint (c.1 + 1, c.2) - Complex.I, gridPoint (c.1 + 1, c.2) + Complex.I),
      (gridPoint (c.1 - 1, c.2) - Complex.I, gridPoint (c.1 - 1, c.2) + Complex.I)})
    (by simp [frontier_gridSquare, union_assoc]) (h := k)
    (hc₃.mono fun z hz => hQW c hc z z hz (by simp))
    (hi₃.mono fun z hz => hQW c hc z z hz (by simp))
    (by
      obtain ⟨-, h1, h2, -⟩ := (hQ c).1 hc
      have hcN : ∀ e : ℤ × ℤ, (c.1 ≤ e.1 + 1 ∧ e.1 ≤ c.1 + 1) ∧ c.2 ≤ e.2 + 1 ∧ e.2 ≤ c.2 + 1 →
        e ∈ N := fun e he => (hN e).2 ⟨c, hc, gridPoint_mem_gridSquare.2 he⟩
      have hcl : ∀ a b : ℂ, IsClosed (segment ℝ a b) := fun a b => by
        rw [← convexHull_pair]
        exact (toFinite _).isClosed_convexHull ℝ
      rw [frontier_gridSquare]
      refine .union ((hcl _ _).union (hcl _ _)) ((hcl _ _).union (hcl _ _))
        (.union (hcl _ _) (hcl _ _) ?_ ?_) (.union (hcl _ _) (hcl _ _) ?_ ?_)
      · exact hkH _ (hcN _ (by simp; omega)) h1 (h2.add_odd odd_one)
      · exact hkH _ (hcN _ (by simp; omega)) h1 (h2.sub_odd odd_one)
      · exact hkE _ (hcN _ (by simp; omega)) (h1.add_odd odd_one) h2
      · exact hkE _ (hcN _ (by simp; omega)) (h1.sub_odd odd_one) h2)
  have hsq : ∀ c c' : ℤ × ℤ, Odd c.1 → Odd c.2 → Odd c'.1 → Odd c'.2 → ∀ z ∈ gridSquare c,
      z ∈ interior (gridSquare c') → c = c' := fun c c' h1 h2 h3 h4 z hz hz' => by
    rw [mem_gridSquare] at hz
    rw [mem_interior_gridSquare] at hz'
    have h5 := near_of_abs_sub hz.1 hz'.1
    have h6 := near_of_abs_sub hz.2 hz'.2
    rw [Int.odd_iff] at h1 h2 h3 h4
    exact Prod.ext (by omega) (by omega)
  obtain ⟨τ₄, hτ₄, hs₄, hm₄, hn₄⟩ := exists_motion_of_cells Q (fun c _ => convex_gridSquare c)
    (fun c _ => isCompact_gridSquare c) (V := W) (fun c hc z hz => hQW c hc z z hz (by simp))
    (fun c hc c' hc' hne => disjoint_left.2 fun z hz hz' => by
      obtain ⟨-, h1, h2, -⟩ := (hQ c).1 hc
      obtain ⟨-, h3, h4, -⟩ := (hQ c').1 hc'
      exact hne (hsq c c' h1 h2 h3 h4 z hz hz')) hc₃ hi₃ hK
  refine ⟨fun t z => τ₁ t (τ₂ t (τ₃ t (τ₄ t z))), hτ₁.comp (hτ₂.comp (hτ₃.comp hτ₄)),
    fun t z => ?_, ?_⟩
  · have key : ∀ {τ : I → ℂ → ℂ} {s : Finset (ℤ × ℤ)} {r : ℝ}, (∀ t z, τ t z = z ∨ ∃ i ∈ s,
        z ∈ ball (gridPoint i) r ∧ τ t z ∈ closedBall (gridPoint i) r) → 0 ≤ r →
        ∀ z, dist (τ t z) z ≤ 2 * r := fun {τ s r} h hr z => by
      rcases h t z with h | ⟨i, -, h1, h2⟩
      · rw [h, dist_self]
        positivity
      · linarith [dist_triangle_right (τ t z) z (gridPoint i), mem_ball.1 h1, mem_closedBall.1 h2]
    have h4 : dist (τ₄ t z) z ≤ 3 := by
      by_cases hz : ∃ c ∈ Q, z ∈ interior (gridSquare c)
      · obtain ⟨c, hc, hz⟩ := hz
        exact dist_le_of_mem_gridSquare (hm₄ t c hc z (interior_subset hz)) (interior_subset hz)
      · push Not at hz
        rw [hn₄ t z hz, dist_self]
        norm_num
    have h1 := key hm₁ (by norm_num) (τ₂ t (τ₃ t (τ₄ t z)))
    have h2 := key hm₂ (norm_nonneg _) (τ₃ t (τ₄ t z))
    have h3 := key hm₃ (norm_nonneg _) (τ₄ t z)
    rw [norm_one] at h2
    rw [norm_I] at h3
    linarith [dist_triangle (τ₁ t (τ₂ t (τ₃ t (τ₄ t z)))) (τ₂ t (τ₃ t (τ₄ t z))) z,
      dist_triangle (τ₂ t (τ₃ t (τ₄ t z))) (τ₃ t (τ₄ t z)) z,
      dist_triangle (τ₃ t (τ₄ t z)) (τ₄ t z) z]
  · refine isPiecewiseAffineOn_of_finite_cover
      (ι := hC'.toFinset.filter fun c => Odd c.1 ∧ Odd c.2) (s := fun c => gridSquare c.1)
      (fun c => (isCompact_gridSquare c).isClosed) (fun z hz => ?_) fun c => ?_
    · obtain ⟨c, h1, h2, hzc⟩ := exists_mem_gridSquare z
      exact mem_iUnion.2 ⟨⟨c, Finset.mem_filter.2 ⟨hC'.mem_toFinset.2 ⟨z, hzc, hz⟩, h1, h2⟩⟩, hzc⟩
    obtain ⟨c, hc⟩ := c
    obtain ⟨hcC, h1, h2⟩ := Finset.mem_filter.1 hc
    by_cases hcO : gridSquare c ⊆ O
    · refine ((isPiecewiseAffineOn_of_forall (hh.mono (hcO.trans hOV)) fun z hz =>
        hO z (hcO hz)).congr fun z hz => ?_).mono inter_subset_right
      obtain ⟨hz1, hz2⟩ := mem_gridSquare.1 hz
      show h (τ₁ 1 (τ₂ 1 (τ₃ 1 (τ₄ 1 z)))) = h z
      rw [hn₄ 1 z (fun c' hc' hz' => ?_), hf₃ z (fun e h3 h4 h5 h6 => ?_),
        hf₂ z (fun e h3 h4 h5 h6 => ?_), hf₁ z (fun v h3 h4 h5 h6 => ?_)]
      · exact hcO (gridPoint_mem_gridSquare.2 ⟨near_of_abs_sub hz1 (h5.trans (by norm_num)),
          near_of_abs_sub hz2 (h6.trans (by norm_num))⟩)
      · have h7 := near_of_abs_sub hz1 h5
        have h8 := gridPoint_mem_gridSquare.2 ⟨h7, near_of_abs_sub hz2 h6⟩
        rw [Int.odd_iff] at h1 h3
        intro w hw
        obtain ⟨hw1, hw2⟩ := mem_horizontal.1 hw
        exact hcO (mem_gridSquare.2 ⟨by rwa [show c.1 = e.1 by omega],
          hw2 ▸ (mem_gridSquare.1 h8).2⟩)
      · have h7 := near_of_abs_sub hz2 h6
        have h8 := gridPoint_mem_gridSquare.2 ⟨near_of_abs_sub hz1 h5, h7⟩
        rw [Int.odd_iff] at h2 h4
        intro w hw
        obtain ⟨hw1, hw2⟩ := mem_vertical.1 hw
        exact hcO (mem_gridSquare.2 ⟨hw1 ▸ (mem_gridSquare.1 h8).1,
          by rwa [show c.2 = e.2 by omega]⟩)
      · obtain ⟨-, h3, h4, h5⟩ := (hQ c').1 hc'
        exact h5 (hsq c c' h1 h2 h3 h4 z hz hz' ▸ hcO)
    · have hc : c ∈ Q := (hQ c).2 ⟨hC'.mem_toFinset.1 hcC, h1, h2, hcO⟩
      exact ((hKs c hc).congr fun z hz => hs₄ c hc z hz).mono inter_subset_right

/-- **Small piecewise affine changes.** An embedding of an open set of the plane, piecewise affine
near a closed set, becomes piecewise affine near a compact set after a small motion that rests near
the closed set. -/
theorem exists_small_motion {V K C : Set ℂ} {h : ℂ → ℂ} (hV : IsOpen V) (hh : ContinuousOn h V)
    (hi : InjOn h V) (hK : IsClosed K) (hKh : ∀ z ∈ K ∩ V, IsAffineSelectionAt id h z)
    (hC : IsCompact C) (hCV : C ⊆ V) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ, IsPlaneMotion (V \ K) τ ∧ (∀ t z, dist (τ t z) z < ε) ∧
      ∀ z ∈ C, IsAffineSelectionAt id (h ∘ τ 1) z := by
  set O := {z ∈ V | IsAffineSelectionAt id h z}
  have hO : IsOpen O := isOpen_iff_mem_nhds.2 fun z ⟨hz, U, hU, A, hA⟩ => by
    filter_upwards [hV.mem_nhds hz, eventually_mem_nhds_iff.2 hU] with y hy hyU
    exact ⟨hy, U, hyU, A, hA⟩
  obtain ⟨r, hr, hrV⟩ := hC.exists_cthickening_subset_open hV hCV
  obtain ⟨s, hs, hsO⟩ := ((hC.cthickening (r := r)).inter_left hK).exists_cthickening_subset_open
    hO fun z hz => ⟨hrV hz.2, hKh z ⟨hz.1, hrV hz.2⟩⟩
  obtain ⟨δ, hδ, hδr, hδs, hδε⟩ : ∃ δ > 0, 5 * δ ≤ r ∧ 7 * δ ≤ s ∧ 8 * δ < ε := by
    refine ⟨min (min r s) ε / 9, by positivity, ?_, ?_, ?_⟩ <;>
      linarith [min_le_left (min r s) ε, min_le_right (min r s) ε, min_le_left r s,
        min_le_right r s]
  have hd : ∀ a b : ℂ, dist (δ • a) (δ • b) = δ * dist a b := fun a b => by
    rw [dist_smul₀, Real.norm_of_nonneg hδ.le]
  have hsel : ∀ {f : ℂ → ℂ} {z : ℂ} (c : ℝ), IsAffineSelectionAt id f (c • z) →
      IsAffineSelectionAt id (fun y => f (c • y)) z := fun c hf =>
    IsAffineSelectionAt.comp (κ := id) (f' := fun y : ℂ => c • y) hf
      (isAffineSelectionAt_of_eventually_eq_affine (LinearMap.lsmul ℝ ℂ c).toAffineMap
        (.of_forall fun _ => rfl)) (by fun_prop)
  have hsm : Continuous fun z : ℂ => δ • z := by fun_prop
  obtain ⟨τ, hτ, hτd, hτC⟩ := exists_motion_grid (h := fun z => h (δ • z))
    (V := (δ • ·) ⁻¹' V) (W := (δ • ·) ⁻¹' (V \ K)) (O := (δ • ·) ⁻¹' O)
    (C := (δ • ·) ⁻¹' cthickening δ C) (hh.comp hsm.continuousOn fun z hz => hz)
    (fun a ha b hb hab => smul_right_injective ℂ hδ.ne' (hi ha hb hab)) (fun z hz => hz.1)
    (fun z hz => hz.1) (fun z hz => hsel δ hz.2)
    ((Homeomorph.smulOfNeZero δ hδ.ne').isCompact_preimage.2 hC.cthickening).isBounded
    fun w hw hwO z hz => by
      have hz' : δ • z ∈ cthickening r C := cthickening_mono (by linarith) _
        (cthickening_cthickening_subset (by positivity : 0 ≤ 4 * δ) hδ.le C
          (mem_cthickening_of_dist_le _ _ _ _ hw (by
            rw [hd, mul_comm 4]
            exact mul_le_mul_of_nonneg_left (mem_closedBall.1 hz) hδ.le)))
      refine ⟨hrV hz', fun hzK => hwO fun y hy => hsO
        (mem_cthickening_of_dist_le _ _ _ _ ⟨hzK, hz'⟩ ?_)⟩
      rw [hd]
      have := dist_triangle_right y z w
      nlinarith [mem_closedBall.1 hy, mem_closedBall.1 hz]
  have hinv : ∀ z : ℂ, δ • δ⁻¹ • z = z := fun z => smul_inv_smul₀ hδ.ne' z
  have hb : ∀ c : ℝ, c ≠ 0 → Bijective fun z : ℂ => c • z := fun c hc =>
    (Homeomorph.smulOfNeZero c hc).bijective
  obtain ⟨S, hSV, hS, hSe⟩ := hτ.exists_support
  refine ⟨fun t z => δ • τ t (δ⁻¹ • z), isPlaneMotion_iff.2 ⟨?_, fun t => (hb δ hδ.ne').comp
    ((hτ.bijective t).comp (hb δ⁻¹ (inv_ne_zero hδ.ne'))), fun z => by rw [hτ.zero, hinv],
    (δ • ·) '' S, image_subset_iff.2 hSV, hS.image hsm, fun t z hz => ?_⟩, fun t z => ?_,
    fun z hz => ?_⟩
  · exact (hτ.continuous.comp (continuous_fst.prodMk (continuous_snd.const_smul δ⁻¹))).const_smul δ
  · rw [hSe t _ fun h => hz ⟨_, h, hinv z⟩, hinv]
  · have := hd (τ t (δ⁻¹ • z)) (δ⁻¹ • z)
    rw [hinv] at this
    rw [this]
    nlinarith [hτd t (δ⁻¹ • z)]
  · refine hsel (f := fun y => h (δ • τ 1 y)) δ⁻¹ (isAffineSelectionAt_of_mem_nhds hτC ?_)
    refine hsm.continuousAt.preimage_mem_nhds ?_
    rw [hinv]
    exact Filter.mem_of_superset (ball_mem_nhds z hδ) fun y hy =>
      mem_cthickening_of_dist_le _ _ _ _ hz (mem_ball.1 hy).le

end PL
