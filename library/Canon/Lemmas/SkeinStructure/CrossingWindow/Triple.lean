/-
The crossing relation for bands which follow the pictures of a crossing in two windows.
-/
import Canon.Lemmas.SkeinStructure.CrossingWindow.Shear

/-!
# The crossing relation in a window

Let two families of bands follow the pictures of the two crossings in two windows of an oriented
chart and agree outside the windows, and let a third follow the picture of the smoothing and run
along the same pieces outside its windows.  Once the cross-sections in the windows are sheared,
the three form a skein triple, so their classes satisfy `L₊ - L₋ = z L₀`.

## Main results

* `SkeinStructure.CrossingWindow.isFramedSkeinTriple_sheared`: the skein triple.
* `SkeinStructure.CrossingWindow.mk_sub_mk_eq_smul`: the crossing relation.
-/

open Set Filter Topology Skein
open scoped Manifold ContDiff

noncomputable section

namespace SkeinStructure.CrossingWindow

/-! ### The pictures -/

/-- A point of the smoothing lies in the window. -/
theorem smoothingPoint_mem_window {e : ℝ} (he : |e| = 1) (w : Fin 2) {θ s : ℝ}
    (hθ : |θ| ≤ radius) (hs : |s| ≤ 1) : smoothingPoint e w θ s ∈ window := by
  refine ⟨?_, hθ.trans (by linarith), ?_⟩
  · show |strandSign w * smoothAbs θ + e * s / 2| ≤ _
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_strandSign, one_mul, abs_div, abs_mul, he, one_mul, abs_two,
      abs_of_pos (smoothAbs_pos θ)]
    linarith [smoothAbs_le θ]
  · show |(0 : ℝ)| ≤ 3
    simp

/-- The preimage of a point of the chart under the linear map. -/
theorem eq_picture (x θ h : ℝ) : point x θ h = picture !₂[(x + θ) / 2, (θ - x) / 2, h] := by
  rw [picture_apply, point_inj]
  simp
  constructor <;> ring

/-- For `θ ≥ 3/2` a band of the crossing is the band of the smoothing with its number. -/
theorem crossingPoint_eq_smoothingPoint (ζ e : ℝ) (w : Fin 2) {θ : ℝ} (hθ : 3 / 2 ≤ θ) (s : ℝ) :
    crossingPoint ζ e w θ s = smoothingPoint e w θ s := by
  have ha : |θ| = θ := abs_of_nonneg (by linarith)
  rw [crossingPoint, smoothingPoint, hill_of_one_le (by rw [ha]; linarith), mul_zero,
    smoothAbs_eq_abs_of_le (by rw [ha]; exact hθ), ha]

/-- For `θ ≤ -3/2` a band of the crossing is the band of the smoothing with the other number. -/
theorem crossingPoint_eq_smoothingPoint_rev (ζ e : ℝ) (w : Fin 2) {θ : ℝ} (hθ : θ ≤ -(3 / 2))
    (s : ℝ) : crossingPoint ζ e w θ s = smoothingPoint e (Fin.rev w) θ s := by
  have ha : |θ| = -θ := abs_of_nonpos (by linarith)
  rw [crossingPoint, smoothingPoint, hill_of_one_le (by rw [ha]; linarith), mul_zero,
    smoothAbs_eq_abs_of_le (by rw [ha]; linarith), ha]
  fin_cases w <;> simp [strandSign]

/-- The two bands of the crossing continue those of the smoothing, on either side. -/
theorem exists_smoothing_branch (ζ e : ℝ) (w : Fin 2) {θ : ℝ} (hθ : 3 / 2 < |θ|) :
    ∃ w', ∀ᶠ θ' in 𝓝 θ, ∀ s, crossingPoint ζ e w θ' s = smoothingPoint e w' θ' s := by
  rcases lt_abs.1 hθ with h | h
  · exact ⟨w, Filter.eventually_of_mem (Ioi_mem_nhds h) fun θ' h' s =>
      crossingPoint_eq_smoothingPoint ζ e w (le_of_lt h') s⟩
  · exact ⟨Fin.rev w, Filter.eventually_of_mem (Iio_mem_nhds (lt_neg_of_lt_neg h)) fun θ' h' s =>
      crossingPoint_eq_smoothingPoint_rev ζ e w (le_of_lt h') s⟩

/-- The two bands of the smoothing continue those of the crossing, on either side. -/
theorem exists_crossing_branch (ζ e : ℝ) (w : Fin 2) {θ : ℝ} (hθ : 3 / 2 < |θ|) :
    ∃ w', ∀ᶠ θ' in 𝓝 θ, ∀ s, smoothingPoint e w θ' s = crossingPoint ζ e w' θ' s := by
  rcases lt_abs.1 hθ with h | h
  · exact ⟨w, Filter.eventually_of_mem (Ioi_mem_nhds h) fun θ' h' s =>
      (crossingPoint_eq_smoothingPoint ζ e w (le_of_lt h') s).symm⟩
  · exact ⟨Fin.rev w, Filter.eventually_of_mem (Iio_mem_nhds (lt_neg_of_lt_neg h)) fun θ' h' s => by
      rw [crossingPoint_eq_smoothingPoint_rev ζ e (Fin.rev w) (le_of_lt h') s, Fin.rev_rev]⟩

/-- Near the crossing the sheared bands are the standard strips. -/
theorem shearedPoint_eq_picture {e : ℝ} (he : |e| = 1) (w : Fin 2) {T s : ℝ} (hT : |T| ≤ 3)
    (hs : |s| ≤ 1) : ∃ p ∈ crossingTangle ∩ standardBall,
      shearedPoint 1 e 1 w (T, s) = picture p := by
  have h2 : e * e = 1 := by rw [← abs_mul_abs_self, he, one_mul]
  have hh := hill_nonneg T
  have hh' := hill_le_one T
  have hes : |e * s| ≤ 1 := by rwa [abs_mul, he, one_mul]
  fin_cases w
  · refine ⟨overStrip (T, -e * s), ⟨Or.inl ⟨?_, ?_⟩, fun k => ?_⟩, ?_⟩
    · simp [overStrip, abs_div, he]
      linarith
    · simp [overStrip]
    · fin_cases k <;> simp [overStrip, abs_div, he, abs_of_nonneg hh] <;> linarith
    · rw [← picture_overStrip he hT]
      rw [show -e * (-e * s) = s by linear_combination s * h2]
      rfl
  · refine ⟨underStrip (T, e * s), ⟨Or.inr ⟨?_, ?_⟩, fun k => ?_⟩, ?_⟩
    · simp [underStrip, abs_div, he]
      linarith
    · simp [underStrip]
    · fin_cases k <;> simp [underStrip, abs_div, he, abs_of_nonneg hh] <;> linarith
    · rw [← picture_underStrip he hT]
      rw [show e * (e * s) = s by linear_combination s * h2]
      rfl

/-- Away from the crossing the sheared bands are outside the standard ball. -/
theorem abs_le_three_of_shearedPoint_eq_picture {ζ e : ℝ} (he : |e| = 1) (w : Fin 2) {T s : ℝ}
    (hs : |s| ≤ 1) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ standardBall)
    (h : shearedPoint ζ e 1 w (T, s) = picture p) : |T| ≤ 3 := by
  rw [picture_apply, shearedPoint, point_inj] at h
  obtain ⟨hx, hS, -⟩ := h
  have h1 := abs_le.1 (abs_shearTime_sub_le he ⟨zero_le_one, le_rfl⟩ w (p := (T, s)) hs)
  have hp0 := abs_le.1 (hp 0)
  have hp1 := abs_le.1 (hp 1)
  have hes := abs_le.1 (show |e * s| ≤ 1 by rwa [abs_mul, he, one_mul])
  have hT : |T| ≤ 4 := by
    fin_cases w <;> simp [strandSign] at hx hS h1 <;> rw [abs_le] <;> constructor <;> linarith
  rw [shearTime, ramp_eq_one hT] at hx hS
  fin_cases w <;> simp [strandSign] at hx hS <;> rw [abs_le] <;> constructor <;> linarith

/-- Near the crossing the smoothing lies in the standard ball. -/
theorem smoothingPoint_mem_picture {e : ℝ} (he : |e| = 1) (w : Fin 2) {θ s : ℝ}
    (hθ : |θ| ≤ 3 / 2) (hs : |s| ≤ 1) :
    smoothingPoint e w θ s ∈ picture '' standardBall := by
  refine ⟨_, fun k => ?_, (eq_picture _ θ 0).symm⟩
  have hes := abs_le.1 (show |e * s| ≤ 1 by rwa [abs_mul, he, one_mul])
  have ha := smoothAbs_le θ
  have hb := one_le_smoothAbs θ
  obtain ⟨h0, h1⟩ := abs_le.1 hθ
  fin_cases w <;> fin_cases k <;> simp [strandSign] <;> rw [abs_le] <;> constructor <;> linarith

/-- A point of the smoothing in the standard ball is a point of the standard smoothing. -/
theorem mem_zeroSmoothing_of_eq_picture {e : ℝ} (he : |e| = 1) (w : Fin 2) {θ s : ℝ}
    (hs : |s| ≤ 1) {p : EuclideanSpace ℝ (Fin 3)} (h : smoothingPoint e w θ s = picture p) :
    p ∈ zeroSmoothing := by
  rw [smoothingPoint, picture_apply, point_inj] at h
  obtain ⟨hx, hθ, hh⟩ := h
  refine ⟨hh.symm, ?_⟩
  have hb := one_le_smoothAbs θ
  have hes := abs_le.1 (show |e * s| ≤ 1 by rwa [abs_mul, he, one_mul])
  rw [← hθ, abs_sub_comm (p 1), ← hx]
  fin_cases w
  · simp only [strandSign]
    simp
    rw [abs_of_nonneg (a := smoothAbs θ + e * s / 2) (by linarith), abs_le]
    constructor <;> linarith
  · simp only [strandSign]
    simp
    rw [abs_of_nonpos (a := -smoothAbs θ + e * s / 2) (by linarith), abs_le]
    constructor <;> linarith

/-- Every point of the standard smoothing is on one of the two bands of the smoothing. -/
theorem exists_smoothingPoint_of_mem {e : ℝ} (he : |e| = 1) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ zeroSmoothing) :
    ∃ w s, |s| ≤ 1 ∧ smoothingPoint e w (p 0 + p 1) s = picture p := by
  obtain ⟨hh, hp⟩ := hp
  have h2 : e * e = 1 := by rw [← abs_mul_abs_self, he, one_mul]
  rw [abs_sub_comm (p 1)] at hp
  obtain ⟨h0, h1⟩ := abs_le.1 hp
  rcases le_total 0 (p 0 - p 1) with h | h
  · rw [abs_of_nonneg h] at h0 h1
    refine ⟨0, 2 * e * (p 0 - p 1 - smoothAbs (p 0 + p 1)), ?_, ?_⟩
    · rw [abs_mul, abs_mul, abs_two, he, mul_one]
      have := abs_le.2 (show -(1 / 2 : ℝ) ≤ p 0 - p 1 - smoothAbs (p 0 + p 1) ∧ _ from ⟨h0, h1⟩)
      linarith
    · rw [smoothingPoint, picture_apply, point_inj]
      refine ⟨?_, rfl, hh.symm⟩
      simp [strandSign]
      linear_combination (p 0 - p 1 - smoothAbs (p 0 + p 1)) * h2
  · rw [abs_of_nonpos h] at h0 h1
    refine ⟨1, 2 * e * (p 0 - p 1 + smoothAbs (p 0 + p 1)), ?_, ?_⟩
    · rw [abs_mul, abs_mul, abs_two, he, mul_one]
      have := abs_le.2 (show -(1 / 2 : ℝ) ≤ p 0 - p 1 + smoothAbs (p 0 + p 1) ∧
        p 0 - p 1 + smoothAbs (p 0 + p 1) ≤ 1 / 2 from ⟨by linarith, by linarith⟩)
      linarith
    · rw [smoothingPoint, picture_apply, point_inj]
      refine ⟨?_, rfl, hh.symm⟩
      simp [strandSign]
      linear_combination (p 0 - p 1 + smoothAbs (p 0 + p 1)) * h2

/-- Every time beyond the crossing is the time of a sheared cross-section beyond it. -/
theorem exists_shearTime_eq {e : ℝ} (he : |e| = 1) (w : Fin 2) {θ s : ℝ} (hs : |s| ≤ 1) :
    ∃ T, |T - θ| ≤ 1 / 2 ∧ shearTime e 1 w (T, s) = θ := by
  have hu : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h0 := abs_le.1 (abs_shearTime_sub_le he hu w (p := (θ - 1 / 2, s)) hs)
  have h1 := abs_le.1 (abs_shearTime_sub_le he hu w (p := (θ + 1 / 2, s)) hs)
  have hc : Continuous fun T => shearTime e 1 w (T, s) :=
    (contDiff_shearTime e w).continuous.comp
      (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  obtain ⟨T, hT, hTθ⟩ :=
    intermediate_value_Icc (show θ - 1 / 2 ≤ θ + 1 / 2 by linarith) hc.continuousOn
      (show θ ∈ Icc _ _ from ⟨by linarith [h0.2], by linarith [h1.1]⟩)
  exact ⟨T, abs_le.2 ⟨by linarith [hT.1], by linarith [hT.2]⟩, hTθ⟩

/-! ### The triple -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n n' : ℕ}
  {C : EuclideanSpace ℝ (Fin 3) → M} {e : ℝ} {bp bm : Fin n → ℝ × ℝ → M}
  {bz : Fin n' → ℝ × ℝ → M} {idx : Fin 2 → Fin n} {idx' : Fin 2 → Fin n'}
  {pos speed pos' speed' : Fin 2 → ℝ}

omit [TopologicalSpace M] in
/-- The shear fixes the centre lines. -/
theorem sheared_center {ζ : ℝ} {b : Fin n → ℝ × ℝ → M}
    (hW : IsWindowed C (crossingPoint ζ e) b idx pos speed)
    (hper : ∀ i s t, b i (s + 1, t) = b i (s, t)) (hζ : |ζ| = 1) (he : |e| = 1)
    (hinj : InjOn C window) (u : ℝ) (k : Fin n) (t : ℝ) :
    sheared C ζ e b idx pos speed u k (t, 0) = b k (t, 0) := by
  by_cases h : t ∈ windowSet idx pos speed k
  · obtain ⟨⟨w, m, θ⟩, hi, hlt, h⟩ := h
    simp only at hi hlt h
    subst hi h
    rw [sheared_eq hW hper hζ he hinj u w m (by linarith), hW.eq_add_int hper w m (by linarith) 0]
    simp [shearedPoint, shearTime, crossingPoint]
  · exact sheared_of_notMem h

omit [TopologicalSpace M] in
/-- A point of a window is in the ball exactly when its coordinates are. -/
theorem mem_image_ball_iff (hinj : InjOn C window) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ window) :
    C q ∈ (fun p => C (picture p)) '' standardBall ↔ q ∈ picture '' standardBall := by
  refine ⟨fun ⟨p, hp, h⟩ => ⟨p, hp, hinj (core_subset_window (picture_mem_core hp)) hq h⟩,
    fun ⟨p, hp, h⟩ => ⟨p, hp, congrArg C h⟩⟩

omit [TopologicalSpace M] in
/-- The ball lies in the image of the core. -/
theorem image_ball_subset (C : EuclideanSpace ℝ (Fin 3) → M) :
    (fun p => C (picture p)) '' standardBall ⊆ C '' core := by
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨_, picture_mem_core hp, rfl⟩

omit [TopologicalSpace M] in
/-- Pieces reparametrised by increasing affine functions give lines which run along. -/
theorem runsAlong_of_affine {U : Set M} {b : Fin n → ℝ × ℝ → M} {b' : Fin n' → ℝ × ℝ → M}
    (h : ∀ i t, b i (t, 0) ∉ U → ∃ (j : Fin n') (a v : ℝ), 0 < v ∧
      ∀ᶠ u in 𝓝 t, b' j (a + v * u, 0) = b i (u, 0)) :
    Homfly.RunsAlong U b b' := by
  intro i t ht
  obtain ⟨j, a, v, hv, hev⟩ := h i t ht
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨j, ε, fun u => a + v * u, hε, fun x _ y _ hxy => by simp only; nlinarith,
    fun u hu => hball ?_⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hu.1], by linarith [hu.2]⟩

variable [IsManifold I ∞ M] {o : Manifold.Orientation I M}

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- A point of a sheared window of the first crossing is in the ball exactly when it is near the
crossing. -/
theorem shearedPoint_mem_ball_iff (hinj : InjOn C window) (he : |e| = 1) (w : Fin 2) {T s : ℝ}
    (hT : |T| ≤ radius) (hs : |s| ≤ 1) :
    C (shearedPoint 1 e 1 w (T, s)) ∈ (fun p => C (picture p)) '' standardBall ↔ |T| ≤ 3 := by
  rw [mem_image_ball_iff hinj (shearedPoint_mem_window abs_one he ⟨zero_le_one, le_rfl⟩ w hT hs)]
  refine ⟨fun ⟨p, hp', h⟩ => abs_le_three_of_shearedPoint_eq_picture he w hs hp' h.symm,
    fun h => ?_⟩
  obtain ⟨p, hp', h'⟩ := shearedPoint_eq_picture he w h hs
  exact ⟨p, hp'.2, h'.symm⟩

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- Once sheared, the first crossing meets the ball in the standard crossing. -/
theorem bandSet_sheared_inter
    (hinj : InjOn C window) (he : |e| = 1)
    (hper : ∀ i s t, bp i (s + 1, t) = bp i (s, t))
    (hWp : IsWindowed C (crossingPoint 1 e) bp idx pos speed)
    (hclear : ∀ k t, t ∉ windowSet idx pos speed k → ∀ s, |s| ≤ 1 → bp k (t, s) ∉ C '' core) :
    bandSet (sheared C 1 e bp idx pos speed 1) ∩ (fun p => C (picture p)) '' standardBall =
      (fun p => C (picture p)) '' (crossingTangle ∩ standardBall) := by
  have hout : ∀ k t, t ∉ windowSet idx pos speed k → ∀ s, |s| ≤ 1 →
      bp k (t, s) ∉ (fun p => C (picture p)) '' standardBall :=
    fun k t ht s hs h => hclear k t ht s hs (image_ball_subset C h)
  have hwin : ∀ w (m : ℤ) T s, |T| ≤ radius + 1 →
      sheared C 1 e bp idx pos speed 1 (idx w) (pos w + speed w * T + m, s) =
        C (shearedPoint 1 e 1 w (T, s)) :=
    fun w m T s hT => sheared_eq hWp hper abs_one he hinj 1 w m hT s
  have hball := fun (w : Fin 2) (T s : ℝ) => shearedPoint_mem_ball_iff (C := C) hinj he w (T := T)
    (s := s)
  ext x
  constructor
  · rintro ⟨⟨k, t, s, hs, rfl⟩, hx⟩
    by_cases h : t ∈ windowSet idx pos speed k
    · obtain ⟨⟨w, m, T⟩, hi, hT, h⟩ := h
      simp only at hi hT h
      subst hi h
      rw [hwin w m T s (by linarith)] at hx ⊢
      obtain ⟨p, hp', h⟩ := shearedPoint_eq_picture he w ((hball w T s hT.le hs).1 hx) hs
      exact ⟨p, hp', congrArg C h.symm⟩
    · rw [sheared_of_notMem h] at hx
      exact absurd hx (hout k t h s hs)
  · rintro ⟨p, ⟨hpt, hpb⟩, rfl⟩
    refine ⟨?_, p, hpb, rfl⟩
    rcases hpt with ⟨hp1, hp2⟩ | ⟨hp0, hp2⟩
    · have hr : |p 0| ≤ radius + 1 := by linarith [hpb 0, six_le_radius]
      refine ⟨idx 0, pos 0 + speed 0 * p 0 + ((0 : ℤ) : ℝ), -e * (4 * p 1), ?_, ?_⟩
      · rw [abs_mul, abs_neg, he, one_mul, abs_mul, abs_of_pos (four_pos : (0 : ℝ) < 4)]
        linarith
      · rw [hwin 0 0 _ _ hr, picture_overStrip he (hpb 0)]
        congr 2
        ext k
        fin_cases k <;> simp [overStrip, hp2]
    · have hr : |p 1| ≤ radius + 1 := by linarith [hpb 1, six_le_radius]
      refine ⟨idx 1, pos 1 + speed 1 * p 1 + ((0 : ℤ) : ℝ), e * (4 * p 0), ?_, ?_⟩
      · rw [abs_mul, he, one_mul, abs_mul, abs_of_pos (four_pos : (0 : ℝ) < 4)]
        linarith
      · rw [hwin 1 0 _ _ hr, picture_underStrip he (hpb 1)]
        congr 2
        ext k
        fin_cases k <;> simp [underStrip, hp2]

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- Once sheared, two crossings which agree outside the windows agree outside the ball. -/
theorem sheared_eq_of_notMem_ball
    (hinj : InjOn C window) (he : |e| = 1)
    (hper : ∀ i s t, bp i (s + 1, t) = bp i (s, t))
    (hper' : ∀ i s t, bm i (s + 1, t) = bm i (s, t))
    (hWp : IsWindowed C (crossingPoint 1 e) bp idx pos speed)
    (hWm : IsWindowed C (crossingPoint (-1) e) bm idx pos speed)
    (hoff : ∀ k t, t ∉ windowSet idx pos speed k → ∀ s, |s| ≤ 1 → bm k (t, s) = bp k (t, s)) :
    ∀ k t s, |s| ≤ 1 →
      sheared C 1 e bp idx pos speed 1 k (t, s) ∉ (fun p => C (picture p)) '' standardBall →
      sheared C (-1) e bm idx pos speed 1 k (t, s) = sheared C 1 e bp idx pos speed 1 k (t, s) := by
  have hwin : ∀ w (m : ℤ) T s, |T| ≤ radius + 1 →
      sheared C 1 e bp idx pos speed 1 (idx w) (pos w + speed w * T + m, s) =
        C (shearedPoint 1 e 1 w (T, s)) :=
    fun w m T s hT => sheared_eq hWp hper abs_one he hinj 1 w m hT s
  have hball := fun (w : Fin 2) (T s : ℝ) => shearedPoint_mem_ball_iff (C := C) hinj he w (T := T)
    (s := s)
  have h1' : |(-1 : ℝ)| = 1 := by simp
  intro k t s hs hx
  by_cases h : t ∈ windowSet idx pos speed k
  · obtain ⟨⟨w, m, T⟩, hi, hT, h⟩ := h
    simp only at hi hT h
    subst hi h
    rw [hwin w m T s (by linarith)] at hx ⊢
    rw [sheared_eq hWm hper' h1' he hinj 1 w m (by linarith)]
    have hT3 : 1 ≤ |T| := by
      have := (not_congr (hball w T s hT.le hs)).1 hx
      linarith [not_le.1 this]
    simp [shearedPoint, hill_of_one_le hT3]
  · rw [sheared_of_notMem h, sheared_of_notMem h]
    exact hoff k t h s hs

/-- **The skein triple of a window.**  With the cross-sections sheared, the two crossings and
the smoothing form a skein triple. -/
theorem isFramedSkeinTriple_sheared
    (hC : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ C)
    (ho : (Manifold.Orientation.euclidean 3).Preserves o C) (hinj : InjOn C window)
    (he : |e| = 1) (hp : IsBandFamily I bp) (hm : IsBandFamily I bm) (hz : IsBandFamily I bz)
    (hWp : IsWindowed C (crossingPoint 1 e) bp idx pos speed)
    (hWm : IsWindowed C (crossingPoint (-1) e) bm idx pos speed)
    (hWz : IsWindowed C (smoothingPoint e) bz idx' pos' speed')
    (hoff : ∀ k t, t ∉ windowSet idx pos speed k → ∀ s, |s| ≤ 1 → bm k (t, s) = bp k (t, s))
    (hclear : ∀ k t, t ∉ windowSet idx pos speed k → ∀ s, |s| ≤ 1 → bp k (t, s) ∉ C '' core)
    (hto : ∀ k t, t ∉ windowSet idx' pos' speed' k → ∃ (i : Fin n) (a v : ℝ), 0 < v ∧
      a + v * t ∉ windowSet idx pos speed i ∧
      ∀ᶠ u in 𝓝 t, ∀ s, |s| ≤ 1 → bz k (u, s) = bp i (a + v * u, s))
    (hfrom : ∀ i t, t ∉ windowSet idx pos speed i → ∃ (k : Fin n') (a v : ℝ), 0 < v ∧
      a + v * t ∉ windowSet idx' pos' speed' k ∧
      ∀ᶠ u in 𝓝 t, ∀ s, |s| ≤ 1 → bp i (u, s) = bz k (a + v * u, s)) :
    Homfly.IsFramedSkeinTriple o (sheared C 1 e bp idx pos speed 1)
      (sheared C (-1) e bm idx pos speed 1) bz := by
  have hu : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h1 : |(1 : ℝ)| = 1 := abs_one
  have h1' : |(-1 : ℝ)| = 1 := by simp
  have h00 : |(0 : ℝ)| ≤ 1 := by simp
  have hclear' : ∀ k t, t ∉ windowSet idx pos speed k → ∀ s, |s| ≤ 1 →
      bm k (t, s) ∉ C '' core := fun k t ht s hs => by
    rw [hoff k t ht s hs]
    exact hclear k t ht s hs
  -- a point of the first family outside the windows is not in the ball
  have hout : ∀ k t, t ∉ windowSet idx pos speed k → ∀ s, |s| ≤ 1 →
      bp k (t, s) ∉ (fun p => C (picture p)) '' standardBall :=
    fun k t ht s hs h => hclear k t ht s hs (image_ball_subset C h)
  -- the sheared windows of the first crossing
  have hwin : ∀ w (m : ℤ) T s, |T| ≤ radius + 1 →
      sheared C 1 e bp idx pos speed 1 (idx w) (pos w + speed w * T + m, s) =
        C (shearedPoint 1 e 1 w (T, s)) :=
    fun w m T s hT => sheared_eq hWp hp.2.1 h1 he hinj 1 w m hT s
  have hball : ∀ w T s, |T| ≤ radius → |s| ≤ 1 →
      (C (shearedPoint 1 e 1 w (T, s)) ∈ (fun p => C (picture p)) '' standardBall ↔ |T| ≤ 3) := by
    intro w T s hT hs
    rw [mem_image_ball_iff hinj (shearedPoint_mem_window h1 he hu w hT hs)]
    refine ⟨fun ⟨p, hp', h⟩ => abs_le_three_of_shearedPoint_eq_picture he w hs hp' h.symm,
      fun h => ?_⟩
    obtain ⟨p, hp', h'⟩ := shearedPoint_eq_picture he w h hs
    exact ⟨p, hp'.2, h'.symm⟩
  refine ⟨fun p => C (picture p),
    isOrientedBall_picture hC ho (hinj.mono core_subset_window),
    isBandFamily_sheared hp hWp h1 he hC ho hinj hclear hu,
    isBandFamily_sheared hm hWm h1' he hC ho hinj hclear' hu, hz,
    ⟨idx 0, pos 0, speed 0, -e, hWp.speed_pos 0, by rwa [abs_neg], fun t ht s _ => ?_⟩,
    ⟨idx 1, pos 1, speed 1, e, hWp.speed_pos 1, he, fun t ht s _ => ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have ht' : |t| ≤ 3 := abs_le.2 ht
    have hr : |t| ≤ radius + 1 := by linarith [six_le_radius]
    rw [show pos 0 + speed 0 * t = pos 0 + speed 0 * t + ((0 : ℤ) : ℝ) by simp, hwin 0 0 t _ hr,
      sheared_eq hWm hm.2.1 h1' he hinj 1 0 0 hr, picture_overStrip he ht',
      picture_oppositeUnderStrip he ht']
    exact ⟨rfl, rfl⟩
  · have ht' : |t| ≤ 3 := abs_le.2 ht
    have hr : |t| ≤ radius + 1 := by linarith [six_le_radius]
    rw [show pos 1 + speed 1 * t = pos 1 + speed 1 * t + ((0 : ℤ) : ℝ) by simp, hwin 1 0 t _ hr,
      sheared_eq hWm hm.2.1 h1' he hinj 1 1 0 hr, picture_underStrip he ht',
      picture_oppositeOverStrip he ht']
    exact ⟨rfl, rfl⟩
  · exact bandSet_sheared_inter hinj he hp.2.1 hWp hclear
  · exact sheared_eq_of_notMem_ball hinj he hp.2.1 hm.2.1 hWp hWm hoff
  · -- the smoothing in the ball
    ext x
    constructor
    · rintro ⟨⟨k, t, s, hs, rfl⟩, hx⟩
      by_cases h : t ∈ windowSet idx' pos' speed' k
      · obtain ⟨⟨w, m, θ⟩, hi, hθ, h⟩ := h
        simp only at hi hθ h
        subst hi h
        rw [hWz.eq_add_int hz.2.1 w m (by linarith) s] at hx ⊢
        obtain ⟨p, hp', h⟩ :=
          (mem_image_ball_iff hinj (smoothingPoint_mem_window he w hθ.le hs)).1 hx
        exact ⟨p, ⟨mem_zeroSmoothing_of_eq_picture he w hs h.symm, hp'⟩, congrArg C h⟩
      · obtain ⟨i, a, v, -, hav, hev⟩ := hto k t h
        rw [hev.self_of_nhds s hs] at hx
        exact absurd hx (hout i _ hav s hs)
    · rintro ⟨p, ⟨hpz, hpb⟩, rfl⟩
      refine ⟨?_, p, hpb, rfl⟩
      obtain ⟨w, s, hs, h⟩ := exists_smoothingPoint_of_mem he hpz
      refine ⟨idx' w, pos' w + speed' w * (p 0 + p 1), s, hs, ?_⟩
      rw [hWz.eq w _ s ((abs_add_le _ _).trans (by linarith [hpb 0, hpb 1, six_le_radius])), h]
  · -- the same points outside the ball
    ext x
    constructor
    · rintro ⟨⟨k, t, s, hs, rfl⟩, hx⟩
      refine ⟨?_, hx⟩
      by_cases h : t ∈ windowSet idx' pos' speed' k
      · obtain ⟨⟨w, m, θ⟩, hi, hθ, h⟩ := h
        simp only at hi hθ h
        subst hi h
        rw [hWz.eq_add_int hz.2.1 w m (by linarith) s] at hx ⊢
        have hθ' : 3 / 2 < |θ| := by
          refine not_le.1 fun hle => hx ?_
          exact (mem_image_ball_iff hinj (smoothingPoint_mem_window he w hθ.le hs)).2
            (smoothingPoint_mem_picture he w hle hs)
        obtain ⟨w', hw'⟩ := exists_crossing_branch 1 e w hθ'
        obtain ⟨T, hT, hTθ⟩ := exists_shearTime_eq he w' (θ := θ) hs
        have hTle : |T| ≤ radius + 1 := by
          linarith [abs_sub_abs_le_abs_sub T θ]
        have hT1 : 1 ≤ |T| := by
          linarith [abs_sub_abs_le_abs_sub θ T, abs_sub_comm θ T]
        refine ⟨idx w', pos w' + speed w' * T + ((0 : ℤ) : ℝ), s, hs, ?_⟩
        rw [hwin w' 0 T s hTle, hw'.self_of_nhds s, shearedPoint, crossingPoint, hTθ,
          hill_of_one_le hT1, hill_of_one_le (by linarith : (1 : ℝ) ≤ |θ|)]
      · obtain ⟨i, a, v, -, hav, hev⟩ := hto k t h
        exact ⟨i, a + v * t, s, hs, by rw [sheared_of_notMem hav, hev.self_of_nhds s hs]⟩
    · rintro ⟨⟨k, t, s, hs, rfl⟩, hx⟩
      refine ⟨?_, hx⟩
      by_cases h : t ∈ windowSet idx pos speed k
      · obtain ⟨⟨w, m, T⟩, hi, hT, h⟩ := h
        simp only at hi hT h
        subst hi h
        rw [hwin w m T s (by linarith)] at hx ⊢
        have hT3 : 3 < |T| := not_le.1 ((not_congr (hball w T s hT.le hs)).1 hx)
        have hd := abs_shearTime_sub_le he hu w (p := (T, s)) hs
        have hS : 3 / 2 < |shearTime e 1 w (T, s)| := by
          linarith [abs_sub_abs_le_abs_sub T (shearTime e 1 w (T, s)),
            abs_sub_comm T (shearTime e 1 w (T, s))]
        obtain ⟨w', hw'⟩ := exists_smoothing_branch 1 e w hS
        refine ⟨idx' w', pos' w' + speed' w' * shearTime e 1 w (T, s), s, hs, ?_⟩
        rw [hWz.eq w' _ s (by
          linarith [abs_sub_abs_le_abs_sub (shearTime e 1 w (T, s)) T]), ← hw'.self_of_nhds s,
          shearedPoint, crossingPoint, hill_of_one_le (by linarith : (1 : ℝ) ≤ |T|),
          hill_of_one_le (by linarith : (1 : ℝ) ≤ |shearTime e 1 w (T, s)|)]
      · obtain ⟨j, a, v, -, -, hev⟩ := hfrom k t h
        exact ⟨j, a + v * t, s, hs, by rw [sheared_of_notMem h, hev.self_of_nhds s hs]⟩
  · -- the centre lines of the crossing
    refine runsAlong_of_affine fun i t hx => ?_
    simp only [sheared_center hWp hp.2.1 h1 he hinj] at hx ⊢
    by_cases h : t ∈ windowSet idx pos speed i
    · obtain ⟨⟨w, m, T⟩, hi, hT, h⟩ := h
      simp only at hi hT h
      subst hi h
      have hT3 : 3 / 2 < |T| := by
        refine not_le.1 fun hle => hx ?_
        rw [← sheared_center hWp hp.2.1 h1 he hinj 1, hwin w m T 0 (by linarith)]
        exact (hball w T 0 hT.le h00).2 (by linarith)
      obtain ⟨w', hw'⟩ := exists_smoothing_branch 1 e w hT3
      have hv := hWp.speed_pos w
      have hv' := hWz.speed_pos w'
      refine ⟨idx' w', pos' w' - speed' w' / speed w * (pos w + m), speed' w' / speed w,
        div_pos hv' hv, ?_⟩
      have hc : Tendsto (fun u => (u - pos w - m) / speed w)
          (𝓝 (pos w + speed w * T + m)) (𝓝 T) := by
        have hc : Continuous fun u : ℝ => (u - pos w - m) / speed w := by fun_prop
        convert hc.tendsto (pos w + speed w * T + m) using 2
        field_simp
        ring
      filter_upwards [hc.eventually hw', hc.eventually (continuous_abs.continuousAt.eventually_lt
        continuousAt_const (show |T| < radius + 1 by linarith))] with u hu hr
      rw [show pos' w' - speed' w' / speed w * (pos w + m) + speed' w' / speed w * u =
          pos' w' + speed' w' * ((u - pos w - m) / speed w) by field_simp; ring,
        hWz.eq w' _ 0 (le_of_lt hr), ← hu 0, ← hWp.eq_add_int hp.2.1 w m (le_of_lt hr) 0]
      congr 2
      field_simp
      ring
    · obtain ⟨j, a, v, hv, -, hev⟩ := hfrom i t h
      exact ⟨j, a, v, hv, hev.mono fun u hu => (hu 0 h00).symm⟩
  · -- the centre lines of the smoothing
    refine runsAlong_of_affine fun k t hx => ?_
    simp only [sheared_center hWp hp.2.1 h1 he hinj]
    by_cases h : t ∈ windowSet idx' pos' speed' k
    · obtain ⟨⟨w, m, θ⟩, hi, hθ, h⟩ := h
      simp only at hi hθ h
      subst hi h
      have hθ' : 3 / 2 < |θ| := by
        refine not_le.1 fun hle => hx ?_
        rw [hWz.eq_add_int hz.2.1 w m (by linarith) 0]
        exact (mem_image_ball_iff hinj (smoothingPoint_mem_window he w hθ.le h00)).2
          (smoothingPoint_mem_picture he w hle h00)
      obtain ⟨w', hw'⟩ := exists_crossing_branch 1 e w hθ'
      have hv := hWz.speed_pos w
      have hv' := hWp.speed_pos w'
      refine ⟨idx w', pos w' - speed w' / speed' w * (pos' w + m), speed w' / speed' w,
        div_pos hv' hv, ?_⟩
      have hc : Tendsto (fun u => (u - pos' w - m) / speed' w)
          (𝓝 (pos' w + speed' w * θ + m)) (𝓝 θ) := by
        have hc : Continuous fun u : ℝ => (u - pos' w - m) / speed' w := by fun_prop
        convert hc.tendsto (pos' w + speed' w * θ + m) using 2
        field_simp
        ring
      filter_upwards [hc.eventually hw', hc.eventually (continuous_abs.continuousAt.eventually_lt
        continuousAt_const (show |θ| < radius + 1 by linarith))] with u hu hr
      rw [show pos w' - speed w' / speed' w * (pos' w + m) + speed w' / speed' w * u =
          pos w' + speed w' * ((u - pos' w - m) / speed' w) by field_simp; ring,
        hWp.eq w' _ 0 (le_of_lt hr), ← hu 0, ← hWz.eq_add_int hz.2.1 w m (le_of_lt hr) 0]
      congr 2
      field_simp
      ring
    · obtain ⟨i, a, v, hv, -, hev⟩ := hto k t h
      exact ⟨i, a, v, hv, hev.mono fun u hu => (hu 0 h00).symm⟩

/-- **The crossing relation of a window.**  If `bp` and `bm` follow the crossings with `ζ = 1` and
`ζ = -1` in two windows and agree outside them, outside the core of the chart, and `bz` follows
the smoothing in its windows and elsewhere runs along the same pieces, then
`[bp] - [bm] = z [bz]`. -/
theorem mk_sub_mk_eq_smul {R : Type*} [CommRing R] {a z δ : R}
    (hC : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ C)
    (ho : (Manifold.Orientation.euclidean 3).Preserves o C) (hinj : InjOn C window)
    (he : |e| = 1) (hp : IsBandFamily I bp) (hm : IsBandFamily I bm) (hz : IsBandFamily I bz)
    (hWp : IsWindowed C (crossingPoint 1 e) bp idx pos speed)
    (hWm : IsWindowed C (crossingPoint (-1) e) bm idx pos speed)
    (hWz : IsWindowed C (smoothingPoint e) bz idx' pos' speed')
    (hoff : ∀ k t, t ∉ windowSet idx pos speed k → ∀ s, |s| ≤ 1 → bm k (t, s) = bp k (t, s))
    (hclear : ∀ k t, t ∉ windowSet idx pos speed k → ∀ s, |s| ≤ 1 → bp k (t, s) ∉ C '' core)
    (hto : ∀ k t, t ∉ windowSet idx' pos' speed' k → ∃ (i : Fin n) (a v : ℝ), 0 < v ∧
      a + v * t ∉ windowSet idx pos speed i ∧
      ∀ᶠ u in 𝓝 t, ∀ s, |s| ≤ 1 → bz k (u, s) = bp i (a + v * u, s))
    (hfrom : ∀ i t, t ∉ windowSet idx pos speed i → ∃ (k : Fin n') (a v : ℝ), 0 < v ∧
      a + v * t ∉ windowSet idx' pos' speed' k ∧
      ∀ᶠ u in 𝓝 t, ∀ s, |s| ≤ 1 → bp i (u, s) = bz k (a + v * u, s)) :
    Homfly.FramedSkein.mk o a z δ bp hp - Homfly.FramedSkein.mk o a z δ bm hm =
      z • Homfly.FramedSkein.mk o a z δ bz hz := by
  have hu : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hclear' : ∀ k t, t ∉ windowSet idx pos speed k → ∀ s, |s| ≤ 1 →
      bm k (t, s) ∉ C '' core := fun k t ht s hs => by
    rw [hoff k t ht s hs]
    exact hclear k t ht s hs
  have h1' : |(-1 : ℝ)| = 1 := by simp
  have hp' := isBandFamily_sheared hp hWp abs_one he hC ho hinj hclear hu
  have hm' := isBandFamily_sheared hm hWm h1' he hC ho hinj hclear' hu
  rw [← Homfly.FramedSkein.mk_congr o a z δ (mk_sheared hp hWp abs_one he hC ho hinj hclear hp'),
    ← Homfly.FramedSkein.mk_congr o a z δ (mk_sheared hm hWm h1' he hC ho hinj hclear' hm')]
  exact Homfly.FramedSkein.mk_triple hp' hm' hz
    (isFramedSkeinTriple_sheared hC ho hinj he hp hm hz hWp hWm hWz hoff hclear hto hfrom)

end SkeinStructure.CrossingWindow
