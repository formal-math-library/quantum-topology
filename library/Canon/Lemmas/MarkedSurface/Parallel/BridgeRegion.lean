/-
The bridge between two strip ends in the plane: the region.
-/
import Canon.Lemmas.MarkedSurface.Parallel.Strip
import Canon.Lemmas.Jordan.Access
import Canon.Lemmas.Jordan.Annulus

/-!
# The cell between two strip ends in the plane

Let `ψ₀` and `ψ₂` be two disjoint strips in the plane (`MarkedSurface.IsPlaneStrip`), the second
further to the right along the real axis.  Between the right end of `ψ₀` and the left end of `ψ₂`
there is a Jordan cell, inside any given neighbourhood of the segment of the axis between the two
ends, of which that segment is a crosscut, and which meets the two strips, once they are made
thin enough, exactly in their end edges (`MarkedSurface.exists_bridge_region`).

The boundary of the cell consists of the two end edges, followed from the axis up and down to
their first points at the heights `κ` and `-κ`, and of the two horizontal segments between these
points.  That the segment of the axis lies inside this curve is seen at its left end `p`: the
inside of the curve accumulates at `p`, the points of the first strip near `p` are outside, and
the complement of the strip is locally connected at `p`.
-/

open Set Metric Jordan

namespace MarkedSurface

/-! ### First point at a level -/

/-- A continuous function on `[0, b]` that starts at `0` and ends above the level `κ > 0`
reaches that level for a first time. -/
theorem exists_first_level {g : ℝ → ℝ} {b κ : ℝ} (hb : 0 < b) (hg : ContinuousOn g (Icc 0 b))
    (h0 : g 0 = 0) (hκ : 0 < κ) (hκb : κ < g b) :
    ∃ y ∈ Ioc 0 b, g y = κ ∧ ∀ y' ∈ Ico 0 y, g y' < κ := by
  have hS : IsClosed (Icc 0 b ∩ g ⁻¹' {κ}) :=
    hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hne : (Icc 0 b ∩ g ⁻¹' {κ}).Nonempty := by
    have hmem : κ ∈ Icc (g 0) (g b) := ⟨by rw [h0]; exact hκ.le, hκb.le⟩
    obtain ⟨y, hy, hyκ⟩ := intermediate_value_Icc hb.le hg hmem
    exact ⟨y, hy, hyκ⟩
  have hbdd : BddBelow (Icc 0 b ∩ g ⁻¹' {κ}) := ⟨0, fun y hy => hy.1.1⟩
  have hmem := hS.csInf_mem hne hbdd
  set y := sInf (Icc 0 b ∩ g ⁻¹' {κ}) with hy
  have hyκ : g y = κ := hmem.2
  have hy0 : 0 < y := by
    rcases hmem.1.1.eq_or_lt with h | h
    · rw [← h, h0] at hyκ
      exact absurd hyκ hκ.ne
    · exact h
  refine ⟨y, ⟨hy0, hmem.1.2⟩, hyκ, fun y' hy' => ?_⟩
  by_contra hcon
  have hle : κ ≤ g y' := not_lt.1 hcon
  have hsub : Icc 0 y' ⊆ Icc 0 b := Icc_subset_Icc_right (hy'.2.le.trans hmem.1.2)
  have hmem' : κ ∈ Icc (g 0) (g y') := ⟨by rw [h0]; exact hκ.le, hle⟩
  obtain ⟨y'', hy'', hy''κ⟩ := intermediate_value_Icc hy'.1 (hg.mono hsub) hmem'
  have : y ≤ y'' := csInf_le hbdd ⟨hsub hy'', hy''κ⟩
  linarith [hy''.2, hy'.2]

/-! ### Half planes and the outside -/

/-- A connected set that misses the compact set `K` and contains the points `a + n u`, for a
vector `u ≠ 0` and all natural numbers `n`, lies in the outside of `K`. -/
theorem subset_outside_of_forall_add_mem {K V : Set ℂ} (hK : IsCompact K)
    (hV : IsPreconnected V) (hVK : Disjoint V K) {a u : ℂ} (hu : u ≠ 0)
    (h : ∀ n : ℕ, a + n * u ∈ V) : V ⊆ outside K := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨n, hn⟩ := exists_nat_gt ((R + ‖a‖) / ‖u‖)
  have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hgt : R < ‖a + n * u‖ := by
    have h1 : (n : ℝ) * ‖u‖ - ‖a‖ ≤ ‖a + n * u‖ := by
      have h2 : ‖(n : ℂ) * u‖ ≤ ‖a + n * u‖ + ‖a‖ := by
        have h3 := norm_sub_le (a + n * u) a
        rwa [add_sub_cancel_left] at h3
      rw [norm_mul, Complex.norm_natCast] at h2
      linarith
    have h4 : R + ‖a‖ < n * ‖u‖ := (div_lt_iff₀ hu').1 hn
    linarith
  have hmem : a + n * u ∈ outside K := by
    apply compl_closedBall_subset_outside hR
    simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]
    exact hgt
  exact subset_outside_of_isPreconnected hV hVK (h n) hmem

/-- The inside of a compact set that lies in a closed rectangle lies in that rectangle. -/
theorem inside_subset_rectangle {K : Set ℂ} (hK : IsCompact K) {a b c d : ℝ}
    (h : ∀ z ∈ K, a ≤ z.re ∧ z.re ≤ b ∧ c ≤ z.im ∧ z.im ≤ d) :
    ∀ z ∈ inside K, a ≤ z.re ∧ z.re ≤ b ∧ c ≤ z.im ∧ z.im ≤ d := by
  intro z hz
  have key : ∀ V : Set ℂ, Convex ℝ V → Disjoint V K → ∀ w u : ℂ, u ≠ 0 →
      (∀ n : ℕ, w + n * u ∈ V) → z ∉ V := fun V hV hVK w u hu hn hzV =>
    (disjoint_inside_outside K).le_bot
      ⟨hz, subset_outside_of_forall_add_mem hK hV.isPreconnected hVK hu hn hzV⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra hcon
    refine key {w | w.re < a} (convex_halfSpace_re_lt a) ?_ ((a - 1 : ℝ) : ℂ) (-1) (by norm_num)
      (fun n => ?_) (not_le.1 hcon)
    · exact disjoint_left.2 fun w hw hwK => absurd (h w hwK).1 (not_le.2 hw)
    · have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      simp only [mem_ofPred_eq, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.natCast_re, Complex.neg_re, Complex.one_re, Complex.natCast_im, Complex.neg_im,
        Complex.one_im]
      linarith
  · by_contra hcon
    refine key {w | b < w.re} (convex_halfSpace_re_gt b) ?_ ((b + 1 : ℝ) : ℂ) 1 one_ne_zero
      (fun n => ?_) (not_le.1 hcon)
    · exact disjoint_left.2 fun w hw hwK => absurd (h w hwK).2.1 (not_le.2 hw)
    · have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      simp only [mem_ofPred_eq, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.natCast_re, Complex.one_re, Complex.natCast_im, Complex.one_im]
      linarith
  · by_contra hcon
    refine key {w | w.im < c} (convex_halfSpace_im_lt c) ?_ (((c - 1 : ℝ) : ℂ) * Complex.I)
      (-Complex.I) (by simp) (fun n => ?_) (not_le.1 hcon)
    · exact disjoint_left.2 fun w hw hwK => absurd (h w hwK).2.2.1 (not_le.2 hw)
    · have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      simp only [mem_ofPred_eq, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, Complex.ofReal_im, Complex.I_re, Complex.natCast_re, Complex.neg_im,
        Complex.natCast_im, Complex.neg_re]
      linarith
  · by_contra hcon
    refine key {w | d < w.im} (convex_halfSpace_im_gt d) ?_ (((d + 1 : ℝ) : ℂ) * Complex.I)
      Complex.I Complex.I_ne_zero (fun n => ?_) (not_le.1 hcon)
    · exact disjoint_left.2 fun w hw hwK => absurd (h w hwK).2.2.2 (not_le.2 hw)
    · have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      simp only [mem_ofPred_eq, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, Complex.ofReal_im, Complex.I_re, Complex.natCast_re, Complex.natCast_im]
      linarith

/-! ### The inside of a curve near a point of a second curve -/

/-- Let `p` be a common point of a Jordan curve `J` and of the Jordan curve `range γ`, and let
`D` be a set whose complement lies outside `range γ`.  If near `p` the curve `J` runs on
`range γ` and the points of `D` are not inside `J`, then all the points near `p` that are not in
`D` are inside `J`: the inside of `J` accumulates at `p`, and the outside of `range γ` is locally
connected at `p`. -/
theorem exists_forall_mem_inside_of_notMem {J D : Set ℂ} {γ : Circle → ℂ}
    (hJ : IsJordanCurve J) (hγ : Continuous γ) (hinj : Function.Injective γ) {p : ℂ}
    (hpJ : p ∈ J) (hpγ : p ∈ range γ) (hD : Dᶜ ⊆ outside (range γ)) {ε : ℝ} (hε : 0 < ε)
    (hJε : J ∩ ball p ε ⊆ range γ) (hDε : Disjoint (D ∩ ball p ε) (inside J)) :
    ∃ δ > 0, ∀ s ∈ ball p δ, s ∉ D → s ∈ inside J := by
  obtain ⟨δ, hδ, hulc⟩ := exists_forall_mem_connectedComponentIn_outside_inter_ball hγ hinj hpγ hε
  refine ⟨min δ ε, lt_min hδ hε, fun s hs hsD => ?_⟩
  have hsδ : s ∈ ball p δ := ball_subset_ball (min_le_left _ _) hs
  -- a point of the inside of `J` near `p`
  have hpcl : p ∈ closure (inside J) := by
    have h1 : p ∈ frontier (inside J) := by rw [hJ.frontier_inside]; exact hpJ
    exact frontier_subset_closure h1
  obtain ⟨w, hw, hwJ⟩ := mem_closure_iff.1 hpcl (ball p (min δ ε)) isOpen_ball
    (mem_ball_self (lt_min hδ hε))
  have hwD : w ∉ D := fun h =>
    hDε.le_bot ⟨⟨h, ball_subset_ball (min_le_right _ _) hw⟩, hwJ⟩
  have hwδ : w ∈ ball p δ := ball_subset_ball (min_le_left _ _) hw
  have hconn := hulc w ⟨hD hwD, hwδ⟩ s ⟨hD hsD, hsδ⟩
  -- the component joining `w` to `s` misses `J`
  have hdisj : Disjoint (connectedComponentIn (outside (range γ) ∩ ball p ε) w) J := by
    rw [disjoint_left]
    intro z hz hzJ
    have hz' := connectedComponentIn_subset _ _ hz
    exact (disjoint_outside (range γ)).le_bot ⟨hz'.1, hJε ⟨hzJ, hz'.2⟩⟩
  have hwmem : w ∈ connectedComponentIn (outside (range γ) ∩ ball p ε) w :=
    mem_connectedComponentIn ⟨hD hwD, ball_subset_ball (min_le_right _ _) hw⟩
  exact subset_inside_of_isPreconnected isPreconnected_connectedComponentIn hdisj hwmem hwJ hconn

/-! ### The boundary curve of a strip -/

/-- The boundary of a strip in the plane contains a Jordan curve through its two end edges, and
the complement of the strip lies outside that curve. -/
theorem exists_boundary_curve {ψ : ℝ × ℝ → ℂ} (hc : ContinuousOn ψ (Icc 0 1 ×ˢ Icc (-1) 1))
    (hi : InjOn ψ (Icc 0 1 ×ˢ Icc (-1) 1)) :
    ∃ γ : Circle → ℂ, Continuous γ ∧ Function.Injective γ ∧
      (∀ y ∈ Icc (-1 : ℝ) 1, ψ (0, y) ∈ range γ ∧ ψ (1, y) ∈ range γ) ∧
      (ψ '' (Icc 0 1 ×ˢ Icc (-1) 1))ᶜ ⊆ outside (range γ) := by
  obtain ⟨γ₀, hγ₀, hinj₀, hrange⟩ := isJordanCurve_frontier_unitSquare
  have hmem : ∀ ζ, γ₀ ζ ∈ unitSquare := fun ζ => by
    have h1 : γ₀ ζ ∈ frontier unitSquare := hrange ▸ mem_range_self ζ
    rw [frontier_unitSquare] at h1
    exact h1.1
  set φ : ℂ → ℝ × ℝ := fun w => (w.re, 2 * w.im - 1) with hφ
  have hφc : Continuous φ := by fun_prop
  have hφmaps : ∀ ζ, φ (γ₀ ζ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun ζ => by
    obtain ⟨h1, h2, h3, h4⟩ := hmem ζ
    exact ⟨⟨h1, h2⟩, ⟨by simp only [hφ]; linarith, by simp only [hφ]; linarith⟩⟩
  have hφinj : Function.Injective φ := fun w w' h => by
    have h1 : w.re = w'.re := congrArg Prod.fst h
    have h2 : 2 * w.im - 1 = 2 * w'.im - 1 := congrArg Prod.snd h
    exact Complex.ext h1 (by linarith)
  have hrangeγ : range (fun ζ => ψ (φ (γ₀ ζ))) ⊆ ψ '' (Icc 0 1 ×ˢ Icc (-1) 1) := by
    rintro _ ⟨ζ, rfl⟩
    exact mem_image_of_mem ψ (hφmaps ζ)
  have hedge : ∀ t y : ℝ, (t = 0 ∨ t = 1) → y ∈ Icc (-1 : ℝ) 1 →
      ψ (t, y) ∈ range (fun ζ => ψ (φ (γ₀ ζ))) := by
    intro t y ht hy
    have hw : (⟨t, (y + 1) / 2⟩ : ℂ) ∈ frontier unitSquare := by
      rw [frontier_unitSquare]
      refine ⟨⟨?_, ?_, ?_, ?_⟩, Or.inr (ht.imp id Or.inl)⟩
      · rcases ht with rfl | rfl <;> norm_num
      · rcases ht with rfl | rfl <;> norm_num
      · change 0 ≤ (y + 1) / 2
        linarith [hy.1]
      · change (y + 1) / 2 ≤ 1
        linarith [hy.2]
    rw [← hrange] at hw
    obtain ⟨ζ, hζ⟩ := hw
    refine ⟨ζ, ?_⟩
    change ψ (φ (γ₀ ζ)) = ψ (t, y)
    rw [hζ]
    congr 1
    simp only [hφ]
    ext
    · rfl
    · change 2 * ((y + 1) / 2) - 1 = y
      ring
  refine ⟨fun ζ => ψ (φ (γ₀ ζ)), hc.comp_continuous (hφc.comp hγ₀) hφmaps, fun ζ ζ' h => ?_,
    fun y hy => ⟨hedge 0 y (Or.inl rfl) hy, hedge 1 y (Or.inr rfl) hy⟩, ?_⟩
  · exact hinj₀ (hφinj (hi (hφmaps ζ) (hφmaps ζ') h))
  · -- the complement of the strip is connected and unbounded
    have hcomp : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
    have hconv : Convex ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
      (convex_Icc 0 1).prod (convex_Icc (-1) 1)
    have hlog : IsLogTrivial (ψ '' (Icc 0 1 ×ˢ Icc (-1) 1)) :=
      isLogTrivial_image hcomp hconv hc hi
    have himg : IsCompact (ψ '' (Icc 0 1 ×ˢ Icc (-1) 1)) := hcomp.image_of_continuousOn hc
    have hpre := hlog.isPreconnected_compl himg
    obtain ⟨R, hR⟩ := himg.isBounded.subset_closedBall 0
    obtain ⟨a, ha⟩ := nonempty_compl_closedBall (0 : ℂ) R
    have haout : a ∈ outside (range fun ζ => ψ (φ (γ₀ ζ))) :=
      compl_closedBall_subset_outside (hrangeγ.trans hR) ha
    exact subset_outside_of_isPreconnected hpre
      (disjoint_left.2 fun z hz hzγ => hz (hrangeγ hzγ)) (fun h => ha (hR h)) haout

/-! ### Thin strips stay near the axis -/

/-- A map that is continuous on the rectangle `[0, 1] × [-1, 1]` moves the points of a thin
enough rectangle round the axis `y = 0` by less than a given amount from the points of the axis
below them. -/
theorem exists_forall_dist_lt {ψ : ℝ × ℝ → ℂ} (hc : ContinuousOn ψ (Icc 0 1 ×ˢ Icc (-1) 1))
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ η ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (-η) η,
      dist (ψ (t, y)) (ψ (t, 0)) < κ := by
  have hcomp : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨ρ, hρ, h⟩ := Metric.uniformContinuousOn_iff.1
    (hcomp.uniformContinuousOn_of_continuous hc) κ hκ
  refine ⟨min (ρ / 2) 1, ⟨lt_min (by positivity) one_pos, min_le_right _ _⟩, fun t ht y hy => ?_⟩
  have hy1 : y ∈ Icc (-1 : ℝ) 1 :=
    ⟨by linarith [hy.1, min_le_right (ρ / 2) 1], by linarith [hy.2, min_le_right (ρ / 2) 1]⟩
  refine h (t, y) ⟨ht, hy1⟩ (t, 0) ⟨ht, by norm_num⟩ ?_
  rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero]
  have h1 : |y| ≤ ρ / 2 := abs_le.2
    ⟨by linarith [hy.1, min_le_left (ρ / 2) 1], by linarith [hy.2, min_le_left (ρ / 2) 1]⟩
  exact max_lt hρ (by linarith)

/-! ### One half of the boundary of the cell -/

/-- The upper (`ε = 1`) or lower (`ε = -1`) half of the boundary of the cell between two strip
ends: the end edge of `ψ₀` from the axis to its first point at the height `ε κ`, the horizontal
segment to the first point of the end edge of `ψ₂` at that height, and that end edge back to the
axis.  It is an arc between the two points on the axis. -/
theorem exists_half_boundary {ψ₀ ψ₂ : ℝ × ℝ → ℂ} (h₀ : IsPlaneStrip ψ₀) (h₂ : IsPlaneStrip ψ₂)
    (hlt : (ψ₀ (1, 0)).re < (ψ₂ (0, 0)).re)
    (hd : Disjoint (ψ₀ '' (Icc 0 1 ×ˢ Icc (-1) 1)) (ψ₂ '' (Icc 0 1 ×ˢ Icc (-1) 1)))
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {y₁ κ δ : ℝ} (hy₁ : 0 < y₁) (hy₁' : y₁ ≤ 1) (hκ : 0 < κ)
    (hκ₀ : κ < ε * (ψ₀ (1, ε * y₁)).im) (hκ₂ : κ < ε * (ψ₂ (0, ε * y₁)).im)
    (hδ₀ : ∀ y ∈ Icc (-y₁) y₁, |(ψ₀ (1, y)).re - (ψ₀ (1, 0)).re| ≤ δ)
    (hδ₂ : ∀ y ∈ Icc (-y₁) y₁, |(ψ₂ (0, y)).re - (ψ₂ (0, 0)).re| ≤ δ) :
    ∃ a₀ ∈ Ioc 0 y₁, ∃ a₂ ∈ Ioc 0 y₁, ∃ A : Set ℂ, IsArc A (ψ₀ (1, 0)) (ψ₂ (0, 0)) ∧
      (∀ z ∈ A, 0 ≤ ε * z.im ∧ ε * z.im ≤ κ) ∧
      (∀ z ∈ A, z.im = 0 → z = ψ₀ (1, 0) ∨ z = ψ₂ (0, 0)) ∧
      (∀ z ∈ A, (ψ₀ (1, 0)).re - δ ≤ z.re ∧ z.re ≤ (ψ₂ (0, 0)).re + δ) ∧
      (∀ y ∈ Icc 0 a₀, ψ₀ (1, ε * y) ∈ A) ∧ (∀ y ∈ Icc 0 a₂, ψ₂ (0, ε * y) ∈ A) ∧
      ∀ z ∈ A, z ∈ ψ₀ '' ({1} ×ˢ Icc (-1) 1) ∨ ε * z.im = κ ∨
        z ∈ ψ₂ '' ({0} ×ˢ Icc (-1) 1) := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hεabs : ∀ y : ℝ, |ε * y| = |y| := fun y => by
    rcases hε with rfl | rfl <;> simp
  have hεinj : ∀ y y' : ℝ, ε * y = ε * y' → y = y' := fun y y' h => by
    rcases hε with rfl | rfl
    · simpa using h
    · simpa using h
  have hmem : ∀ y ∈ Icc 0 y₁, ε * y ∈ Icc (-y₁) y₁ := fun y hy => by
    have := hεabs y
    rw [abs_of_nonneg hy.1] at this
    exact ⟨by linarith [neg_abs_le (ε * y), hy.2], by linarith [le_abs_self (ε * y), hy.2]⟩
  have hmem1 : ∀ y ∈ Icc 0 y₁, ε * y ∈ Icc (-1 : ℝ) 1 := fun y hy =>
    ⟨by linarith [(hmem y hy).1], by linarith [(hmem y hy).2]⟩
  -- the sign of the imaginary part along an end edge
  have hsign : ∀ ψ : ℝ × ℝ → ℂ, IsPlaneStrip ψ → ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc 0 y₁,
      (0 ≤ ε * (ψ (t, ε * y)).im) ∧ (ε * (ψ (t, ε * y)).im = 0 → y = 0) := by
    intro ψ hψ t ht y hy
    rcases hy.1.eq_or_lt with rfl | hpos
    · rw [mul_zero, hψ.im_eq_zero ht, mul_zero]
      exact ⟨le_rfl, fun _ => rfl⟩
    · rcases hε with rfl | rfl
      · have h1 : 0 < (ψ (t, 1 * y)).im :=
          (hψ.im_pos_iff t ht _ (hmem1 y hy)).2 (by linarith)
        exact ⟨by linarith, fun h => by linarith⟩
      · have h1 : (ψ (t, -1 * y)).im < 0 :=
          (hψ.im_neg_iff t ht _ (hmem1 y hy)).2 (by linarith)
        exact ⟨by linarith, fun h => by linarith⟩
  -- the two half edges
  have hedge : ∀ (ψ : ℝ × ℝ → ℂ) (t : ℝ), IsPlaneStrip ψ → t ∈ Icc (0 : ℝ) 1 →
      κ < ε * (ψ (t, ε * y₁)).im →
      ∃ a ∈ Ioc 0 y₁, ε * (ψ (t, ε * a)).im = κ ∧ (∀ y ∈ Ico 0 a, ε * (ψ (t, ε * y)).im < κ) ∧
        IsArc ((fun y : ℝ => ψ (t, ε * y)) '' Icc 0 a) (ψ (t, 0)) (ψ (t, ε * a)) := by
    intro ψ t hψ ht hκψ
    have hcont : ContinuousOn (fun y : ℝ => ψ (t, ε * y)) (Icc 0 y₁) :=
      hψ.continuousOn.comp (by fun_prop) fun y hy => ⟨ht, hmem1 y hy⟩
    have hg : ContinuousOn (fun y : ℝ => ε * (ψ (t, ε * y)).im) (Icc 0 y₁) :=
      continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hcont)
    have hg0 : (fun y : ℝ => ε * (ψ (t, ε * y)).im) 0 = 0 := by
      simp only [mul_zero]
      rw [hψ.im_eq_zero ht, mul_zero]
    obtain ⟨a, ha, haκ, halt⟩ := exists_first_level hy₁ hg hg0 hκ hκψ
    refine ⟨a, ha, haκ, halt, ?_⟩
    have hsub : Icc 0 a ⊆ Icc 0 y₁ := Icc_subset_Icc_right ha.2
    have harc := IsArc.of_Icc ha.1 (hcont.mono hsub) (fun y hy y' hy' h => by
      have h1 := hψ.injOn ⟨ht, hmem1 y (hsub hy)⟩ ⟨ht, hmem1 y' (hsub hy')⟩ h
      exact hεinj y y' (congrArg Prod.snd h1))
    simpa using harc
  obtain ⟨a₀, ha₀, ha₀κ, ha₀lt, harc₀⟩ := hedge ψ₀ 1 h₀ h11 hκ₀
  obtain ⟨a₂, ha₂, ha₂κ, ha₂lt, harc₂⟩ := hedge ψ₂ 0 h₂ h01 hκ₂
  set A₀ : Set ℂ := (fun y : ℝ => ψ₀ (1, ε * y)) '' Icc 0 a₀ with hA₀
  set A₂ : Set ℂ := (fun y : ℝ => ψ₂ (0, ε * y)) '' Icc 0 a₂ with hA₂
  set u₀ : ℂ := ψ₀ (1, ε * a₀) with hu₀
  set u₂ : ℂ := ψ₂ (0, ε * a₂) with hu₂
  have hsub₀ : Icc 0 a₀ ⊆ Icc 0 y₁ := Icc_subset_Icc_right ha₀.2
  have hsub₂ : Icc 0 a₂ ⊆ Icc 0 y₁ := Icc_subset_Icc_right ha₂.2
  have hA₀D : A₀ ⊆ ψ₀ '' ({1} ×ˢ Icc (-1) 1) := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨(1, ε * y), ⟨rfl, hmem1 y (hsub₀ hy)⟩, rfl⟩
  have hA₂D : A₂ ⊆ ψ₂ '' ({0} ×ˢ Icc (-1) 1) := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨(0, ε * y), ⟨rfl, hmem1 y (hsub₂ hy)⟩, rfl⟩
  have hD₀ : ψ₀ '' ({1} ×ˢ Icc (-1) 1) ⊆ ψ₀ '' (Icc 0 1 ×ˢ Icc (-1) 1) :=
    image_mono (prod_mono (singleton_subset_iff.2 h11) subset_rfl)
  have hD₂ : ψ₂ '' ({0} ×ˢ Icc (-1) 1) ⊆ ψ₂ '' (Icc 0 1 ×ˢ Icc (-1) 1) :=
    image_mono (prod_mono (singleton_subset_iff.2 h01) subset_rfl)
  have hu₀A : u₀ ∈ A₀ := ⟨a₀, ⟨ha₀.1.le, le_rfl⟩, rfl⟩
  have hu₂A : u₂ ∈ A₂ := ⟨a₂, ⟨ha₂.1.le, le_rfl⟩, rfl⟩
  have hne : u₀ ≠ u₂ := fun h =>
    hd.le_bot ⟨hD₀ (hA₀D hu₀A), h ▸ hD₂ (hA₂D hu₂A)⟩
  -- the horizontal segment
  have hT : IsArc (segment ℝ u₀ u₂) u₀ u₂ := isArc_segment hne
  have hTim : ∀ z ∈ segment ℝ u₀ u₂, ε * z.im = κ := by
    rintro z ⟨a, b, ha, hb, hab, rfl⟩
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    have h1 : ε * (a * u₀.im + b * u₂.im) = a * (ε * u₀.im) + b * (ε * u₂.im) := by ring
    rw [h1, ha₀κ, ha₂κ, ← add_mul, hab, one_mul]
  have hA₀T : A₀ ∩ segment ℝ u₀ u₂ = {u₀} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨hu₀A, left_mem_segment ℝ u₀ u₂⟩)
    rintro _ ⟨⟨y, hy, rfl⟩, hzT⟩
    rcases hy.2.eq_or_lt with rfl | hlt'
    · rfl
    · exact absurd (hTim _ hzT) (ha₀lt y ⟨hy.1, hlt'⟩).ne
  have hA₂T : segment ℝ u₀ u₂ ∩ A₂ = {u₂} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨right_mem_segment ℝ u₀ u₂, hu₂A⟩)
    rintro _ ⟨hzT, ⟨y, hy, rfl⟩⟩
    rcases hy.2.eq_or_lt with rfl | hlt'
    · rfl
    · exact absurd (hTim _ hzT) (ha₂lt y ⟨hy.1, hlt'⟩).ne
  have hA₀A₂ : A₀ ∩ A₂ = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun z hz => ?_
    exact hd.le_bot ⟨hD₀ (hA₀D hz.1), hD₂ (hA₂D hz.2)⟩
  have harc : IsArc (A₀ ∪ segment ℝ u₀ u₂ ∪ A₂) (ψ₀ (1, 0)) (ψ₂ (0, 0)) := by
    refine (harc₀.union hT hA₀T).union harc₂.symm ?_
    rw [union_inter_distrib_right, hA₀A₂, empty_union, hA₂T]
  refine ⟨a₀, ha₀, a₂, ha₂, A₀ ∪ segment ℝ u₀ u₂ ∪ A₂, harc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro z ((⟨y, hy, rfl⟩ | hz) | ⟨y, hy, rfl⟩)
    · refine ⟨(hsign ψ₀ h₀ 1 h11 y (hsub₀ hy)).1, ?_⟩
      rcases hy.2.eq_or_lt with rfl | hlt'
      · exact ha₀κ.le
      · exact (ha₀lt y ⟨hy.1, hlt'⟩).le
    · rw [hTim z hz]
      exact ⟨hκ.le, le_rfl⟩
    · refine ⟨(hsign ψ₂ h₂ 0 h01 y (hsub₂ hy)).1, ?_⟩
      rcases hy.2.eq_or_lt with rfl | hlt'
      · exact ha₂κ.le
      · exact (ha₂lt y ⟨hy.1, hlt'⟩).le
  · rintro z ((⟨y, hy, rfl⟩ | hz) | ⟨y, hy, rfl⟩) hz0
    · left
      have := (hsign ψ₀ h₀ 1 h11 y (hsub₀ hy)).2 (by rw [hz0, mul_zero])
      simp only [this, mul_zero]
    · have := hTim z hz
      rw [hz0, mul_zero] at this
      exact absurd this hκ.ne
    · right
      have := (hsign ψ₂ h₂ 0 h01 y (hsub₂ hy)).2 (by rw [hz0, mul_zero])
      simp only [this, mul_zero]
  · have hre₀ : ∀ y ∈ Icc 0 a₀, (ψ₀ (1, 0)).re - δ ≤ (ψ₀ (1, ε * y)).re ∧
        (ψ₀ (1, ε * y)).re ≤ (ψ₂ (0, 0)).re + δ := fun y hy => by
      have := abs_le.1 (hδ₀ _ (hmem y (hsub₀ hy)))
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    have hre₂ : ∀ y ∈ Icc 0 a₂, (ψ₀ (1, 0)).re - δ ≤ (ψ₂ (0, ε * y)).re ∧
        (ψ₂ (0, ε * y)).re ≤ (ψ₂ (0, 0)).re + δ := fun y hy => by
      have := abs_le.1 (hδ₂ _ (hmem y (hsub₂ hy)))
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    rintro z ((⟨y, hy, rfl⟩ | hz) | ⟨y, hy, rfl⟩)
    · exact hre₀ y hy
    · obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
      have h1 := hre₀ a₀ ⟨ha₀.1.le, le_rfl⟩
      have h2 := hre₂ a₂ ⟨ha₂.1.le, le_rfl⟩
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      have e : ∀ c : ℝ, a * c + b * c = c := fun c => by rw [← add_mul, hab, one_mul]
      constructor
      · have e1 := mul_le_mul_of_nonneg_left h1.1 ha
        have e2 := mul_le_mul_of_nonneg_left h2.1 hb
        linarith [e ((ψ₀ (1, 0)).re - δ)]
      · have e1 := mul_le_mul_of_nonneg_left h1.2 ha
        have e2 := mul_le_mul_of_nonneg_left h2.2 hb
        linarith [e ((ψ₂ (0, 0)).re + δ)]
    · exact hre₂ y hy
  · exact fun y hy => Or.inl (Or.inl ⟨y, hy, rfl⟩)
  · exact fun y hy => Or.inr ⟨y, hy, rfl⟩
  · rintro z ((hz | hz) | hz)
    · exact Or.inl (hA₀D hz)
    · exact Or.inr (Or.inl (hTim z hz))
    · exact Or.inr (Or.inr (hA₂D hz))

/-! ### A rectangle round a segment -/

/-- A neighbourhood of a segment of the real axis contains a closed rectangle round it. -/
theorem exists_rectangle_subset {Ω : Set ℂ} (hΩ : IsOpen Ω) {x₀ x₂ : ℝ} (hle : x₀ ≤ x₂)
    (hseg : ∀ x : ℝ, x₀ ≤ x → x ≤ x₂ → (x : ℂ) ∈ Ω) :
    ∃ δ > 0, ∀ z : ℂ, x₀ - δ ≤ z.re → z.re ≤ x₂ + δ → -δ ≤ z.im → z.im ≤ δ → z ∈ Ω := by
  have hKseg : IsCompact ((fun x : ℝ => (x : ℂ)) '' Icc x₀ x₂) :=
    isCompact_Icc.image Complex.continuous_ofReal
  have hsubΩ : (fun x : ℝ => (x : ℂ)) '' Icc x₀ x₂ ⊆ Ω := by
    rintro _ ⟨x, hx, rfl⟩
    exact hseg x hx.1 hx.2
  obtain ⟨δ₁, hδ₁, hthick⟩ := hKseg.exists_thickening_subset_open hΩ hsubΩ
  refine ⟨δ₁ / 3, by positivity, fun z h1 h2 h3 h4 => ?_⟩
  apply hthick
  rw [Metric.mem_thickening_iff]
  refine ⟨((max x₀ (min z.re x₂) : ℝ) : ℂ),
    ⟨_, ⟨le_max_left _ _, max_le hle (min_le_right _ _)⟩, rfl⟩, ?_⟩
  rw [Complex.dist_eq]
  have hn := Complex.norm_le_abs_re_add_abs_im (z - ((max x₀ (min z.re x₂) : ℝ) : ℂ))
  rw [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero] at hn
  have hx : |z.re - max x₀ (min z.re x₂)| ≤ δ₁ / 3 := by
    rw [abs_le]
    rcases le_total z.re x₂ with h | h
    · rw [min_eq_left h]
      rcases le_total x₀ z.re with h' | h'
      · rw [max_eq_right h']
        constructor <;> linarith
      · rw [max_eq_left h']
        constructor <;> linarith
    · rw [min_eq_right h, max_eq_right hle]
      constructor <;> linarith
  have hy : |z.im| ≤ δ₁ / 3 := abs_le.2 ⟨h3, h4⟩
  linarith

/-! ### The boundary of the cell -/

/-- The boundary of the cell between two strip ends: two arcs `J₁` and `J₂` from the right end
`ψ₀ (1, 0)` of the first strip to the left end `ψ₂ (0, 0)` of the second, which meet in these two
points only, contain the upper and the lower halves of the two end edges near the axis, and
otherwise consist of points at the heights `κ` and `-κ`.  The curve and its inside lie in the
given neighbourhood `Ω` of the segment between the two ends, and the far ends of the axes of the
two strips lie outside. -/
theorem exists_bridge_curve {ψ₀ ψ₂ : ℝ × ℝ → ℂ} {Ω : Set ℂ} (h₀ : IsPlaneStrip ψ₀)
    (h₂ : IsPlaneStrip ψ₂) (hlt : (ψ₀ (1, 0)).re < (ψ₂ (0, 0)).re)
    (hd : Disjoint (ψ₀ '' (Icc 0 1 ×ˢ Icc (-1) 1)) (ψ₂ '' (Icc 0 1 ×ˢ Icc (-1) 1)))
    (hΩ : IsOpen Ω)
    (hseg : ∀ x : ℝ, (ψ₀ (1, 0)).re ≤ x → x ≤ (ψ₂ (0, 0)).re → (x : ℂ) ∈ Ω) :
    ∃ κ > 0, ∃ a ∈ Ioc (0 : ℝ) 1, ∃ J₁ J₂ : Set ℂ,
      IsArc J₁ (ψ₀ (1, 0)) (ψ₂ (0, 0)) ∧ IsArc J₂ (ψ₀ (1, 0)) (ψ₂ (0, 0)) ∧
      J₁ ∩ J₂ = {ψ₀ (1, 0), ψ₂ (0, 0)} ∧
      (∀ z ∈ J₁ ∪ J₂, z.im = 0 → z = ψ₀ (1, 0) ∨ z = ψ₂ (0, 0)) ∧
      cell (J₁ ∪ J₂) ⊆ Ω ∧
      ψ₀ (0, 0) ∈ outside (J₁ ∪ J₂) ∧ ψ₂ (1, 0) ∈ outside (J₁ ∪ J₂) ∧
      (∀ y ∈ Icc 0 a, ψ₀ (1, y) ∈ J₁ ∧ ψ₀ (1, -y) ∈ J₂ ∧ ψ₂ (0, y) ∈ J₁ ∧ ψ₂ (0, -y) ∈ J₂) ∧
      ∀ z ∈ J₁ ∪ J₂,
        z ∈ ψ₀ '' ({1} ×ˢ Icc (-1) 1) ∪ ψ₂ '' ({0} ×ˢ Icc (-1) 1) ∨ |z.im| = κ := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hleft : (ψ₀ (0, 0)).re < (ψ₀ (1, 0)).re := h₀.strictMonoOn h01 h11 zero_lt_one
  have hright : (ψ₂ (0, 0)).re < (ψ₂ (1, 0)).re := h₂.strictMonoOn h01 h11 zero_lt_one
  -- a rectangle round the segment inside `Ω`, short of the far ends of the two axes
  obtain ⟨δ₁, hδ₁, hrect₁⟩ := exists_rectangle_subset hΩ hlt.le hseg
  obtain ⟨δ, hδpos, hδm⟩ := exists_between (lt_min hδ₁
    (lt_min (sub_pos.2 hleft) (sub_pos.2 hright)))
  have hδ₁' : δ ≤ δ₁ := (hδm.trans_le (min_le_left _ _)).le
  have hδl : δ < (ψ₀ (1, 0)).re - (ψ₀ (0, 0)).re :=
    hδm.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδr : δ < (ψ₂ (1, 0)).re - (ψ₂ (0, 0)).re :=
    hδm.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hrectΩ : ∀ z : ℂ, (ψ₀ (1, 0)).re - δ ≤ z.re → z.re ≤ (ψ₂ (0, 0)).re + δ → -δ ≤ z.im →
      z.im ≤ δ → z ∈ Ω := fun z e1 e2 e3 e4 =>
    hrect₁ z (by linarith) (by linarith) (by linarith) (by linarith)
  -- the end edges near the axis
  obtain ⟨y₀, hy₀, hdist₀⟩ := exists_forall_dist_lt h₀.continuousOn hδpos
  obtain ⟨y₂, hy₂, hdist₂⟩ := exists_forall_dist_lt h₂.continuousOn hδpos
  obtain ⟨y₁, hy₁, hy₁', hy₁₀, hy₁₂⟩ : ∃ y₁ > 0, y₁ ≤ 1 ∧ y₁ ≤ y₀ ∧ y₁ ≤ y₂ :=
    ⟨min y₀ y₂, lt_min hy₀.1 hy₂.1, (min_le_left _ _).trans hy₀.2, min_le_left _ _,
      min_le_right _ _⟩
  have hδ₀ : ∀ y ∈ Icc (-y₁) y₁, |(ψ₀ (1, y)).re - (ψ₀ (1, 0)).re| ≤ δ := fun y hy => by
    have h1 := hdist₀ 1 h11 y ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rw [Complex.dist_eq] at h1
    have h2 := Complex.abs_re_le_norm (ψ₀ (1, y) - ψ₀ (1, 0))
    rw [Complex.sub_re] at h2
    exact h2.trans h1.le
  have hδ₂ : ∀ y ∈ Icc (-y₁) y₁, |(ψ₂ (0, y)).re - (ψ₂ (0, 0)).re| ≤ δ := fun y hy => by
    have h1 := hdist₂ 0 h01 y ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rw [Complex.dist_eq] at h1
    have h2 := Complex.abs_re_le_norm (ψ₂ (0, y) - ψ₂ (0, 0))
    rw [Complex.sub_re] at h2
    exact h2.trans h1.le
  -- the height of the cell
  have hy₁mem : y₁ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, hy₁'⟩
  have hny₁mem : -y₁ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hpos₀ : 0 < (ψ₀ (1, y₁)).im := (h₀.im_pos_iff 1 h11 y₁ hy₁mem).2 hy₁
  have hneg₀ : (ψ₀ (1, -y₁)).im < 0 := (h₀.im_neg_iff 1 h11 (-y₁) hny₁mem).2 (by linarith)
  have hpos₂ : 0 < (ψ₂ (0, y₁)).im := (h₂.im_pos_iff 0 h01 y₁ hy₁mem).2 hy₁
  have hneg₂ : (ψ₂ (0, -y₁)).im < 0 := (h₂.im_neg_iff 0 h01 (-y₁) hny₁mem).2 (by linarith)
  obtain ⟨κ, hκ, hκm⟩ := exists_between (lt_min hδpos
    (lt_min (lt_min hpos₀ (neg_pos.2 hneg₀)) (lt_min hpos₂ (neg_pos.2 hneg₂))))
  have hκδ : κ ≤ δ := (hκm.trans_le (min_le_left _ _)).le
  have hκ1 : κ < (ψ₀ (1, y₁)).im :=
    hκm.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hκ2 : κ < -(ψ₀ (1, -y₁)).im :=
    hκm.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hκ3 : κ < (ψ₂ (0, y₁)).im :=
    hκm.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hκ4 : κ < -(ψ₂ (0, -y₁)).im :=
    hκm.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  -- the two halves of the curve
  obtain ⟨a₀, ha₀, a₂, ha₂, J₁, hJ₁, hJ₁im, hJ₁ax, hJ₁re, hJ₁₀, hJ₁₂, hJ₁d⟩ :=
    exists_half_boundary h₀ h₂ hlt hd (ε := 1) (Or.inl rfl) hy₁ hy₁' hκ
      (by rw [one_mul, one_mul]; exact hκ1) (by rw [one_mul, one_mul]; exact hκ3) hδ₀ hδ₂
  obtain ⟨b₀, hb₀, b₂, hb₂, J₂, hJ₂, hJ₂im, hJ₂ax, hJ₂re, hJ₂₀, hJ₂₂, hJ₂d⟩ :=
    exists_half_boundary h₀ h₂ hlt hd (ε := -1) (Or.inr rfl) hy₁ hy₁' hκ
      (by rw [neg_one_mul, neg_one_mul]; exact hκ2) (by rw [neg_one_mul, neg_one_mul]; exact hκ4)
      hδ₀ hδ₂
  have hint : J₁ ∩ J₂ = {ψ₀ (1, 0), ψ₂ (0, 0)} := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      have e1 := (hJ₁im z h1).1
      have e2 := (hJ₂im z h2).1
      exact hJ₁ax z h1 (by linarith)
    · rintro (rfl | rfl)
      · exact ⟨hJ₁.left_mem, hJ₂.left_mem⟩
      · exact ⟨hJ₁.right_mem, hJ₂.right_mem⟩
  have hJ : IsJordanCurve (J₁ ∪ J₂) := hJ₁.isJordanCurve_union hJ₂.symm hint
  have hJrect : ∀ z ∈ J₁ ∪ J₂, (ψ₀ (1, 0)).re - δ ≤ z.re ∧ z.re ≤ (ψ₂ (0, 0)).re + δ ∧
      -κ ≤ z.im ∧ z.im ≤ κ := by
    rintro z (hz | hz)
    · have e1 := hJ₁im z hz
      have e2 := hJ₁re z hz
      exact ⟨e2.1, e2.2, by linarith, by linarith⟩
    · have e1 := hJ₂im z hz
      have e2 := hJ₂re z hz
      exact ⟨e2.1, e2.2, by linarith, by linarith⟩
  have hinrect := inside_subset_rectangle hJ.isCompact hJrect
  have hcellrect : ∀ z ∈ cell (J₁ ∪ J₂), (ψ₀ (1, 0)).re - δ ≤ z.re ∧
      z.re ≤ (ψ₂ (0, 0)).re + δ ∧ -κ ≤ z.im ∧ z.im ≤ κ := by
    rintro z (hz | hz)
    · exact hinrect z hz
    · exact hJrect z hz
  have hcellΩ : cell (J₁ ∪ J₂) ⊆ Ω := fun z hz => by
    obtain ⟨e1, e2, e3, e4⟩ := hcellrect z hz
    exact hrectΩ z e1 e2 (by linarith) (by linarith)
  have hnotcell : ∀ z : ℂ, z ∉ cell (J₁ ∪ J₂) → z ∈ outside (J₁ ∪ J₂) := fun z hz =>
    (mem_inside_or_mem_outside fun h => hz (Or.inr h)).resolve_left fun h => hz (Or.inl h)
  obtain ⟨a, ha, haa₀, hab₀, haa₂, hab₂⟩ : ∃ a > 0, a ≤ a₀ ∧ a ≤ b₀ ∧ a ≤ a₂ ∧ a ≤ b₂ :=
    ⟨min (min a₀ b₀) (min a₂ b₂), lt_min (lt_min ha₀.1 hb₀.1) (lt_min ha₂.1 hb₂.1),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨κ, hκ, a, ⟨ha, haa₀.trans (ha₀.2.trans hy₁')⟩, J₁, J₂, hJ₁, hJ₂, hint,
    fun z hz => hz.elim (hJ₁ax z) (hJ₂ax z), hcellΩ, ?_, ?_, fun y hy => ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · refine hnotcell _ fun h => ?_
    have := (hcellrect _ h).1
    linarith
  · refine hnotcell _ fun h => ?_
    have := (hcellrect _ h).2.1
    linarith
  · have := hJ₁₀ y ⟨hy.1, hy.2.trans haa₀⟩
    rwa [one_mul] at this
  · have := hJ₂₀ y ⟨hy.1, hy.2.trans hab₀⟩
    rwa [neg_one_mul] at this
  · have := hJ₁₂ y ⟨hy.1, hy.2.trans haa₂⟩
    rwa [one_mul] at this
  · have := hJ₂₂ y ⟨hy.1, hy.2.trans hab₂⟩
    rwa [neg_one_mul] at this
  · rintro z (hz | hz)
    · rcases hJ₁d z hz with h | h | h
      · exact Or.inl (Or.inl h)
      · rw [one_mul] at h
        exact Or.inr (by rw [h, abs_of_pos hκ])
      · exact Or.inl (Or.inr h)
    · rcases hJ₂d z hz with h | h | h
      · exact Or.inl (Or.inl h)
      · rw [neg_one_mul] at h
        exact Or.inr (by rw [← abs_neg, h, abs_of_pos hκ])
      · exact Or.inl (Or.inr h)

/-! ### Thin strips outside the curve -/

/-- A thin part of a strip lies outside a set `J`, if one of its points on the axis does, the
thin part stays below the height `κ`, and the points of `J` are at the height `κ` or `-κ` or in a
set `E` that the strip misses. -/
theorem image_prod_subset_outside {ψ : ℝ × ℝ → ℂ} (hc : ContinuousOn ψ (Icc 0 1 ×ˢ Icc (-1) 1))
    {J E : Set ℂ} {κ η : ℝ} {T : Set ℝ} (hT : Convex ℝ T) (hTsub : T ⊆ Icc 0 1)
    (hJd : ∀ z ∈ J, z ∈ E ∨ |z.im| = κ) (hE : Disjoint (ψ '' (T ×ˢ Icc (-1) 1)) E)
    (hη : 0 < η) (hη' : η ≤ 1)
    (him : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (-η) η, |(ψ (t, y)).im| < κ)
    {t₀ : ℝ} (ht₀ : t₀ ∈ T) (hout : ψ (t₀, 0) ∈ outside J) :
    ψ '' (T ×ˢ Icc (-η) η) ⊆ outside J := by
  have hsubη : Icc (-η) η ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc (by linarith) hη'
  have hsubR : T ×ˢ Icc (-η) η ⊆ Icc 0 1 ×ˢ Icc (-1) 1 := prod_mono hTsub hsubη
  have hpre : IsPreconnected (ψ '' (T ×ˢ Icc (-η) η)) :=
    (hT.prod (convex_Icc (-η) η)).isPreconnected.image _ (hc.mono hsubR)
  have hdisj : Disjoint (ψ '' (T ×ˢ Icc (-η) η)) J := by
    rw [disjoint_left]
    rintro _ ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩ hz
    rcases hJd _ hz with h | h
    · exact hE.le_bot ⟨⟨(t, y), ⟨ht, hsubη hy⟩, rfl⟩, h⟩
    · exact (him t (hTsub ht) y hy).ne h
  exact subset_outside_of_isPreconnected hpre hdisj
    ⟨(t₀, 0), ⟨ht₀, ⟨by linarith, hη.le⟩⟩, rfl⟩ hout

/-! ### The segment inside the curve -/

/-- The open segment of the real axis from the right end `p` of a strip `ψ₀` to a point further
to the right lies inside a Jordan curve `J` through `p`, if `J` misses that segment, runs on the
end edge of the strip near `p`, and has the rest of a thin part of the strip outside. -/
theorem image_Ioo_subset_inside {ψ₀ : ℝ × ℝ → ℂ} (h₀ : IsPlaneStrip ψ₀) {J E : Set ℂ}
    (hJ : IsJordanCurve J) {x₂ κ η₀ : ℝ} (hlt : (ψ₀ (1, 0)).re < x₂) (hE : IsClosed E)
    (hpE : ψ₀ (1, 0) ∉ E)
    (hJd : ∀ z ∈ J, z ∈ ψ₀ '' ({1} ×ˢ Icc (-1) 1) ∪ E ∨ |z.im| = κ) (hκ : 0 < κ)
    (hη₀ : 0 < η₀) (hedge : ∀ y ∈ Icc (-η₀) η₀, ψ₀ (1, y) ∈ J)
    (hout : ψ₀ '' (Ico 0 1 ×ˢ Icc (-η₀) η₀) ⊆ outside J)
    (hax : ∀ x ∈ Ioo (ψ₀ (1, 0)).re x₂, (x : ℂ) ∉ J) :
    (fun x : ℝ => (x : ℂ)) '' Ioo (ψ₀ (1, 0)).re x₂ ⊆ inside J := by
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h0y : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨γ, hγ, hγinj, hγedge, hγout⟩ := exists_boundary_curve h₀.continuousOn h₀.injOn
  -- the part of the strip away from the axis
  have hFsub : Icc (0 : ℝ) 1 ×ˢ (Icc (-1 : ℝ) (-η₀) ∪ Icc η₀ 1) ⊆ Icc 0 1 ×ˢ Icc (-1) 1 :=
    prod_mono subset_rfl (union_subset (Icc_subset_Icc_right (by linarith))
      (Icc_subset_Icc_left (by linarith)))
  have hF : IsCompact (ψ₀ '' (Icc (0 : ℝ) 1 ×ˢ (Icc (-1 : ℝ) (-η₀) ∪ Icc η₀ 1))) :=
    (isCompact_Icc.prod (isCompact_Icc.union isCompact_Icc)).image_of_continuousOn
      (h₀.continuousOn.mono hFsub)
  have hpF : ψ₀ (1, 0) ∉ ψ₀ '' (Icc (0 : ℝ) 1 ×ˢ (Icc (-1 : ℝ) (-η₀) ∪ Icc η₀ 1)) := by
    rintro ⟨⟨t, y⟩, hty, h⟩
    have e := h₀.injOn (hFsub hty) ⟨h11, h0y⟩ h
    have hy0 : y = 0 := congrArg Prod.snd e
    rcases hty.2 with hy | hy
    · linarith [hy.2]
    · linarith [hy.1]
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.mem_nhds_iff.1 (hE.isOpen_compl.mem_nhds hpE)
  obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.mem_nhds_iff.1 (hF.isClosed.isOpen_compl.mem_nhds hpF)
  obtain ⟨ε, hε, hεκ, hεε₁, hεε₂⟩ : ∃ ε > 0, ε ≤ κ ∧ ε ≤ ε₁ ∧ ε ≤ ε₂ :=
    ⟨min κ (min ε₁ ε₂), lt_min hκ (lt_min hε₁ hε₂), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hJε : J ∩ ball (ψ₀ (1, 0)) ε ⊆ range γ := by
    rintro z ⟨hz, hzb⟩
    have hzd : dist z (ψ₀ (1, 0)) < ε := hzb
    rcases hJd z hz with (⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩ | h) | h
    · have ht1 : t = 1 := ht
      rw [ht1]
      exact (hγedge y hy).2
    · exact absurd h (hball₁ (ball_subset_ball hεε₁ hzb))
    · exfalso
      have h2 : |z.im| ≤ dist z (ψ₀ (1, 0)) := by
        rw [Complex.dist_eq]
        have := Complex.abs_im_le_norm (z - ψ₀ (1, 0))
        rwa [Complex.sub_im, h₀.im_eq_zero h11, sub_zero] at this
      linarith
  have hDε : Disjoint (ψ₀ '' (Icc 0 1 ×ˢ Icc (-1) 1) ∩ ball (ψ₀ (1, 0)) ε) (inside J) := by
    rw [disjoint_left]
    rintro _ ⟨⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩, hzb⟩ hin
    by_cases hyη : y ∈ Icc (-η₀) η₀
    · rcases ht.2.eq_or_lt with rfl | hlt'
      · exact (Jordan.disjoint_inside J).le_bot ⟨hin, hedge y hyη⟩
      · exact (disjoint_inside_outside J).le_bot
          ⟨hin, hout ⟨(t, y), ⟨⟨ht.1, hlt'⟩, hyη⟩, rfl⟩⟩
    · have hyF : (t, y) ∈ Icc (0 : ℝ) 1 ×ˢ (Icc (-1 : ℝ) (-η₀) ∪ Icc η₀ 1) := by
        refine ⟨ht, ?_⟩
        rw [mem_Icc, not_and_or, not_le, not_le] at hyη
        rcases hyη with h | h
        · exact Or.inl ⟨hy.1, h.le⟩
        · exact Or.inr ⟨h.le, hy.2⟩
      exact hball₂ (ball_subset_ball hεε₂ hzb) (mem_image_of_mem _ hyF)
  obtain ⟨ρ, hρ, hins⟩ := exists_forall_mem_inside_of_notMem hJ hγ hγinj
    (hedge 0 ⟨by linarith, hη₀.le⟩) (hγedge 0 h0y).2 hγout hε hJε hDε
  -- a point of the segment near its left end
  obtain ⟨s, hs₁, hs₂, hsρ⟩ : ∃ s : ℝ, (ψ₀ (1, 0)).re < s ∧ s < x₂ ∧
      s - (ψ₀ (1, 0)).re < ρ := by
    have hmin : 0 < min (ρ / 2) ((x₂ - (ψ₀ (1, 0)).re) / 2) :=
      lt_min (by positivity) (by linarith)
    refine ⟨(ψ₀ (1, 0)).re + min (ρ / 2) ((x₂ - (ψ₀ (1, 0)).re) / 2), by linarith, ?_, ?_⟩
    · linarith [min_le_right (ρ / 2) ((x₂ - (ψ₀ (1, 0)).re) / 2)]
    · linarith [min_le_left (ρ / 2) ((x₂ - (ψ₀ (1, 0)).re) / 2)]
  have hsball : (s : ℂ) ∈ ball (ψ₀ (1, 0)) ρ := by
    have e : (s : ℂ) - ψ₀ (1, 0) = ((s - (ψ₀ (1, 0)).re : ℝ) : ℂ) :=
      Complex.ext (by simp) (by simp [h₀.im_eq_zero h11])
    rw [mem_ball, Complex.dist_eq, e, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
    exact hsρ
  have hsD : (s : ℂ) ∉ ψ₀ '' (Icc 0 1 ×ˢ Icc (-1) 1) := by
    rintro ⟨⟨t, y⟩, ⟨ht, hy⟩, h⟩
    have him : (ψ₀ (t, y)).im = 0 := by rw [h]; exact Complex.ofReal_im s
    have hy0 : y = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · have := (h₀.im_neg_iff t ht y hy).2 hneg
        linarith
      · have := (h₀.im_pos_iff t ht y hy).2 hpos
        linarith
    subst hy0
    have hre : (ψ₀ (t, 0)).re = s := by rw [h]; exact Complex.ofReal_re s
    have hmono : (ψ₀ (t, 0)).re ≤ (ψ₀ (1, 0)).re := h₀.strictMonoOn.monotoneOn ht h11 ht.2
    linarith
  have hsin := hins _ hsball hsD
  have hpre : IsPreconnected ((fun x : ℝ => (x : ℂ)) '' Ioo (ψ₀ (1, 0)).re x₂) :=
    isPreconnected_Ioo.image _ Complex.continuous_ofReal.continuousOn
  have hdisj : Disjoint ((fun x : ℝ => (x : ℂ)) '' Ioo (ψ₀ (1, 0)).re x₂) J := by
    rw [disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hz
    exact hax x hx hz
  exact subset_inside_of_isPreconnected hpre hdisj ⟨s, ⟨hs₁, hs₂⟩, rfl⟩ hsin

/-! ### The cell -/

/-- Between the right end of a strip `ψ₀` in the plane and the left end of a disjoint strip `ψ₂`
further along the real axis there is a Jordan cell, inside a given neighbourhood `Ω` of the
segment of the axis between them, of which that segment is a crosscut and which meets the two
strips, once they are made thin enough, exactly in their end edges. -/
theorem exists_bridge_region {ψ₀ ψ₂ : ℝ × ℝ → ℂ} {Ω : Set ℂ} (h₀ : IsPlaneStrip ψ₀)
    (h₂ : IsPlaneStrip ψ₂) (hlt : (ψ₀ (1, 0)).re < (ψ₂ (0, 0)).re)
    (hd : Disjoint (ψ₀ '' (Icc 0 1 ×ˢ Icc (-1) 1)) (ψ₂ '' (Icc 0 1 ×ˢ Icc (-1) 1)))
    (hΩ : IsOpen Ω)
    (hseg : ∀ x : ℝ, (ψ₀ (1, 0)).re ≤ x → x ≤ (ψ₂ (0, 0)).re → (x : ℂ) ∈ Ω) :
    ∃ J J₁ J₂ : Set ℂ,
      Jordan.IsCut J J₁ J₂ ((fun x : ℝ => (x : ℂ)) '' Icc (ψ₀ (1, 0)).re (ψ₂ (0, 0)).re)
        (ψ₀ (1, 0)) (ψ₂ (0, 0)) ∧
      Jordan.cell J ⊆ Ω ∧
      ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧ ∀ η ∈ Ioc 0 η₀,
        (fun y : ℝ => ψ₀ (1, η * y)) '' Icc 0 1 ⊆ J₁ ∧
        (fun y : ℝ => ψ₀ (1, η * y)) '' Icc (-1) 0 ⊆ J₂ ∧
        (fun y : ℝ => ψ₂ (0, η * y)) '' Icc 0 1 ⊆ J₁ ∧
        (fun y : ℝ => ψ₂ (0, η * y)) '' Icc (-1) 0 ⊆ J₂ ∧
        Jordan.cell J ∩ ψ₀ '' (Icc 0 1 ×ˢ Icc (-η) η) = ψ₀ '' ({1} ×ˢ Icc (-η) η) ∧
        Jordan.cell J ∩ ψ₂ '' (Icc 0 1 ×ˢ Icc (-η) η) = ψ₂ '' ({0} ×ˢ Icc (-η) η) := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h0y : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hp : ψ₀ (1, 0) = (((ψ₀ (1, 0)).re : ℝ) : ℂ) :=
    Complex.ext rfl (by rw [h₀.im_eq_zero h11, Complex.ofReal_im])
  have hq : ψ₂ (0, 0) = (((ψ₂ (0, 0)).re : ℝ) : ℂ) :=
    Complex.ext rfl (by rw [h₂.im_eq_zero h01, Complex.ofReal_im])
  obtain ⟨κ, hκ, a, ha, J₁, J₂, hJ₁, hJ₂, hint, hax, hcellΩ, hout₀', hout₂', hedges, hJd⟩ :=
    exists_bridge_curve h₀ h₂ hlt hd hΩ hseg
  have hJ : IsJordanCurve (J₁ ∪ J₂) := hJ₁.isJordanCurve_union hJ₂.symm hint
  have hcompR : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hD₀sub : ψ₀ '' ({1} ×ˢ Icc (-1) 1) ⊆ ψ₀ '' (Icc 0 1 ×ˢ Icc (-1) 1) :=
    image_mono (prod_mono (singleton_subset_iff.2 h11) subset_rfl)
  have hD₂sub : ψ₂ '' ({0} ×ˢ Icc (-1) 1) ⊆ ψ₂ '' (Icc 0 1 ×ˢ Icc (-1) 1) :=
    image_mono (prod_mono (singleton_subset_iff.2 h01) subset_rfl)
  -- thin strips
  obtain ⟨η₁, hη₁, hsmall₀⟩ := exists_forall_dist_lt h₀.continuousOn hκ
  obtain ⟨η₂, hη₂, hsmall₂⟩ := exists_forall_dist_lt h₂.continuousOn hκ
  have him₀ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (-η₁) η₁, |(ψ₀ (t, y)).im| < κ := by
    intro t ht y hy
    have h1 := hsmall₀ t ht y hy
    rw [Complex.dist_eq] at h1
    have h2 := Complex.abs_im_le_norm (ψ₀ (t, y) - ψ₀ (t, 0))
    rw [Complex.sub_im, h₀.im_eq_zero ht, sub_zero] at h2
    exact h2.trans_lt h1
  have him₂ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (-η₂) η₂, |(ψ₂ (t, y)).im| < κ := by
    intro t ht y hy
    have h1 := hsmall₂ t ht y hy
    rw [Complex.dist_eq] at h1
    have h2 := Complex.abs_im_le_norm (ψ₂ (t, y) - ψ₂ (t, 0))
    rw [Complex.sub_im, h₂.im_eq_zero ht, sub_zero] at h2
    exact h2.trans_lt h1
  obtain ⟨η₀, hη₀pos, hη₀a, hηη₁, hηη₂⟩ : ∃ η₀ > 0, η₀ ≤ a ∧ η₀ ≤ η₁ ∧ η₀ ≤ η₂ :=
    ⟨min a (min η₁ η₂), lt_min ha.1 (lt_min hη₁.1 hη₂.1), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hη₀le : η₀ ≤ 1 := hη₀a.trans ha.2
  -- the end edges of the thin strips lie on the curve
  have hedge₀ : ∀ y ∈ Icc (-η₀) η₀, ψ₀ (1, y) ∈ J₁ ∪ J₂ := fun y hy => by
    rcases le_total 0 y with h | h
    · exact Or.inl (hedges y ⟨h, hy.2.trans hη₀a⟩).1
    · have := (hedges (-y) ⟨by linarith, by linarith [hy.1]⟩).2.1
      rw [neg_neg] at this
      exact Or.inr this
  have hedge₂ : ∀ y ∈ Icc (-η₀) η₀, ψ₂ (0, y) ∈ J₁ ∪ J₂ := fun y hy => by
    rcases le_total 0 y with h | h
    · exact Or.inl (hedges y ⟨h, hy.2.trans hη₀a⟩).2.2.1
    · have := (hedges (-y) ⟨by linarith, by linarith [hy.1]⟩).2.2.2
      rw [neg_neg] at this
      exact Or.inr this
  -- a thin strip without its end edge lies outside the curve
  have hE₀ : Disjoint (ψ₀ '' (Ico 0 1 ×ˢ Icc (-1) 1))
      (ψ₀ '' ({1} ×ˢ Icc (-1) 1) ∪ ψ₂ '' ({0} ×ˢ Icc (-1) 1)) := by
    rw [disjoint_left]
    rintro _ ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩ (⟨⟨t', y'⟩, ⟨ht', hy'⟩, h⟩ | h)
    · have ht'1 : t' = 1 := ht'
      have e := h₀.injOn ⟨by rw [ht'1]; exact h11, hy'⟩ ⟨Ico_subset_Icc_self ht, hy⟩ h
      have : t' = t := congrArg Prod.fst e
      exact absurd (this ▸ ht'1) ht.2.ne
    · exact hd.le_bot ⟨mem_image_of_mem ψ₀ ⟨Ico_subset_Icc_self ht, hy⟩, hD₂sub h⟩
  have hE₂ : Disjoint (ψ₂ '' (Ioc 0 1 ×ˢ Icc (-1) 1))
      (ψ₀ '' ({1} ×ˢ Icc (-1) 1) ∪ ψ₂ '' ({0} ×ˢ Icc (-1) 1)) := by
    rw [disjoint_left]
    rintro _ ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩ (h | ⟨⟨t', y'⟩, ⟨ht', hy'⟩, h⟩)
    · exact hd.le_bot ⟨hD₀sub h, mem_image_of_mem ψ₂ ⟨Ioc_subset_Icc_self ht, hy⟩⟩
    · have ht'0 : t' = 0 := ht'
      have e := h₂.injOn ⟨by rw [ht'0]; exact h01, hy'⟩ ⟨Ioc_subset_Icc_self ht, hy⟩ h
      have : t' = t := congrArg Prod.fst e
      exact absurd (this ▸ ht'0) ht.1.ne'
  have hout₀ : ∀ η ∈ Ioc 0 η₀, ψ₀ '' (Ico 0 1 ×ˢ Icc (-η) η) ⊆ outside (J₁ ∪ J₂) :=
    fun η hη => image_prod_subset_outside h₀.continuousOn (convex_Ico 0 1) Ico_subset_Icc_self
      hJd hE₀ hη.1 (hη.2.trans hη₀le)
      (fun t ht y hy => him₀ t ht y ⟨by linarith [hy.1, hη.2], by linarith [hy.2, hη.2]⟩)
      (t₀ := 0) ⟨le_rfl, zero_lt_one⟩ hout₀'
  have hout₂ : ∀ η ∈ Ioc 0 η₀, ψ₂ '' (Ioc 0 1 ×ˢ Icc (-η) η) ⊆ outside (J₁ ∪ J₂) :=
    fun η hη => image_prod_subset_outside h₂.continuousOn (convex_Ioc 0 1) Ioc_subset_Icc_self
      hJd hE₂ hη.1 (hη.2.trans hη₀le)
      (fun t ht y hy => him₂ t ht y ⟨by linarith [hy.1, hη.2], by linarith [hy.2, hη.2]⟩)
      (t₀ := 1) ⟨zero_lt_one, le_rfl⟩ hout₂'
  -- the open segment of the axis lies inside the curve
  have hopen : (fun x : ℝ => (x : ℂ)) '' Ioo (ψ₀ (1, 0)).re (ψ₂ (0, 0)).re ⊆
      inside (J₁ ∪ J₂) := by
    refine image_Ioo_subset_inside h₀ hJ hlt
      ((isCompact_singleton.prod isCompact_Icc).image_of_continuousOn
        (h₂.continuousOn.mono (prod_mono (singleton_subset_iff.2 h01) subset_rfl))).isClosed
      (fun h => hd.le_bot ⟨mem_image_of_mem _ ⟨h11, h0y⟩, hD₂sub h⟩) hJd hκ hη₀pos hedge₀
      (hout₀ η₀ ⟨hη₀pos, le_rfl⟩) fun x hx hxJ => ?_
    rcases hax _ hxJ (Complex.ofReal_im x) with h | h
    · rw [hp] at h
      linarith [Complex.ofReal_injective h, hx.1]
    · rw [hq] at h
      linarith [Complex.ofReal_injective h, hx.2]
  -- the crosscut
  have harc : IsArc ((fun x : ℝ => (x : ℂ)) '' Icc (ψ₀ (1, 0)).re (ψ₂ (0, 0)).re) (ψ₀ (1, 0))
      (ψ₂ (0, 0)) := by
    have h := IsArc.of_Icc hlt (γ := fun x : ℝ => (x : ℂ))
      Complex.continuous_ofReal.continuousOn Complex.ofReal_injective.injOn
    rwa [← hp, ← hq] at h
  have hsub : (fun x : ℝ => (x : ℂ)) '' Icc (ψ₀ (1, 0)).re (ψ₂ (0, 0)).re ⊆
      inside (J₁ ∪ J₂) ∪ {ψ₀ (1, 0), ψ₂ (0, 0)} := by
    rintro _ ⟨x, hx, rfl⟩
    rcases hx.1.eq_or_lt with h | h
    · exact Or.inr (Or.inl (by rw [← h]; exact hp.symm))
    · rcases hx.2.eq_or_lt with h' | h'
      · exact Or.inr (Or.inr (by rw [h']; exact hq.symm))
      · exact Or.inl (hopen ⟨x, ⟨h, h'⟩, rfl⟩)
  refine ⟨J₁ ∪ J₂, J₁, J₂, ⟨hJ, hJ₁, hJ₂, rfl, hint, harc, hsub⟩, hcellΩ, η₀, hη₀pos, hη₀le,
    fun η hη => ?_⟩
  have hηy : ∀ y ∈ Icc (0 : ℝ) 1, η * y ∈ Icc 0 a := fun y hy =>
    ⟨mul_nonneg hη.1.le hy.1, (mul_le_of_le_one_right hη.1.le hy.2).trans (hη.2.trans hη₀a)⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact (hedges _ (hηy y hy)).1
  · rintro _ ⟨y, hy, rfl⟩
    have := (hedges _ (hηy (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩)).2.1
    rwa [mul_neg, neg_neg] at this
  · rintro _ ⟨y, hy, rfl⟩
    exact (hedges _ (hηy y hy)).2.2.1
  · rintro _ ⟨y, hy, rfl⟩
    have := (hedges _ (hηy (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩)).2.2.2
    rwa [mul_neg, neg_neg] at this
  · ext z
    constructor
    · rintro ⟨hzc, ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩⟩
      rcases ht.2.eq_or_lt with rfl | hlt'
      · exact ⟨(1, y), ⟨rfl, hy⟩, rfl⟩
      · exact absurd hzc fun h => (disjoint_cell_outside _).le_bot
          ⟨h, hout₀ η hη ⟨(t, y), ⟨⟨ht.1, hlt'⟩, hy⟩, rfl⟩⟩
    · rintro ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
      have ht1 : t = 1 := ht
      rw [ht1]
      exact ⟨subset_cell _ (hedge₀ y ⟨by linarith [hy.1, hη.2], by linarith [hy.2, hη.2]⟩),
        ⟨(1, y), ⟨h11, hy⟩, rfl⟩⟩
  · ext z
    constructor
    · rintro ⟨hzc, ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩⟩
      rcases ht.1.eq_or_lt with rfl | hlt'
      · exact ⟨(0, y), ⟨rfl, hy⟩, rfl⟩
      · exact absurd hzc fun h => (disjoint_cell_outside _).le_bot
          ⟨h, hout₂ η hη ⟨(t, y), ⟨⟨hlt', ht.2⟩, hy⟩, rfl⟩⟩
    · rintro ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
      have ht0 : t = 0 := ht
      rw [ht0]
      exact ⟨subset_cell _ (hedge₂ y ⟨by linarith [hy.1, hη.2], by linarith [hy.2, hη.2]⟩),
        ⟨(0, y), ⟨h01, hy⟩, rfl⟩⟩

end MarkedSurface
