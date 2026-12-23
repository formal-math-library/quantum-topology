/-
Embeddings of a half plane become piecewise affine near a segment of its boundary.
-/
import Canon.Lemmas.PL.Proofs.PlaneApproximation.Grid

/-!
# Piecewise affine changes along a boundary line

An embedding of a part of the closed upper half plane that is piecewise affine on a segment of the
real line, and near its two ends, becomes piecewise affine near the segment after a motion of the
plane that fixes the lower half plane.

## Main results

* `PL.exists_motion_strip`: the motion.
-/

open Set Metric Topology Filter Canon Jordan Complex
open scoped unitInterval

namespace PL

/-- Horizontal segments as products. -/
theorem segment_horizontal {s t : ℝ} (hst : s ≤ t) (c : ℝ) :
    segment ℝ (⟨s, c⟩ : ℂ) ⟨t, c⟩ = Icc s t ×ℂ {c} := by
  rw [← segment_eq_Icc hst]
  ext z
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    exact ⟨⟨a, b, ha, hb, hab, by simp⟩, by simp [← add_mul, hab]⟩
  · rintro ⟨⟨a, b, ha, hb, hab, h1⟩, h2 : z.im = c⟩
    exact ⟨a, b, ha, hb, hab, Complex.ext (by simpa using h1) (by simp [h2, ← add_mul, hab])⟩

/-- Vertical segments as products. -/
theorem segment_vertical {s t : ℝ} (hst : s ≤ t) (c : ℝ) :
    segment ℝ (⟨c, s⟩ : ℂ) ⟨c, t⟩ = {c} ×ℂ Icc s t := by
  rw [← segment_eq_Icc hst]
  ext z
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    exact ⟨by simp [← add_mul, hab], a, b, ha, hb, hab, by simp⟩
  · rintro ⟨h2 : z.re = c, a, b, ha, hb, hab, h1⟩
    exact ⟨a, b, ha, hb, hab, Complex.ext (by simp [h2, ← add_mul, hab]) (by simpa using h1)⟩

/-- **Strips.** An embedding of a part of the closed upper half plane, piecewise affine on a segment
of the real line and near its ends, becomes piecewise affine near the segment after a motion that
fixes the lower half plane and rests near the other points of the line. -/
theorem exists_motion_strip {V : Set ℂ} (hV : IsOpen V) {h : ℂ → ℂ}
    (hh : ContinuousOn h (V ∩ {z | 0 ≤ z.im})) (hi : InjOn h (V ∩ {z | 0 ≤ z.im})) {s t : ℝ}
    (hst : s < t) (hsV : Icc s t ×ℂ {0} ⊆ V) (hl : IsPiecewiseAffineOn h (Icc s t ×ℂ {0}))
    (hp : ∀ p ∈ ({s, t} : Set ℝ), ∃ U ∈ 𝓝 (p : ℂ), IsPiecewiseAffineOn h (U ∩ {z | 0 ≤ z.im})) :
    ∃ τ, IsPlaneMotion V τ ∧ (∀ r z, z.im ≤ 0 → τ r z = z) ∧
      (∀ x ∉ Icc s t, ∀ᶠ z in 𝓝 (x : ℂ), ∀ r, τ r z = z) ∧
      ∀ x ∈ Icc s t, ∃ U ∈ 𝓝 (x : ℂ),
        IsPiecewiseAffineOn (h ∘ τ 1) (U ∩ {z | 0 ≤ z.im}) := by
  set H : Set ℂ := {z | 0 ≤ z.im}
  have hHc : IsClosed H := isClosed_le continuous_const continuous_im
  have hH' : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  have hHH : {z : ℂ | 0 < z.im} ⊆ H := fun z hz => le_of_lt (show 0 < z.im from hz)
  have hL : IsCompact (Icc s t ×ℂ ({0} : Set ℝ)) := isCompact_Icc.reProdIm isCompact_singleton
  -- the height of the rectangle
  obtain ⟨r, hr, hrV⟩ := hL.exists_cthickening_subset_open hV hsV
  obtain ⟨r', hr', hr'U⟩ : ∃ r' > 0, ∀ p ∈ ({s, t} : Set ℝ),
      IsPiecewiseAffineOn h (closedBall (p : ℂ) r' ∩ H) := by
    obtain ⟨U, hU, h1⟩ := hp s (by simp)
    obtain ⟨U', hU', h2⟩ := hp t (by simp)
    obtain ⟨a, ha, haU⟩ := nhds_basis_closedBall.mem_iff.1 hU
    obtain ⟨b, hb, hbU⟩ := nhds_basis_closedBall.mem_iff.1 hU'
    refine ⟨min a b, lt_min ha hb, ?_⟩
    rintro p (rfl | rfl)
    · exact h1.mono (inter_subset_inter_left _
        ((closedBall_subset_closedBall (min_le_left _ _)).trans haU))
    · exact h2.mono (inter_subset_inter_left _
        ((closedBall_subset_closedBall (min_le_right _ _)).trans hbU))
  obtain ⟨η, hη, hηr, hηr'⟩ : ∃ η > 0, η ≤ r ∧ η < r' :=
    ⟨min r r' / 2, by positivity, by linarith [min_le_left r r', lt_min hr hr'],
      by linarith [min_le_right r r', lt_min hr hr']⟩
  set R : Set ℂ := Icc s t ×ℂ Icc 0 η
  have hRc : IsCompact R := isCompact_Icc.reProdIm isCompact_Icc
  have hRi : interior R = Ioo s t ×ℂ Ioo 0 η := by
    rw [interior_reProdIm, interior_Icc, interior_Icc]
  have hdist : ∀ z : ℂ, 0 ≤ z.im → dist z (z.re : ℂ) = z.im := fun z hz => by
    rw [Complex.dist_of_re_eq (by simp), ofReal_im, Real.dist_0_eq_abs, abs_of_nonneg hz]
  have hRV : R ⊆ V := fun z hz => hrV <| mem_cthickening_of_dist_le _ (z.re : ℂ) _ _
    ⟨by simpa using hz.1, by simp⟩ ((hdist z hz.2.1).trans_le (hz.2.2.trans hηr))
  have hRH : R ⊆ V ∩ H := fun z hz => ⟨hRV hz, hz.2.1⟩
  -- the upper side becomes piecewise affine, and nothing changes near the vertical sides
  have hKb : ∀ p ∈ ({s, t} : Set ℝ), ∀ z ∈ ({p} ×ℂ Icc 0 η), z ∈ closedBall (p : ℂ) r' ∩ H :=
    fun p _ z hz => ⟨by
      have h1 := hdist z hz.2.1
      rw [show z.re = p from hz.1] at h1
      exact mem_closedBall.2 (h1.trans_le (hz.2.2.trans hηr'.le)), hz.2.1⟩
  obtain ⟨τ₁, hτ₁, -, h1C⟩ := exists_small_motion (V := V ∩ {z | 0 < z.im})
    (K := {s, t} ×ℂ Icc 0 η) (C := Icc s t ×ℂ {η}) (hV.inter hH')
    (hh.mono (inter_subset_inter_right _ hHH)) (hi.mono (inter_subset_inter_right _ hHH))
    ((toFinite {s, t}).isClosed.reProdIm isClosed_Icc) (fun z ⟨hz, _, hz0⟩ => by
      refine isAffineSelectionAt_of_mem_nhds (hr'U z.re hz.1) (inter_mem ?_ ?_)
      · refine mem_of_superset (isOpen_ball.mem_nhds (mem_ball.2 ?_)) ball_subset_closedBall
        exact (hdist z hz.2.1).trans_lt (hz.2.2.trans_lt hηr')
      · exact mem_of_superset (hH'.mem_nhds hz0) hHH)
    (isCompact_Icc.reProdIm isCompact_singleton)
    (fun z hz => ⟨hRV ⟨hz.1, by simp [show z.im = η from hz.2, hη.le]⟩,
      by simp [show z.im = η from hz.2, hη]⟩) one_pos
  obtain ⟨S, hSV, hS, hSe⟩ := hτ₁.exists_support
  have hS0 : ∀ z ∈ S, 0 < z.im := fun z hz => (hSV hz).1.2
  have hmaps : MapsTo (τ₁ 1) (V ∩ H) (V ∩ H) := fun z hz => by
    by_cases hzV : z ∈ (V ∩ {z | 0 < z.im}) \ ({s, t} ×ℂ Icc 0 η)
    · have := hτ₁.mapsTo 1 hzV
      exact ⟨this.1.1, hHH this.1.2⟩
    · rwa [hτ₁.apply_of_notMem 1 hzV]
  have hτ₁c : Continuous (τ₁ 1) :=
    hτ₁.continuous.comp (by fun_prop : Continuous fun z : ℂ => ((1 : I), z))
  have hh₁ : ContinuousOn (h ∘ τ₁ 1) (V ∩ H) := hh.comp hτ₁c.continuousOn hmaps
  have hi₁ : InjOn (h ∘ τ₁ 1) (V ∩ H) := hi.comp (hτ₁.bijective 1).1.injOn hmaps
  -- the rectangle is filled
  have hfr : frontier R = Icc s t ×ℂ {0} ∪ Icc s t ×ℂ {η} ∪ {s, t} ×ℂ Icc 0 η := by
    rw [frontier_reProdIm, closure_Icc, closure_Icc, frontier_Icc hst.le, frontier_Icc hη.le]
    ext z
    simp [mem_reProdIm, and_or_left]
  have hbot : EqOn (h ∘ τ₁ 1) h (Icc s t ×ℂ {0}) := fun z hz => by
    rw [Function.comp_apply, hSe 1 z fun h => (hS0 z h).ne' hz.2]
  have hside : EqOn (h ∘ τ₁ 1) h ({s, t} ×ℂ Icc 0 η) := fun z hz => by
    rw [Function.comp_apply, hSe 1 z fun h => (hSV h).2 hz]
  have hRx : Convex ℝ R := by
    have h1 := ((convex_Icc s t).prod (convex_Icc 0 η)).linear_preimage equivRealProdLm.toLinearMap
    exact h1
  have hK : IsPiecewiseAffineOn h ({s, t} ×ℂ Icc 0 η) := by
    have h1 : {s, t} ×ℂ Icc 0 η = {s} ×ℂ Icc 0 η ∪ {t} ×ℂ Icc 0 η := by
      ext z
      simp [mem_reProdIm, or_and_right]
    rw [h1]
    exact .union (isClosed_singleton.reProdIm isClosed_Icc)
      (isClosed_singleton.reProdIm isClosed_Icc) ((hr'U s (by simp)).mono (hKb s (by simp)))
      ((hr'U t (by simp)).mono (hKb t (by simp)))
  obtain ⟨k, hk, hkR⟩ := exists_cellChange_fill (A := R) (S := {(⟨s, 0⟩, ⟨t, 0⟩), (⟨s, η⟩, ⟨t, η⟩),
    (⟨s, 0⟩, ⟨s, η⟩), (⟨t, 0⟩, ⟨t, η⟩)}) hRx hRc
    (by
      rw [hRi]
      exact ⟨⟨(s + t) / 2, η / 2⟩, ⟨by simp; linarith, by simp; linarith⟩,
        by simp [hη], by simp [hη]⟩) (by
      rw [hfr]
      simp only [Finset.mem_insert, Finset.mem_singleton, iUnion_iUnion_eq_or_left,
        iUnion_iUnion_eq_left, segment_horizontal hst.le, segment_vertical hη.le]
      ext z
      simp only [mem_union, mem_reProdIm, mem_insert_iff, mem_singleton_iff]
      tauto) (hh₁.mono hRH) (hi₁.mono hRH) (by
      rw [hfr]
      exact .union (hL.isClosed.union (isClosed_Icc.reProdIm isClosed_singleton))
        ((toFinite {s, t}).isClosed.reProdIm isClosed_Icc) (.union hL.isClosed
        (isClosed_Icc.reProdIm isClosed_singleton) (hl.congr hbot)
        (isPiecewiseAffineOn_of_forall (hh₁.mono fun z hz => hRH ⟨hz.1, by
          simp [show z.im = η from hz.2, hη.le]⟩) h1C)) (hK.congr hside))
  obtain ⟨τ₂, hτ₂, h2k, -, h2f⟩ := exists_motion_of_cells {()} (A := fun _ => R) (k := fun _ => k)
    (fun _ _ => hRx) (fun _ _ => hRc) (fun _ _ => hRH) (fun _ _ _ _ h => absurd rfl h) hh₁ hi₁
    fun _ _ => hk
  simp only [Finset.mem_singleton, forall_const] at h2k h2f
  refine ⟨_, (hτ₁.mono fun z hz => hz.1.1).comp (hτ₂.mono inter_subset_left), fun r z hz => ?_,
    fun x hx => ?_, fun x hx => ?_⟩
  · rw [h2f r z ?_, hSe r z fun h => (hS0 z h).not_ge hz]
    rw [hRi]
    exact fun h => h.2.1.not_ge hz
  · filter_upwards [hRc.isClosed.isOpen_compl.mem_nhds (show (x : ℂ) ∉ R from fun h => hx h.1),
      hS.isClosed.isOpen_compl.mem_nhds (show (x : ℂ) ∉ S from fun h => (hS0 _ h).ne' rfl)]
      with z hz hz' r
    rw [h2f r z fun h => hz (interior_subset h), hSe r z hz']
  · have hR : IsPiecewiseAffineOn (h ∘ fun z => τ₁ 1 (τ₂ 1 z)) R := hkR.congr h2k
    by_cases hxe : x ∈ ({s, t} : Set ℝ)
    · obtain ⟨ρ, hρ, hρS⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem
        (hS.isClosed.isOpen_compl.mem_nhds fun h => (hS0 (x : ℂ) h).ne' rfl)
        (closedBall_mem_nhds _ hr'))
      refine ⟨_, closedBall_mem_nhds _ hρ, ?_⟩
      have hu : R ∪ (interior R)ᶜ = univ := eq_univ_of_forall fun z =>
        (em (z ∈ interior R)).imp (fun h => interior_subset h) id
      have hc : IsClosed (closedBall (x : ℂ) ρ ∩ H) := isClosed_closedBall.inter hHc
      rw [← inter_univ (closedBall _ _ ∩ H), ← hu, inter_union_distrib_left]
      refine .union (hc.inter hRc.isClosed) (hc.inter isOpen_interior.isClosed_compl)
        (hR.mono inter_subset_right) (((hr'U x hxe).mono fun z hz => ⟨(hρS hz.1.1).2, hz.1.2⟩).congr
        fun z hz => ?_)
      rw [Function.comp_apply, h2f 1 z hz.2, hSe 1 z (hρS hz.1.1).1]
    · refine ⟨Ioo s t ×ℂ Iio η, (isOpen_Ioo.reProdIm isOpen_Iio).mem_nhds ⟨?_, hη⟩, hR.mono ?_⟩
      · exact ⟨lt_of_le_of_ne hx.1 fun h => hxe (.inl h.symm), lt_of_le_of_ne hx.2 fun h =>
          hxe (.inr h)⟩
      · exact fun z hz => ⟨Ioo_subset_Icc_self hz.1.1, hz.2, le_of_lt hz.1.2⟩

end PL
