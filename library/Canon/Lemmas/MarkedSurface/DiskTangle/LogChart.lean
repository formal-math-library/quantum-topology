/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MarkedSurface.DiskTangle.Arcs

/-!
# A chart at a crossing with the boundary circle of a parametrised disc

Let `f` parametrise a closed disc `B` of a Hausdorff space by the closed unit disc, and let a
closed set `K₀`, which inside the disc is the union of the radii in finitely many directions,
cross the boundary circle `C` at the end `f u₁` of one of these radii.  This file constructs a
planar chart at `f u₁` in which `K₀` is the real axis, the disc is the closed left half-plane,
and which on the disc is the logarithmic polar coordinate of the parametrisation:
`f z ↦ c * log (z / u₁)`.

## Main results

* `MarkedSurface.CrossesAt.exists_chart_left`: a chart at a crossing of `K₀` with the boundary
  circle of a disc in which the disc is, near the crossing, the closed left half-plane.
* `MarkedSurface.exists_logChart`: the chart in logarithmic polar coordinates.
-/

open Set Metric Topology

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [T2Space S]

/-- **A crossing chart with the disc on the left.**  If `K₀` crosses the boundary circle `C` of
a disc `B` with open interior at `x`, there is a planar chart at `x` in which `K₀` is the real
axis, `C` is the imaginary axis and, over a ball about the origin, `B` is the closed left
half-plane. -/
theorem CrossesAt.exists_chart_left {B C K₀ : Set S} {x : S} (h : CrossesAt K₀ C x)
    (hB : IsDisk B C) (hBo : IsOpen (B \ C)) :
    ∃ (e : OpenPartialHomeomorph S ℂ) (r : ℝ), 0 < r ∧ x ∈ e.source ∧ e x = 0 ∧
      ball (0 : ℂ) r ⊆ e.target ∧ (∀ y ∈ e.source, (y ∈ K₀ ↔ (e y).im = 0)) ∧
      (∀ y ∈ e.source, (y ∈ C ↔ (e y).re = 0)) ∧
      ∀ y ∈ e.source, e y ∈ ball (0 : ℂ) r → (y ∈ B ↔ (e y).re ≤ 0) := by
  obtain ⟨e, hx, hx0, hK, hC⟩ := h
  obtain ⟨r, hr, s, hs, hball, hside⟩ := hB.exists_side hBo e hx hx0 hC
  rw [image_inter_source_eq_iff] at hK hC
  rcases hs with rfl | rfl
  · refine ⟨e.transHomeomorph (Homeomorph.neg ℂ), r, hr, hx, ?_, ?_, ?_, ?_, ?_⟩
    · change -(e x) = 0
      rw [hx0, neg_zero]
    · intro w hw
      change -w ∈ e.target
      exact hball (by simpa using hw)
    · intro y hy
      change y ∈ K₀ ↔ (-(e y)).im = 0
      rw [hK y hy, Complex.neg_im, neg_eq_zero]
      rfl
    · intro y hy
      change y ∈ C ↔ (-(e y)).re = 0
      rw [hC y hy, Complex.neg_re, neg_eq_zero]
      rfl
    · intro y hy hyr
      change y ∈ B ↔ (-(e y)).re ≤ 0
      have hyr' : e y ∈ ball (0 : ℂ) r := by
        have : -(e y) ∈ ball (0 : ℂ) r := hyr
        simpa using this
      rw [hside y hy hyr', Complex.neg_re, one_mul, neg_nonpos]
  · refine ⟨e, r, hr, hx, hx0, hball, fun y hy => hK y hy, fun y hy => hC y hy, ?_⟩
    intro y hy hyr
    rw [hside y hy hyr]
    constructor <;> intro h <;> linarith

/-- A positive lower bound for half the distances from `u₁` to the other directions of a finite
set. -/
theorem exists_pos_forall_two_mul_le_norm_sub (dirs : Finset ℂ) (u₁ : ℂ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ u ∈ dirs, u ≠ u₁ → 2 * δ ≤ ‖u - u₁‖ := by
  classical
  induction dirs using Finset.induction_on with
  | empty => exact ⟨1, one_pos, le_rfl, by simp⟩
  | insert a s ha ih =>
    obtain ⟨δ, hδ, hδ1, h⟩ := ih
    by_cases hau : a = u₁
    · refine ⟨δ, hδ, hδ1, fun u hu hne => ?_⟩
      rcases Finset.mem_insert.1 hu with rfl | hu'
      · exact absurd hau hne
      · exact h u hu' hne
    · have hpos : 0 < ‖a - u₁‖ := norm_pos_iff.2 (sub_ne_zero.2 hau)
      refine ⟨min δ (‖a - u₁‖ / 2), lt_min hδ (by positivity), (min_le_left _ _).trans hδ1,
        fun u hu hne => ?_⟩
      rcases Finset.mem_insert.1 hu with rfl | hu'
      · have := min_le_right δ (‖u - u₁‖ / 2)
        linarith
      · have h1 := min_le_left δ (‖a - u₁‖ / 2)
        have h2 := h u hu' hne
        linarith

/-- A point of the ray in the unit direction `u` is at least half as far from the unit vector
`u₁` as `u` is. -/
theorem norm_sub_le_two_mul_norm_mul_sub {u u₁ : ℂ} (hu : ‖u‖ = 1) (hu₁ : ‖u₁‖ = 1) {t : ℝ}
    (ht : 0 ≤ t) : ‖u - u₁‖ ≤ 2 * ‖(t : ℂ) * u - u₁‖ := by
  have h1 : ‖u - (t : ℂ) * u‖ = |1 - t| := by
    have : u - (t : ℂ) * u = ((1 - t : ℝ) : ℂ) * u := by
      push_cast
      ring
    rw [this, norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have h2 : |1 - t| ≤ ‖(t : ℂ) * u - u₁‖ := by
    have h3 : ‖(t : ℂ) * u‖ = t := by
      rw [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_of_nonneg ht]
    have h4 := abs_norm_sub_norm_le ((t : ℂ) * u) u₁
    rw [h3, hu₁] at h4
    rwa [abs_sub_comm]
  calc ‖u - u₁‖ = ‖(u - (t : ℂ) * u) + ((t : ℂ) * u - u₁)‖ := by ring_nf
    _ ≤ ‖u - (t : ℂ) * u‖ + ‖(t : ℂ) * u - u₁‖ := norm_add_le _ _
    _ ≤ 2 * ‖(t : ℂ) * u - u₁‖ := by
      rw [h1]
      linarith

/-- **The chart in logarithmic polar coordinates.**  Let `f` parametrise the disc `B` with open
interior and boundary circle `C`, let `K₀` be, in the parametrisation, the union of the radii
in the directions `dirs`, and let `K₀` cross `C` at the end `f u₁` of one of them.  Inside any
neighbourhood `U` of `f u₁` and for arbitrarily large `c` there is a planar chart `e` at
`f u₁` onto the open square `|re w| + |im w| < R` in which `K₀` is the real axis, `B` is the
closed left half-plane, and the point `f z` of the disc has the coordinate `c * log (z / u₁)`. -/
theorem exists_logChart {f : closedBall (0 : ℂ) 1 → S} (hf : IsEmbedding f) {B C K₀ : Set S}
    (hfB : range f = B) (hfC : f '' {z | ‖(z : ℂ)‖ = 1} = C) (hBo : IsOpen (B \ C))
    {dirs : Finset ℂ} (hdirs : ∀ u ∈ dirs, ‖u‖ = 1)
    (hK₀B : f ⁻¹' K₀ = {z : closedBall (0 : ℂ) 1 | (z : ℂ) ∈ star dirs})
    {u₁ : closedBall (0 : ℂ) 1}
    (hu₁ : (u₁ : ℂ) ∈ dirs) (hcross : CrossesAt K₀ C (f u₁)) {U : Set S} (hU : IsOpen U)
    (hyU : f u₁ ∈ U) (c₀ : ℝ) {R : ℝ} (hR : 0 < R) :
    ∃ (e : OpenPartialHomeomorph S ℂ) (c : ℝ), c₀ ≤ c ∧ 0 < c ∧ f u₁ ∈ e.source ∧
      e (f u₁) = 0 ∧ e.source ⊆ U ∧ e.target = {w | |w.re| + |w.im| < R} ∧
      (∀ x ∈ e.source, (x ∈ K₀ ↔ (e x).im = 0)) ∧
      (∀ x ∈ e.source, (x ∈ B ↔ (e x).re ≤ 0)) ∧
      ∀ z : closedBall (0 : ℂ) 1, f z ∈ e.source →
        (z : ℂ) = u₁ * Complex.exp (e (f z) / c) := by
  classical
  have hB : IsDisk B C := ⟨f, hf, hfB, hfC⟩
  have hnu₁ : ‖(u₁ : ℂ)‖ = 1 := hdirs _ hu₁
  have hu₁0 : (u₁ : ℂ) ≠ 0 := fun h => by
    rw [h, norm_zero] at hnu₁
    exact zero_ne_one hnu₁
  obtain ⟨e₀, r₀, hr₀, hy₀, hy0, hball₀, hK₀e, hCe, hside⟩ := hcross.exists_chart_left hB hBo
  -- the inverse of the parametrisation
  have : Nonempty (closedBall (0 : ℂ) 1) := ⟨u₁⟩
  set ψ : S → ℂ := fun x => (Function.invFun f x : closedBall (0 : ℂ) 1) with hψ
  have hψf : ∀ z, ψ (f z) = z := fun z => by
    simp only [hψ]
    rw [Function.leftInverse_invFun hf.injective z]
  have hψc : ContinuousOn ψ B := by
    have h1 : ContinuousOn (Function.invFun f) B := by
      rw [hf.isInducing.continuousOn_iff]
      refine continuousOn_id.congr fun x hx => ?_
      rw [← hfB] at hx
      exact Function.invFun_eq hx
    exact continuous_subtype_val.comp_continuousOn h1
  have hmemK : ∀ z : closedBall (0 : ℂ) 1, f z ∈ K₀ ↔ (z : ℂ) ∈ star dirs := fun z =>
    Set.ext_iff.1 hK₀B z
  have hmemC : ∀ z : closedBall (0 : ℂ) 1, f z ∈ C ↔ ‖(z : ℂ)‖ = 1 := fun z => by
    rw [← hfC]
    exact ⟨fun ⟨z', hz', h⟩ => by rw [← hf.injective h]; exact hz', fun h => ⟨z, h, rfl⟩⟩
  obtain ⟨δ, hδ, hδ1, hδdirs⟩ := exists_pos_forall_two_mul_le_norm_sub dirs u₁
  -- the points of the chart inside the disc, as points of the unit disc
  set g : ℂ → ℂ := fun w => ψ (e₀.symm w) with hg
  have hsymm : ∀ w ∈ ball (0 : ℂ) r₀, e₀.symm w ∈ e₀.source ∧ e₀ (e₀.symm w) = w := fun w hw =>
    ⟨e₀.map_target (hball₀ hw), e₀.right_inv (hball₀ hw)⟩
  have hin : ∀ w ∈ ball (0 : ℂ) r₀, w.re ≤ 0 →
      ∃ z : closedBall (0 : ℂ) 1, f z = e₀.symm w ∧ g w = z := by
    intro w hw hre
    obtain ⟨h1, h2⟩ := hsymm w hw
    have h3 : e₀.symm w ∈ B := (hside _ h1 (by rw [h2]; exact hw)).2 (by rw [h2]; exact hre)
    rw [← hfB] at h3
    obtain ⟨z, hz⟩ := h3
    exact ⟨z, hz, by simp only [hg]; rw [← hz, hψf]⟩
  have hgc : ContinuousOn g (ball (0 : ℂ) r₀ ∩ {w | w.re ≤ 0}) := by
    refine hψc.comp (e₀.continuousOn_symm.mono fun w hw => hball₀ hw.1) fun w hw => ?_
    obtain ⟨z, hz, -⟩ := hin w hw.1 hw.2
    rw [← hz, ← hfB]
    exact mem_range_self z
  have hsymm0 : e₀.symm 0 = f u₁ := by
    have h1 := e₀.left_inv hy₀
    rwa [hy0] at h1
  have hg0 : g 0 = u₁ := by
    simp only [hg]
    rw [hsymm0, hψf]
  -- a smaller ball
  obtain ⟨r₁, hr₁, hr₁g⟩ : ∃ r₁ > 0, ∀ w ∈ ball (0 : ℂ) r₀ ∩ {w | w.re ≤ 0}, ‖w‖ < r₁ →
      ‖g w - u₁‖ < δ := by
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) r₀ ∩ {w | w.re ≤ 0} := ⟨mem_ball_self hr₀, by simp⟩
    obtain ⟨r₁, hr₁, h⟩ := Metric.continuousWithinAt_iff.1 (hgc 0 h0) δ hδ
    refine ⟨r₁, hr₁, fun w hw hwr => ?_⟩
    have := h hw (by rwa [dist_zero_right])
    rwa [hg0, dist_eq_norm] at this
  obtain ⟨r₂, hr₂, hr₂U⟩ : ∃ r₂ > 0, ball (0 : ℂ) r₂ ⊆ e₀.target ∩ e₀.symm ⁻¹' U := by
    have hW : IsOpen (e₀.target ∩ e₀.symm ⁻¹' U) := e₀.symm.isOpen_inter_preimage hU
    have h0W : (0 : ℂ) ∈ e₀.target ∩ e₀.symm ⁻¹' U := by
      refine ⟨hy0 ▸ e₀.map_source hy₀, ?_⟩
      rw [mem_preimage, ← hy0, e₀.left_inv hy₀]
      exact hyU
    exact Metric.isOpen_iff.1 hW 0 h0W
  set r : ℝ := min r₀ (min r₁ r₂) with hr
  have hrpos : 0 < r := lt_min hr₀ (lt_min hr₁ hr₂)
  have hrr₀ : ball (0 : ℂ) r ⊆ ball 0 r₀ := ball_subset_ball (min_le_left _ _)
  have hgin : ∀ w ∈ ball (0 : ℂ) r, w.re ≤ 0 → ∃ z : closedBall (0 : ℂ) 1,
      f z = e₀.symm w ∧ g w = z ∧ ‖(z : ℂ) - u₁‖ < δ := by
    intro w hw hre
    obtain ⟨z, hz, hgz⟩ := hin w (hrr₀ hw) hre
    refine ⟨z, hz, hgz, ?_⟩
    rw [← hgz]
    exact hr₁g w ⟨hrr₀ hw, hre⟩ (lt_of_lt_of_le (mem_ball_zero_iff.1 hw)
      ((min_le_right _ _).trans (min_le_left _ _)))
  have hslit : ∀ z : ℂ, ‖z - u₁‖ < δ → z / u₁ ∈ Complex.slitPlane := by
    intro z hz
    have h1 : z / u₁ = 1 + (z - u₁) / u₁ := by field_simp; ring
    rw [h1]
    refine Complex.mem_slitPlane_of_norm_lt_one ?_
    rw [norm_div, hnu₁, div_one]
    exact lt_of_lt_of_le hz hδ1
  -- the logarithmic polar coordinate on the left half of the ball
  set Lg : ℂ → ℂ := fun w => Complex.log (g w / u₁) with hLg
  have hLexp : ∀ w ∈ ball (0 : ℂ) r, w.re ≤ 0 → ∀ z : closedBall (0 : ℂ) 1, g w = z →
      (z : ℂ) = u₁ * Complex.exp (Lg w) := by
    intro w hw hre z hz
    obtain ⟨z', -, hz', hzδ⟩ := hgin w hw hre
    have hzz : (z' : ℂ) = z := by rw [← hz', hz]
    simp only [hLg]
    rw [hz, Complex.exp_log (Complex.slitPlane_ne_zero (hslit z (hzz ▸ hzδ))),
      mul_div_cancel₀ _ hu₁0]
  have hLre : ∀ w ∈ ball (0 : ℂ) r, w.re ≤ 0 → (Lg w).re ≤ 0 ∧ ((Lg w).re = 0 ↔ w.re = 0) := by
    intro w hw hre
    obtain ⟨z, hfz, hgz, hzδ⟩ := hgin w hw hre
    obtain ⟨h1, h2⟩ := hsymm w (hrr₀ hw)
    have hre' : (Lg w).re = Real.log ‖(z : ℂ)‖ := by
      simp only [hLg]
      rw [Complex.log_re, hgz, norm_div, hnu₁, div_one]
    have hz1 : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
    have hz0 : 0 < ‖(z : ℂ)‖ := by
      rw [norm_pos_iff]
      intro h0
      have := Complex.slitPlane_ne_zero (hslit z hzδ)
      rw [h0, zero_div] at this
      exact this rfl
    refine ⟨hre' ▸ Real.log_nonpos hz0.le hz1, ?_⟩
    rw [hre']
    have h3 : Real.log ‖(z : ℂ)‖ = 0 ↔ ‖(z : ℂ)‖ = 1 := by
      constructor
      · intro h
        rcases Real.log_eq_zero.1 h with h | h | h
        · exact absurd h hz0.ne'
        · exact h
        · linarith
      · intro h
        rw [h, Real.log_one]
    rw [h3, ← hmemC z, hfz, hCe _ h1, h2]
  have hLim : ∀ w ∈ ball (0 : ℂ) r, w.re ≤ 0 → ((Lg w).im = 0 ↔ w.im = 0) := by
    intro w hw hre
    obtain ⟨z, hfz, hgz, hzδ⟩ := hgin w hw hre
    obtain ⟨h1, h2⟩ := hsymm w (hrr₀ hw)
    have hK : w.im = 0 ↔ (z : ℂ) ∈ star dirs := by
      rw [← hmemK z, hfz, hK₀e _ h1, h2]
    rw [hK]
    have him : (Lg w).im = Complex.arg ((z : ℂ) / u₁) := by
      simp only [hLg]
      rw [Complex.log_im, hgz]
    rw [him, Complex.arg_eq_zero_iff]
    constructor
    · rintro ⟨h3, h4⟩
      refine ⟨u₁, hu₁, ((z : ℂ) / u₁).re, h3, ?_⟩
      have h5 : (z : ℂ) / u₁ = (((z : ℂ) / u₁).re : ℂ) := Complex.ext rfl (by simpa using h4)
      rw [← h5, div_mul_cancel₀ _ hu₁0]
    · rintro ⟨u, hu, t, ht, hzt⟩
      have huu : u = u₁ := by
        by_contra hne
        have h3 := hδdirs u hu hne
        have h4 := norm_sub_le_two_mul_norm_mul_sub (hdirs u hu) hnu₁ ht
        rw [← hzt] at h4
        linarith
      rw [hzt, huu, mul_div_assoc, div_self hu₁0, mul_one]
      exact ⟨by simpa using ht, by simp⟩
  have hLc : ContinuousOn Lg (ball (0 : ℂ) r ∩ {w | w.re ≤ 0}) := by
    refine ContinuousOn.clog ((hgc.mono fun w hw => ⟨hrr₀ hw.1, hw.2⟩).div_const _) ?_
    intro w hw
    obtain ⟨z, -, hgz, hzδ⟩ := hgin w hw.1 hw.2
    rw [hgz]
    exact hslit z hzδ
  have hLinj : ∀ w ∈ ball (0 : ℂ) r, w.re ≤ 0 → ∀ w' ∈ ball (0 : ℂ) r, w'.re ≤ 0 →
      Lg w = Lg w' → w = w' := by
    intro w hw hre w' hw' hre' h
    obtain ⟨z, hfz, hgz, -⟩ := hgin w hw hre
    obtain ⟨z', hfz', hgz', -⟩ := hgin w' hw' hre'
    have h1 : (z : ℂ) = z' := by
      rw [hLexp w hw hre z hgz, hLexp w' hw' hre' z' hgz', h]
    have h2 : e₀.symm w = e₀.symm w' := by rw [← hfz, ← hfz', Subtype.ext h1]
    rw [← (hsymm w (hrr₀ hw)).2, ← (hsymm w' (hrr₀ hw')).2, h2]
  have hL0 : Lg 0 = 0 := by
    simp only [hLg]
    rw [hg0, div_self hu₁0, Complex.log_one]
  -- the extension to the right half of the ball
  set q : ℂ → ℂ := fun w => ((w.im : ℝ) : ℂ) * Complex.I with hq
  have hqball : ∀ w ∈ ball (0 : ℂ) r, q w ∈ ball (0 : ℂ) r ∧ (q w).re = 0 ∧ (q w).im = w.im := by
    intro w hw
    refine ⟨?_, by simp [hq], by simp [hq]⟩
    rw [mem_ball_zero_iff] at hw ⊢
    have h1 : ‖q w‖ = |w.im| := by simp [hq]
    rw [h1]
    exact lt_of_le_of_lt (Complex.abs_im_le_norm w) hw
  have hqeq : ∀ w : ℂ, w.re = 0 → q w = w := fun w h =>
    Complex.ext (by simp [hq, h]) (by simp [hq])
  set lam : ℂ → ℂ := fun w =>
    if w.re ≤ 0 then Lg w else ((w.re : ℝ) : ℂ) + (((Lg (q w)).im : ℝ) : ℂ) * Complex.I with hlam
  have hlam_left : ∀ w : ℂ, w.re ≤ 0 → lam w = Lg w := fun w h => if_pos h
  have hlam_right : ∀ w : ℂ, 0 < w.re →
      lam w = ((w.re : ℝ) : ℂ) + (((Lg (q w)).im : ℝ) : ℂ) * Complex.I :=
    fun w h => if_neg (not_le.2 h)
  have hlam_re : ∀ w ∈ ball (0 : ℂ) r, ((lam w).re ≤ 0 ↔ w.re ≤ 0) := by
    intro w hw
    by_cases hre : w.re ≤ 0
    · rw [hlam_left w hre]
      exact ⟨fun _ => hre, fun _ => (hLre w hw hre).1⟩
    · rw [hlam_right w (not_le.1 hre)]
      simp
  have hlam_im : ∀ w ∈ ball (0 : ℂ) r, ((lam w).im = 0 ↔ w.im = 0) := by
    intro w hw
    by_cases hre : w.re ≤ 0
    · rw [hlam_left w hre]
      exact hLim w hw hre
    · rw [hlam_right w (not_le.1 hre)]
      obtain ⟨h1, h2, h3⟩ := hqball w hw
      have := hLim (q w) h1 h2.le
      rw [h3] at this
      simpa using this
  have hlamc : ContinuousOn lam (ball (0 : ℂ) r) := by
    refine ContinuousOn.if ?_ ?_ ?_
    · rintro w ⟨hw, hfr⟩
      rw [Complex.frontier_setOfPred_re_le] at hfr
      have hw0 : w.re = 0 := hfr
      have h1 := (hLre w hw hw0.le).2.2 hw0
      rw [hqeq w hw0, hw0]
      exact Complex.ext (by simp [h1]) (by simp)
    · rw [closure_eq_iff_isClosed.2 (isClosed_le Complex.continuous_re continuous_const)]
      exact hLc
    · have h1 : {w : ℂ | ¬ w.re ≤ 0} = {w : ℂ | 0 < w.re} := by
        ext w
        simp
      rw [h1]
      refine (Continuous.continuousOn (by fun_prop)).add (ContinuousOn.mul ?_ continuousOn_const)
      refine Complex.continuous_ofReal.comp_continuousOn
        (Complex.continuous_im.comp_continuousOn ?_)
      refine hLc.comp (Continuous.continuousOn (by fun_prop)) fun w hw => ?_
      obtain ⟨h2, h3, -⟩ := hqball w hw.1
      exact ⟨h2, h3.le⟩
  have hlaminj : InjOn lam (ball (0 : ℂ) r) := by
    intro w hw w' hw' h
    by_cases hre : w.re ≤ 0 <;> by_cases hre' : w'.re ≤ 0
    · rw [hlam_left w hre, hlam_left w' hre'] at h
      exact hLinj w hw hre w' hw' hre' h
    · have h1 := (hlam_re w hw).2 hre
      rw [h, hlam_re w' hw'] at h1
      exact absurd h1 hre'
    · have h1 := (hlam_re w' hw').2 hre'
      rw [← h, hlam_re w hw] at h1
      exact absurd h1 hre
    · rw [hlam_right w (not_le.1 hre), hlam_right w' (not_le.1 hre')] at h
      have h1 : w.re = w'.re := by simpa using congrArg Complex.re h
      have h2 : (Lg (q w)).im = (Lg (q w')).im := by simpa using congrArg Complex.im h
      obtain ⟨hq1, hq2, hq3⟩ := hqball w hw
      obtain ⟨hq1', hq2', hq3'⟩ := hqball w' hw'
      have h3 : Lg (q w) = Lg (q w') :=
        Complex.ext (by rw [(hLre _ hq1 hq2.le).2.2 hq2, (hLre _ hq1' hq2'.le).2.2 hq2']) h2
      have h4 := hLinj _ hq1 hq2.le _ hq1' hq2'.le h3
      have h5 : w.im = w'.im := by rw [← hq3, ← hq3', h4]
      exact Complex.ext h1 h5
  have hlam0 : lam 0 = 0 := by rw [hlam_left 0 (by simp), hL0]
  -- the scale
  have hopen : IsOpen (lam '' ball (0 : ℂ) r) :=
    Complex.isOpen_image_of_continuousOn_of_injOn isOpen_ball hlamc hlaminj
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.isOpen_iff.1 hopen 0 ⟨0, mem_ball_self hrpos, hlam0⟩
  set c : ℝ := max c₀ (max 1 (R / ρ)) with hc
  have hc1 : 1 ≤ c := (le_max_left _ _).trans (le_max_right _ _)
  have hcpos : 0 < c := lt_of_lt_of_le one_pos hc1
  have hcρ : R ≤ c * ρ := by
    have h1 : R / ρ ≤ c := (le_max_right _ _).trans (le_max_right _ _)
    rw [div_le_iff₀ hρ] at h1
    exact h1
  set D : Set ℂ := {w | |w.re| + |w.im| < R} with hD
  have hDo : IsOpen D :=
    isOpen_lt ((continuous_abs.comp Complex.continuous_re).add
      (continuous_abs.comp Complex.continuous_im)) continuous_const
  set Lam : ℂ → ℂ := fun w => (c : ℂ) * lam w with hLam
  have hLamc : ContinuousOn Lam (ball (0 : ℂ) r) := continuousOn_const.mul hlamc
  have hLaminj : InjOn Lam (ball (0 : ℂ) r) := fun w hw w' hw' h =>
    hlaminj hw hw' (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hcpos.ne') h)
  set W : Set ℂ := ball (0 : ℂ) r ∩ Lam ⁻¹' D with hW
  have hWo : IsOpen W := hLamc.isOpen_inter_preimage isOpen_ball hDo
  have hWimg : Lam '' W = D := by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw.2
    · intro hv
      have h1 : v / c ∈ ball (0 : ℂ) ρ := by
        rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hcpos.le,
          div_lt_iff₀ hcpos]
        have h2 : ‖v‖ < R := lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im v) hv
        nlinarith
      obtain ⟨w, hw, hwv⟩ := hρsub h1
      have h3 : Lam w = v := by
        simp only [hLam]
        rw [hwv, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hcpos.ne')]
      exact ⟨w, ⟨hw, by rw [mem_preimage, h3]; exact hv⟩, h3⟩
  -- the chart of the plane
  have hχopen : IsOpenMap (W.domRestrict Lam) := by
    intro V hV
    have h1 : W.domRestrict Lam '' V = Lam '' (Subtype.val '' V) := by
      rw [image_image]
      rfl
    rw [h1]
    exact Complex.isOpen_image_of_continuousOn_of_injOn (hWo.isOpenMap_subtype_val V hV)
      (hLamc.mono fun w hw => by obtain ⟨v, -, rfl⟩ := hw; exact v.2.1)
      (hLaminj.mono fun w hw => by obtain ⟨v, -, rfl⟩ := hw; exact v.2.1)
  set χ : OpenPartialHomeomorph ℂ ℂ :=
    OpenPartialHomeomorph.ofContinuousOpenRestrict
      ((hLaminj.mono inter_subset_left).toPartialEquiv Lam W)
      (hLamc.mono inter_subset_left) hχopen hWo with hχ
  have hχs : χ.source = W := rfl
  have hχt : χ.target = D := hWimg
  have hχa : ∀ w, χ w = Lam w := fun w => rfl
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hcpos.ne'
  have hsrc : ∀ x, x ∈ (e₀.trans χ).source ↔ x ∈ e₀.source ∧ e₀ x ∈ W := fun x => by
    rw [OpenPartialHomeomorph.trans_source, hχs]
    rfl
  have happ : ∀ x, (e₀.trans χ) x = Lam (e₀ x) := fun x => rfl
  have hWr : ∀ w ∈ W, w ∈ ball (0 : ℂ) r := fun w hw => hw.1
  have h0W : (0 : ℂ) ∈ W := by
    refine ⟨mem_ball_self hrpos, ?_⟩
    rw [mem_preimage]
    simp only [hLam]
    rw [hlam0, mul_zero]
    simpa [hD] using hR
  refine ⟨e₀.trans χ, c, (le_max_left _ _), hcpos, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hsrc _).2 ⟨hy₀, hy0 ▸ h0W⟩
  · rw [happ, hy0]
    simp only [hLam]
    rw [hlam0, mul_zero]
  · intro x hx
    obtain ⟨hx₀, hxW⟩ := (hsrc x).1 hx
    have h1 : e₀ x ∈ ball (0 : ℂ) r₂ :=
      ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) (hWr _ hxW)
    have h2 := (hr₂U h1).2
    rwa [mem_preimage, e₀.left_inv hx₀] at h2
  · rw [OpenPartialHomeomorph.trans_target, hχt]
    refine inter_eq_left.2 fun v hv => ?_
    have h1 : χ.symm v ∈ χ.source := χ.map_target (hχt ▸ hv)
    exact hball₀ (hrr₀ (hWr _ (hχs ▸ h1)))
  · intro x hx
    obtain ⟨hx₀, hxW⟩ := (hsrc x).1 hx
    rw [happ, hK₀e x hx₀, ← hlam_im _ (hWr _ hxW)]
    simp only [hLam]
    rw [Complex.im_ofReal_mul]
    constructor
    · intro h
      rw [h, mul_zero]
    · intro h
      exact (mul_eq_zero.1 h).resolve_left hcpos.ne'
  · intro x hx
    obtain ⟨hx₀, hxW⟩ := (hsrc x).1 hx
    rw [happ, hside x hx₀ (hrr₀ (hWr _ hxW)), ← hlam_re _ (hWr _ hxW)]
    simp only [hLam]
    rw [Complex.re_ofReal_mul]
    constructor
    · intro h
      exact mul_nonpos_of_nonneg_of_nonpos hcpos.le h
    · intro h
      by_contra hpos
      exact absurd h (not_le.2 (mul_pos hcpos (not_le.1 hpos)))
  · intro z hz
    obtain ⟨hz₀, hzW⟩ := (hsrc _).1 hz
    have hzr := hWr _ hzW
    have hre : (e₀ (f z)).re ≤ 0 :=
      (hside _ hz₀ (hrr₀ hzr)).1 (hfB ▸ mem_range_self z)
    have hgz : g (e₀ (f z)) = z := by
      simp only [hg]
      rw [e₀.left_inv hz₀, hψf]
    rw [happ]
    simp only [hLam]
    rw [mul_div_cancel_left₀ _ hc0, hlam_left _ hre]
    exact hLexp _ hzr hre z hgz

end MarkedSurface
