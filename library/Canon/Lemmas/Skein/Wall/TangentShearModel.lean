/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.CupDefs
import Canon.Lemmas.Analysis.PeriodicReparam
import Canon.Lemmas.Analysis.SmoothDivision

/-!
# The shear at a tangential crossing of the wall: the model in `ℝ³`

A band of a tangle may cross the wall in a vertical segment to which it is tangent: in
coordinates `(x, y, z)` with the wall `x = 0` and the height `z`, the band over the curve
`x = y³`.  A shear `x ↦ x + l * c z * (y - y₀)` along the first coordinate, with a suitable
smooth function `c` of the height, makes the crossing transverse, fixes the segment, and keeps
the two halves of the band near the segment on their sides of the wall at all times
`0 ≤ l ≤ 1`.  This file gives the coefficient `c` and the estimates; no manifold appears.

## Main definitions

* `Skein.IsHalfBand ε y₀ lo hi τ₁ p`: the map `p` of the half-strip `[0, τ₁] × [-1, 1]` is a
  half-band which ends on the wall in the vertical segment over `(0, y₀)` between the heights
  `lo` and `hi` and lies on the side `ε x > 0` of the wall.

## Main results

* `Skein.exists_continuous_mul_eq_sub`: Hadamard's lemma with a parameter.
* `Skein.exists_pos_forall_add_mul_pos`: the sign estimate near the end.
* `Skein.IsHalfBand.exists_contDiff_param`: the parameter of the end as a smooth function of the
  height.
* `Skein.exists_shearCoeff`: the coefficient of the shear for two half-bands which end on the
  same segment from the two sides of the wall.
* `Skein.exists_shearCoeff_of_twoSided`: the same for the two halves of one smooth band.
-/

open Set Filter Topology Function
open scoped ContDiff

noncomputable section

namespace Skein

/-! ### The quotient by the distance to the end -/

/-- **Hadamard's lemma with a parameter.**  A smooth function of `(τ, s)` minus its value at
`τ = 0` is `τ` times a continuous function, whose value at `τ = 0` is the derivative in `τ`. -/
theorem exists_continuous_mul_eq_sub {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) :
    ∃ Q : ℝ × ℝ → ℝ, Continuous Q ∧ (∀ τ s, τ * Q (τ, s) = F (τ, s) - F (0, s)) ∧
      ∀ s, Q (0, s) = deriv (fun τ => F (τ, s)) 0 := by
  have hsec : ∀ s, ContDiff ℝ ∞ fun τ : ℝ => F (τ, s) := fun s =>
    hF.comp (contDiff_id.prodMk contDiff_const)
  refine ⟨fun p => SmoothDivision.hadamard (fun τ => F (τ, p.2)) 0 p.1, ?_, fun τ s => ?_,
    fun s => ?_⟩
  · have hd : ∀ (s x : ℝ), deriv (fun τ => F (τ, s)) x = fderiv ℝ F (x, s) (1, 0) := by
      intro s x
      have h1 : HasDerivAt (fun τ : ℝ => ((τ, s) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) x :=
        (hasDerivAt_id' x).prodMk (hasDerivAt_const x s)
      have h2 : HasFDerivAt F (fderiv ℝ F (x, s)) ((fun τ : ℝ => ((τ, s) : ℝ × ℝ)) x) :=
        (hF.differentiable (by simp) _).hasFDerivAt
      exact (h2.comp_hasDerivAt x h1).deriv
    have hc : Continuous (Function.uncurry fun (p : ℝ × ℝ) (t : ℝ) =>
        deriv (fun τ => F (τ, p.2)) (0 + t * (p.1 - 0))) := by
      have h3 : Continuous fun q : (ℝ × ℝ) × ℝ =>
          fderiv ℝ F (0 + q.2 * (q.1.1 - 0), q.1.2) (1, 0) := by
        have h4 : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by simp)
        exact (h4.comp (by fun_prop)).clm_apply continuous_const
      refine h3.congr fun q => ?_
      simp only [Function.uncurry]
      rw [hd]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc 0 1
  · have := SmoothDivision.sub_mul_hadamard (hsec s) 0 τ
    simpa using this
  · exact SmoothDivision.hadamard_self _ 0

/-- **The sign estimate of a shear at a tangential end.**  On the half-strip `[0, τ₁] × [-1, 1]`
let `A`, `B`, `κ` be continuous, `A` positive off the line `τ = 0`; on this line let `κ * B` be
nonnegative, and positive where `A` vanishes.  Then near the line `A + l * κ * B` is positive off
the line, for all `l` in `[0, 1]` at once. -/
theorem exists_pos_forall_add_mul_pos {τ₁ : ℝ} (hτ₁ : 0 < τ₁) {A B κ : ℝ × ℝ → ℝ}
    (hA : ContinuousOn A (Icc 0 τ₁ ×ˢ Icc (-1 : ℝ) 1))
    (hB : ContinuousOn B (Icc 0 τ₁ ×ˢ Icc (-1 : ℝ) 1))
    (hκ : ContinuousOn κ (Icc 0 τ₁ ×ˢ Icc (-1 : ℝ) 1))
    (hpos : ∀ p ∈ Icc 0 τ₁ ×ˢ Icc (-1 : ℝ) 1, 0 < p.1 → 0 < A p)
    (h0 : ∀ s ∈ Icc (-1 : ℝ) 1, 0 ≤ κ (0, s) * B (0, s))
    (h1 : ∀ s ∈ Icc (-1 : ℝ) 1, A (0, s) = 0 → 0 < κ (0, s) * B (0, s)) :
    (∀ s ∈ Icc (-1 : ℝ) 1, 0 < A (0, s) + κ (0, s) * B (0, s)) ∧
    ∃ τ₀ ∈ Ioc 0 τ₁, ∀ p ∈ Icc 0 τ₁ ×ˢ Icc (-1 : ℝ) 1, 0 < p.1 → p.1 ≤ τ₀ →
      ∀ l ∈ Icc (0 : ℝ) 1, 0 < A p + l * (κ p * B p) := by
  set D : Set (ℝ × ℝ) := Icc 0 τ₁ ×ˢ Icc (-1 : ℝ) 1 with hD
  have hκB : ContinuousOn (fun p => κ p * B p) D := hκ.mul hB
  have hA0 : ∀ s ∈ Icc (-1 : ℝ) 1, 0 ≤ A (0, s) := by
    intro s hs
    have hmem : ((0 : ℝ), s) ∈ D := ⟨⟨le_rfl, hτ₁.le⟩, hs⟩
    -- limit of positive values
    have hlim : Tendsto (fun τ : ℝ => A (τ, s)) (𝓝[Ioc 0 τ₁] 0) (𝓝 (A (0, s))) := by
      have h2 : Tendsto (fun τ : ℝ => ((τ, s) : ℝ × ℝ)) (𝓝[Ioc 0 τ₁] 0) (𝓝[D] (0, s)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · exact (Continuous.prodMk_left s).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with τ hτ
          exact ⟨⟨hτ.1.le, hτ.2⟩, hs⟩
      exact (hA (0, s) hmem).tendsto.comp h2
    have : (𝓝[Ioc 0 τ₁] (0 : ℝ)).NeBot := by
      have : (𝓝[Ioo 0 τ₁] (0 : ℝ)).NeBot := left_nhdsWithin_Ioo_neBot hτ₁
      exact this.mono (nhdsWithin_mono _ Ioo_subset_Ioc_self)
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact (hpos (τ, s) ⟨⟨hτ.1.le, hτ.2⟩, hs⟩ hτ.1).le
  refine ⟨fun s hs => ?_, ?_⟩
  · rcases (hA0 s hs).eq_or_lt with hz | hz
    · have := h1 s hs hz.symm
      linarith
    · have := h0 s hs
      linarith
  -- near every point of the line
  have hloc : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ᶠ p in 𝓝[D] ((0 : ℝ), s), 0 < p.1 →
      ∀ l ∈ Icc (0 : ℝ) 1, 0 < A p + l * (κ p * B p) := by
    intro s hs
    have hmem : ((0 : ℝ), s) ∈ D := ⟨⟨le_rfl, hτ₁.le⟩, hs⟩
    rcases (hA0 s hs).eq_or_lt with hz | hz
    · -- tangential: `κ B > 0` near the point
      have h2 := h1 s hs hz.symm
      have h3 : ∀ᶠ p in 𝓝[D] ((0 : ℝ), s), 0 < κ p * B p :=
        (hκB (0, s) hmem).eventually (lt_mem_nhds h2)
      filter_upwards [h3, self_mem_nhdsWithin] with p hp hpD hp1 l hl
      have := hpos p hpD hp1
      have := mul_nonneg hl.1 hp.le
      linarith
    · -- transverse: `A > c` and `κ B > -c` near the point
      have h2 := h0 s hs
      have h3 : ∀ᶠ p in 𝓝[D] ((0 : ℝ), s), A (0, s) / 2 < A p :=
        (hA (0, s) hmem).eventually (lt_mem_nhds (by linarith))
      have h4 : ∀ᶠ p in 𝓝[D] ((0 : ℝ), s), -(A (0, s) / 2) < κ p * B p :=
        (hκB (0, s) hmem).eventually (lt_mem_nhds (by linarith))
      filter_upwards [h3, h4] with p hp3 hp4 _ l hl
      have h5 : -(A (0, s) / 2) ≤ l * (κ p * B p) := by
        rcases le_or_gt 0 (κ p * B p) with h | h
        · have := mul_nonneg hl.1 h
          linarith
        · have : κ p * B p ≤ l * (κ p * B p) := by nlinarith [hl.1, hl.2]
          linarith
      linarith
  -- compactness of the line
  have hcomp : IsCompact (Icc (-1 : ℝ) 1) := isCompact_Icc
  have key : ∀ s ∈ Icc (-1 : ℝ) 1, ∃ ε > 0, ∀ p ∈ D, p.1 < ε → |p.2 - s| < ε → 0 < p.1 →
      ∀ l ∈ Icc (0 : ℝ) 1, 0 < A p + l * (κ p * B p) := by
    intro s hs
    have h := hloc s hs
    rw [Filter.Eventually, mem_nhdsWithin_iff_exists_mem_nhds_inter] at h
    obtain ⟨U, hU, hUD⟩ := h
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
    refine ⟨ε, hε, fun p hp hp1 hp2 hpos' => ?_⟩
    have hpU : p ∈ Metric.ball ((0 : ℝ), s) ε := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero,
        abs_of_nonneg hp.1.1]
      exact ⟨hp1, hp2⟩
    exact hUD ⟨hball hpU, hp⟩ hpos'
  choose! ε hε hεp using key
  obtain ⟨F, hF, hFfin, hcov⟩ := hcomp.elim_finite_subcover_image (b := Icc (-1 : ℝ) 1)
    (c := fun s => Metric.ball s (ε s)) (fun s _ => Metric.isOpen_ball)
    (fun s hs => mem_iUnion₂.2 ⟨s, hs, Metric.mem_ball_self (hε s hs)⟩)
  by_cases hFe : F = ∅
  · exfalso
    subst hFe
    have : (0 : ℝ) ∈ (⋃ i ∈ (∅ : Set ℝ), Metric.ball i (ε i)) := hcov ⟨by norm_num, by norm_num⟩
    simp at this
  have hFne : F.Nonempty := nonempty_iff_ne_empty.2 hFe
  obtain ⟨s₀, hs₀F, hs₀min⟩ := hFfin.exists_minimalFor ε F hFne
  have hmin : ∀ s ∈ F, ε s₀ ≤ ε s := by
    intro s hs
    by_contra hlt
    push Not at hlt
    exact absurd (hs₀min hs hlt.le) (not_le.2 hlt)
  refine ⟨min (ε s₀ / 2) τ₁, ⟨lt_min (half_pos (hε s₀ (hF hs₀F))) hτ₁, min_le_right _ _⟩,
    fun p hp hp0 hple l hl => ?_⟩
  obtain ⟨s, hsF, hps⟩ := mem_iUnion₂.1 (hcov hp.2)
  refine hεp s (hF hsF) p hp ?_ ?_ hp0 l hl
  · have := hmin s hsF
    have := hε s₀ (hF hs₀F)
    have := min_le_left (ε s₀ / 2) τ₁
    linarith
  · rwa [Metric.mem_ball, Real.dist_eq] at hps


/-! ### Half-bands ending on the wall -/

/-- In the coordinates `(x, y, z)` of `ℝ³`, with the wall `x = 0` and the height `z`, the map `p`
of the half-strip `[0, τ₁] × [-1, 1]` is a *half-band ending on the wall* on the side `ε x > 0`:
its end `τ = 0` is the vertical segment over `(0, y₀)` between the heights `lo` and `hi`, run
through upwards with positive speed; off its end it lies on the side `ε x > 0` of the wall; and
it leaves its end with nonzero horizontal velocity.  (The map is smooth on the plane, but only
its values on the half-strip matter.) -/
structure IsHalfBand (ε y₀ lo hi τ₁ : ℝ) (p : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- The map is smooth. -/
  contDiff : ContDiff ℝ ∞ p
  /-- The end lies on the wall. -/
  apply_zero : ∀ s ∈ Icc (-1 : ℝ) 1, p (0, s) 0 = 0
  /-- The end lies over the point `y₀` of the wall. -/
  apply_one : ∀ s ∈ Icc (-1 : ℝ) 1, p (0, s) 1 = y₀
  /-- The end starts at the height `lo`. -/
  lo_eq : p (0, -1) 2 = lo
  /-- The end stops at the height `hi`. -/
  hi_eq : p (0, 1) 2 = hi
  /-- The end is run through upwards with positive speed. -/
  deriv_pos : ∀ s ∈ Icc (-1 : ℝ) 1, 0 < deriv (fun s => p (0, s) 2) s
  /-- Off its end the half-band lies on the side `ε x > 0` of the wall. -/
  side : ∀ τ ∈ Ioc 0 τ₁, ∀ s ∈ Icc (-1 : ℝ) 1, 0 < ε * p (τ, s) 0
  /-- The half-band leaves its end with nonzero horizontal velocity. -/
  ne_zero : ∀ s ∈ Icc (-1 : ℝ) 1,
    deriv (fun τ => p (τ, s) 0) 0 ≠ 0 ∨ deriv (fun τ => p (τ, s) 1) 0 ≠ 0

namespace IsHalfBand

variable {ε y₀ lo hi τ₁ : ℝ} {p : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The coordinates of a half-band are smooth functions. -/
theorem contDiff_coord (h : IsHalfBand ε y₀ lo hi τ₁ p) (i : Fin 3) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => p q i :=
  (KRel.contDiff_coord i).comp h.contDiff

/-- The velocity along the band of a coordinate, at the end, is a smooth function of the
transverse variable. -/
theorem contDiff_deriv (h : IsHalfBand ε y₀ lo hi τ₁ p) (i : Fin 3) :
    ContDiff ℝ ∞ fun s : ℝ => deriv (fun τ => p (τ, s) i) 0 := by
  have hF := h.contDiff_coord i
  have hd : ∀ s : ℝ, deriv (fun τ => p (τ, s) i) 0 =
      fderiv ℝ (fun q : ℝ × ℝ => p q i) (0, s) (1, 0) := by
    intro s
    have h1 : HasDerivAt (fun τ : ℝ => ((τ, s) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) 0 :=
      (hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) s)
    have h2 : HasFDerivAt (fun q : ℝ × ℝ => p q i) (fderiv ℝ (fun q : ℝ × ℝ => p q i) (0, s))
        ((fun τ : ℝ => ((τ, s) : ℝ × ℝ)) 0) :=
      (hF.differentiable (by simp) _).hasFDerivAt
    exact (h2.comp_hasDerivAt 0 h1).deriv
  have h3 : ContDiff ℝ ∞ (fderiv ℝ fun q : ℝ × ℝ => p q i) := hF.fderiv_right (by simp)
  have h4 : ContDiff ℝ ∞ fun s : ℝ => fderiv ℝ (fun q : ℝ × ℝ => p q i) (0, s) (1, 0) :=
    (h3.comp (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const
  have h5 : (fun s : ℝ => deriv (fun τ => p (τ, s) i) 0) =
      fun s : ℝ => fderiv ℝ (fun q : ℝ × ℝ => p q i) (0, s) (1, 0) := funext hd
  rw [h5]
  exact h4

/-- The height along the end of a half-band is a smooth function. -/
theorem contDiff_height (h : IsHalfBand ε y₀ lo hi τ₁ p) :
    ContDiff ℝ ∞ fun s : ℝ => p (0, s) 2 :=
  (h.contDiff_coord 2).comp (contDiff_const.prodMk contDiff_id)

/-- The height along the end is strictly increasing. -/
theorem strictMonoOn_height (h : IsHalfBand ε y₀ lo hi τ₁ p) :
    StrictMonoOn (fun s : ℝ => p (0, s) 2) (Icc (-1 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) h.contDiff_height.continuous.continuousOn ?_
  intro s hs
  rw [interior_Icc] at hs
  exact h.deriv_pos s (Ioo_subset_Icc_self hs)

/-- The heights of the end of a half-band lie between `lo` and `hi`. -/
theorem height_mem (h : IsHalfBand ε y₀ lo hi τ₁ p) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    p (0, s) 2 ∈ Icc lo hi := by
  have hm := h.strictMonoOn_height.monotoneOn
  have h1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have h2 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  exact ⟨h.lo_eq ▸ hm h1 hs hs.1, h.hi_eq ▸ hm hs h2 hs.2⟩

/-- **The parameter of the end as a function of the height.**  There is a smooth function on the
line which gives, for every point of the end of a half-band, its transverse parameter as a
function of its height, and which sends the heights between `lo` and `hi` to `[-1, 1]`. -/
theorem exists_contDiff_param (h : IsHalfBand ε y₀ lo hi τ₁ p) :
    ∃ r : ℝ → ℝ, ContDiff ℝ ∞ r ∧ (∀ s ∈ Icc (-1 : ℝ) 1, r (p (0, s) 2) = s) ∧
      ∀ z ∈ Icc lo hi, r z ∈ Icc (-1 : ℝ) 1 ∧ p (0, r z) 2 = z := by
  set η : ℝ → ℝ := fun s => p (0, s) 2 with hη
  have hηs : ContDiff ℝ ∞ η := h.contDiff_height
  have h1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have h2 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  obtain ⟨σ, hσ, hσpos, hση, c', d', hc', hd', hσl, hσr⟩ :=
    SmoothReparam.exists_contDiff_eq_on_Icc (φ := η) (a := -1) (b := 1) (c := min (-2) (η (-1) - 1))
      (d := max 2 (η 1 + 1)) hηs h.deriv_pos
      (lt_of_le_of_lt (min_le_left _ _) (by norm_num)) (by norm_num)
      (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
      (lt_of_le_of_lt (min_le_right _ _) (by linarith))
      (lt_of_lt_of_le (by linarith) (le_max_right _ _))
  have hmono : StrictMono σ := strictMono_of_deriv_pos hσpos
  have hsurj : Surjective σ := by
    intro z
    have hc : Continuous σ := hσ.continuous
    have ha : σ (min z c') ≤ z := by
      rw [hσl _ (min_le_right _ _)]
      exact min_le_left _ _
    have hb : z ≤ σ (max z d') := by
      rw [hσr _ (le_max_right _ _)]
      exact le_max_left _ _
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc (le_trans (min_le_left _ _) (le_max_left _ _))
      hc.continuousOn ⟨ha, hb⟩
    exact ⟨x, hx⟩
  refine ⟨(MonotoneInterpolation.homeomorph σ hσpos hsurj).symm,
    MonotoneInterpolation.contDiff_homeomorph_symm hσ hσpos hsurj, fun s hs => ?_, fun z hz => ?_⟩
  · rw [Homeomorph.symm_apply_eq, MonotoneInterpolation.homeomorph_apply, hση s hs]
  · set x := (MonotoneInterpolation.homeomorph σ hσpos hsurj).symm z with hx
    have hxz : σ x = z := by
      rw [← MonotoneInterpolation.homeomorph_apply hσpos hsurj, hx, Homeomorph.apply_symm_apply]
    have hlo : σ (-1) = lo := by rw [hση _ h1]; exact h.lo_eq
    have hhi : σ 1 = hi := by rw [hση _ h2]; exact h.hi_eq
    have hx1 : x ∈ Icc (-1 : ℝ) 1 := by
      constructor
      · rw [← hmono.le_iff_le, hlo, hxz]
        exact hz.1
      · rw [← hmono.le_iff_le, hhi, hxz]
        exact hz.2
    exact ⟨hx1, hxz ▸ (hση x hx1).symm⟩

end IsHalfBand

/-! ### The coefficient of the shear -/

/-- **The shear at a crossing of the wall which may be tangential.**  Let two half-bands end on
the same vertical segment of the wall `x = 0`, from the two sides, and let their velocities
along the wall at the end, compared at equal heights, never have the same sign.  Then there is a
smooth function `c` of the height such that the shears `x ↦ x + l * c z * (y - y₀)`, for all
`0 ≤ l ≤ 1`, keep the parts of the two half-bands near the end on their sides of the wall, and
for `l = 1` the sheared half-bands leave the wall with nonzero velocity across it. -/
theorem exists_shearCoeff {y₀ lo hi τ₁ : ℝ} (hτ₁ : 0 < τ₁)
    {p₁ p₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (h₁ : IsHalfBand 1 y₀ lo hi τ₁ p₁) (h₂ : IsHalfBand (-1) y₀ lo hi τ₁ p₂)
    (hC : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ s' ∈ Icc (-1 : ℝ) 1, p₁ (0, s) 2 = p₂ (0, s') 2 →
      deriv (fun τ => p₁ (τ, s) 1) 0 * deriv (fun τ => p₂ (τ, s') 1) 0 ≤ 0) :
    ∃ c : ℝ → ℝ, ContDiff ℝ ∞ c ∧
      (∀ s ∈ Icc (-1 : ℝ) 1, 0 < deriv (fun τ => p₁ (τ, s) 0) 0 +
        c (p₁ (0, s) 2) * deriv (fun τ => p₁ (τ, s) 1) 0) ∧
      (∀ s ∈ Icc (-1 : ℝ) 1, deriv (fun τ => p₂ (τ, s) 0) 0 +
        c (p₂ (0, s) 2) * deriv (fun τ => p₂ (τ, s) 1) 0 < 0) ∧
      ∃ τ₀ ∈ Ioc 0 τ₁, ∀ τ ∈ Ioc 0 τ₀, ∀ s ∈ Icc (-1 : ℝ) 1, ∀ l ∈ Icc (0 : ℝ) 1,
        0 < p₁ (τ, s) 0 + l * (c (p₁ (τ, s) 2) * (p₁ (τ, s) 1 - y₀)) ∧
        p₂ (τ, s) 0 + l * (c (p₂ (τ, s) 2) * (p₂ (τ, s) 1 - y₀)) < 0 := by
  obtain ⟨r₁, hr₁, -, hr₁z⟩ := h₁.exists_contDiff_param
  obtain ⟨r₂, hr₂, -, hr₂z⟩ := h₂.exists_contDiff_param
  set β₁ : ℝ → ℝ := fun s => deriv (fun τ => p₁ (τ, s) 1) 0 with hβ₁
  set β₂ : ℝ → ℝ := fun s => deriv (fun τ => p₂ (τ, s) 1) 0 with hβ₂
  have hβ₁s : ContDiff ℝ ∞ β₁ := h₁.contDiff_deriv 1
  have hβ₂s : ContDiff ℝ ∞ β₂ := h₂.contDiff_deriv 1
  set c : ℝ → ℝ := fun z => β₁ (r₁ z) - β₂ (r₂ z) with hc
  have hcs : ContDiff ℝ ∞ c := (hβ₁s.comp hr₁).sub (hβ₂s.comp hr₂)
  obtain ⟨A₁, hA₁c, hA₁, hA₁0⟩ := exists_continuous_mul_eq_sub (h₁.contDiff_coord 0)
  obtain ⟨B₁, hB₁c, hB₁, hB₁0⟩ := exists_continuous_mul_eq_sub (h₁.contDiff_coord 1)
  obtain ⟨A₂, hA₂c, hA₂, hA₂0⟩ := exists_continuous_mul_eq_sub (h₂.contDiff_coord 0)
  obtain ⟨B₂, hB₂c, hB₂, hB₂0⟩ := exists_continuous_mul_eq_sub (h₂.contDiff_coord 1)
  -- the signs on the end
  have key₁ : ∀ s ∈ Icc (-1 : ℝ) 1, 0 ≤ c (p₁ (0, s) 2) * β₁ s ∧
      (β₁ s ≠ 0 → 0 < c (p₁ (0, s) 2) * β₁ s) := by
    intro s hs
    obtain ⟨hs', hz'⟩ := hr₂z _ (h₁.height_mem hs)
    obtain ⟨hs'', hz''⟩ := hr₁z _ (h₁.height_mem hs)
    have hs1 : r₁ (p₁ (0, s) 2) = s :=
      h₁.strictMonoOn_height.injOn hs'' hs hz''
    have hC' := hC s hs _ hs' hz'.symm
    have hcv : c (p₁ (0, s) 2) = β₁ s - β₂ (r₂ (p₁ (0, s) 2)) := by
      simp only [hc, hs1]
    rw [hcv]
    constructor
    · nlinarith [sq_nonneg (β₁ s)]
    · intro hne
      have := sq_pos_of_ne_zero hne
      nlinarith
  have key₂ : ∀ s ∈ Icc (-1 : ℝ) 1, c (p₂ (0, s) 2) * β₂ s ≤ 0 ∧
      (β₂ s ≠ 0 → c (p₂ (0, s) 2) * β₂ s < 0) := by
    intro s hs
    obtain ⟨hs', hz'⟩ := hr₁z _ (h₂.height_mem hs)
    obtain ⟨hs'', hz''⟩ := hr₂z _ (h₂.height_mem hs)
    have hs1 : r₂ (p₂ (0, s) 2) = s :=
      h₂.strictMonoOn_height.injOn hs'' hs hz''
    have hC' := hC _ hs' s hs hz'
    have hcv : c (p₂ (0, s) 2) = β₁ (r₁ (p₂ (0, s) 2)) - β₂ s := by
      simp only [hc, hs1]
    rw [hcv]
    constructor
    · nlinarith [sq_nonneg (β₂ s)]
    · intro hne
      have := sq_pos_of_ne_zero hne
      nlinarith
  have hκ₁ : Continuous fun q : ℝ × ℝ => c (p₁ q 2) :=
    hcs.continuous.comp (h₁.contDiff_coord 2).continuous
  have hκ₂ : Continuous fun q : ℝ × ℝ => c (p₂ q 2) :=
    hcs.continuous.comp (h₂.contDiff_coord 2).continuous
  -- the two quotients off the end
  have hX₁ : ∀ q ∈ Icc 0 τ₁ ×ˢ Icc (-1 : ℝ) 1, q.1 * A₁ q = p₁ q 0 := by
    rintro ⟨τ, s⟩ hq
    rw [hA₁ τ s, h₁.apply_zero s hq.2, sub_zero]
  have hX₂ : ∀ q ∈ Icc 0 τ₁ ×ˢ Icc (-1 : ℝ) 1, q.1 * A₂ q = p₂ q 0 := by
    rintro ⟨τ, s⟩ hq
    rw [hA₂ τ s, h₂.apply_zero s hq.2, sub_zero]
  have hY₁ : ∀ q ∈ Icc 0 τ₁ ×ˢ Icc (-1 : ℝ) 1, q.1 * B₁ q = p₁ q 1 - y₀ := by
    rintro ⟨τ, s⟩ hq
    rw [hB₁ τ s, h₁.apply_one s hq.2]
  have hY₂ : ∀ q ∈ Icc 0 τ₁ ×ˢ Icc (-1 : ℝ) 1, q.1 * B₂ q = p₂ q 1 - y₀ := by
    rintro ⟨τ, s⟩ hq
    rw [hB₂ τ s, h₂.apply_one s hq.2]
  obtain ⟨hd₁, τa, hτa, hsa⟩ := exists_pos_forall_add_mul_pos hτ₁ (A := A₁) (B := B₁)
    (κ := fun q => c (p₁ q 2)) hA₁c.continuousOn hB₁c.continuousOn hκ₁.continuousOn
    (fun q hq hq1 => by
      have h3 := h₁.side q.1 ⟨hq1, hq.1.2⟩ q.2 hq.2
      rw [one_mul, ← hX₁ q hq] at h3
      exact (mul_pos_iff_of_pos_left hq1).1 h3)
    (fun s hs => by
      rw [hB₁0 s]
      exact (key₁ s hs).1)
    (fun s hs hz => by
      rw [hB₁0 s]
      refine (key₁ s hs).2 ?_
      rw [hA₁0 s] at hz
      exact (h₁.ne_zero s hs).resolve_left (not_not.2 hz))
  obtain ⟨hd₂, τb, hτb, hsb⟩ := exists_pos_forall_add_mul_pos hτ₁ (A := fun q => -A₂ q)
    (B := fun q => -B₂ q) (κ := fun q => c (p₂ q 2)) hA₂c.neg.continuousOn hB₂c.neg.continuousOn
    hκ₂.continuousOn
    (fun q hq hq1 => by
      have h3 := h₂.side q.1 ⟨hq1, hq.1.2⟩ q.2 hq.2
      rw [← hX₂ q hq] at h3
      have h4 : 0 < q.1 * (-A₂ q) := by linarith
      exact (mul_pos_iff_of_pos_left hq1).1 h4)
    (fun s hs => by
      show 0 ≤ c (p₂ (0, s) 2) * (-B₂ (0, s))
      rw [hB₂0 s]
      have := (key₂ s hs).1
      linarith)
    (fun s hs hz => by
      show 0 < c (p₂ (0, s) 2) * (-B₂ (0, s))
      rw [hB₂0 s]
      have hz' : deriv (fun τ => p₂ (τ, s) 0) 0 = 0 := by
        have : -A₂ (0, s) = 0 := hz
        rw [hA₂0 s] at this
        linarith
      have := (key₂ s hs).2 ((h₂.ne_zero s hs).resolve_left (not_not.2 hz'))
      linarith)
  refine ⟨c, hcs, fun s hs => ?_, fun s hs => ?_, min τa τb,
    ⟨lt_min hτa.1 hτb.1, le_trans (min_le_left _ _) hτa.2⟩, fun τ hτ s hs l hl => ⟨?_, ?_⟩⟩
  · have := hd₁ s hs
    rw [hA₁0 s, hB₁0 s] at this
    exact this
  · have := hd₂ s hs
    simp only [] at this
    rw [hA₂0 s, hB₂0 s] at this
    linarith
  · have hq : ((τ, s) : ℝ × ℝ) ∈ Icc 0 τ₁ ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨⟨hτ.1.le, le_trans hτ.2 (le_trans (min_le_left _ _) hτa.2)⟩, hs⟩
    have h3 := hsa (τ, s) hq hτ.1 (le_trans hτ.2 (min_le_left _ _)) l hl
    have h4 := hX₁ (τ, s) hq
    have h5 := hY₁ (τ, s) hq
    simp only [] at h3 h4 h5
    have h6 : p₁ (τ, s) 0 + l * (c (p₁ (τ, s) 2) * (p₁ (τ, s) 1 - y₀)) =
        τ * (A₁ (τ, s) + l * (c (p₁ (τ, s) 2) * B₁ (τ, s))) := by
      rw [← h4, ← h5]
      ring
    rw [h6]
    exact mul_pos hτ.1 h3
  · have hq : ((τ, s) : ℝ × ℝ) ∈ Icc 0 τ₁ ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨⟨hτ.1.le, le_trans hτ.2 (le_trans (min_le_left _ _) hτa.2)⟩, hs⟩
    have h3 := hsb (τ, s) hq hτ.1 (le_trans hτ.2 (min_le_right _ _)) l hl
    have h4 := hX₂ (τ, s) hq
    have h5 := hY₂ (τ, s) hq
    simp only [] at h3 h4 h5
    have h6 : p₂ (τ, s) 0 + l * (c (p₂ (τ, s) 2) * (p₂ (τ, s) 1 - y₀)) =
        -(τ * (-A₂ (τ, s) + l * (c (p₂ (τ, s) 2) * -B₂ (τ, s)))) := by
      rw [← h4, ← h5]
      ring
    rw [h6]
    exact neg_neg_of_pos (mul_pos hτ.1 h3)

/-- **The shear at a straight crossing of the wall which may be tangential.**  Let the smooth
band `p` cross the wall `x = 0` in a vertical segment, its half `τ > 0` on the side `x > 0` and
its half `τ < 0` on the side `x < 0`.  Then there is a smooth function `c` of the height such
that the shears `x ↦ x + l * c z * (y - y₀)`, for all `0 ≤ l ≤ 1`, keep the parts of the two
halves near the segment on their sides of the wall, and for `l = 1` the sheared band crosses the
wall with positive velocity across it. -/
theorem exists_shearCoeff_of_twoSided {y₀ lo hi τ₁ : ℝ} (hτ₁ : 0 < τ₁)
    {p : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (h₁ : IsHalfBand 1 y₀ lo hi τ₁ p)
    (h₂ : IsHalfBand (-1) y₀ lo hi τ₁ fun q => p (-q.1, q.2)) :
    ∃ c : ℝ → ℝ, ContDiff ℝ ∞ c ∧
      (∀ s ∈ Icc (-1 : ℝ) 1, 0 < deriv (fun τ => p (τ, s) 0) 0 +
        c (p (0, s) 2) * deriv (fun τ => p (τ, s) 1) 0) ∧
      ∃ τ₀ ∈ Ioc 0 τ₁, ∀ τ ∈ Ioc 0 τ₀, ∀ s ∈ Icc (-1 : ℝ) 1, ∀ l ∈ Icc (0 : ℝ) 1,
        0 < p (τ, s) 0 + l * (c (p (τ, s) 2) * (p (τ, s) 1 - y₀)) ∧
        p (-τ, s) 0 + l * (c (p (-τ, s) 2) * (p (-τ, s) 1 - y₀)) < 0 := by
  obtain ⟨c, hc, hd, -, τ₀, hτ₀, hs⟩ := exists_shearCoeff hτ₁ h₁ h₂ (by
    intro s hs s' hs' hz
    have hz' : p (0, s) 2 = p (0, s') 2 := by simpa using hz
    have hss : s = s' := h₁.strictMonoOn_height.injOn hs hs' hz'
    subst hss
    have hneg : deriv (fun τ => p (-τ, s) 1) 0 = -deriv (fun τ => p (τ, s) 1) 0 := by
      have := deriv_comp_neg (fun τ => p (τ, s) 1) 0
      simpa using this
    simp only []
    rw [hneg]
    nlinarith [sq_nonneg (deriv (fun τ => p (τ, s) 1) 0)])
  exact ⟨c, hc, hd, τ₀, hτ₀, hs⟩

end Skein
