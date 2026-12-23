/-
Two vertical bands crossing in a chart of the surface, made flat: the isotopies.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.ChartBand
import Canon.Lemmas.Skein.GridAnalysis

/-!
# Flattening a crossing of two vertical bands

Let `γ` and `c` be simple closed curves of a surface with a crossing chart `ψ`
(`Skein.KCF.IsCrossingChart`), and let the vertical bands over them at the heights `h`, `g` be
apart.  This file replaces the two vertical bands by a pair of bands which are flat strips of the
chart near the crossing, one passing over the other with the standard hill, without changing
what is threaded along them.

## Main definitions

* `Skein.KCF.IsHillCutoff t₀ a P χ`: a hill `P` and a cutoff `χ` of period `1` on the arc of
  half-length `a` round the parameter `t₀`.
* `Skein.KCF.chartBall ψ e δ ρ`: the coordinate ball `(X, Y, Z) ↦ (ψ (e δ X, δ Y), ρ Z)` of the
  thickened surface.
* `Skein.KCF.flatPair`: the pair of bands over `γ` and `c` which are flat where the cutoffs are
  `1` and vertical where they vanish.

## Main statements

* `Skein.KCF.thread_verticalBand_pair_eq`: threading along two vertical bands is unchanged by a
  straight-line homotopy of the heights which keeps the bands apart.
* `Skein.KCF.isBandFamily_flatPair_of_lt`, `Skein.KCF.isBandFamily_flatPair_of_gt`: the pair of
  flat bands, with `γ` passing over resp. under `c`, is a family of bands, and threading along it
  is threading along the vertical bands.

The isotopy has two stages: the heights of the vertical bands are moved to plateaus on the arcs
of the chart (`Skein.thread_verticalBand_eq_of_family`); then the bands are tilted until they are
flat while the plateaus become hills (`Skein.KCF.thread_chartBand_eq_of_family`).
-/

open scoped Manifold ContDiff
open Set Polynomial

noncomputable section

namespace Skein.KCF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-! ### Two vertical bands -/

/-- **Vertical isotopy of two bands.**  Threading along the vertical bands over two simple closed
curves does not change when the two height functions are changed, provided that at every time of
the straight-line homotopy of the heights the intervals of heights are disjoint over every common
point of the curves. -/
theorem thread_verticalBand_pair_eq [T2Space S] (o : Manifold.Orientation I S) {R : Type*}
    [CommRing R]
    (A : Rˣ) {γ c : ℝ → S} (hγ : IsLoop I γ) (hc : IsLoop I c) {h g h₁ g₁ : ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) (hh : ContDiff ℝ ∞ h) (hg : ContDiff ℝ ∞ g) (hh₁ : ContDiff ℝ ∞ h₁)
    (hg₁ : ContDiff ℝ ∞ g₁) (hhp : Function.Periodic h 1) (hgp : Function.Periodic g 1)
    (hhp₁ : Function.Periodic h₁ 1) (hgp₁ : Function.Periodic g₁ 1)
    (hsep : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t t', γ t = c t' →
      2 * r < |((1 - u) * h t + u * h₁ t) - ((1 - u) * g t' + u * g₁ t')|)
    (P : Fin 2 → R[X]) :
    threadFamily (thickenedOrientation o) A P ![verticalBand γ h r, verticalBand c g r] =
      threadFamily (thickenedOrientation o) A P ![verticalBand γ h₁ r, verticalBand c g₁ r] := by
  have key := thread_verticalBand_eq_of_family (I := I) (thickenedOrientation o) A
    (γ := fun _ => ![γ, c])
    (h := fun u => ![fun t => (1 - u) * h t + u * h₁ t, fun t => (1 - u) * g t + u * g₁ t])
    (r := fun _ _ => r)
    (by
      intro i
      fin_cases i
      · exact hγ.contMDiff.comp contDiff_snd.contMDiff
      · exact hc.contMDiff.comp contDiff_snd.contMDiff)
    (by
      intro i
      fin_cases i
      · show ContDiff ℝ ∞ fun q : ℝ × ℝ => (1 - q.1) * h q.2 + q.1 * h₁ q.2
        fun_prop
      · show ContDiff ℝ ∞ fun q : ℝ × ℝ => (1 - q.1) * g q.2 + q.1 * g₁ q.2
        fun_prop)
    (fun _ => contDiff_const) (fun _ _ _ => hr)
    (by intro u i; fin_cases i; exacts [hγ.periodic, hc.periodic])
    (by
      intro u i
      fin_cases i
      · intro t
        show (1 - u) * h (t + 1) + u * h₁ (t + 1) = (1 - u) * h t + u * h₁ t
        rw [hhp t, hhp₁ t]
      · intro t
        show (1 - u) * g (t + 1) + u * g₁ (t + 1) = (1 - u) * g t + u * g₁ t
        rw [hgp t, hgp₁ t])
    (by intro u _ i; fin_cases i; exacts [hγ.mfderiv_ne_zero, hc.mfderiv_ne_zero])
    (by
      intro u hu i j t t' e
      fin_cases i <;> fin_cases j
      · exact Or.inl ⟨rfl, hγ.eq_add_int t t' e⟩
      · refine Or.inr ?_
        have := hsep u hu t t' e
        show r + r < |((1 - u) * h t + u * h₁ t) - ((1 - u) * g t' + u * g₁ t')|
        linarith
      · refine Or.inr ?_
        have := hsep u hu t' t e.symm
        show r + r < |((1 - u) * g t + u * g₁ t) - ((1 - u) * h t' + u * h₁ t')|
        rw [abs_sub_comm]
        linarith
      · exact Or.inl ⟨rfl, hc.eq_add_int t t' e⟩)
    (by intro u _ i; fin_cases i; exacts [hγ.isInteriorPoint, hc.isInteriorPoint]) P
  have e0 : (fun i => verticalBand (![γ, c] i)
      (![fun t => (1 - (0 : ℝ)) * h t + 0 * h₁ t, fun t => (1 - (0 : ℝ)) * g t + 0 * g₁ t] i) r) =
      ![verticalBand γ h r, verticalBand c g r] := by
    funext i
    fin_cases i
    · show verticalBand γ (fun t => (1 - (0 : ℝ)) * h t + 0 * h₁ t) r = verticalBand γ h r
      congr 1
      funext t
      ring
    · show verticalBand c (fun t => (1 - (0 : ℝ)) * g t + 0 * g₁ t) r = verticalBand c g r
      congr 1
      funext t
      ring
  have e1 : (fun i => verticalBand (![γ, c] i)
      (![fun t => (1 - (1 : ℝ)) * h t + 1 * h₁ t, fun t => (1 - (1 : ℝ)) * g t + 1 * g₁ t] i) r) =
      ![verticalBand γ h₁ r, verticalBand c g₁ r] := by
    funext i
    fin_cases i
    · show verticalBand γ (fun t => (1 - (1 : ℝ)) * h t + 1 * h₁ t) r = verticalBand γ h₁ r
      congr 1
      funext t
      ring
    · show verticalBand c (fun t => (1 - (1 : ℝ)) * g t + 1 * g₁ t) r = verticalBand c g₁ r
      congr 1
      funext t
      ring
  rw [e0, e1] at key
  exact key

/-! ### Common points of the two curves -/

section Chart

variable {γ c : ℝ → S} {ψ : ℝ × ℝ → S} {t₀ t₁ a : ℝ}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- In a crossing chart, a point of `γ` whose parameter is within `a` of `t₀` modulo `1` lies on
the first axis. -/
theorem IsCrossingChart.left_eq (hψ : IsCrossingChart I γ c ψ t₀ t₁ a)
    (hγ : Function.Periodic γ 1) {t : ℝ} {k : ℤ} (hk : |t - t₀ - k| ≤ a) :
    γ t = ψ (t - t₀ - k, 0) := by
  rw [hψ.map_left _ hk]
  have h1 : t = t₀ + (t - t₀ - k) + k * 1 := by ring
  conv_lhs => rw [h1]
  exact hγ.int_mul k _

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- In a crossing chart, a point of `c` whose parameter is within `a` of `t₁` modulo `1` lies on
the second axis. -/
theorem IsCrossingChart.right_eq (hψ : IsCrossingChart I γ c ψ t₀ t₁ a)
    (hc : Function.Periodic c 1) {t : ℝ} {k : ℤ} (hk : |t - t₁ - k| ≤ a) :
    c t = ψ (0, t - t₁ - k) := by
  rw [hψ.map_right _ hk]
  have h1 : t = t₁ + (t - t₁ - k) + k * 1 := by ring
  conv_lhs => rw [h1]
  exact hc.int_mul k _

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- A common point of the two curves is the centre of the crossing chart, or both its parameters
are farther than `a` from the centre modulo `1`. -/
theorem IsCrossingChart.eq_or_off (hψ : IsCrossingChart I γ c ψ t₀ t₁ a)
    (hγ : Function.Periodic γ 1) (hc : Function.Periodic c 1) {t t' : ℝ} (e : γ t = c t') :
    (∃ k k' : ℤ, t = t₀ + k ∧ t' = t₁ + k') ∨
      ((∀ k : ℤ, a < |t - t₀ - k|) ∧ ∀ k : ℤ, a < |t' - t₁ - k|) := by
  have ha := hψ.pos
  by_cases h1 : ∃ k : ℤ, |t - t₀ - k| ≤ a
  · obtain ⟨k, hk⟩ := h1
    have e1 := hψ.left_eq hγ hk
    have hmem : c t' ∈ ψ '' (Icc (-a) a ×ˢ Icc (-a) a) := by
      rw [← e, e1]
      exact ⟨_, ⟨abs_le.1 hk, ⟨by linarith, ha.le⟩⟩, rfl⟩
    obtain ⟨k', hk'⟩ := hψ.right_mem t' hmem
    have e2 := hψ.right_eq hc hk'
    have e3 : ((t - t₀ - k, 0) : ℝ × ℝ) = (0, t' - t₁ - k') :=
      hψ.injective (by rw [← e1, ← e2, e])
    have h3 : t - t₀ - k = 0 := congrArg Prod.fst e3
    have h4 : (0 : ℝ) = t' - t₁ - k' := congrArg Prod.snd e3
    exact Or.inl ⟨k, k', by linarith, by linarith⟩
  · simp only [not_exists, not_le] at h1
    refine Or.inr ⟨h1, fun k' => ?_⟩
    by_contra hk'
    rw [not_lt] at hk'
    have e2 := hψ.right_eq hc hk'
    have hmem : γ t ∈ ψ '' (Icc (-a) a ×ˢ Icc (-a) a) := by
      rw [e, e2]
      exact ⟨_, ⟨⟨by linarith, ha.le⟩, abs_le.1 hk'⟩, rfl⟩
    obtain ⟨k, hk⟩ := hψ.left_mem t hmem
    exact absurd hk (not_le.2 (h1 k))

end Chart

/-! ### A hill and a cutoff on an arc -/

/-- The functions `P` and `χ` are a hill and a cutoff of period `1` round the parameter `t₀`: `P`
is the hill of width `a / 6` on the arc `|x| ≤ a / 2` round `t₀` and vanishes on the rest of the
period; `χ` has values in `[0, 1]`, is `1` on that arc and vanishes at the parameters which are
not within `3 a / 4` of `t₀` modulo `1`. -/
structure IsHillCutoff (t₀ a : ℝ) (P χ : ℝ → ℝ) : Prop where
  /-- The hill is smooth. -/
  contDiff_hill : ContDiff ℝ ∞ P
  /-- The hill has period `1`. -/
  periodic_hill : Function.Periodic P 1
  /-- The hill on the middle arc. -/
  hill_eq : ∀ x, |x| ≤ a / 2 → P (t₀ + x) = hill (x / (a / 6))
  /-- The hill vanishes off the middle arc. -/
  hill_eq_zero : ∀ t, (∀ k : ℤ, a / 2 ≤ |t - t₀ - k|) → P t = 0
  /-- The cutoff is smooth. -/
  contDiff_cutoff : ContDiff ℝ ∞ χ
  /-- The cutoff has period `1`. -/
  periodic_cutoff : Function.Periodic χ 1
  /-- The cutoff is nonnegative. -/
  cutoff_nonneg : ∀ t, 0 ≤ χ t
  /-- The cutoff is at most `1`. -/
  cutoff_le_one : ∀ t, χ t ≤ 1
  /-- The cutoff is `1` on the middle arc. -/
  cutoff_eq_one : ∀ x, |x| ≤ a / 2 → χ (t₀ + x) = 1
  /-- The cutoff vanishes off a slightly longer arc. -/
  cutoff_eq_zero : ∀ t, (∀ k : ℤ, 3 * a / 4 ≤ |t - t₀ - k|) → χ t = 0

namespace IsHillCutoff

variable {t₀ a : ℝ} {P χ : ℝ → ℝ}

/-- The cutoff is `1` at the parameters within `a / 2` of `t₀` modulo `1`. -/
theorem cutoff_eq_one_of_abs_le (h : IsHillCutoff t₀ a P χ) {t : ℝ} {k : ℤ}
    (hk : |t - t₀ - k| ≤ a / 2) : χ t = 1 := by
  rw [← h.cutoff_eq_one _ hk]
  have h1 : t = t₀ + (t - t₀ - k) + k * 1 := by ring
  conv_lhs => rw [h1]
  exact h.periodic_cutoff.int_mul k _

/-- The hill at the parameters within `a / 2` of `t₀` modulo `1`. -/
theorem hill_eq_of_abs_le (h : IsHillCutoff t₀ a P χ) {t : ℝ} {k : ℤ}
    (hk : |t - t₀ - k| ≤ a / 2) : P t = hill ((t - t₀ - k) / (a / 6)) := by
  rw [← h.hill_eq _ hk]
  have h1 : t = t₀ + (t - t₀ - k) + k * 1 := by ring
  conv_lhs => rw [h1]
  exact h.periodic_hill.int_mul k _

/-- The hill is positive within `a / 6` of `t₀`. -/
theorem hill_pos (h : IsHillCutoff t₀ a P χ) (ha : 0 < a) {x : ℝ} (hx : |x| < a / 6) :
    0 < P (t₀ + x) := by
  rw [h.hill_eq x (by linarith), hill_pos_iff, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < a / 6), div_lt_one (by positivity)]
  exact hx

end IsHillCutoff

/-! ### The tilt -/

/-- The transverse half-width at the time `u` of the tilt: from `0` to `a / 24` where the cutoff
`χ` is `1`. -/
def tiltWidth (a : ℝ) (χ : ℝ → ℝ) (u t : ℝ) : ℝ :=
  u * (a / 24 * χ t)

/-- The half-height at the time `u` of the tilt: from `r` to `0` where the cutoff `χ` is `1`. -/
def tiltRise (r : ℝ) (χ : ℝ → ℝ) (u t : ℝ) : ℝ :=
  r * (1 - u * χ t)

/-- The core height at the time `u` of the tilt: the height `h` off the arc where the cutoff `χ`
does not vanish, and where `χ` is `1` the plateau `K` at the time `0` and the hill `ρ P` at the
time `1`. -/
def tiltCore (K ρ : ℝ) (χ P h : ℝ → ℝ) (u t : ℝ) : ℝ :=
  (1 - u) * (K * χ t) + u * (ρ * P t) + (1 - χ t) * h t

/-- At the time `0` the band is not tilted. -/
theorem tiltWidth_zero (a : ℝ) (χ : ℝ → ℝ) : tiltWidth a χ 0 = fun _ => 0 := by
  funext t
  simp [tiltWidth]

/-- At the time `1` the transverse half-width is `a / 24` times the cutoff. -/
theorem tiltWidth_one (a : ℝ) (χ : ℝ → ℝ) : tiltWidth a χ 1 = fun t => a / 24 * χ t := by
  funext t
  simp [tiltWidth]

/-- At the time `0` the band has its full half-height. -/
theorem tiltRise_zero (r : ℝ) (χ : ℝ → ℝ) : tiltRise r χ 0 = fun _ => r := by
  funext t
  simp [tiltRise]

/-- At the time `1` the band is flat where the cutoff is `1`. -/
theorem tiltRise_one (r : ℝ) (χ : ℝ → ℝ) : tiltRise r χ 1 = fun t => r * (1 - χ t) := by
  funext t
  simp [tiltRise]

/-- At the time `0` the core height has the plateau `K`. -/
theorem tiltCore_zero (K ρ : ℝ) (χ P h : ℝ → ℝ) :
    tiltCore K ρ χ P h 0 = fun t => K * χ t + (1 - χ t) * h t := by
  funext t
  simp [tiltCore]

/-- At the time `1` the core height has the hill `ρ P`. -/
theorem tiltCore_one (K ρ : ℝ) (χ P h : ℝ → ℝ) :
    tiltCore K ρ χ P h 1 = fun t => ρ * P t + (1 - χ t) * h t := by
  funext t
  simp [tiltCore]

/-- The transverse half-width is smooth in the time and the parameter. -/
theorem contDiff_tiltWidth (a : ℝ) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => tiltWidth a χ q.1 q.2 := by
  unfold tiltWidth
  fun_prop

/-- The half-height is smooth in the time and the parameter. -/
theorem contDiff_tiltRise (r : ℝ) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => tiltRise r χ q.1 q.2 := by
  unfold tiltRise
  fun_prop

/-- The core height is smooth in the time and the parameter. -/
theorem contDiff_tiltCore (K ρ : ℝ) {χ P h : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hP : ContDiff ℝ ∞ P)
    (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ fun q : ℝ × ℝ => tiltCore K ρ χ P h q.1 q.2 := by
  unfold tiltCore
  fun_prop

/-- The transverse half-width has period `1`. -/
theorem periodic_tiltWidth (a : ℝ) {χ : ℝ → ℝ} (hχ : Function.Periodic χ 1) (u : ℝ) :
    Function.Periodic (tiltWidth a χ u) 1 := by
  intro t
  simp only [tiltWidth]
  rw [hχ t]

/-- The half-height has period `1`. -/
theorem periodic_tiltRise (r : ℝ) {χ : ℝ → ℝ} (hχ : Function.Periodic χ 1) (u : ℝ) :
    Function.Periodic (tiltRise r χ u) 1 := by
  intro t
  simp only [tiltRise]
  rw [hχ t]

/-- The core height has period `1`. -/
theorem periodic_tiltCore (K ρ : ℝ) {χ P h : ℝ → ℝ} (hχ : Function.Periodic χ 1)
    (hP : Function.Periodic P 1) (hh : Function.Periodic h 1) (u : ℝ) :
    Function.Periodic (tiltCore K ρ χ P h u) 1 := by
  intro t
  simp only [tiltCore]
  rw [hχ t, hP t, hh t]

namespace IsHillCutoff

variable {t₀ a : ℝ} {P χ : ℝ → ℝ}

/-- The tilt vanishes at the parameters which are not within `3 a / 4` of `t₀` modulo `1`. -/
theorem tiltWidth_eq_zero (h : IsHillCutoff t₀ a P χ) (u : ℝ) {t : ℝ}
    (ht : ∀ k : ℤ, 3 * a / 4 < |t - t₀ - k|) : tiltWidth a χ u t = 0 := by
  unfold tiltWidth
  rw [h.cutoff_eq_zero t fun k => (ht k).le]
  ring

/-- The transverse half-width is at most `a / 24`. -/
theorem abs_tiltWidth_le (h : IsHillCutoff t₀ a P χ) (ha : 0 < a) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (t : ℝ) : |tiltWidth a χ u t| ≤ a / 24 := by
  unfold tiltWidth
  have h1 := h.cutoff_nonneg t
  have h2 := h.cutoff_le_one t
  have h3 := hu.1
  rw [abs_of_nonneg (by positivity)]
  have h4 : u * (a / 24 * χ t) ≤ 1 * (a / 24 * 1) :=
    mul_le_mul hu.2 (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity) zero_le_one
  linarith

end IsHillCutoff

/-- Where the band is not tilted it has its full half-height. -/
theorem tiltRise_ne_zero {a r : ℝ} (ha : 0 < a) (hr : 0 < r) {χ : ℝ → ℝ} {u t : ℝ}
    (h : tiltWidth a χ u t = 0) : tiltRise r χ u t ≠ 0 := by
  have h1 : u * χ t = 0 := by
    have h2 : a / 24 * (u * χ t) = 0 := by
      rw [← h]
      unfold tiltWidth
      ring
    exact (mul_eq_zero.1 h2).resolve_left (by positivity)
  unfold tiltRise
  rw [h1, sub_zero, mul_one]
  exact hr.ne'

/-- A point of the segment between two numbers larger than `m` is larger than `m`. -/
theorem lt_lerp {m x y u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hx : m < x) (hy : m < y) :
    m < (1 - u) * x + u * y := by
  rcases eq_or_lt_of_le hu0 with rfl | hpos
  · simpa using hx
  · nlinarith [mul_nonneg (sub_nonneg.2 hu1) (sub_nonneg.2 hx.le), mul_pos hpos (sub_pos.2 hy)]

/-! ### The pair of flat bands -/

/-- The coordinate ball of the thickened surface made from a chart `ψ` of the surface: the point
`(X, Y, Z)` goes to the point over `ψ (e δ X, δ Y)` at the height `ρ Z`. -/
def chartBall {S : Type*} (ψ : ℝ × ℝ → S) (e δ ρ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : S × ℝ :=
  (ψ (e * δ * q 0, δ * q 1), ρ * q 2)

/-- The pair of bands over the curves `γ` and `c` at the core heights `H₀`, `H₁` which are flat
strips of half-width `a / 24` of the chart `ψ` where the cutoffs `χ₀`, `χ₁` are `1`, vertical of
half-height `r` where they vanish, and tilted in between. -/
def flatPair {S : Type*} (γ c : ℝ → S) (ψ : ℝ × ℝ → S) (t₀ t₁ a r : ℝ) (χ₀ χ₁ H₀ H₁ : ℝ → ℝ) :
    Fin 2 → ℝ × ℝ → S × ℝ :=
  ![chartBand γ ψ t₀ (fun t => a / 24 * χ₀ t) (fun t => r * (1 - χ₀ t)) H₀,
    chartBand c (ψ ∘ Prod.swap) t₁ (fun t => a / 24 * χ₁ t) (fun t => r * (1 - χ₁ t)) H₁]

section Tilt

variable {γ c : ℝ → S} {ψ : ℝ × ℝ → S} {t₀ t₁ a : ℝ} {P₀ χ₀ P₁ χ₁ : ℝ → ℝ}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- During the tilt the two bands stay apart over the common points of the chart: there the band
of `γ` is on the side `σ` of the band of `c`. -/
theorem tiltCore_add_ne (hψ : IsCrossingChart I γ c ψ t₀ t₁ a)
    (h₀ : IsHillCutoff t₀ a P₀ χ₀) (h₁ : IsHillCutoff t₁ a P₁ χ₁) {K ρ r σ : ℝ} (hρ : 0 < ρ)
    (hr : 0 < r) (hK : r < K) (hσ : σ = 1 ∨ σ = -1) (h g : ℝ → ℝ) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) {x y s s' : ℝ} (hs : |s| ≤ 1) (hs' : |s'| ≤ 1)
    (e1 : x = tiltWidth a χ₁ u (t₁ + y) * s') (e2 : y = tiltWidth a χ₀ u (t₀ + x) * s) :
    tiltCore (σ * K) (σ * ρ) χ₀ P₀ h u (t₀ + x) + tiltRise r χ₀ u (t₀ + x) * s ≠
      tiltCore (-(σ * K)) (-(σ * ρ)) χ₁ P₁ g u (t₁ + y) + tiltRise r χ₁ u (t₁ + y) * s' := by
  have ha := hψ.pos
  have hx : |x| ≤ a / 24 := by
    rw [e1, abs_mul]
    have := mul_le_mul (h₁.abs_tiltWidth_le ha hu (t₁ + y)) hs' (abs_nonneg _) (by positivity)
    linarith
  have hy : |y| ≤ a / 24 := by
    rw [e2, abs_mul]
    have := mul_le_mul (h₀.abs_tiltWidth_le ha hu (t₀ + x)) hs (abs_nonneg _) (by positivity)
    linarith
  have c0 : χ₀ (t₀ + x) = 1 := h₀.cutoff_eq_one x (by linarith)
  have c1 : χ₁ (t₁ + y) = 1 := h₁.cutoff_eq_one y (by linarith)
  have p0 : 0 < P₀ (t₀ + x) := h₀.hill_pos ha (by linarith)
  have p1 : 0 < P₁ (t₁ + y) := h₁.hill_pos ha (by linarith)
  unfold tiltCore tiltRise
  rw [c0, c1]
  intro e
  have hX : 0 < (1 - u) * (2 * (K - r)) + u * (ρ * (P₀ (t₀ + x) + P₁ (t₁ + y))) :=
    lt_lerp hu.1 hu.2 (by linarith) (by positivity)
  have hru : 0 ≤ r * (1 - u) := mul_nonneg hr.le (by linarith [hu.2])
  have hb1 : r * (1 - u) * (s' - s) ≤ r * (1 - u) * 2 :=
    mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 hs).1, (abs_le.1 hs').2]) hru
  have hb2 : r * (1 - u) * (s - s') ≤ r * (1 - u) * 2 :=
    mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 hs).2, (abs_le.1 hs').1]) hru
  rcases hσ with rfl | rfl
  · linarith
  · linarith

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- During the tilt nothing happens at the common points of the two curves outside the chart. -/
theorem abs_tiltRise_add_lt (hψ : IsCrossingChart I γ c ψ t₀ t₁ a)
    (hγ : Function.Periodic γ 1) (hc : Function.Periodic c 1)
    (h₀ : IsHillCutoff t₀ a P₀ χ₀) (h₁ : IsHillCutoff t₁ a P₁ χ₁) (K K' ρ ρ' : ℝ) {r : ℝ}
    (hr : 0 < r) {h g : ℝ → ℝ} (hsep : ∀ t t', γ t = c t' → 2 * r < |h t - g t'|) (u : ℝ)
    {t t' : ℝ} (e : γ t = c t') (hlt : ∀ k : ℤ, a < |t - t₀ - k|) :
    |tiltRise r χ₀ u t| + |tiltRise r χ₁ u t'| <
      |tiltCore K ρ χ₀ P₀ h u t - tiltCore K' ρ' χ₁ P₁ g u t'| := by
  have ha := hψ.pos
  rcases hψ.eq_or_off hγ hc e with ⟨k, _, hk, _⟩ | ⟨h1, h2⟩
  · have := hlt k
    rw [hk, add_sub_cancel_left, sub_self, abs_zero] at this
    linarith
  · have c0 : χ₀ t = 0 := h₀.cutoff_eq_zero t fun k => by linarith [h1 k]
    have c1 : χ₁ t' = 0 := h₁.cutoff_eq_zero t' fun k => by linarith [h2 k]
    have p0 : P₀ t = 0 := h₀.hill_eq_zero t fun k => by linarith [h1 k]
    have p1 : P₁ t' = 0 := h₁.hill_eq_zero t' fun k => by linarith [h2 k]
    unfold tiltCore tiltRise
    rw [c0, c1, p0, p1]
    have e3 : |r * (1 - u * 0)| + |r * (1 - u * 0)| = 2 * r := by
      rw [mul_zero, sub_zero, mul_one, abs_of_pos hr]
      ring
    have e4 : (1 - u) * (K * 0) + u * (ρ * 0) + (1 - 0) * h t -
        ((1 - u) * (K' * 0) + u * (ρ' * 0) + (1 - 0) * g t') = h t - g t' := by
      ring
    rw [e3, e4]
    exact hsep t t' e

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- Moving the two heights to plateaus on the arcs of the chart, the plateau of `γ` on the side
`σ` of the plateau of `c`, keeps the two vertical bands apart when `γ` is on the side `σ` of `c`
at the crossing. -/
theorem two_mul_lt_abs_lerp_plateau (hψ : IsCrossingChart I γ c ψ t₀ t₁ a)
    (hγ : Function.Periodic γ 1) (hc : Function.Periodic c 1)
    (h₀ : IsHillCutoff t₀ a P₀ χ₀) (h₁ : IsHillCutoff t₁ a P₁ χ₁) {K r σ : ℝ} (hK : r < K)
    (hσ : σ = 1 ∨ σ = -1) {h g : ℝ → ℝ} (hhp : Function.Periodic h 1)
    (hgp : Function.Periodic g 1) (hsep : ∀ t t', γ t = c t' → 2 * r < |h t - g t'|)
    (hside : 0 < σ * (h t₀ - g t₁)) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {t t' : ℝ}
    (e : γ t = c t') :
    2 * r < |((1 - u) * h t + u * (σ * K * χ₀ t + (1 - χ₀ t) * h t)) -
      ((1 - u) * g t' + u * (-(σ * K) * χ₁ t' + (1 - χ₁ t') * g t'))| := by
  have ha := hψ.pos
  rcases hψ.eq_or_off hγ hc e with ⟨k, k', rfl, rfl⟩ | ⟨h1, h2⟩
  · have c0 : χ₀ (t₀ + k) = 1 :=
      h₀.cutoff_eq_one_of_abs_le (k := k)
        (by rw [add_sub_cancel_left, sub_self, abs_zero]; linarith)
    have c1 : χ₁ (t₁ + k') = 1 :=
      h₁.cutoff_eq_one_of_abs_le (k := k')
        (by rw [add_sub_cancel_left, sub_self, abs_zero]; linarith)
    have eh : h (t₀ + k) = h t₀ := apply_add_intCast_of_periodic hhp t₀ k
    have eg : g (t₁ + k') = g t₁ := apply_add_intCast_of_periodic hgp t₁ k'
    have eγ : γ t₀ = c t₁ := by
      rw [← apply_add_intCast_of_periodic hγ t₀ k, ← apply_add_intCast_of_periodic hc t₁ k', e]
    rw [c0, c1, eh, eg]
    have h3 : 2 * r < σ * (h t₀ - g t₁) := by
      have := hsep t₀ t₁ eγ
      rcases hσ with rfl | rfl
      · rw [one_mul] at hside ⊢
        rwa [abs_of_pos hside] at this
      · rw [abs_of_neg (by linarith)] at this
        linarith
    have h4 : 2 * r < (1 - u) * (σ * (h t₀ - g t₁)) + u * (2 * K) :=
      lt_lerp hu.1 hu.2 h3 (by linarith)
    have h5 : σ * (((1 - u) * h t₀ + u * (σ * K * 1 + (1 - 1) * h t₀)) -
        ((1 - u) * g t₁ + u * (-(σ * K) * 1 + (1 - 1) * g t₁))) =
        (1 - u) * (σ * (h t₀ - g t₁)) + u * (2 * K) := by
      rcases hσ with rfl | rfl <;> ring
    have h6 : |σ| = 1 := by
      rcases hσ with rfl | rfl <;> simp
    calc 2 * r < (1 - u) * (σ * (h t₀ - g t₁)) + u * (2 * K) := h4
      _ = σ * (((1 - u) * h t₀ + u * (σ * K * 1 + (1 - 1) * h t₀)) -
        ((1 - u) * g t₁ + u * (-(σ * K) * 1 + (1 - 1) * g t₁))) := h5.symm
      _ ≤ |σ * (((1 - u) * h t₀ + u * (σ * K * 1 + (1 - 1) * h t₀)) -
        ((1 - u) * g t₁ + u * (-(σ * K) * 1 + (1 - 1) * g t₁)))| := le_abs_self _
      _ = _ := by rw [abs_mul, h6, one_mul]
  · have c0 : χ₀ t = 0 := h₀.cutoff_eq_zero t fun k => by linarith [h1 k]
    have c1 : χ₁ t' = 0 := h₁.cutoff_eq_zero t' fun k => by linarith [h2 k]
    rw [c0, c1]
    have e4 : ((1 - u) * h t + u * (σ * K * 0 + (1 - 0) * h t)) -
        ((1 - u) * g t' + u * (-(σ * K) * 0 + (1 - 0) * g t')) = h t - g t' := by
      ring
    rw [e4]
    exact hsep t t' e

/-- **The pair of flat bands.**  Let the vertical bands over `γ` and `c` be apart, with `γ` on
the side `σ` of `c` at the crossing of the chart.  The pair of bands which are flat on the middle
arcs of the chart, with the hill `σ ρ P₀` on the band of `γ` and the hill `-σ ρ P₁` on the band of
`c`, is a family of bands, and threading along it is threading along the vertical bands. -/
theorem isBandFamily_flatPair [T2Space S] (o : Manifold.Orientation I S) {R : Type*} [CommRing R]
    (A : Rˣ) (hγ : IsLoop I γ) (hc : IsLoop I c) (hψ : IsCrossingChart I γ c ψ t₀ t₁ a)
    (h₀ : IsHillCutoff t₀ a P₀ χ₀) (h₁ : IsHillCutoff t₁ a P₁ χ₁) {ρ r σ : ℝ} (hρ : 0 < ρ)
    (hr : 0 < r) (hσ : σ = 1 ∨ σ = -1) {h g : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hg : ContDiff ℝ ∞ g) (hhp : Function.Periodic h 1) (hgp : Function.Periodic g 1)
    (hsep : ∀ t t', γ t = c t' → 2 * r < |h t - g t'|) (hside : 0 < σ * (h t₀ - g t₁))
    {H₀ H₁ : ℝ → ℝ} (hH₀ : ∀ t, H₀ t = σ * ρ * P₀ t + (1 - χ₀ t) * h t)
    (hH₁ : ∀ t, H₁ t = -(σ * ρ) * P₁ t + (1 - χ₁ t) * g t) :
    IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (flatPair γ c ψ t₀ t₁ a r χ₀ χ₁ H₀ H₁) ∧
      ∀ P : Fin 2 → R[X],
        threadFamily (thickenedOrientation o) A P (flatPair γ c ψ t₀ t₁ a r χ₀ χ₁ H₀ H₁) =
          threadFamily (thickenedOrientation o) A P ![verticalBand γ h r, verticalBand c g r] := by
  have ha := hψ.pos
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hK : r < r + 1 := by linarith
  -- the family of the tilt
  have hsupp : ∀ u t, (∀ k : ℤ, 3 * a / 4 < |t - t₀ - k|) → tiltWidth a χ₀ u t = 0 :=
    fun u t => h₀.tiltWidth_eq_zero u
  have hsupp' : ∀ u t, (∀ k : ℤ, 3 * a / 4 < |t - t₁ - k|) → tiltWidth a χ₁ u t = 0 :=
    fun u t => h₁.tiltWidth_eq_zero u
  have hbd : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, |tiltWidth a χ₀ u t| ≤ a := fun u hu t =>
    (h₀.abs_tiltWidth_le ha hu t).trans (by linarith)
  have hbd' : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, |tiltWidth a χ₁ u t| ≤ a := fun u hu t =>
    (h₁.abs_tiltWidth_le ha hu t).trans (by linarith)
  have hnz : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, tiltWidth a χ₀ u t = 0 → tiltRise r χ₀ u t ≠ 0 :=
    fun u _ t => tiltRise_ne_zero ha hr
  have hnz' : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, tiltWidth a χ₁ u t = 0 → tiltRise r χ₁ u t ≠ 0 :=
    fun u _ t => tiltRise_ne_zero ha hr
  have hin : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x y s s', |x| ≤ a → |y| ≤ a → |s| ≤ 1 → |s'| ≤ 1 →
      x = tiltWidth a χ₁ u (t₁ + y) * s' → y = tiltWidth a χ₀ u (t₀ + x) * s →
      tiltCore (σ * (r + 1)) (σ * ρ) χ₀ P₀ h u (t₀ + x) + tiltRise r χ₀ u (t₀ + x) * s ≠
        tiltCore (-(σ * (r + 1))) (-(σ * ρ)) χ₁ P₁ g u (t₁ + y) +
          tiltRise r χ₁ u (t₁ + y) * s' :=
    fun u hu x y s s' _ _ hs hs' e1 e2 =>
      tiltCore_add_ne hψ h₀ h₁ hρ hr hK hσ h g hu hs hs' e1 e2
  have hout : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t t', γ t = c t' → (∀ k : ℤ, a < |t - t₀ - k|) →
      |tiltRise r χ₀ u t| + |tiltRise r χ₁ u t'| <
        |tiltCore (σ * (r + 1)) (σ * ρ) χ₀ P₀ h u t -
          tiltCore (-(σ * (r + 1))) (-(σ * ρ)) χ₁ P₁ g u t'| :=
    fun u _ t t' e hlt =>
      abs_tiltRise_add_lt hψ hγ.periodic hc.periodic h₀ h₁ _ _ _ _ hr hsep u e hlt
  -- the final pair
  have e1 : flatPair γ c ψ t₀ t₁ a r χ₀ χ₁ H₀ H₁ =
      ![chartBand γ ψ t₀ (tiltWidth a χ₀ 1) (tiltRise r χ₀ 1)
          (tiltCore (σ * (r + 1)) (σ * ρ) χ₀ P₀ h 1),
        chartBand c (ψ ∘ Prod.swap) t₁ (tiltWidth a χ₁ 1) (tiltRise r χ₁ 1)
          (tiltCore (-(σ * (r + 1))) (-(σ * ρ)) χ₁ P₁ g 1)] := by
    have e2 : tiltCore (σ * (r + 1)) (σ * ρ) χ₀ P₀ h 1 = H₀ := by
      rw [tiltCore_one]
      funext t
      rw [hH₀ t]
    have e3 : tiltCore (-(σ * (r + 1))) (-(σ * ρ)) χ₁ P₁ g 1 = H₁ := by
      rw [tiltCore_one]
      funext t
      rw [hH₁ t]
    rw [e2, e3, tiltWidth_one, tiltWidth_one, tiltRise_one, tiltRise_one]
    rfl
  have e0 : ![chartBand γ ψ t₀ (tiltWidth a χ₀ 0) (tiltRise r χ₀ 0)
          (tiltCore (σ * (r + 1)) (σ * ρ) χ₀ P₀ h 0),
        chartBand c (ψ ∘ Prod.swap) t₁ (tiltWidth a χ₁ 0) (tiltRise r χ₁ 0)
          (tiltCore (-(σ * (r + 1))) (-(σ * ρ)) χ₁ P₁ g 0)] =
      ![verticalBand γ (fun t => σ * (r + 1) * χ₀ t + (1 - χ₀ t) * h t) r,
        verticalBand c (fun t => -(σ * (r + 1)) * χ₁ t + (1 - χ₁ t) * g t) r] := by
    rw [tiltWidth_zero, tiltWidth_zero, tiltRise_zero, tiltRise_zero, tiltCore_zero,
      tiltCore_zero, chartBand_zero, chartBand_zero]
  have hχ₀ := h₀.contDiff_cutoff
  have hχ₁ := h₁.contDiff_cutoff
  have hP₀ := h₀.contDiff_hill
  have hP₁ := h₁.contDiff_hill
  refine ⟨?_, fun P => ?_⟩
  · rw [e1]
    exact isBandFamily_chartBand_pair hγ hc hψ
      (by unfold tiltWidth; fun_prop) (by unfold tiltRise; fun_prop)
      (by unfold tiltCore; fun_prop) (by unfold tiltWidth; fun_prop)
      (by unfold tiltRise; fun_prop) (by unfold tiltCore; fun_prop)
      (periodic_tiltWidth a h₀.periodic_cutoff 1) (periodic_tiltRise r h₀.periodic_cutoff 1)
      (periodic_tiltCore _ _ h₀.periodic_cutoff h₀.periodic_hill hhp 1)
      (periodic_tiltWidth a h₁.periodic_cutoff 1) (periodic_tiltRise r h₁.periodic_cutoff 1)
      (periodic_tiltCore _ _ h₁.periodic_cutoff h₁.periodic_hill hgp 1)
      (hsupp 1) (hsupp' 1) (hbd 1 h11) (hbd' 1 h11) (hnz 1 h11) (hnz' 1 h11) (hin 1 h11)
      (hout 1 h11)
  · have key := thread_chartBand_eq_of_family o A hγ hc hψ
      (contDiff_tiltWidth a hχ₀) (contDiff_tiltRise r hχ₀)
      (contDiff_tiltCore (σ * (r + 1)) (σ * ρ) hχ₀ hP₀ hh)
      (contDiff_tiltWidth a hχ₁) (contDiff_tiltRise r hχ₁)
      (contDiff_tiltCore (-(σ * (r + 1))) (-(σ * ρ)) hχ₁ hP₁ hg)
      (periodic_tiltWidth a h₀.periodic_cutoff) (periodic_tiltRise r h₀.periodic_cutoff)
      (periodic_tiltCore _ _ h₀.periodic_cutoff h₀.periodic_hill hhp)
      (periodic_tiltWidth a h₁.periodic_cutoff) (periodic_tiltRise r h₁.periodic_cutoff)
      (periodic_tiltCore _ _ h₁.periodic_cutoff h₁.periodic_hill hgp)
      hsupp hsupp' hbd hbd' hnz hnz' hin hout P
    rw [e1, ← key, e0]
    refine (thread_verticalBand_pair_eq o A hγ hc hr hh hg (by fun_prop) (by fun_prop) hhp hgp
      ?_ ?_ ?_ P).symm
    · intro t
      simp only
      rw [h₀.periodic_cutoff t, hhp t]
    · intro t
      simp only
      rw [h₁.periodic_cutoff t, hgp t]
    · intro u hu t t' e
      exact two_mul_lt_abs_lerp_plateau hψ hγ.periodic hc.periodic h₀ h₁ hK hσ hhp hgp hsep hside
        hu e

/-- **The pair of flat bands, `γ` on top.**  The pair of bands which are flat on the middle arcs
of the chart, with the hill `ρ P₀` on the band of `γ` and the valley `-ρ P₁` on the band of `c`,
is a family of bands, and threading along it is threading along the vertical bands at the
heights `h`, `g`, when `γ` is above `c` at the crossing. -/
theorem isBandFamily_flatPair_of_lt [T2Space S] (o : Manifold.Orientation I S) {R : Type*}
    [CommRing R]
    (A : Rˣ) (hγ : IsLoop I γ) (hc : IsLoop I c) (hψ : IsCrossingChart I γ c ψ t₀ t₁ a)
    (h₀ : IsHillCutoff t₀ a P₀ χ₀) (h₁ : IsHillCutoff t₁ a P₁ χ₁) {ρ r : ℝ} (hρ : 0 < ρ)
    (hr : 0 < r) {h g : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hg : ContDiff ℝ ∞ g)
    (hhp : Function.Periodic h 1) (hgp : Function.Periodic g 1)
    (hsep : ∀ t t', γ t = c t' → 2 * r < |h t - g t'|) (hover : g t₁ < h t₀) :
    IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (flatPair γ c ψ t₀ t₁ a r χ₀ χ₁
        (fun t => ρ * P₀ t + (1 - χ₀ t) * h t) (fun t => -(ρ * P₁ t) + (1 - χ₁ t) * g t)) ∧
      ∀ P : Fin 2 → R[X], threadFamily (thickenedOrientation o) A P (flatPair γ c ψ t₀ t₁ a r χ₀ χ₁
          (fun t => ρ * P₀ t + (1 - χ₀ t) * h t) (fun t => -(ρ * P₁ t) + (1 - χ₁ t) * g t)) =
        threadFamily (thickenedOrientation o) A P ![verticalBand γ h r, verticalBand c g r] :=
  isBandFamily_flatPair o A hγ hc hψ h₀ h₁ hρ hr (Or.inl rfl) hh hg hhp hgp hsep
    (by linarith) (fun t => by ring) (fun t => by ring)

/-- **The pair of flat bands, `c` on top.**  The pair of bands which are flat on the middle arcs
of the chart, with the valley `-ρ P₀` on the band of `γ` and the hill `ρ P₁` on the band of `c`,
is a family of bands, and threading along it is threading along the vertical bands at the
heights `h`, `g`, when `γ` is below `c` at the crossing. -/
theorem isBandFamily_flatPair_of_gt [T2Space S] (o : Manifold.Orientation I S) {R : Type*}
    [CommRing R]
    (A : Rˣ) (hγ : IsLoop I γ) (hc : IsLoop I c) (hψ : IsCrossingChart I γ c ψ t₀ t₁ a)
    (h₀ : IsHillCutoff t₀ a P₀ χ₀) (h₁ : IsHillCutoff t₁ a P₁ χ₁) {ρ r : ℝ} (hρ : 0 < ρ)
    (hr : 0 < r) {h g : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hg : ContDiff ℝ ∞ g)
    (hhp : Function.Periodic h 1) (hgp : Function.Periodic g 1)
    (hsep : ∀ t t', γ t = c t' → 2 * r < |h t - g t'|) (hunder : h t₀ < g t₁) :
    IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (flatPair γ c ψ t₀ t₁ a r χ₀ χ₁
        (fun t => -(ρ * P₀ t) + (1 - χ₀ t) * h t) (fun t => ρ * P₁ t + (1 - χ₁ t) * g t)) ∧
      ∀ P : Fin 2 → R[X], threadFamily (thickenedOrientation o) A P (flatPair γ c ψ t₀ t₁ a r χ₀ χ₁
          (fun t => -(ρ * P₀ t) + (1 - χ₀ t) * h t) (fun t => ρ * P₁ t + (1 - χ₁ t) * g t)) =
        threadFamily (thickenedOrientation o) A P ![verticalBand γ h r, verticalBand c g r] :=
  isBandFamily_flatPair o A hγ hc hψ h₀ h₁ hρ hr (Or.inr rfl) hh hg hhp hgp hsep
    (by linarith) (fun t => by ring) (fun t => by ring)

end Tilt

end Skein.KCF
