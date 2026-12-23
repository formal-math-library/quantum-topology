/-
The maximum principle on Euclidean space with an exhaustion.
-/
import Canon.Lemmas.Riemannian.Coordinate.OperatorRules
import Canon.Lemmas.Riemannian.PositiveRicci.GlobalScalars

/-!
# The maximum principle with an exhaustion

On `ℝⁿ` with metrics `G t` the parabolic maximum principle needs a substitute for compactness: a
non-negative proper function `ρ` with `Δρ` bounded above in every `G t`.  A function that is
bounded above, is non-positive at the initial time and is a subsolution of `∂ - Δ - L` where it is
positive stays non-positive, as subtracting `ε e^(M t) (ρ + 1)` makes its maxima attained.

* `Riemannian.Coord.nonpos_of_exhaustion`: the maximum principle.
-/

open scoped ContDiff Topology
open Set Filter Function

namespace Riemannian.Coord

variable {n : ℕ}

/-- **The maximum principle with an exhaustion.** Let `ρ ≥ 0` be proper with `Δρ ≤ C` and let `v`
be bounded above, non-positive at time `a`, with `∂v ≤ Δv + L v` wherever it is positive.  Then
`v ≤ 0` up to time `b`. -/
theorem nonpos_of_exhaustion {G : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ}
    {ρ : Space n → ℝ} {v v' : ℝ → Space n → ℝ} {a b B C L : ℝ}
    (hg : ∀ t ∈ Ioc a b, IsMetricOn (G t) univ) (hρ : ContDiff ℝ ∞ ρ) (hρ0 : ∀ y, 0 ≤ ρ y)
    (hρc : ∀ c, IsCompact {y | ρ y ≤ c}) (hΔρ : ∀ t ∈ Ioc a b, ∀ y, lap (G t) ρ y ≤ C)
    (hv : ContinuousOn (uncurry v) (Icc a b ×ˢ (univ : Set (Space n))))
    (hv2 : ∀ t ∈ Ioc a b, ContDiff ℝ ∞ (v t)) (hbd : ∀ t ∈ Icc a b, ∀ y, v t y ≤ B)
    (hd : ∀ t ∈ Ioc a b, ∀ y, HasDerivWithinAt (fun s => v s y) (v' t y) (Icc a t) t)
    (hsub : ∀ t ∈ Ioc a b, ∀ y, 0 < v t y → v' t y ≤ lap (G t) (v t) y + L * v t y)
    (h0 : ∀ y, v a y ≤ 0) {t : ℝ} (ht : t ∈ Icc a b) (y : Space n) : v t y ≤ 0 := by
  by_contra! hpos
  set M : ℝ := |L| + |C| + 1 with hM
  set E : ℝ → ℝ := fun s => Real.exp (M * (s - a)) with hE
  have hEpos : ∀ s, 0 < E s := fun s => Real.exp_pos _
  set ε : ℝ := v t y / ((ρ y + 1) * E t) with hεdef
  have hε : 0 < ε := div_pos hpos (mul_pos (by linarith [hρ0 y]) (hEpos t))
  set w : ℝ → Space n → ℝ := fun s z => ε * E s * (ρ z + 1) with hw
  set K : Set (ℝ × Space n) := {p ∈ Icc a b ×ˢ univ | w p.1 p.2 ≤ uncurry v p} with hK
  have hwc : Continuous fun p : ℝ × Space n => w p.1 p.2 :=
    ((continuous_const.mul ((continuous_const.mul (continuous_fst.sub continuous_const)).rexp)).mul
      ((hρ.continuous.comp continuous_snd).add continuous_const))
  have hKc : IsCompact K := by
    refine ((isCompact_Icc (a := a) (b := b)).prod (hρc (B / ε))).of_isClosed_subset
      ((isClosed_Icc.prod isClosed_univ).isClosed_le hwc.continuousOn hv) fun p hp => ?_
    refine ⟨hp.1.1, ?_⟩
    have h1 : 1 ≤ E p.1 := Real.one_le_exp (mul_nonneg (by positivity) (by linarith [hp.1.1.1]))
    have h2 : ε * (ρ p.2 + 1) ≤ B :=
      le_trans (by
        show ε * (ρ p.2 + 1) ≤ ε * E p.1 * (ρ p.2 + 1)
        exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hε.le h1)
          (by linarith [hρ0 p.2])) (hp.2.trans (hbd p.1 hp.1.1 p.2))
    show ρ p.2 ≤ B / ε
    rw [le_div_iff₀ hε]
    linarith
  have hty : (t, y) ∈ K := by
    refine ⟨⟨ht, mem_univ _⟩, le_of_eq ?_⟩
    show ε * E t * (ρ y + 1) = v t y
    rw [hεdef]
    field_simp [(hEpos t).ne', (show ρ y + 1 ≠ 0 by linarith [hρ0 y])]
  obtain ⟨⟨t₀, x₀⟩, ⟨⟨ht₀, -⟩, hle⟩, hmin⟩ :=
    hKc.exists_isMinOn ⟨_, hty⟩ continuous_fst.continuousOn
  simp only [uncurry_apply_pair] at hle
  have hw0 : ∀ s z, 0 < w s z := fun s z =>
    mul_pos (mul_pos hε (hEpos s)) (by linarith [hρ0 z])
  have hat : a < t₀ := lt_of_le_of_ne ht₀.1 fun h => by
    subst h
    linarith [h0 x₀, hw0 a x₀]
  have ht₀' : t₀ ∈ Ioc a b := ⟨hat, ht₀.2⟩
  have hbefore : ∀ s ∈ Ico a t₀, ∀ z, v s z < w s z := by
    intro s hs z
    by_contra h
    exact hs.2.not_ge (hmin (show (s, z) ∈ K from
      ⟨⟨⟨hs.1, hs.2.le.trans ht₀.2⟩, mem_univ _⟩, not_lt.mp h⟩))
  have hwd : ∀ z, HasDerivAt (fun s => w s z) (ε * (E t₀ * M) * (ρ z + 1)) t₀ := fun z => by
    have h1 : HasDerivAt E (E t₀ * M) t₀ := by
      simpa using (((hasDerivAt_id t₀).sub_const a).const_mul M).exp
    exact (h1.const_mul ε).mul_const (ρ z + 1)
  have hge : ∀ z, v t₀ z ≤ w t₀ z := by
    intro z
    have : NeBot (𝓝[Ico a t₀] t₀) := by
      rw [nhdsWithin_Ico_eq_nhdsLT hat]
      infer_instance
    refine le_of_tendsto_of_tendsto
      ((hd t₀ ht₀' z).continuousWithinAt.mono Ico_subset_Icc_self)
      (hwd z).continuousAt.continuousWithinAt ?_
    filter_upwards [self_mem_nhdsWithin] with s hs using (hbefore s hs z).le
  have heq : v t₀ x₀ = w t₀ x₀ := le_antisymm (hge x₀) hle
  -- the Laplacian at the touching point
  have hlap : lap (G t₀) (v t₀) x₀ ≤ ε * E t₀ * C := by
    set f : Space n → ℝ := v t₀ - (ε * E t₀) • ρ with hf
    have hfs : ContDiff ℝ ∞ f := (hv2 t₀ ht₀').sub (hρ.const_smul (ε * E t₀))
    have hmax : IsLocalMax f x₀ := Filter.Eventually.of_forall fun z => by
      have h1 := hge z
      have h2 := heq
      simp only [hw] at h1 h2
      simp only [hf, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    have h := (pd_eq_zero_and_lap_nonpos (hg t₀ ht₀') (mem_univ x₀)
      (hfs.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)) hmax).2
    rw [hf, lap_sub isOpen_univ (hv2 t₀ ht₀').contDiffOn
      (show ContDiffOn ℝ ∞ ((ε * E t₀) • ρ) univ from hρ.contDiffOn.const_smul (ε * E t₀))
      (mem_univ x₀),
      lap_const_smul isOpen_univ hρ.contDiffOn (mem_univ x₀)] at h
    linarith [mul_le_mul_of_nonneg_left (hΔρ t₀ ht₀' x₀) (mul_nonneg hε.le (hEpos t₀).le)]
  have hv0 : 0 < v t₀ x₀ := heq ▸ hw0 t₀ x₀
  have hlt : v' t₀ x₀ < ε * (E t₀ * M) * (ρ x₀ + 1) := by
    refine lt_of_le_of_lt ((hsub t₀ ht₀' x₀ hv0).trans
      (add_le_add hlap (le_of_eq (by rw [heq])))) ?_
    simp only [hw, hM]
    nlinarith [mul_pos hε (hEpos t₀), le_abs_self L, le_abs_self C, abs_nonneg C,
      mul_nonneg (mul_pos hε (hEpos t₀)).le (mul_nonneg (abs_nonneg C) (hρ0 x₀)),
      mul_le_mul_of_nonneg_left (le_abs_self L)
        (mul_nonneg (mul_pos hε (hEpos t₀)).le (show (0 : ℝ) ≤ ρ x₀ + 1 by linarith [hρ0 x₀])),
      mul_nonneg (mul_pos hε (hEpos t₀)).le (hρ0 x₀)]
  obtain ⟨s, hs, hneg⟩ := MaximumPrinciple.exists_lt_zero_of_hasDerivWithinAt_pos hat
    ((hwd x₀).hasDerivWithinAt.sub (hd t₀ ht₀' x₀)) (sub_pos.mpr hlt) (by simp [heq])
  simp only [Pi.sub_apply, sub_neg] at hneg
  exact lt_asymm hneg (hbefore s hs x₀)

end Riemannian.Coord
