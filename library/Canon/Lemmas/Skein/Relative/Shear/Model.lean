/-
The shears and the vertical correction of the standard-arc theorem, in the model `ℝ³`.
-/
import Canon.Lemmas.Skein.Relative.Shear.BoxConj
import Canon.Lemmas.Analysis.DirectionalShear
import Canon.Lemmas.Analysis.ImplicitSmooth
import Canon.Lemmas.Analysis.MorseLemma

/-!
# Shears of the corner region of `ℝ³`

The coordinates of `ℝ × ℝ × ℝ` are read as `(x₀, h, x₁)`: in a corner box chart of an
`I`-bundle over a surface at a point of the zero section over the boundary, `x₀ ≥ 0` is the
inward coordinate of the surface, `h` the height in the fibre, with the zero section at the
level `h = 1/2`, and `x₁` runs along the boundary of the surface.

## Main definitions and results

* `Skein.ShearModel.IsBump`, `Skein.ShearModel.exists_isBump`: bump functions on the line with
  a bound for the derivative.
* `Skein.ShearModel.isBoxFamily_shear`: the shears `q ↦ q + (τ * σ q) • v`, `τ` running from
  `0` to `1`, form a box family when `|∂ᵥσ| ≤ κ < 1`.
* `Skein.ShearModel.exists_correction`: the vertical correction which undoes a height defect
  `D` of the zero section along a graph `x₁ = k x₀` and fixes the face `x₀ = 0`.
* `Skein.ShearModel.exists_shear`: the two shears which carry the germ of an arc in the face
  `x₀ = 0` through `(0, 1 / 2, β₀)` into the line `x₀ = 0`, `h = 1 / 2`.
* `Skein.ShearModel.exists_shear_model`: the shears and the correction together.
* `Skein.ShearModel.exists_horizontal_shear`: a shear along the third coordinate which carries
  one graph `x₁ = k x₀` at the level `h = 1 / 2` to another and fixes the face `x₀ = 0`.
-/

open scoped ContDiff Topology Manifold
open Set Filter

namespace Skein.ShearModel

/-- The function `f` on the line is a *bump* about `c`: smooth with values in `[0, 1]`, equal to
`1` within `r₁` of `c` and to `0` at distance at least `r₂` from `c`, with derivative bounded by
`C`. -/
structure IsBump (f : ℝ → ℝ) (c r₁ r₂ C : ℝ) : Prop where
  /-- A bump is smooth. -/
  contDiff : ContDiff ℝ ∞ f
  /-- A bump is nonnegative. -/
  nonneg : ∀ s, 0 ≤ f s
  /-- A bump is at most one. -/
  le_one : ∀ s, f s ≤ 1
  /-- A bump is one near its centre. -/
  eq_one : ∀ s, |s - c| ≤ r₁ → f s = 1
  /-- A bump vanishes away from its centre. -/
  eq_zero : ∀ s, r₂ ≤ |s - c| → f s = 0
  /-- The derivative of a bump is bounded. -/
  abs_deriv_le : ∀ s, |deriv f s| ≤ C

/-- Bumps exist for all radii `0 < r₁ < r₂`. -/
theorem exists_isBump (c : ℝ) {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₂ : r₁ < r₂) :
    ∃ f C, IsBump f c r₁ r₂ C := by
  let ρ : ContDiffBump c := ⟨r₁, r₂, h₁, h₂⟩
  have hs : ContDiff ℝ ∞ ρ := ρ.contDiff
  have hc : Continuous (deriv ρ) := hs.continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support ρ.hasCompactSupport.deriv
  exact ⟨ρ, C, hs, fun s => ρ.nonneg, fun s => ρ.le_one,
    fun s hs => ρ.one_of_mem_closedBall (by rwa [Metric.mem_closedBall, Real.dist_eq]),
    fun s hs => ρ.zero_of_le_dist (by rwa [Real.dist_eq]), fun s => by simpa using hC s⟩

/-- The bound of the derivative of a bump is nonnegative. -/
theorem IsBump.nonneg_bound {f : ℝ → ℝ} {c r₁ r₂ C : ℝ} (h : IsBump f c r₁ r₂ C) : 0 ≤ C :=
  (abs_nonneg _).trans (h.abs_deriv_le 0)

/-- A bump has absolute value at most one. -/
theorem IsBump.abs_le_one {f : ℝ → ℝ} {c r₁ r₂ C : ℝ} (h : IsBump f c r₁ r₂ C) (s : ℝ) :
    |f s| ≤ 1 := by
  rw [abs_of_nonneg (h.nonneg s)]
  exact h.le_one s

/-- A bump does not vanish only within `r₂` of its centre. -/
theorem IsBump.abs_lt_of_ne_zero {f : ℝ → ℝ} {c r₁ r₂ C : ℝ} (h : IsBump f c r₁ r₂ C) {s : ℝ}
    (hs : f s ≠ 0) : |s - c| < r₂ :=
  not_le.1 fun hle => hs (h.eq_zero s hle)

/-- A continuous function on the line is near `0` close to its value at `0`. -/
theorem eventually_abs_sub_lt {f : ℝ → ℝ} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : ℝ), |f t - f 0| < ε :=
  (hf.continuousAt.eventually_mem (Metric.ball_mem_nhds (f 0) hε)).mono fun t ht => by
    rwa [Metric.mem_ball, Real.dist_eq] at ht

/-- The derivative in the direction of the height of a function `A (x₀, x₁) * f h`. -/
theorem fderiv_mul_height {A : ℝ × ℝ → ℝ} {f : ℝ → ℝ} (hA : Differentiable ℝ A)
    (hf : Differentiable ℝ f) (q : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ × ℝ => A (q.1, q.2.2) * f q.2.1) q ((0 : ℝ), (1 : ℝ), (0 : ℝ)) =
      A (q.1, q.2.2) * deriv f q.2.1 := by
  have hσ : Differentiable ℝ fun q : ℝ × ℝ × ℝ => A (q.1, q.2.2) * f q.2.1 :=
    (hA.comp (differentiable_fst.prodMk (differentiable_snd.comp differentiable_snd))).mul
      (hf.comp (differentiable_fst.comp differentiable_snd))
  rw [DirectionalShear.fderiv_apply_eq_deriv hσ]
  have h1 : (fun t : ℝ => A ((q + t • ((0 : ℝ), (1 : ℝ), (0 : ℝ))).1,
      (q + t • ((0 : ℝ), (1 : ℝ), (0 : ℝ))).2.2) *
      f (q + t • ((0 : ℝ), (1 : ℝ), (0 : ℝ))).2.1) = fun t => A (q.1, q.2.2) * f (q.2.1 + t) := by
    funext t
    simp
  rw [h1]
  have h2 : HasDerivAt (fun t : ℝ => f (q.2.1 + t)) (deriv f q.2.1) 0 := by
    have h3 := (hf (q.2.1 + 0)).hasDerivAt.comp_const_add q.2.1 0
    simpa using h3
  exact (h2.const_mul _).deriv

/-- The derivative in the direction of the third coordinate of a function `A (x₀, h) * f x₁`. -/
theorem fderiv_mul_third {A : ℝ × ℝ → ℝ} {f : ℝ → ℝ} (hA : Differentiable ℝ A)
    (hf : Differentiable ℝ f) (q : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ × ℝ => A (q.1, q.2.1) * f q.2.2) q ((0 : ℝ), (0 : ℝ), (1 : ℝ)) =
      A (q.1, q.2.1) * deriv f q.2.2 := by
  have hσ : Differentiable ℝ fun q : ℝ × ℝ × ℝ => A (q.1, q.2.1) * f q.2.2 :=
    (hA.comp (differentiable_fst.prodMk (differentiable_fst.comp differentiable_snd))).mul
      (hf.comp (differentiable_snd.comp differentiable_snd))
  rw [DirectionalShear.fderiv_apply_eq_deriv hσ]
  have h1 : (fun t : ℝ => A ((q + t • ((0 : ℝ), (0 : ℝ), (1 : ℝ))).1,
      (q + t • ((0 : ℝ), (0 : ℝ), (1 : ℝ))).2.1) *
      f (q + t • ((0 : ℝ), (0 : ℝ), (1 : ℝ))).2.2) = fun t => A (q.1, q.2.1) * f (q.2.2 + t) := by
    funext t
    simp
  rw [h1]
  have h2 : HasDerivAt (fun t : ℝ => f (q.2.2 + t)) (deriv f q.2.2) 0 := by
    have h3 := (hf (q.2.2 + 0)).hasDerivAt.comp_const_add q.2.2 0
    simpa using h3
  exact (h2.const_mul _).deriv

/-- **Shears form box families.**  Let `σ` be a smooth bounded function on `ℝ³` which vanishes
outside `K`, with `|∂ᵥσ| ≤ κ < 1`, such that the maps `q ↦ q + (τ * σ q) • v`, `0 ≤ τ ≤ 1`,
preserve the corner region and its complement.  Then these maps, with `τ` running from `0` to
`1` by the smooth step, form a box family supported in `K`. -/
theorem isBoxFamily_shear {K : Set (ℝ × ℝ × ℝ)} {σ : ℝ × ℝ × ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (v : ℝ × ℝ × ℝ) {κ : ℝ} (hκ : κ < 1) (hd : ∀ z, |fderiv ℝ σ z v| ≤ κ) {M : ℝ}
    (hM : ∀ z, |σ z| ≤ M) (hsupp : ∀ q, q ∉ K → σ q = 0)
    (hcorner : ∀ q, ∀ τ ∈ Icc (0 : ℝ) 1,
      (q + (τ * σ q) • v ∈ cornerRegion ↔ q ∈ cornerRegion)) :
    IsBoxFamily K fun u q => q + (Real.smoothTransition u * σ q) • v where
  exists_diffeomorph := DirectionalShear.exists_diffeomorph_prod hσ v hκ hd hM
    Real.smoothTransition.contDiff
    fun u => ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  eq_self_of_notMem u q hq := by rw [hsupp q hq, mul_zero, zero_smul, add_zero]
  mem_cornerRegion_iff u q := hcorner q _
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  apply_zero q := by rw [Real.smoothTransition.zero, zero_mul, zero_smul, add_zero]

/-- **The vertical correction.**  Let `D` be a smooth function of `(x₀, x₁)`, bounded by `m`,
which vanishes at `(0, β₀)` and outside the rectangle `|x₀| ≤ r`, `|x₁ - β₀| ≤ 2 * ρ`, and let
`x₁ = k x₀` be a smooth graph through `(0, β₀)`.  There is a box family of maps which move the
points along the vertical lines, fix the face `x₀ = 0`, and whose last map carries the point at
height `1 / 2 + D (x₀, x₁)` over `(x₀, x₁)` back to height `1 / 2`, for every `(x₀, x₁)` which
lies on the graph if `x₀ < ε` and `|x₁ - β₀| ≤ 3 * ρ`. -/
theorem exists_correction {β₀ r η ρ m C : ℝ} (hr : 0 < r) (hη' : η ≤ 1 / 16) (hρ : 0 < ρ)
    (hm : m ≤ η) (hmC : 4 * m * C ≤ 1) {fh : ℝ → ℝ}
    (hfh : IsBump fh (1 / 2) (2 * η) (3 * η) C)
    {D : ℝ × ℝ → ℝ} (hD : ContDiff ℝ ∞ D) (hD0 : D (0, β₀) = 0) (hDm : ∀ p, |D p| ≤ m)
    (hDs : ∀ x₀ x₁, D (x₀, x₁) ≠ 0 → |x₀| ≤ r ∧ |x₁ - β₀| ≤ 2 * ρ)
    {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k) (hk0 : k 0 = β₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ Tc : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ,
      IsBoxFamily
        (Icc (-r) r ×ˢ Icc (1 / 2 - 3 * η) (1 / 2 + 3 * η) ×ˢ Icc (β₀ - 3 * ρ) (β₀ + 3 * ρ)) Tc ∧
      (∀ u q, q.1 = 0 → Tc u q = q) ∧
      ∀ x₀ x₁ : ℝ, (x₀ < ε → |x₁ - β₀| ≤ 3 * ρ → x₁ = k x₀) →
        Tc 1 (x₀, 1 / 2 + D (x₀, x₁), x₁) = (x₀, 1 / 2, x₁) := by
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hDm (0, β₀))
  -- the width of the strip along the face `x₀ = 0` in which the graph is used
  obtain ⟨ε', hε', hε'ε, hε'r, hkε'⟩ : ∃ ε' > 0, ε' ≤ ε ∧ ε' ≤ r ∧
      ∀ x₀, |x₀| ≤ ε' → |k x₀ - β₀| ≤ ρ := by
    obtain ⟨d, hd, hkd⟩ := Metric.continuousAt_iff.1 hk.continuous.continuousAt ρ hρ
    refine ⟨min (min ε r) (d / 2), by positivity, (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), fun x₀ hx₀ => ?_⟩
    have h1 : dist x₀ 0 < d := by
      rw [Real.dist_eq, sub_zero]
      have := (min_le_right (min ε r) (d / 2))
      linarith
    have h2 := hkd h1
    rw [Real.dist_eq, hk0] at h2
    exact h2.le
  obtain ⟨lam, Cl, hlam⟩ := exists_isBump 0 (half_pos hε') (half_lt_self hε')
  have hlam0 : lam 0 = 1 := hlam.eq_one 0 (by rw [sub_zero, abs_zero]; positivity)
  -- the corrected defect
  set G : ℝ × ℝ → ℝ := fun p => D p - lam p.1 * D (0, p.2 - k p.1 + β₀) with hG
  have hGs : ContDiff ℝ ∞ G :=
    hD.sub ((hlam.contDiff.comp contDiff_fst).mul (hD.comp (contDiff_const.prodMk
      ((contDiff_snd.sub (hk.comp contDiff_fst)).add contDiff_const))))
  have hGm : ∀ p, |G p| ≤ 2 * m := by
    intro p
    have h1 : |lam p.1 * D (0, p.2 - k p.1 + β₀)| ≤ 1 * m := by
      rw [abs_mul]
      exact mul_le_mul (hlam.abs_le_one _) (hDm _) (abs_nonneg _) zero_le_one
    calc |G p| ≤ |D p| + |lam p.1 * D (0, p.2 - k p.1 + β₀)| := abs_sub _ _
      _ ≤ m + 1 * m := add_le_add (hDm p) h1
      _ = 2 * m := by ring
  have hG0 : ∀ x₁, G (0, x₁) = 0 := by
    intro x₁
    simp only [hG, hlam0, hk0, one_mul, sub_add_cancel, sub_self]
  have hGsupp : ∀ x₀ x₁, G (x₀, x₁) ≠ 0 → |x₀| ≤ r ∧ |x₁ - β₀| ≤ 3 * ρ := by
    intro x₀ x₁ hne
    by_cases h1 : D (x₀, x₁) = 0
    · have h2 : lam x₀ * D (0, x₁ - k x₀ + β₀) ≠ 0 := by
        intro h3
        apply hne
        simp only [hG, h1, h3, sub_self]
      have h3 : |x₀| < ε' := by
        by_contra h4
        exact (mul_ne_zero_iff.1 h2).1 (hlam.eq_zero x₀ (by rw [sub_zero]; exact not_lt.1 h4))
      have h4 := (hDs 0 _ (mul_ne_zero_iff.1 h2).2).2
      have h5 := hkε' x₀ h3.le
      refine ⟨h3.le.trans hε'r, ?_⟩
      have h6 : x₁ - β₀ = (x₁ - k x₀ + β₀ - β₀) + (k x₀ - β₀) := by ring
      rw [h6]
      exact (abs_add_le _ _).trans (by linarith)
    · obtain ⟨h2, h3⟩ := hDs x₀ x₁ h1
      exact ⟨h2, by linarith⟩
  -- the shear function
  set σ : ℝ × ℝ × ℝ → ℝ := fun q => (fun p : ℝ × ℝ => -G p) (q.1, q.2.2) * fh q.2.1 with hσ
  have hσs : ContDiff ℝ ∞ σ :=
    ((hGs.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))).neg).mul
      (hfh.contDiff.comp (contDiff_fst.comp contDiff_snd))
  have hσm : ∀ q, |σ q| ≤ 2 * m := by
    intro q
    simp only [hσ]
    rw [abs_mul, abs_neg]
    calc |G (q.1, q.2.2)| * |fh q.2.1| ≤ 2 * m * 1 :=
          mul_le_mul (hGm _) (hfh.abs_le_one _) (abs_nonneg _) (by positivity)
      _ = 2 * m := mul_one _
  have hσd : ∀ q, |fderiv ℝ σ q ((0 : ℝ), (1 : ℝ), (0 : ℝ))| ≤ 1 / 2 := by
    intro q
    rw [hσ, fderiv_mul_height (hGs.neg.differentiable (by simp))
      (hfh.contDiff.differentiable (by simp)), abs_mul, abs_neg]
    calc |G (q.1, q.2.2)| * |deriv fh q.2.1| ≤ 2 * m * C :=
          mul_le_mul (hGm _) (hfh.abs_deriv_le _) (abs_nonneg _) (by positivity)
      _ ≤ 1 / 2 := by linarith
  have hσne : ∀ q, σ q ≠ 0 → (|q.1| ≤ r ∧ |q.2.2 - β₀| ≤ 3 * ρ) ∧ |q.2.1 - 1 / 2| < 3 * η := by
    intro q hq
    simp only [hσ] at hq
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hq
    refine ⟨hGsupp _ _ (neg_ne_zero.1 h1), ?_⟩
    by_contra h3
    exact h2 (hfh.eq_zero _ (not_lt.1 h3))
  refine ⟨fun u q => q + (Real.smoothTransition u * σ q) • ((0 : ℝ), (1 : ℝ), (0 : ℝ)),
    isBoxFamily_shear hσs _ (by norm_num) hσd hσm (fun q hq => ?_) (fun q τ hτ => ?_),
    fun u q hq => ?_, fun x₀ x₁ hx => ?_⟩
  · by_contra hne
    obtain ⟨⟨h1, h2⟩, h3⟩ := hσne q hne
    rw [abs_le] at h1 h2
    rw [abs_lt] at h3
    exact hq ⟨⟨h1.1, h1.2⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · by_cases hne : σ q = 0
    · rw [hne, mul_zero, zero_smul, add_zero]
    · have h3 := abs_lt.1 (hσne q hne).2
      have h4 := abs_le.1 (hσm q)
      have h5 : |τ * σ q| ≤ 2 * m := by
        rw [abs_mul, abs_of_nonneg hτ.1]
        calc τ * |σ q| ≤ 1 * |σ q| := by gcongr; exact hτ.2
          _ ≤ 2 * m := by rw [one_mul]; exact hσm q
      have h6 := abs_le.1 h5
      simp only [cornerRegion, mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul, mul_zero, add_zero, mul_one]
      constructor
      · exact fun h => ⟨h.1, by linarith⟩
      · exact fun h => ⟨h.1, by linarith⟩
  · have h1 : σ q = 0 := by
      simp only [hσ]
      rw [hq, hG0, neg_zero, zero_mul]
    change q + (Real.smoothTransition u * σ q) • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) = q
    rw [h1, mul_zero, zero_smul, add_zero]
  · have hDle := abs_le.1 (hDm (x₀, x₁))
    have h1 : fh (1 / 2 + D (x₀, x₁)) = 1 :=
      hfh.eq_one _ (by rw [add_sub_cancel_left]; exact (hDm _).trans (by linarith))
    have h2 : lam x₀ * D (0, x₁ - k x₀ + β₀) = 0 := by
      by_cases h3 : |x₀| < ε'
      · have h4 := hkε' x₀ h3.le
        have h5 : x₀ < ε := (le_abs_self x₀).trans_lt (h3.trans_le hε'ε)
        by_cases h6 : |x₁ - β₀| ≤ 3 * ρ
        · rw [← hx h5 h6, sub_self, zero_add, hD0, mul_zero]
        · have h7 : D (0, x₁ - k x₀ + β₀) = 0 := by
            by_contra h8
            have h9 := (hDs 0 _ h8).2
            apply h6
            have h10 : x₁ - β₀ = (x₁ - k x₀ + β₀ - β₀) + (k x₀ - β₀) := by ring
            rw [h10]
            exact (abs_add_le _ _).trans (by linarith)
          rw [h7, mul_zero]
      · rw [hlam.eq_zero x₀ (by rw [sub_zero]; exact not_lt.1 h3), zero_mul]
    have h3 : σ (x₀, 1 / 2 + D (x₀, x₁), x₁) = -D (x₀, x₁) := by
      simp only [hσ, hG]
      rw [h1, h2, sub_zero, mul_one]
    change (x₀, 1 / 2 + D (x₀, x₁), x₁) + (Real.smoothTransition 1 *
      σ (x₀, 1 / 2 + D (x₀, x₁), x₁)) • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) = (x₀, 1 / 2, x₁)
    rw [Real.smoothTransition.one, one_mul, h3]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp

/-- **The components of the germ of a boundary arc.**  A curve in `ℝ³` which near `0` is smooth
and stays in the plane `x₀ = 0`, passes through `(0, 1 / 2, β₀)` at time `0` and has non-zero
velocity there, is near `0` the curve `t ↦ (0, 1 / 2 + hh t, xx t)` for two smooth functions
`hh`, `xx` on the line whose derivatives at `0` do not both vanish. -/
theorem exists_germ_components {β₀ : ℝ} {γ : ℝ → ℝ × ℝ × ℝ}
    (hγs : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ γ t) (hγ0 : γ 0 = (0, 1 / 2, β₀))
    (hγb : ∀ᶠ t in 𝓝 (0 : ℝ), (γ t).1 = 0) (hγd : deriv γ 0 ≠ 0) :
    ∃ hh xx : ℝ → ℝ, ContDiff ℝ ∞ hh ∧ ContDiff ℝ ∞ xx ∧ hh 0 = 0 ∧ xx 0 = β₀ ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), γ t = (0, 1 / 2 + hh t, xx t)) ∧
      (deriv hh 0 ≠ 0 ∨ deriv xx 0 ≠ 0) := by
  obtain ⟨hh, hhs, hhe⟩ := MorseLemma.exists_contDiff_eventuallyEq
    (g := fun t => (γ t).2.1 - 1 / 2) (y₀ := (0 : ℝ))
    (hγs.mono fun t ht => ht.snd.fst.sub contDiffAt_const)
  obtain ⟨xx, hxs, hxe⟩ := MorseLemma.exists_contDiff_eventuallyEq
    (g := fun t => (γ t).2.2) (y₀ := (0 : ℝ)) (hγs.mono fun t ht => ht.snd.snd)
  have hh0 : hh 0 = 0 := by
    have h1 : hh 0 = (γ 0).2.1 - 1 / 2 := hhe.self_of_nhds
    rw [h1, hγ0]
    norm_num
  have hx0 : xx 0 = β₀ := by
    have h1 : xx 0 = (γ 0).2.2 := hxe.self_of_nhds
    rw [h1, hγ0]
  have hγe : ∀ᶠ t in 𝓝 (0 : ℝ), γ t = (0, 1 / 2 + hh t, xx t) := by
    filter_upwards [hγb, hhe, hxe] with t h1 h2 h3
    refine Prod.ext h1 (Prod.ext ?_ h3.symm)
    change (γ t).2.1 = 1 / 2 + hh t
    rw [h2]
    ring
  refine ⟨hh, xx, hhs, hxs, hh0, hx0, hγe, ?_⟩
  by_contra hcon
  rw [not_or, not_not, not_not] at hcon
  have h1 : HasDerivAt hh 0 0 := by
    simpa [hcon.1] using (hhs.differentiable (by simp) 0).hasDerivAt
  have h2 : HasDerivAt xx 0 0 := by
    simpa [hcon.2] using (hxs.differentiable (by simp) 0).hasDerivAt
  have h3 : HasDerivAt (fun t : ℝ => ((0 : ℝ), 1 / 2 + hh t, xx t)) (0, 0 + 0, 0) 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
      (((hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ)).add h1).prodMk h2)
  have h4 : deriv γ 0 = (0, 0 + 0, 0) := by
    rw [Filter.EventuallyEq.deriv_eq hγe]
    exact h3.deriv
  apply hγd
  rw [h4]
  simp

/-- **The graph function.**  If `deriv xx 0 + c * deriv hh 0 ≠ 0`, the curve
`t ↦ (xx t + c * hh t, hh t)` of the plane is near `0` part of the graph of a smooth function
on the line. -/
theorem exists_graph_function {hh xx : ℝ → ℝ} (hhs : ContDiff ℝ ∞ hh) (hxs : ContDiff ℝ ∞ xx)
    {c : ℝ} (hd : deriv xx 0 + c * deriv hh 0 ≠ 0) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ᶠ t in 𝓝 (0 : ℝ), g (xx t + c * hh t) = hh t := by
  set Φ : ℝ × ℝ → ℝ := fun z => xx z.2 + c * hh z.2 - z.1 with hΦ
  have hΦs : ContDiff ℝ ∞ Φ :=
    ((hxs.comp contDiff_snd).add (contDiff_const.mul (hhs.comp contDiff_snd))).sub contDiff_fst
  have h0 : Φ (xx 0 + c * hh 0, 0) = 0 := by simp [hΦ]
  have hx' := (hxs.differentiable (by simp) 0).hasDerivAt
  have hh' := (hhs.differentiable (by simp) 0).hasDerivAt
  have hd' : deriv (fun y => Φ (xx 0 + c * hh 0, y)) 0 ≠ 0 := by
    have h1 : HasDerivAt (fun y => Φ (xx 0 + c * hh 0, y)) (deriv xx 0 + c * deriv hh 0) 0 :=
      (hx'.add (hh'.const_mul c)).sub_const _
    rw [h1.deriv]
    exact hd
  obtain ⟨ψ, ε, δ, hε, hδ, -, hψ, -, huniq⟩ :=
    ParametricMorse.exists_contDiff_implicit hΦs h0 hd' one_pos
  refine ⟨fun x => hh (ψ x), hhs.comp hψ, ?_⟩
  have hcont : ContinuousAt (fun t => xx t + c * hh t) 0 :=
    (hxs.continuous.add (continuous_const.mul hhs.continuous)).continuousAt
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ,
    hcont.preimage_mem_nhds (Metric.ball_mem_nhds _ hε)] with t h1 h2
  have h3 : t = ψ (xx t + c * hh t) :=
    (huniq _ h2).2.2 t (by simpa [Real.dist_eq] using h1) (by simp [hΦ])
  rw [← h3]

/-- **The two shears.**  Let `γ` be a curve in `ℝ³` which near `0` is smooth and stays in the
face `x₀ = 0`, passes through the point `(0, 1 / 2, β₀)` of an open box at time `0` and has
non-zero velocity there.  There is a box family `T` supported in a compact box inside the open
box and off the face `h = 0`, whose last map carries `γ t`, for `t` near `0`, into the line
`x₀ = 0`, `h = 1 / 2`, and moves the points of the level `h = 1 / 2` along the vertical lines,
by a height defect `D` which is bounded by `m`, vanishes at `(0, β₀)` and is supported in the
rectangle `|x₀| ≤ r`, `|x₁ - β₀| ≤ 2 * ρ`.  The constants and the bump `fh` of the heights are
those which `Skein.ShearModel.exists_correction` consumes. -/
theorem exists_shear {a b : ℝ × ℝ × ℝ} {β₀ : ℝ}
    (hq₀ : ((0 : ℝ), (1 / 2 : ℝ), β₀) ∈ openBox a b) {γ : ℝ → ℝ × ℝ × ℝ}
    (hγs : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ γ t) (hγ0 : γ 0 = (0, 1 / 2, β₀))
    (hγb : ∀ᶠ t in 𝓝 (0 : ℝ), (γ t).1 = 0) (hγd : deriv γ 0 ≠ 0) :
    ∃ (T : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (r η ρ₁ ρ m C : ℝ) (fh : ℝ → ℝ) (D : ℝ × ℝ → ℝ),
      0 < r ∧ 0 < η ∧ η ≤ 1 / 16 ∧ 0 < ρ ∧ 3 * ρ ≤ ρ₁ ∧ m ≤ η ∧ 4 * m * C ≤ 1 ∧
      IsBump fh (1 / 2) (2 * η) (3 * η) C ∧
      Icc (-r) r ×ˢ Icc (1 / 2 - 3 * η) (1 / 2 + 3 * η) ×ˢ Icc (β₀ - ρ₁) (β₀ + ρ₁) ⊆
        openBox a b ∧
      IsBoxFamily
        (Icc (-r) r ×ˢ Icc (1 / 2 - 3 * η) (1 / 2 + 3 * η) ×ˢ Icc (β₀ - ρ₁) (β₀ + ρ₁)) T ∧
      ContDiff ℝ ∞ D ∧ D (0, β₀) = 0 ∧ (∀ p, |D p| ≤ m) ∧
      (∀ x₀ x₁, D (x₀, x₁) ≠ 0 → |x₀| ≤ r ∧ |x₁ - β₀| ≤ 2 * ρ) ∧
      (∀ x₀ x₁, T 1 (x₀, 1 / 2, x₁) = (x₀, 1 / 2 + D (x₀, x₁), x₁)) ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), (T 1 (γ t)).1 = 0 ∧ (T 1 (γ t)).2.1 = 1 / 2 := by
  obtain ⟨hh, xx, hhs, hxs, hh0, hx0, hγe, hder⟩ := exists_germ_components hγs hγ0 hγb hγd
  unfold openBox at hq₀
  obtain ⟨⟨ha1, hb1⟩, ⟨ha2, hb2⟩, ha3, hb3⟩ := hq₀
  simp only at ha1 hb1 ha2 hb2 ha3 hb3
  -- the box
  obtain ⟨r, hr0, hra, hrb⟩ : ∃ r > 0, a.1 < -r ∧ r < b.1 :=
    ⟨min (-a.1) b.1 / 2, by have := lt_min (neg_pos.2 ha1) hb1; positivity,
      by have := min_le_left (-a.1) b.1; have := lt_min (neg_pos.2 ha1) hb1; linarith,
      by have := min_le_right (-a.1) b.1; have := lt_min (neg_pos.2 ha1) hb1; linarith⟩
  obtain ⟨η, hη0, hη16, hηa, hηb⟩ : ∃ η > 0, η ≤ 1 / 16 ∧ a.2.1 < 1 / 2 - 3 * η ∧
      1 / 2 + 3 * η < b.2.1 := by
    have h1 : 0 < min ((1 / 2 - a.2.1) / 4) ((b.2.1 - 1 / 2) / 4) :=
      lt_min (by linarith) (by linarith)
    refine ⟨min (1 / 16) (min ((1 / 2 - a.2.1) / 4) ((b.2.1 - 1 / 2) / 4)),
      lt_min (by norm_num) h1, min_le_left _ _, ?_, ?_⟩
    · have := (min_le_right (1 / 16 : ℝ) _).trans
        (min_le_left ((1 / 2 - a.2.1) / 4) ((b.2.1 - 1 / 2) / 4))
      linarith
    · have := (min_le_right (1 / 16 : ℝ) _).trans
        (min_le_right ((1 / 2 - a.2.1) / 4) ((b.2.1 - 1 / 2) / 4))
      linarith
  obtain ⟨ρ₁, hρ₁0, hρ₁a, hρ₁b⟩ : ∃ ρ₁ > 0, a.2.2 < β₀ - ρ₁ ∧ β₀ + ρ₁ < b.2.2 :=
    ⟨min (β₀ - a.2.2) (b.2.2 - β₀) / 2,
      by have := lt_min (sub_pos.2 ha3) (sub_pos.2 hb3); positivity,
      by have := min_le_left (β₀ - a.2.2) (b.2.2 - β₀)
         have := lt_min (sub_pos.2 ha3) (sub_pos.2 hb3); linarith,
      by have := min_le_right (β₀ - a.2.2) (b.2.2 - β₀)
         have := lt_min (sub_pos.2 ha3) (sub_pos.2 hb3); linarith⟩
  set K : Set (ℝ × ℝ × ℝ) :=
    Icc (-r) r ×ˢ Icc (1 / 2 - 3 * η) (1 / 2 + 3 * η) ×ˢ Icc (β₀ - ρ₁) (β₀ + ρ₁) with hK
  have hKb : K ⊆ openBox a b := by
    rintro q ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  -- the bumps
  obtain ⟨f₀, C₀, hf₀⟩ := exists_isBump 0 (half_pos hr0) (half_lt_self hr0)
  obtain ⟨fh, C, hfh⟩ := exists_isBump (1 / 2) (r₁ := 2 * η) (r₂ := 3 * η) (by positivity)
    (by linarith)
  obtain ⟨f₁, C₁, hf₁⟩ := exists_isBump β₀ (half_pos hρ₁0) (half_lt_self hρ₁0)
  have hC₁ := hf₁.nonneg_bound
  have hC := hfh.nonneg_bound
  have hf₀0 : f₀ 0 = 1 := hf₀.eq_one 0 (by rw [sub_zero, abs_zero]; positivity)
  have hfh1 : ∀ s, |s| ≤ 2 * η → fh (1 / 2 + s) = 1 := fun s hs =>
    hfh.eq_one _ (by rwa [add_sub_cancel_left])
  -- the first shear: along the third coordinate
  set c₁ : ℝ := if deriv xx 0 = 0 then 1 / (C₁ + 1) else 0 with hc₁
  have hc₁0 : 0 ≤ c₁ := by
    rw [hc₁]
    split_ifs <;> positivity
  have hc₁C : c₁ * C₁ ≤ C₁ / (C₁ + 1) := by
    rw [hc₁]
    split_ifs
    · exact le_of_eq (by ring)
    · rw [zero_mul]
      positivity
  have hc₁1 : c₁ ≤ 1 := by
    rw [hc₁]
    split_ifs
    · exact (div_le_one (by positivity)).2 (by linarith)
    · exact zero_le_one
  have hder' : deriv xx 0 + c₁ * deriv hh 0 ≠ 0 := by
    rw [hc₁]
    split_ifs with h
    · rw [h, zero_add]
      exact mul_ne_zero (by positivity) (hder.resolve_right (not_not.2 h))
    · rwa [zero_mul, add_zero]
  set A₁ : ℝ × ℝ → ℝ := fun p => c₁ * f₀ p.1 * (fh p.2 * (p.2 - 1 / 2)) with hA₁
  have hA₁s : ContDiff ℝ ∞ A₁ :=
    (contDiff_const.mul (hf₀.contDiff.comp contDiff_fst)).mul
      ((hfh.contDiff.comp contDiff_snd).mul (contDiff_snd.sub contDiff_const))
  have hA₁m : ∀ p, |A₁ p| ≤ c₁ := by
    intro p
    have h1 : |fh p.2 * (p.2 - 1 / 2)| ≤ 1 := by
      by_cases h : 3 * η ≤ |p.2 - 1 / 2|
      · rw [hfh.eq_zero _ h, zero_mul, abs_zero]
        exact zero_le_one
      · rw [abs_mul]
        calc |fh p.2| * |p.2 - 1 / 2| ≤ 1 * (3 * η) :=
              mul_le_mul (hfh.abs_le_one _) (not_le.1 h).le (abs_nonneg _) zero_le_one
          _ ≤ 1 := by linarith
    simp only [hA₁]
    rw [abs_mul, abs_mul, abs_of_nonneg hc₁0]
    calc c₁ * |f₀ p.1| * |fh p.2 * (p.2 - 1 / 2)| ≤ c₁ * 1 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hf₀.abs_le_one _) hc₁0) h1 (abs_nonneg _)
            (by positivity)
      _ = c₁ := by ring
  set σ₁ : ℝ × ℝ × ℝ → ℝ := fun q => A₁ (q.1, q.2.1) * f₁ q.2.2 with hσ₁
  have hσ₁s : ContDiff ℝ ∞ σ₁ :=
    (hA₁s.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).mul
      (hf₁.contDiff.comp (contDiff_snd.comp contDiff_snd))
  have hσ₁m : ∀ q, |σ₁ q| ≤ 1 := by
    intro q
    simp only [hσ₁]
    rw [abs_mul]
    calc |A₁ (q.1, q.2.1)| * |f₁ q.2.2| ≤ 1 * 1 :=
          mul_le_mul ((hA₁m _).trans hc₁1) (hf₁.abs_le_one _) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hσ₁d : ∀ q, |fderiv ℝ σ₁ q ((0 : ℝ), (0 : ℝ), (1 : ℝ))| ≤ C₁ / (C₁ + 1) := by
    intro q
    rw [hσ₁, fderiv_mul_third (hA₁s.differentiable (by simp))
      (hf₁.contDiff.differentiable (by simp)), abs_mul]
    calc |A₁ (q.1, q.2.1)| * |deriv f₁ q.2.2| ≤ c₁ * C₁ :=
          mul_le_mul (hA₁m _) (hf₁.abs_deriv_le _) (abs_nonneg _) hc₁0
      _ ≤ C₁ / (C₁ + 1) := hc₁C
  have hσ₁K : ∀ q, q ∉ K → σ₁ q = 0 := by
    intro q hq
    by_contra hne
    simp only [hσ₁, hA₁] at hne
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hne
    obtain ⟨h3, h4⟩ := mul_ne_zero_iff.1 h1
    have h5 := abs_lt.1 (hf₀.abs_lt_of_ne_zero (mul_ne_zero_iff.1 h3).2)
    have h6 := abs_lt.1 (hfh.abs_lt_of_ne_zero (mul_ne_zero_iff.1 h4).1)
    have h7 := abs_lt.1 (hf₁.abs_lt_of_ne_zero h2)
    exact hq ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  set T₁ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
    fun u q => q + (Real.smoothTransition u * σ₁ q) • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) with hT₁
  have hT₁box : IsBoxFamily K T₁ :=
    isBoxFamily_shear hσ₁s _ ((div_lt_one (by positivity)).2 (by linarith)) hσ₁d hσ₁m hσ₁K
      fun q τ _ => by simp [cornerRegion]
  -- the graph function of the sheared arc
  obtain ⟨g, hgs, hge⟩ := exists_graph_function hhs hxs hder'
  have hg0 : g β₀ = 0 := by
    have h1 := hge.self_of_nhds
    rwa [hx0, hh0, mul_zero, add_zero] at h1
  obtain ⟨m, hm0, hmη, hmC⟩ : ∃ m > 0, m ≤ η ∧ 4 * m * C ≤ 1 := by
    refine ⟨min η (1 / (4 * (C + 1))), lt_min hη0 (by positivity), min_le_left _ _, ?_⟩
    have h1 : min η (1 / (4 * (C + 1))) ≤ 1 / (4 * (C + 1)) := min_le_right _ _
    have h2 : 4 * (1 / (4 * (C + 1))) * C ≤ 1 := by
      rw [show 4 * (1 / (4 * (C + 1))) * C = C / (C + 1) by field_simp]
      exact (div_le_one (by positivity)).2 (by linarith)
    nlinarith
  obtain ⟨ρ, hρ0, hρρ₁, hgρ⟩ : ∃ ρ > 0, 3 * ρ ≤ ρ₁ ∧ ∀ x, |x - β₀| ≤ 2 * ρ → |g x| ≤ m := by
    obtain ⟨d, hd, hgd⟩ := Metric.continuousAt_iff.1 (hgs.continuous.continuousAt (x := β₀)) m hm0
    refine ⟨min (ρ₁ / 3) (d / 3), by positivity, by
      have := min_le_left (ρ₁ / 3) (d / 3); linarith, fun x hx => ?_⟩
    have h1 : dist x β₀ < d := by
      rw [Real.dist_eq]
      have := min_le_right (ρ₁ / 3) (d / 3)
      linarith
    have h2 := hgd h1
    rw [Real.dist_eq, hg0, sub_zero] at h2
    exact h2.le
  obtain ⟨f₂, C₂, hf₂⟩ := exists_isBump β₀ hρ0 (r₂ := 2 * ρ) (by linarith)
  -- the height defect and the second shear: along the height
  set D : ℝ × ℝ → ℝ := fun p => -(f₀ p.1 * f₂ p.2 * g p.2) with hD
  have hDs : ContDiff ℝ ∞ D :=
    (((hf₀.contDiff.comp contDiff_fst).mul (hf₂.contDiff.comp contDiff_snd)).mul
      (hgs.comp contDiff_snd)).neg
  have hD0 : D (0, β₀) = 0 := by simp [hD, hg0]
  have hDm : ∀ p, |D p| ≤ m := by
    intro p
    simp only [hD]
    rw [abs_neg, abs_mul, abs_mul]
    by_cases h : f₂ p.2 = 0
    · rw [h, abs_zero, mul_zero, zero_mul]
      exact hm0.le
    · calc |f₀ p.1| * |f₂ p.2| * |g p.2| ≤ 1 * 1 * m :=
            mul_le_mul (mul_le_mul (hf₀.abs_le_one _) (hf₂.abs_le_one _) (abs_nonneg _)
              zero_le_one) (hgρ _ (hf₂.abs_lt_of_ne_zero h).le) (abs_nonneg _) (by norm_num)
        _ = m := by ring
  have hDsupp : ∀ x₀ x₁, D (x₀, x₁) ≠ 0 → |x₀| ≤ r ∧ |x₁ - β₀| ≤ 2 * ρ := by
    intro x₀ x₁ hne
    simp only [hD] at hne
    obtain ⟨h1, -⟩ := mul_ne_zero_iff.1 (neg_ne_zero.1 hne)
    obtain ⟨h2, h3⟩ := mul_ne_zero_iff.1 h1
    have h4 := hf₀.abs_lt_of_ne_zero h2
    rw [sub_zero] at h4
    exact ⟨h4.le, (hf₂.abs_lt_of_ne_zero h3).le⟩
  set σ₂ : ℝ × ℝ × ℝ → ℝ := fun q => D (q.1, q.2.2) * fh q.2.1 with hσ₂
  have hσ₂s : ContDiff ℝ ∞ σ₂ :=
    (hDs.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))).mul
      (hfh.contDiff.comp (contDiff_fst.comp contDiff_snd))
  have hσ₂m : ∀ q, |σ₂ q| ≤ m := by
    intro q
    simp only [hσ₂]
    rw [abs_mul]
    calc |D (q.1, q.2.2)| * |fh q.2.1| ≤ m * 1 :=
          mul_le_mul (hDm _) (hfh.abs_le_one _) (abs_nonneg _) hm0.le
      _ = m := mul_one m
  have hσ₂d : ∀ q, |fderiv ℝ σ₂ q ((0 : ℝ), (1 : ℝ), (0 : ℝ))| ≤ 1 / 4 := by
    intro q
    rw [hσ₂, fderiv_mul_height (hDs.differentiable (by simp))
      (hfh.contDiff.differentiable (by simp)), abs_mul]
    calc |D (q.1, q.2.2)| * |deriv fh q.2.1| ≤ m * C :=
          mul_le_mul (hDm _) (hfh.abs_deriv_le _) (abs_nonneg _) hm0.le
      _ ≤ 1 / 4 := by linarith
  have hσ₂ne : ∀ q, σ₂ q ≠ 0 →
      (|q.1| ≤ r ∧ |q.2.2 - β₀| ≤ 2 * ρ) ∧ |q.2.1 - 1 / 2| < 3 * η := by
    intro q hq
    simp only [hσ₂] at hq
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hq
    exact ⟨hDsupp _ _ h1, hfh.abs_lt_of_ne_zero h2⟩
  set T₂ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
    fun u q => q + (Real.smoothTransition u * σ₂ q) • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) with hT₂
  have hT₂box : IsBoxFamily K T₂ := by
    refine isBoxFamily_shear hσ₂s _ (by norm_num) hσ₂d hσ₂m (fun q hq => ?_) fun q τ hτ => ?_
    · by_contra hne
      obtain ⟨⟨h1, h2⟩, h3⟩ := hσ₂ne q hne
      rw [abs_le] at h1 h2
      rw [abs_lt] at h3
      exact hq ⟨⟨h1.1, h1.2⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · by_cases hne : σ₂ q = 0
      · rw [hne, mul_zero, zero_smul, add_zero]
      · have h3 := abs_lt.1 (hσ₂ne q hne).2
        have h5 : |τ * σ₂ q| ≤ m := by
          rw [abs_mul, abs_of_nonneg hτ.1]
          calc τ * |σ₂ q| ≤ 1 * |σ₂ q| := by gcongr; exact hτ.2
            _ ≤ m := by rw [one_mul]; exact hσ₂m q
        have h6 := abs_le.1 h5
        simp only [cornerRegion, mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
          Prod.smul_snd, smul_eq_mul, mul_zero, add_zero, mul_one]
        constructor
        · exact fun h => ⟨h.1, by linarith⟩
        · exact fun h => ⟨h.1, by linarith⟩
  refine ⟨fun u q => T₂ u (T₁ u q), r, η, ρ₁, ρ, m, C, fh, D, hr0, hη0, hη16, hρ0, hρρ₁, hmη,
    hmC, hfh, hKb, hT₁box.comp hT₂box, hDs, hD0, hDm, hDsupp, fun x₀ x₁ => ?_, ?_⟩
  · have h1 : σ₁ (x₀, 1 / 2, x₁) = 0 := by simp [hσ₁, hA₁]
    have h2 : T₁ 1 (x₀, 1 / 2, x₁) = (x₀, 1 / 2, x₁) := by
      simp only [hT₁]
      rw [h1, mul_zero, zero_smul, add_zero]
    have h3 : σ₂ (x₀, 1 / 2, x₁) = D (x₀, x₁) := by
      have h4 := hfh1 0 (by rw [abs_zero]; positivity)
      rw [add_zero] at h4
      simp only [hσ₂]
      rw [h4, mul_one]
    change T₂ 1 (T₁ 1 (x₀, 1 / 2, x₁)) = _
    rw [h2]
    simp only [hT₂]
    rw [Real.smoothTransition.one, one_mul, h3]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
  · have hX : Continuous fun t => xx t + c₁ * hh t :=
      hxs.continuous.add (continuous_const.mul hhs.continuous)
    filter_upwards [hγe, eventually_abs_sub_lt hhs.continuous (ε := 2 * η) (by positivity),
      eventually_abs_sub_lt hxs.continuous (half_pos hρ₁0), eventually_abs_sub_lt hX hρ0, hge]
      with t h1 h2 h3 h4 h5
    rw [hh0, sub_zero] at h2
    rw [hx0] at h3
    simp only [hx0, hh0, mul_zero, add_zero] at h4
    have h6 : σ₁ (0, 1 / 2 + hh t, xx t) = c₁ * hh t := by
      simp only [hσ₁, hA₁]
      rw [hf₀0, hfh1 _ h2.le, hf₁.eq_one _ h3.le]
      ring
    have h7 : T₁ 1 (γ t) = (0, 1 / 2 + hh t, xx t + c₁ * hh t) := by
      rw [h1]
      simp only [hT₁]
      rw [Real.smoothTransition.one, one_mul, h6]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
    have h8 : σ₂ (0, 1 / 2 + hh t, xx t + c₁ * hh t) = -hh t := by
      simp only [hσ₂, hD]
      rw [hf₀0, hfh1 _ h2.le, hf₂.eq_one _ h4.le, h5]
      ring
    have h9 : T₂ 1 (T₁ 1 (γ t)) = (0, 1 / 2, xx t + c₁ * hh t) := by
      rw [h7]
      simp only [hT₂]
      rw [Real.smoothTransition.one, one_mul, h8]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
    change (T₂ 1 (T₁ 1 (γ t))).1 = 0 ∧ (T₂ 1 (T₁ 1 (γ t))).2.1 = 1 / 2
    rw [h9]
    exact ⟨rfl, rfl⟩

/-- **The model of the standard-arc theorem.**  Let `γ` be a curve in `ℝ³` which near `0` is
smooth and stays in the face `x₀ = 0`, passes through the point `(0, 1 / 2, β₀)` of an open box
at time `0` and has non-zero velocity there.  There are a compact subset `K` of the box, off
the face `h = 0`, and a box family `T` supported in `K` whose last map fixes `(0, 1 / 2, β₀)`
and carries `γ t`, `|t| ≤ δ`, into the line `x₀ = 0`, `h = 1 / 2`.  Moreover, for every smooth
graph `x₁ = k x₀` through `(0, β₀)` and every `ε > 0` there is a box family `Tc` supported in
`K` which fixes the face `x₀ = 0` and whose last map undoes the last map of `T` at the points
`(x₀, 1 / 2, x₁)` of the level `1 / 2`, for all `(x₀, x₁)` which lie on the graph if `x₀ < ε`
and `|x₁ - β₀| ≤ ρ`. -/
theorem exists_shear_model {a b : ℝ × ℝ × ℝ} {β₀ : ℝ}
    (hq₀ : ((0 : ℝ), (1 / 2 : ℝ), β₀) ∈ openBox a b) {γ : ℝ → ℝ × ℝ × ℝ}
    (hγs : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ γ t) (hγ0 : γ 0 = (0, 1 / 2, β₀))
    (hγb : ∀ᶠ t in 𝓝 (0 : ℝ), (γ t).1 = 0) (hγd : deriv γ 0 ≠ 0) :
    ∃ (K : Set (ℝ × ℝ × ℝ)) (T : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (δ r ρ : ℝ), IsCompact K ∧
      K ⊆ openBox a b ∧ (∀ q ∈ K, 0 < q.2.1) ∧ IsBoxFamily K T ∧ 0 < δ ∧ 0 < r ∧ 0 < ρ ∧
      Icc 0 r ×ˢ ({1 / 2} : Set ℝ) ×ˢ Icc (β₀ - ρ) (β₀ + ρ) ⊆ openBox a b ∧
      (∀ t, |t| ≤ δ → (T 1 (γ t)).1 = 0 ∧ (T 1 (γ t)).2.1 = 1 / 2) ∧
      T 1 (0, 1 / 2, β₀) = (0, 1 / 2, β₀) ∧
      ∀ k : ℝ → ℝ, ContDiff ℝ ∞ k → k 0 = β₀ → ∀ ε : ℝ, 0 < ε →
        ∃ Tc : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, IsBoxFamily K Tc ∧
          (∀ u q, q.1 = 0 → Tc u q = q) ∧
          ∀ x₀ x₁ : ℝ, (x₀ < ε → |x₁ - β₀| ≤ ρ → x₁ = k x₀) →
            Tc 1 (T 1 (x₀, 1 / 2, x₁)) = (x₀, 1 / 2, x₁) := by
  obtain ⟨T, r, η, ρ₁, ρ, m, C, fh, D, hr0, hη0, hη16, hρ0, hρρ₁, hmη, hmC, hfh, hKb, hT, hDs,
    hD0, hDm, hDsupp, hTz, harc⟩ := exists_shear hq₀ hγs hγ0 hγb hγd
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 harc
  have hsub : Icc (-r) r ×ˢ Icc (1 / 2 - 3 * η) (1 / 2 + 3 * η) ×ˢ
      Icc (β₀ - 3 * ρ) (β₀ + 3 * ρ) ⊆
      Icc (-r) r ×ˢ Icc (1 / 2 - 3 * η) (1 / 2 + 3 * η) ×ˢ Icc (β₀ - ρ₁) (β₀ + ρ₁) := by
    rintro q ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, by linarith, by linarith⟩
  refine ⟨_, T, δ / 2, r, 3 * ρ, isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc), hKb,
    fun q hq => by have := hq.2.1.1; linarith, hT, by positivity, hr0, by positivity, ?_,
    fun t ht => hball (by rw [Real.dist_eq, sub_zero]; linarith), ?_,
    fun k hk hk0 ε hε => ?_⟩
  · rintro q ⟨⟨h1, h2⟩, h3, h4, h5⟩
    refine hKb (hsub ⟨⟨by linarith, h2⟩, ⟨?_, ?_⟩, h4, h5⟩)
    · rw [mem_singleton_iff.1 h3]
      linarith
    · rw [mem_singleton_iff.1 h3]
      linarith
  · rw [hTz, hD0, add_zero]
  · obtain ⟨Tc, hTc, hfix, hfin⟩ :=
      exists_correction hr0 hη16 hρ0 hmη hmC hfh hDs hD0 hDm hDsupp hk hk0 hε
    exact ⟨Tc, hTc.mono hsub, hfix, fun x₀ x₁ hx => by rw [hTz]; exact hfin x₀ x₁ hx⟩

/-- **The horizontal shear.**  Let `x₁ = k x₀` and `x₁ = g x₀` be two smooth graphs through the
point `(0, β₀)`, and let `(0, 1 / 2, β₀)` lie in an open box.  There is a box family `T`
supported in a compact subset of the box off the face `h = 0` whose maps move the points along
the lines of the third coordinate and fix the face `x₀ = 0`, and whose last map carries the
point `(x₀, 1 / 2, k x₀)` to `(x₀, 1 / 2, g x₀)` for `|x₀| ≤ r`. -/
theorem exists_horizontal_shear {a b : ℝ × ℝ × ℝ} {β₀ : ℝ}
    (hq₀ : ((0 : ℝ), (1 / 2 : ℝ), β₀) ∈ openBox a b) {k g : ℝ → ℝ} (hk : ContDiff ℝ ∞ k)
    (hg : ContDiff ℝ ∞ g) (hk0 : k 0 = β₀) (hg0 : g 0 = β₀) :
    ∃ (K : Set (ℝ × ℝ × ℝ)) (T : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (r : ℝ), IsCompact K ∧
      K ⊆ openBox a b ∧ (∀ q ∈ K, 0 < q.2.1) ∧ IsBoxFamily K T ∧ 0 < r ∧
      (∀ u q, (T u q).1 = q.1 ∧ (T u q).2.1 = q.2.1) ∧ (∀ u q, q.1 = 0 → T u q = q) ∧
      ∀ x₀, |x₀| ≤ r → T 1 (x₀, 1 / 2, k x₀) = (x₀, 1 / 2, g x₀) := by
  unfold openBox at hq₀
  obtain ⟨⟨ha1, hb1⟩, ⟨ha2, hb2⟩, ha3, hb3⟩ := hq₀
  simp only at ha1 hb1 ha2 hb2 ha3 hb3
  -- the box
  obtain ⟨r₀, hr0, hra, hrb⟩ : ∃ r > 0, a.1 < -r ∧ r < b.1 :=
    ⟨min (-a.1) b.1 / 2, by have := lt_min (neg_pos.2 ha1) hb1; positivity,
      by have := min_le_left (-a.1) b.1; have := lt_min (neg_pos.2 ha1) hb1; linarith,
      by have := min_le_right (-a.1) b.1; have := lt_min (neg_pos.2 ha1) hb1; linarith⟩
  obtain ⟨η, hη0, hη4, hηa, hηb⟩ : ∃ η > 0, η ≤ 1 / 4 ∧ a.2.1 < 1 / 2 - η ∧
      1 / 2 + η < b.2.1 := by
    have h1 : 0 < min ((1 / 2 - a.2.1) / 2) ((b.2.1 - 1 / 2) / 2) :=
      lt_min (by linarith) (by linarith)
    refine ⟨min (1 / 4) (min ((1 / 2 - a.2.1) / 2) ((b.2.1 - 1 / 2) / 2)),
      lt_min (by norm_num) h1, min_le_left _ _, ?_, ?_⟩
    · have := (min_le_right (1 / 4 : ℝ) _).trans
        (min_le_left ((1 / 2 - a.2.1) / 2) ((b.2.1 - 1 / 2) / 2))
      linarith
    · have := (min_le_right (1 / 4 : ℝ) _).trans
        (min_le_right ((1 / 2 - a.2.1) / 2) ((b.2.1 - 1 / 2) / 2))
      linarith
  obtain ⟨ρ, hρ0, hρa, hρb⟩ : ∃ ρ > 0, a.2.2 < β₀ - ρ ∧ β₀ + ρ < b.2.2 :=
    ⟨min (β₀ - a.2.2) (b.2.2 - β₀) / 2,
      by have := lt_min (sub_pos.2 ha3) (sub_pos.2 hb3); positivity,
      by have := min_le_left (β₀ - a.2.2) (b.2.2 - β₀)
         have := lt_min (sub_pos.2 ha3) (sub_pos.2 hb3); linarith,
      by have := min_le_right (β₀ - a.2.2) (b.2.2 - β₀)
         have := lt_min (sub_pos.2 ha3) (sub_pos.2 hb3); linarith⟩
  set K : Set (ℝ × ℝ × ℝ) :=
    Icc (-r₀) r₀ ×ˢ Icc (1 / 2 - η) (1 / 2 + η) ×ˢ Icc (β₀ - ρ) (β₀ + ρ) with hK
  have hKb : K ⊆ openBox a b := by
    rintro q ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  -- the bumps of the height and of the third coordinate
  obtain ⟨fh, Ch, hfh⟩ := exists_isBump (1 / 2) (half_pos hη0) (half_lt_self hη0)
  obtain ⟨f₁, C₁, hf₁⟩ := exists_isBump β₀ (half_pos hρ0) (half_lt_self hρ0)
  have hC₁ := hf₁.nonneg_bound
  -- near `0` the two graphs are close to each other and to `β₀`
  set d : ℝ → ℝ := fun x => g x - k x with hd
  have hds : ContDiff ℝ ∞ d := hg.sub hk
  have hd0 : d 0 = 0 := by rw [hd]; simp only; rw [hk0, hg0, sub_self]
  set ε : ℝ := 1 / (2 * (C₁ + 1)) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨r₂, hr₂0, hr₂r, hr₂⟩ : ∃ r₂ > 0, r₂ ≤ r₀ ∧
      ∀ x, |x| ≤ r₂ → |d x| ≤ ε ∧ |k x - β₀| ≤ ρ / 2 := by
    have h1 := eventually_abs_sub_lt hds.continuous hε0
    have h2 := eventually_abs_sub_lt hk.continuous (half_pos hρ0)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
    refine ⟨min r₀ (δ / 2), lt_min hr0 (half_pos hδ), min_le_left _ _, fun x hx => ?_⟩
    have h3 : dist x 0 < δ := by
      rw [Real.dist_eq, sub_zero]
      exact lt_of_le_of_lt (hx.trans (min_le_right _ _)) (half_lt_self hδ)
    obtain ⟨h4, h5⟩ := hball h3
    rw [hd0, sub_zero] at h4
    rw [hk0] at h5
    exact ⟨h4.le, h5.le⟩
  obtain ⟨f₀, C₀, hf₀⟩ := exists_isBump 0 (half_pos hr₂0) (half_lt_self hr₂0)
  -- the shear function
  set A : ℝ × ℝ → ℝ := fun p => f₀ p.1 * d p.1 * fh p.2 with hA
  have hAs : ContDiff ℝ ∞ A :=
    ((hf₀.contDiff.comp contDiff_fst).mul (hds.comp contDiff_fst)).mul
      (hfh.contDiff.comp contDiff_snd)
  have hAm : ∀ p, |A p| ≤ ε := by
    intro p
    simp only [hA]
    rw [abs_mul, abs_mul]
    by_cases h : r₂ ≤ |p.1 - 0|
    · rw [hf₀.eq_zero _ h, abs_zero, zero_mul, zero_mul]
      exact hε0.le
    · rw [sub_zero] at h
      calc |f₀ p.1| * |d p.1| * |fh p.2| ≤ 1 * ε * 1 :=
            mul_le_mul (mul_le_mul (hf₀.abs_le_one _) (hr₂ _ (not_le.1 h).le).1 (abs_nonneg _)
              zero_le_one) (hfh.abs_le_one _) (abs_nonneg _) (by positivity)
        _ = ε := by ring
  set σ : ℝ × ℝ × ℝ → ℝ := fun q => A (q.1, q.2.1) * f₁ q.2.2 with hσ
  have hσs : ContDiff ℝ ∞ σ :=
    (hAs.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).mul
      (hf₁.contDiff.comp (contDiff_snd.comp contDiff_snd))
  have hσm : ∀ q, |σ q| ≤ ε := by
    intro q
    simp only [hσ]
    rw [abs_mul]
    calc |A (q.1, q.2.1)| * |f₁ q.2.2| ≤ ε * 1 :=
          mul_le_mul (hAm _) (hf₁.abs_le_one _) (abs_nonneg _) hε0.le
      _ = ε := mul_one ε
  have hσd : ∀ q, |fderiv ℝ σ q ((0 : ℝ), (0 : ℝ), (1 : ℝ))| ≤ 1 / 2 := by
    intro q
    rw [hσ, fderiv_mul_third (hAs.differentiable (by simp))
      (hf₁.contDiff.differentiable (by simp)), abs_mul]
    calc |A (q.1, q.2.1)| * |deriv f₁ q.2.2| ≤ ε * C₁ :=
          mul_le_mul (hAm _) (hf₁.abs_deriv_le _) (abs_nonneg _) hε0.le
      _ ≤ 1 / 2 := by
          rw [hε, show 1 / (2 * (C₁ + 1)) * C₁ = 1 / 2 * (C₁ / (C₁ + 1)) by field_simp]
          have h1 : C₁ / (C₁ + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
          linarith
  have hσK : ∀ q, q ∉ K → σ q = 0 := by
    intro q hq
    by_contra hne
    simp only [hσ, hA] at hne
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hne
    obtain ⟨h3, h4⟩ := mul_ne_zero_iff.1 h1
    have h5 := abs_lt.1 (hf₀.abs_lt_of_ne_zero (mul_ne_zero_iff.1 h3).1)
    have h6 := abs_lt.1 (hfh.abs_lt_of_ne_zero h4)
    have h7 := abs_lt.1 (hf₁.abs_lt_of_ne_zero h2)
    exact hq ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hT : IsBoxFamily K fun u q =>
      q + (Real.smoothTransition u * σ q) • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) :=
    isBoxFamily_shear hσs _ (by norm_num : (1 / 2 : ℝ) < 1) hσd hσm hσK
      fun q τ _ => by simp [cornerRegion]
  refine ⟨K, _, r₂ / 2, isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc), hKb,
    fun q hq => by linarith [hq.2.1.1], hT, half_pos hr₂0, fun u q => by simp, fun u q hq => ?_,
    fun x₀ hx₀ => ?_⟩
  · have h1 : σ q = 0 := by
      simp only [hσ, hA]
      rw [hq, hd0, mul_zero, zero_mul, zero_mul]
    rw [h1, mul_zero, zero_smul, add_zero]
  · have h1 : σ (x₀, 1 / 2, k x₀) = g x₀ - k x₀ := by
      simp only [hσ, hA]
      rw [hf₀.eq_one _ (by rwa [sub_zero]), hfh.eq_one _ (by rw [sub_self, abs_zero]; positivity),
        hf₁.eq_one _ (hr₂ _ (hx₀.trans (by linarith))).2, one_mul, mul_one, mul_one]
    rw [h1, Real.smoothTransition.one, one_mul]
    simp

end Skein.ShearModel
