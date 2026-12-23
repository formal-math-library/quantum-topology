import Canon.Lemmas.Teichmuller.Penner.CuspCoordinateLink
import Canon.Lemmas.Teichmuller.Penner.CuspLift
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# The horocycles of the decorated Teichmüller space

A point of the decorated Teichmüller space of a punctured surface is recorded as a point of the
Teichmüller space with a positive number at each puncture.  Here it is shown that the numbers stand
for horocycles: the points are the hyperbolic metrics of finite area with a horocycle about each
puncture, up to isotopy, and the numbers are the lengths of the horocycles.

## Main definitions

* `Teichmuller.IsHorocycle`: the horocycles about a puncture, with their lengths.
* `Teichmuller.DecoratedMetric`: metrics with a horocycle about each puncture.
* `Teichmuller.DecoratedMetric.Isotopic`: isotopy of such metrics.

## Main statements

* `Teichmuller.eVariationOn_vadd`: the hyperbolic length of a horizontal segment.
* `Teichmuller.isHorocycle_iff`: the horocycles in a cusp chart.
* `Teichmuller.exists_equiv_decoratedSpace`: the decorated Teichmüller space.
-/

open UpperHalfPlane Topology Set Filter
open scoped MatrixGroups

namespace Teichmuller

/-- The distance between two points of one height. -/
theorem dist_vadd_vadd (z : ℍ) (s t : ℝ) :
    dist (s +ᵥ z) (t +ᵥ z) = 2 * Real.arsinh (|s - t| / (2 * z.im)) := by
  rw [UpperHalfPlane.dist_eq]
  have h1 : dist ((s +ᵥ z : ℍ) : ℂ) ((t +ᵥ z : ℍ) : ℂ) = |s - t| := by
    rw [UpperHalfPlane.coe_vadd, UpperHalfPlane.coe_vadd, Complex.dist_eq, add_sub_add_right_eq_sub,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [h1, UpperHalfPlane.vadd_im, UpperHalfPlane.vadd_im, Real.sqrt_mul_self z.im_pos.le]

/-- **The length of a horocyclic segment.** The hyperbolic length of a horizontal segment is its
Euclidean length divided by its height. -/
theorem eVariationOn_vadd (z : ℍ) {T : ℝ} (hT : 0 < T) :
    eVariationOn (fun t : ℝ => t +ᵥ z) (Icc 0 T) = ENNReal.ofReal (T / z.im) := by
  have hz := z.im_pos
  refine le_antisymm ?_ ?_
  · have hL : LipschitzWith (Real.toNNReal (1 / z.im)) fun t : ℝ => t +ᵥ z := by
      refine LipschitzWith.of_dist_le_mul fun s t => ?_
      rw [dist_vadd_vadd, Real.coe_toNNReal _ (by positivity), Real.dist_eq]
      have hx : 0 ≤ |s - t| / (2 * z.im) := by positivity
      have h := Real.arsinh_le_arsinh.2 (Real.self_le_sinh_iff.2 hx)
      rw [Real.arsinh_sinh] at h
      calc _ ≤ 2 * (|s - t| / (2 * z.im)) := by linarith
        _ = _ := by field_simp
    refine (hL.lipschitzOnWith.comp_eVariationOn_le (mapsTo_univ id (Icc 0 T))).trans ?_
    have h := (monotone_id.monotoneOn (univ : Set ℝ)).eVariationOn_eq (mem_univ 0) (mem_univ T)
    rw [univ_inter, id, id, sub_zero] at h
    rw [h, ENNReal.ofReal, ENNReal.ofReal, ← ENNReal.coe_mul, ← Real.toNNReal_mul (by positivity)]
    exact le_of_eq (congrArg _ (congrArg _ (by ring)))
  · have hd := (Real.hasDerivAt_arsinh 0).tendsto_slope_zero
    have hn : Tendsto (fun n : ℕ => T / (2 * z.im) / (n + 1)) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · exact tendsto_const_div_atTop_nhds_zero_nat (T / (2 * z.im)) |>.comp
          (tendsto_add_atTop_nat 1) |>.congr fun n => by simp
      · exact (by positivity : (0 : ℝ) < T / (2 * z.im) / (n + 1)).ne'
    have hlim : Tendsto (fun n : ℕ => (n + 1 : ℝ) *
        (2 * Real.arsinh (T / (2 * z.im) / (n + 1)))) atTop (𝓝 (T / z.im)) := by
      have h1 := (hd.comp hn).const_mul (T / z.im)
      simp only [zero_add, Real.arsinh_zero, sub_zero, smul_eq_mul, Function.comp_def] at h1
      convert h1 using 2
      · field_simp
      · norm_num
    refine le_of_tendsto' ((ENNReal.continuous_ofReal.tendsto _).comp hlim) fun n => ?_
    have hc : (0 : ℝ) ≤ T / (n + 1) := by positivity
    refine le_trans (le_of_eq ?_) (eVariationOn.sum_le_of_monotoneOn_Iic (n := n + 1)
      (u := fun i : ℕ => i * (T / (n + 1))) (fun i _ j _ hij => mul_le_mul_of_nonneg_right
        (Nat.cast_le.2 hij) hc) fun i hi => ⟨by positivity, ?_⟩)
    · rw [Finset.sum_eq_card_nsmul fun i _ => ?_, Finset.card_range, nsmul_eq_mul,
        Function.comp_apply, ENNReal.ofReal_mul (by positivity)]
      · congr 1
        exact_mod_cast ENNReal.ofReal_natCast (n + 1)
      · rw [edist_dist, dist_vadd_vadd, ← sub_mul, Nat.cast_add_one, add_sub_cancel_left, one_mul,
          abs_of_nonneg hc, div_right_comm]
    · calc (i : ℝ) * (T / (n + 1)) ≤ (n + 1 : ℕ) * (T / (n + 1)) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi) hc
        _ = T := by
            rw [Nat.cast_add_one]
            field_simp

section Chart

variable {Sbar : Type*} [TopologicalSpace Sbar] {Δ : Subgroup SL(2, ℝ)} {r : ℍ → Sbar} {v : Sbar}
  {c c' : SL(2, ℝ)}

/-- A matrix whose high points go to the point of a cusp chart differs from a translate of the
chart by a scaling and a translation. -/
theorem IsCuspChart.exists_lower_left_eq_zero (hc : IsCuspChart Δ r v c) (hv : ∀ u, r u ≠ v)
    (hfib : ∀ u u', r u = r u' → ∃ γ ∈ Δ, γ • u = u')
    (h : Tendsto (fun w => r (c' • w)) atImInfty (𝓝 v)) :
    ∃ γ ∈ Δ, ((γ * c)⁻¹ * c') 1 0 = 0 := by
  obtain ⟨Y, hY, hsub⟩ := hc.exists_subset_horoball
  obtain ⟨A, hA⟩ := (atImInfty_mem _).1 (h (hc.exists_forall_mem_translate hv hfib Y))
  have hcov : ∀ u ∈ cuspHoroball c' (max A 0), ∃ γ ∈ Δ, u ∈ cuspHoroball (γ * c) Y := fun u hu =>
    hA (c'⁻¹ • u) ((le_max_left A 0).trans (le_of_lt hu)) u (by simp)
  let w : ℍ := ⟨⟨0, max A 0 + 1⟩, show 0 < max A 0 + 1 by positivity⟩
  have hw : c' • w ∈ cuspHoroball c' (max A 0) := smul_mem_cuspHoroball.2 (lt_add_one _)
  obtain ⟨γ, hγ, hwγ⟩ := hcov _ hw
  refine ⟨γ, hγ, lower_left_eq_zero_of_forall_im hY (Y := max A 0) fun u hu => ?_⟩
  rw [mul_smul]
  exact hsub Y le_rfl _ (isPreconnected_cuspHoroball c' (le_max_right A 0)) hcov γ hγ
    ⟨_, hw, hwγ⟩ hcov (smul_mem_cuspHoroball.2 hu)

/-- A matrix that moves infinitely many points of one height to points of one height fixes
infinity. -/
theorem lower_left_eq_zero_of_infinite {M : SL(2, ℝ)} {w : ℍ} {y : ℝ}
    (h : {s : ℝ | (M • (s +ᵥ w)).im = y}.Infinite) : M 1 0 = 0 := by
  by_contra hM
  obtain ⟨s₀, hs₀⟩ := h.nonempty
  refine h ((toFinite {s₀, -2 * (w.re + M 1 1 / M 1 0) - s₀}).subset fun s hs => ?_)
  have key : ∀ t ∈ {s : ℝ | (M • (s +ᵥ w)).im = y},
      (M 1 0 * (t + w.re) + M 1 1) ^ 2 + (M 1 0 * w.im) ^ 2 = w.im / y := fun t ht => by
    have h1 : (M • (t +ᵥ w)).im = y := ht
    rw [sl2_smul_im, vadd_im, vadd_re] at h1
    have hy : y ≠ 0 := by
      rw [← h1]
      have := w.im_pos
      positivity
    rw [eq_div_iff hy, ← h1]
    have := w.im_pos
    field_simp
  have h2 : (s - s₀) * (s + s₀ + 2 * (w.re + M 1 1 / M 1 0)) = 0 := by
    refine (mul_eq_zero_iff_left (pow_ne_zero 2 hM)).1 ?_
    field_simp
    linear_combination (key s hs).trans (key s₀ hs₀).symm
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact Or.inl (by linarith)
  · exact Or.inr (show s = _ by linarith)

/-- If every point of a horizontal line has, in a cusp chart, a translate under the group at a given
height, then some translate is by an integer. -/
theorem IsCuspChart.exists_eq_trans_smul [Countable Δ] (hc : IsCuspChart Δ r v c) {w : ℍ}
    {f : ℝ → ℍ} {y : ℝ} (hf : ∀ s, (f s).im = y) (h : ∀ s, ∃ γ ∈ Δ, γ • c • (s +ᵥ w) = c • f s) :
    ∃ s, ∃ m : ℤ, f s = (m : ℝ) +ᵥ s +ᵥ w := by
  obtain ⟨γ, hγ⟩ : ∃ γ : Δ, ¬ {s | (γ : SL(2, ℝ)) • c • (s +ᵥ w) = c • f s}.Countable := by
    by_contra hall
    push Not at hall
    refine not_countable_univ (α := ℝ) ((countable_iUnion hall).mono fun s _ => ?_)
    obtain ⟨γ, hγ, e⟩ := h s
    exact mem_iUnion.2 ⟨⟨γ, hγ⟩, e⟩
  have hinf : {s | (γ : SL(2, ℝ)) • c • (s +ᵥ w) = c • f s}.Infinite := fun hfin =>
    hγ hfin.countable
  obtain ⟨M, hM⟩ : ∃ M : SL(2, ℝ), ∀ u : ℍ, c • M • u = (γ : SL(2, ℝ)) • c • u :=
    ⟨c⁻¹ * γ * c, fun u => by rw [mul_smul, mul_smul, smul_inv_smul]⟩
  have hlow : M 1 0 = 0 :=
    lower_left_eq_zero_of_infinite (w := w) (y := y) (hinf.mono fun s hs =>
      (congrArg UpperHalfPlane.im ((smul_left_cancel_iff c).1 ((hM _).trans hs))).trans (hf s))
  obtain ⟨Y, hY, hc'⟩ := hc.exists_height
  have ha : 0 < M 0 0 ^ 2 := by
    have hdet := sl2_det M
    rw [hlow, mul_zero, sub_zero] at hdet
    have := left_ne_zero_of_mul (hdet ▸ one_ne_zero)
    positivity
  set a := M 0 0 ^ 2
  let u : ℍ := ⟨⟨0, max Y (Y / a) + 1⟩, show 0 < max Y (Y / a) + 1 by positivity⟩
  have hu : max Y (Y / a) < u.im := lt_add_one _
  have hu' : Y < (M • u).im := by
    have h1 := congrArg Complex.im (smul_coe_of_lower_left_eq_zero hlow u)
    rw [Complex.add_im, Complex.ofReal_im, add_zero, Complex.im_ofReal_mul] at h1
    refine ((div_lt_iff₀' ha).1 ((le_max_right _ _).trans_lt hu)).trans_eq h1.symm
  obtain ⟨m, hm⟩ := hc' γ γ.2 u _ ((le_max_left _ _).trans_lt hu) hu' (hM u).symm
  obtain ⟨s, hs⟩ := hinf.nonempty
  exact ⟨s, m, ((smul_left_cancel_iff c).1 ((hm _).symm.trans hs)).symm.trans
    (trans_smul_eq_vadd _ _)⟩

end Chart

section Definitions

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] (ι : S → Sbar)

/-- The subset `C` of the punctured surface `S` is a **horocycle of hyperbolic length `h` about the
puncture `q`** for the metric that the covering `p : ℍ → S` carries: the image of a horizontal line
moved by an isometry `φ` of the hyperbolic plane whose centre lies over `q`, that is, the images of
the horoballs `φ {im > A}` shrink to `q`.  The length is that of the segment of the line that goes
round `C` once.

See more: penner-cell-decomposition-compactification p.3 -/
def IsHorocycle (p : ℍ → S) (q : Puncture ι) (C : Set S) (h : ℝ) : Prop :=
  ∃ (φ : ℍ ≃ᵢ ℍ) (z : ℍ) (T : ℝ), Tendsto (fun w => ι (p (φ w))) atImInfty (𝓝 q.1) ∧
    range (fun t : ℝ => p (φ (t +ᵥ z))) = C ∧
    IsLeast {t | 0 < t ∧ Function.Periodic (fun t : ℝ => p (φ (t +ᵥ z))) t} T ∧
    eVariationOn (fun t : ℝ => φ (t +ᵥ z)) (Icc 0 T) = ENNReal.ofReal h

/-- A **decorated metric** on the punctured surface `S`: a complete hyperbolic metric of finite
area, given by its universal covering, with a horocycle about each puncture.

See more: penner-cell-decomposition-compactification p.3 -/
structure DecoratedMetric where
  /-- The universal covering, a local isometry for the metric. -/
  cover : ℍ → S
  isFiniteArea : IsFiniteAreaUniformization cover
  /-- The horocycles. -/
  horocycle : Puncture ι → Set S
  isHorocycle : ∀ q, ∃ h, IsHorocycle ι cover q (horocycle q) h

variable {ι}

/-- Two decorated metrics are isotopic when a homeomorphism of `S` isotopic to the identity is an
isometry from one metric to the other and carries the horocycles of one to those of the other. -/
def DecoratedMetric.Isotopic (x y : DecoratedMetric ι) : Prop :=
  ∃ (k : S ≃ₜ S) (g : ℍ ≃ᵢ ℍ), k.IsotopicB (Homeomorph.refl S) ∧ k ∘ x.cover = y.cover ∘ g ∧
    ∀ q, k '' x.horocycle q = y.horocycle q

end Definitions

section Surface

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar}
  {Δ : Subgroup SL(2, ℝ)} {p : ℍ → S} {g n : ℕ} {q : Puncture ι} {c : SL(2, ℝ)}

/-- An isometry whose high points go to a puncture is a cusp chart there, up to a scaling, a
translation and a reflection. -/
theorem exists_chart_of_tendsto (hι : Surface.IsPuncturedSurface ι g n)
    (hp : IsUniformization Δ p) (hc : IsCuspChart Δ (ι ∘ p) q.1 c) {φ : ℍ → ℍ} (hφ : Isometry φ)
    (h : Tendsto (fun w => ι (p (φ w))) atImInfty (𝓝 q.1)) :
    ∃ γ ∈ Δ, ∃ κ : ℝ, κ ≠ 0 ∧ ∀ z, ∃ w : ℍ, w.im = |κ| * z.im ∧
      ∀ t : ℝ, φ (t +ᵥ z) = γ • c • (κ * t +ᵥ w) := by
  have hmirror : Tendsto mirror atImInfty atImInfty := tendsto_comap_iff.2 tendsto_comap
  have hfib := hp.exists_smul_of_comp_eq hι.2.1.injective
  have hv : ∀ u, (ι ∘ p) u ≠ q.1 := comp_ne_of_notMem_range q.2
  obtain ⟨M, hM⟩ := exists_eq_smul_or_smul_mirror hφ
  have hMq : Tendsto (fun w => (ι ∘ p) (M • w)) atImInfty (𝓝 q.1) := by
    rcases hM with hM | hM
    · exact h.congr fun w => by rw [hM, Function.comp_apply]
    · exact (h.comp hmirror).congr fun w => by
        rw [Function.comp_apply, hM, mirror_mirror, Function.comp_apply]
  obtain ⟨γ, hγ, hlow⟩ := hc.exists_lower_left_eq_zero hv hfib hMq
  obtain ⟨N, hN, hMN⟩ : ∃ N : SL(2, ℝ), N 1 0 = 0 ∧ ∀ u : ℍ, M • u = γ • c • N • u :=
    ⟨_, hlow, fun u => by rw [← mul_smul γ, mul_smul (γ * c)⁻¹, smul_inv_smul]⟩
  have hdet := sl2_det N
  rw [hN, mul_zero, sub_zero] at hdet
  have h0 : N 0 0 ≠ 0 := left_ne_zero_of_mul (hdet ▸ one_ne_zero)
  have hNt : ∀ (t : ℝ) (u : ℍ), N • (t +ᵥ u) = (N 0 0 ^ 2 * t) +ᵥ N • u := fun t u => by
    apply UpperHalfPlane.ext
    rw [coe_vadd, smul_coe_of_lower_left_eq_zero hN, smul_coe_of_lower_left_eq_zero hN, coe_vadd]
    push_cast
    ring
  have hNim : ∀ u : ℍ, (N • u).im = N 0 0 ^ 2 * u.im := fun u => by
    have h1 := congrArg Complex.im (smul_coe_of_lower_left_eq_zero hN u)
    rwa [Complex.add_im, Complex.ofReal_im, add_zero, Complex.im_ofReal_mul] at h1
  rcases hM with hM | hM
  · refine ⟨γ, hγ, N 0 0 ^ 2, pow_ne_zero 2 h0, fun z => ⟨N • z, ?_, fun t => ?_⟩⟩
    · rw [hNim, abs_of_nonneg (sq_nonneg _)]
    · rw [hM, hMN, hNt]
  · refine ⟨γ, hγ, -N 0 0 ^ 2, neg_ne_zero.2 (pow_ne_zero 2 h0), fun z => ⟨N • mirror z, ?_,
      fun t => ?_⟩⟩
    · rw [hNim, abs_neg, abs_of_nonneg (sq_nonneg _), mirror_im]
    · rw [hM, mirror_vadd, hMN, hNt, mul_neg, neg_mul]

/-- In a cusp chart the projection is periodic along a horizontal line exactly under the integral
translations. -/
theorem periodic_chart_iff (hp : IsUniformization Δ p) (hc : IsCuspChart Δ (ι ∘ p) q.1 c) (w : ℍ)
    {t : ℝ} :
    Function.Periodic (fun s : ℝ => p (c • (s +ᵥ w))) t ↔ ∃ m : ℤ, t = m := by
  refine ⟨fun h => ?_, ?_⟩
  · have := hp.countable
    obtain ⟨s, m, e⟩ := hc.exists_eq_trans_smul (w := w) (f := fun s => (s + t) +ᵥ w) (y := w.im)
      (fun s => vadd_im _ _) fun s => (hp.2.2.2 _ _).1 (h s).symm
    refine ⟨m, ?_⟩
    have := congrArg UpperHalfPlane.re e
    simp only [vadd_re] at this
    linarith
  · rintro ⟨m, rfl⟩
    have h1 : Function.Periodic (fun s : ℝ => p (c • (s +ᵥ w))) 1 := fun s => by
      simpa only [add_comm s 1, add_vadd] using (hc.isCuspCoordinate hp).2.1 (s +ᵥ w)
    simpa using h1.int_mul m

/-- **Horocycles in a chart.** The horocycles about a puncture are the images of the horizontal
lines of a cusp chart, and their lengths the inverse heights. -/
theorem isHorocycle_iff (hι : Surface.IsPuncturedSurface ι g n) (hp : IsUniformization Δ p)
    (hc : IsCuspChart Δ (ι ∘ p) q.1 c) {C : Set S} {h : ℝ} :
    IsHorocycle ι p q C h ↔ 0 < h ∧ C = p '' liftedHorocycle c h := by
  have hlen : ∀ (φ : ℍ ≃ᵢ ℍ) (z : ℍ) {T : ℝ}, 0 < T →
      eVariationOn (fun t : ℝ => φ (t +ᵥ z)) (Icc 0 T) = ENNReal.ofReal (T / z.im) :=
    fun φ z T hT => by
      rw [← eVariationOn_vadd z hT]
      simp only [eVariationOn, φ.isometry.edist_eq]
  have himage : ∀ w : ℍ, range (fun t : ℝ => p (c • (t +ᵥ w))) =
      p '' liftedHorocycle c (1 / w.im) := fun w => by
    rw [liftedHorocycle, image_image, one_div_one_div]
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t +ᵥ w, vadd_im _ _, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u.re - w.re, congrArg (fun v : ℍ => p (c • v)) (UpperHalfPlane.ext
        (Complex.ext (by simp) ((vadd_im _ _).trans (Eq.symm hu))))⟩
  constructor
  · rintro ⟨φ, z, T, hφ, rfl, hT, hT'⟩
    obtain ⟨γ, hγ, κ, hκ, hz⟩ := exists_chart_of_tendsto hι hp hc φ.isometry hφ
    obtain ⟨w, hw, hwt⟩ := hz z
    have hpt : (fun t : ℝ => p (φ (t +ᵥ z))) = (fun t : ℝ => p (c • (t +ᵥ w))) ∘ (κ * ·) :=
      funext fun t => by rw [hwt, hp.apply_smul hγ, Function.comp_apply]
    have hκ' := abs_pos.2 hκ
    have hper : ∀ t, Function.Periodic (fun t : ℝ => p (φ (t +ᵥ z))) t ↔ ∃ m : ℤ, κ * t = m :=
      fun t => by
        rw [← periodic_chart_iff hp hc w, hpt]
        refine ⟨fun h s => ?_, fun h s => ?_⟩
        · have := h (κ⁻¹ * s)
          simpa only [Function.comp_apply, mul_add, mul_inv_cancel_left₀ hκ] using this
        · simpa only [Function.comp_apply, mul_add] using h (κ * s)
    have hT1 : |κ| * T = 1 := by
      refine le_antisymm ?_ ?_
      · have hm : ∃ m : ℤ, κ * |κ|⁻¹ = m := by
          rcases abs_choice κ with h | h
          · exact ⟨1, by rw [h, mul_inv_cancel₀ hκ, Int.cast_one]⟩
          · exact ⟨-1, by rw [h, inv_neg, mul_neg, mul_inv_cancel₀ hκ, Int.cast_neg, Int.cast_one]⟩
        have h1 := hT.2 ⟨inv_pos.2 hκ', (hper _).2 hm⟩
        rwa [inv_eq_one_div, le_div_iff₀' hκ'] at h1
      · obtain ⟨m, hm⟩ := (hper T).1 hT.1.2
        rw [← abs_of_pos hT.1.1, ← abs_mul, hm]
        have hm0 : m ≠ 0 := fun h0 => by
          rw [h0, Int.cast_zero] at hm
          exact mul_ne_zero hκ hT.1.1.ne' hm
        exact_mod_cast Int.one_le_abs hm0
    have hTw : T / z.im = 1 / w.im := by
      rw [hw, ← hT1]
      have := z.im_pos
      field_simp
    rw [hlen φ z hT.1.1, hTw] at hT'
    have hw0 : 0 < 1 / w.im := one_div_pos.2 w.im_pos
    have hh : 0 < h := ENNReal.ofReal_pos.1 (hT' ▸ ENNReal.ofReal_pos.2 hw0)
    refine ⟨hh, ?_⟩
    rw [← (ENNReal.ofReal_eq_ofReal_iff hw0.le hh.le).1 hT', ← himage, hpt]
    exact (mul_left_surjective₀ hκ).range_comp _
  · rintro ⟨hh, rfl⟩
    let z : ℍ := ⟨⟨0, 1 / h⟩, one_div_pos.2 hh⟩
    have hz : 1 / z.im = h := one_div_one_div h
    refine ⟨IsometryEquiv.constSMul c, z, 1, hc.tendsto_atImInfty, (himage z).trans (by rw [hz]),
      ⟨⟨one_pos, (periodic_chart_iff hp hc z).2 ⟨1, Int.cast_one.symm⟩⟩, fun t ht => ?_⟩,
      (hlen _ z one_pos).trans (by rw [hz])⟩
    obtain ⟨m, rfl⟩ := (periodic_chart_iff hp hc z).1 ht.2
    exact_mod_cast ht.1

/-- Horocycles of different lengths are different. -/
theorem eq_of_image_liftedHorocycle (hp : IsUniformization Δ p)
    (hc : IsCuspChart Δ (ι ∘ p) q.1 c) {h h' : ℝ} (hh : 0 < h)
    (e : p '' liftedHorocycle c h = p '' liftedHorocycle c h') : h = h' := by
  have := hp.countable
  let w : ℍ := ⟨⟨0, 1 / h⟩, one_div_pos.2 hh⟩
  have hw : ∀ s : ℝ, ∃ u : ℍ, u.im = 1 / h' ∧ ∃ γ ∈ Δ, γ • c • (s +ᵥ w) = c • u := fun s => by
    obtain ⟨_, ⟨u, hu, rfl⟩, hpu⟩ := e ▸ mem_image_of_mem p
      (show c • (s +ᵥ w) ∈ liftedHorocycle c h from ⟨_, vadd_im _ _, rfl⟩)
    exact ⟨u, hu, (hp.2.2.2 _ _).1 hpu.symm⟩
  choose f hf hγ using hw
  obtain ⟨s, m, hs⟩ := hc.exists_eq_trans_smul hf hγ
  have h1 : 1 / h' = 1 / h := by
    rw [← hf s, hs, vadd_im, vadd_im]
    rfl
  rw [← one_div_one_div h, ← h1, one_div_one_div]

/-- A homeomorphism isotopic to the identity that is an isometry of one metric to another carries
horocycles to horocycles of the same length about the same puncture. -/
theorem IsHorocycle.image (hι : Surface.IsPuncturedSurface ι g n) {p' : ℍ → S} {k : S ≃ₜ S}
    (hk : k.IsotopicB (Homeomorph.refl S)) {ψ : ℍ ≃ᵢ ℍ} (e : k ∘ p = p' ∘ ψ) {C : Set S} {h : ℝ}
    (hC : IsHorocycle ι p q C h) : IsHorocycle ι p' q (k '' C) h := by
  obtain ⟨φ, z, T, hφ, rfl, hT, hl⟩ := hC
  have he : ∀ u, p' (ψ u) = k (p u) := fun u => (congrFun e u).symm
  refine ⟨φ.trans ψ, z, T, fun N hN => ?_, ?_, ?_, ?_⟩
  · obtain ⟨V, hV, hVN⟩ := exists_nhds_of_isotopicB hι hk q.2 hN
    refine mem_map.2 (mem_of_superset (mem_map.1 (hφ hV)) fun w hw => ?_)
    rw [mem_preimage, IsometryEquiv.trans_apply, he]
    exact hVN _ hw
  · rw [← range_comp]
    exact congrArg range (funext fun t => he _)
  · simpa only [IsometryEquiv.trans_apply, he, Function.Periodic, k.injective.eq_iff] using hT
  · rw [← hl]
    simp only [eVariationOn, IsometryEquiv.trans_apply, ψ.isometry.edist_eq]

/-- **The decorated Teichmüller space.** The points of the decorated Teichmüller space of a
punctured surface are the decorated metrics up to isotopy: the metric gives the point of the
Teichmüller space, and the recorded numbers are the hyperbolic lengths of the horocycles. -/
theorem exists_equiv_decoratedSpace (hι : Surface.IsPuncturedSurface ι g n) :
    ∃ Φ : Quot (@DecoratedMetric.Isotopic S _ _ _ ι) ≃ DecoratedSpace ι, ∀ x : DecoratedMetric ι,
      (Φ (.mk _ x)).forget = .mk x.cover x.isFiniteArea ∧
        ∀ q h, IsHorocycle ι x.cover q (x.horocycle q) h ↔
          h = (Φ (.mk _ x)).horocycleLength q := by
  have hchart : ∀ {p : ℍ → S} (hp : IsFiniteAreaUniformization p) (q : Puncture ι),
      ∃ c : SL(2, ℝ), IsCuspChart hp.1.choose (ι ∘ p) q.1 c := fun hp q => by
    obtain ⟨D, hD, hD1, hD2⟩ := hp.exists_measurableSet
    exact hp.1.choose_spec.exists_isCuspChart hι hD hD1 hD2 q.2
  have hpos : ∀ (x : DecoratedMetric ι) (q), 0 < (x.isHorocycle q).choose := fun x q => by
    obtain ⟨c, hc⟩ := hchart x.isFiniteArea q
    exact ((isHorocycle_iff hι x.isFiniteArea.1.choose_spec hc).1 (x.isHorocycle q).choose_spec).1
  have huniq : ∀ {p : ℍ → S} (hp : IsFiniteAreaUniformization p) {q : Puncture ι} {C C' : Set S}
      {h h' : ℝ}, IsHorocycle ι p q C h → IsHorocycle ι p q C' h' → (C = C' ↔ h = h') := by
    intro p hp q C C' h h' hC hC'
    obtain ⟨c, hc⟩ := hchart hp q
    obtain ⟨hh, rfl⟩ := (isHorocycle_iff hι hp.1.choose_spec hc).1 hC
    obtain ⟨hh', rfl⟩ := (isHorocycle_iff hι hp.1.choose_spec hc).1 hC'
    exact ⟨eq_of_image_liftedHorocycle hp.1.choose_spec hc hh, fun e => e ▸ rfl⟩
  let F : DecoratedMetric ι → DecoratedSpace ι := fun x =>
    ⟨.mk x.cover x.isFiniteArea, fun q => ⟨_, hpos x q⟩⟩
  have hF : ∀ x y, F x = F y ↔ x.Isotopic y := fun x y => by
    refine ⟨fun h => ?_, fun ⟨k, ψ, hk, e, hxy⟩ => ?_⟩
    · obtain ⟨k, ψ, hk, e⟩ := FiniteAreaSpace.mk_eq_mk_iff.1 (congrArg DecoratedSpace.forget h)
      refine ⟨k, ψ, hk, e, fun q => ?_⟩
      exact (huniq y.isFiniteArea ((x.isHorocycle q).choose_spec.image hι hk e)
        (y.isHorocycle q).choose_spec).2
          (congrArg Subtype.val (congrFun (congrArg DecoratedSpace.horocycleLength h) q))
    · refine DecoratedSpace.ext (Quot.sound ⟨k, ψ, hk, e⟩) (funext fun q => Subtype.ext ?_)
      exact (huniq y.isFiniteArea ((x.isHorocycle q).choose_spec.image hι hk e)
        (y.isHorocycle q).choose_spec).1 (hxy q)
  refine ⟨.ofBijective (Quot.lift F fun x y h => (hF x y).2 h) ⟨?_, fun y => ?_⟩, fun x =>
    ⟨rfl, fun q h => ⟨fun hh => (huniq x.isFiniteArea hh (x.isHorocycle q).choose_spec).1 rfl, ?_⟩⟩⟩
  · rintro ⟨x⟩ ⟨y⟩ h
    exact Quot.sound ((hF x y).1 h)
  · obtain ⟨⟨p, hp⟩, hy⟩ := Quot.exists_rep y.forget
    choose c hc using hchart hp
    have hC : ∀ q, IsHorocycle ι p q (p '' liftedHorocycle (c q) (y.horocycleLength q))
        (y.horocycleLength q) := fun q =>
      (isHorocycle_iff hι hp.1.choose_spec (hc q)).2 ⟨(y.horocycleLength q).2, rfl⟩
    let x : DecoratedMetric ι := ⟨p, hp, _, fun q => ⟨_, hC q⟩⟩
    refine ⟨.mk _ x, DecoratedSpace.ext hy (funext fun q => Subtype.ext ?_)⟩
    exact (huniq hp (x.isHorocycle q).choose_spec (hC q)).1 rfl
  · rintro rfl
    exact (x.isHorocycle q).choose_spec

end Surface

end Teichmuller
