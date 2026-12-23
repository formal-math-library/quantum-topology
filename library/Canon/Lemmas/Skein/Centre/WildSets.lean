/-
A subset of a surface whose vertical band is a framed link is a smooth link.
-/
import Canon.Knot.Basic
import Canon.Lemmas.Skein.Algebra
import Canon.Lemmas.Skein.ChebyshevFrobenius.Loop
import Canon.Lemmas.Skein.CurveClassInterior
import Canon.Lemmas.Skein.Punctured.PeripheralBand

/-!
# Subsets of a surface whose vertical band is a framed link

Let `C` be a subset of a surface `F` such that `C × [-1, 1]` is swept out by a family of bands
of `F × ℝ`.  No condition is put on `C`.  Then `C` is a link of `F`: the union of pairwise
disjoint smooth simple closed curves, one for each band.

Each band is a union of vertical segments, so it is the set `D × [-1, 1]` over a subset `D` of
`C`, and the vertical direction is tangent to it.  Hence the height has no critical point on
the band:

* no interior point of the annulus lies at the height `±1`, where the height has a local
  extremum;
* a boundary circle of the annulus is vertical at its points of height strictly between `-1`
  and `1`, so if it had such a point it would climb a vertical segment up to the height `±1` and
  stop there, which an immersed curve does not do.

So the two boundary circles of the band are `D × {1}` and `D × {-1}`, and `D` is the image of a
smooth simple closed curve.

## Main results

* `Skein.IsBandOver`: a band whose image is `C × [-1, 1]`.
* `Skein.IsBandOver.abs_snd_lt_one`, `Skein.IsBandOver.abs_snd_eq_one`: the interior of the
  band lies at the heights strictly between `-1` and `1`, its boundary circles at `±1`.
* `Skein.IsBandOver.exists_curve`: the set `C` is a smooth simple closed curve.
* `Skein.IsBandFamily.isBandOver`: every band of a family sweeping out `C × [-1, 1]` is a band
  over a subset of `C`.
* `Skein.exists_isLoop_of_prod_Icc_eq_bandSet`,
  `Skein.exists_link_carrier_eq_of_prod_Icc_eq_bandSet`: the set `C` is a union of disjoint
  loops, the union of the components of a link.
* `Skein.curveClass_eq_one_or_exists_isLoop`, `Skein.curveClass_eq_one_or_exists_link`: the
  class of an arbitrary subset of a surface is the unit of the skein algebra or the class of a
  link.
-/

open scoped Manifold ContDiff
open Set Topology

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- The map `b` is a **band over** the subset `C` of the surface `F`: it is smooth, has the
period `1` in the first variable, is an immersion on the strip `ℝ × [-1, 1]` and injective
there modulo the period, and the image of the strip is `C × [-1, 1]`. -/
structure IsBandOver (I : ModelWithCorners ℝ E H) (C : Set F) (b : ℝ × ℝ → F × ℝ) : Prop where
  /-- The band is smooth. -/
  contMDiff : ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ b
  /-- The band has the period `1` in the first variable. -/
  periodic : ∀ s t, b (s + 1, t) = b (s, t)
  /-- The band is an immersion on the strip. -/
  injective_mfderiv : ∀ s t, |t| ≤ 1 →
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) b (s, t))
  /-- The band is injective on the strip modulo the period. -/
  eq_imp : ∀ s t s' t', |t| ≤ 1 → |t'| ≤ 1 → b (s, t) = b (s', t') →
    t = t' ∧ ∃ k : ℤ, s' = s + k
  /-- The image of the strip is the product of `C` and the interval of heights. -/
  image_eq : C ×ˢ Icc (-1 : ℝ) 1 = b '' {q | |q.2| ≤ 1}

namespace IsBandOver

variable {C : Set F} {b : ℝ × ℝ → F × ℝ}

/-- The points of a band over `C` lie over `C`, at heights between `-1` and `1`. -/
theorem mem_prod (hb : IsBandOver I C b) {q : ℝ × ℝ} (hq : |q.2| ≤ 1) :
    b q ∈ C ×ˢ Icc (-1 : ℝ) 1 := by
  rw [hb.image_eq]
  exact ⟨q, hq, rfl⟩

/-- The heights of the points of a band are at most `1` in absolute value. -/
theorem abs_snd_le (hb : IsBandOver I C b) {q : ℝ × ℝ} (hq : |q.2| ≤ 1) : |(b q).2| ≤ 1 :=
  abs_le.2 (hb.mem_prod hq).2

/-- The first coordinate of a band along a horizontal line of the strip is a smooth curve. -/
theorem contMDiff_fst (hb : IsBandOver I C b) (t : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) I ∞ fun s : ℝ => (b (s, t)).1 :=
  _root_.contMDiff_fst.comp (hb.contMDiff.comp (contDiff_id.prodMk contDiff_const).contMDiff)

/-- The height of a band along a horizontal line of the strip is a smooth function. -/
theorem contDiff_snd (hb : IsBandOver I C b) (t : ℝ) :
    ContDiff ℝ ∞ fun s : ℝ => (b (s, t)).2 :=
  (_root_.contMDiff_snd.comp
    (hb.contMDiff.comp (contDiff_id.prodMk contDiff_const).contMDiff)).contDiff

/-- **The vertical segment through a point of a band.**  The points at nearby heights on the
vertical through the image of `q₀` are the images of points of the strip near `q₀`. -/
theorem exists_near [T2Space F] (hb : IsBandOver I C b) {q₀ : ℝ × ℝ} (hq₀ : |q₀.2| ≤ 1) {r : ℝ}
    (hr : 0 < r) :
    ∃ δ > 0, ∀ z ∈ Icc (-1 : ℝ) 1, |z - (b q₀).2| < δ →
      ∃ q : ℝ × ℝ, |q.2| ≤ 1 ∧ dist q q₀ < r ∧ b q = ((b q₀).1, z) := by
  obtain ⟨O, hO, hbO, hOr⟩ := Punctured.exists_isOpen_forall_dist_lt hb.contMDiff.continuous
    hb.periodic hb.eq_imp hq₀ hr
  have hcont : Continuous fun z : ℝ => ((b q₀).1, z) := by fun_prop
  obtain ⟨δ, hδ, hδO⟩ := Metric.isOpen_iff.1 (hO.preimage hcont) (b q₀).2 hbO
  refine ⟨δ, hδ, fun z hz hzδ => ?_⟩
  have hmem : ((b q₀).1, z) ∈ C ×ˢ Icc (-1 : ℝ) 1 := ⟨(hb.mem_prod hq₀).1, hz⟩
  rw [hb.image_eq] at hmem
  obtain ⟨q', hq', hbq'⟩ := hmem
  obtain ⟨k, hk⟩ := hOr q' hq' (by
    rw [hbq']
    exact hδO (by rwa [Metric.mem_ball, Real.dist_eq]))
  exact ⟨(q'.1 + k, q'.2), hq', hk, by rw [Punctured.apply_add_intCast hb.periodic, hbq']⟩

/-- **A band in a chart.**  At a point `q₀` of the strip, the first coordinate of the band read
in the chart at its value and the second coordinate are differentiable, and their derivatives
have no common nonzero kernel vector. -/
theorem exists_hasFDerivAt (hb : IsBandOver I C b) {q₀ : ℝ × ℝ} (hq₀ : |q₀.2| ≤ 1) :
    ∃ (f' : ℝ × ℝ →L[ℝ] E) (g' : ℝ × ℝ →L[ℝ] ℝ),
      HasFDerivAt (fun q => extChartAt I (b q₀).1 (b q).1) f' q₀ ∧
      HasFDerivAt (fun q => (b q).2) g' q₀ ∧ ∀ u, f' u = 0 → g' u = 0 → u = 0 := by
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) b q₀ :=
    hb.contMDiff.mdifferentiableAt (by simp)
  have h := Punctured.hasFDerivAt_extChartAt_comp hmd
  have h2 : (fun q => extChartAt (I.prod 𝓘(ℝ, ℝ)) (b q₀) (b q)) =
      fun q => (extChartAt I (b q₀).1 (b q).1, (b q).2) := by
    funext q
    simp only [extChartAt_prod, PartialEquiv.prod_coe, extChartAt_model_space_eq_id,
      PartialEquiv.refl_coe, id]
  rw [h2] at h
  obtain ⟨D, hD⟩ : ∃ D : ℝ × ℝ →L[ℝ] E × ℝ,
      D = mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) b q₀ := ⟨_, rfl⟩
  have hDinj : Function.Injective D := by
    rw [hD]
    exact hb.injective_mfderiv q₀.1 q₀.2 hq₀
  have h' : HasFDerivAt (fun q => (extChartAt I (b q₀).1 (b q).1, (b q).2)) D q₀ := by
    rw [hD]
    exact h
  refine ⟨(ContinuousLinearMap.fst ℝ _ _).comp D, (ContinuousLinearMap.snd ℝ _ _).comp D,
    h'.fst, h'.snd, fun u h1 h2 => ?_⟩
  apply hDinj
  rw [map_zero]
  exact Prod.ext h1 h2

/-- **No interior point of a band lies at the extreme heights.** -/
theorem abs_snd_lt_one [T2Space F] (hb : IsBandOver I C b) {q₀ : ℝ × ℝ} (hq₀ : |q₀.2| < 1) :
    |(b q₀).2| < 1 := by
  by_contra hcon
  have h1 : |(b q₀).2| = 1 := le_antisymm (hb.abs_snd_le hq₀.le) (not_lt.1 hcon)
  obtain ⟨f', g', hf, hg, hinj⟩ := hb.exists_hasFDerivAt hq₀.le
  -- the height, times its sign, has a local maximum
  have hstrip : ∀ᶠ q : ℝ × ℝ in 𝓝 q₀, |q.2| < 1 :=
    (continuous_abs.comp continuous_snd).continuousAt.eventually (gt_mem_nhds hq₀)
  have hmax : IsLocalMax (fun q => (b q₀).2 * (b q).2) q₀ := by
    filter_upwards [hstrip] with q hq
    have h2 := hb.abs_snd_le hq.le
    have h3 : (b q₀).2 * (b q).2 ≤ |(b q₀).2| * |(b q).2| := by
      rw [← abs_mul]
      exact le_abs_self _
    have h4 : (b q₀).2 * (b q₀).2 = 1 := by
      rw [← abs_mul_abs_self, h1, one_mul]
    rw [h1, one_mul] at h3
    change (b q₀).2 * (b q).2 ≤ (b q₀).2 * (b q₀).2
    rw [h4]
    exact h3.trans h2
  have hg0 : g' = 0 := by
    have h2 := hmax.hasFDerivAt_eq_zero (hg.const_mul (b q₀).2)
    have h3 : (b q₀).2 ≠ 0 := by
      intro h
      rw [h, abs_zero] at h1
      exact zero_ne_one h1
    exact (smul_eq_zero.1 h2).resolve_left h3
  -- the vertical through the point gives points with the same first coordinate
  have hfreq : ∃ᶠ q in 𝓝[≠] q₀, extChartAt I (b q₀).1 (b q).1 =
      extChartAt I (b q₀).1 (b q₀).1 := by
    rw [frequently_nhdsWithin_iff, Metric.nhds_basis_ball.frequently_iff]
    intro r hr
    obtain ⟨δ, hδ, hnear⟩ := hb.exists_near hq₀.le hr
    have hδ' : 0 < min (δ / 2) 1 := lt_min (half_pos hδ) one_pos
    have hδ1 : min (δ / 2) 1 ≤ 1 := min_le_right _ _
    have hδ2 : min (δ / 2) 1 < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
    obtain ⟨q, -, hqr, hbq⟩ := hnear ((b q₀).2 * (1 - min (δ / 2) 1)) (by
      rw [mem_Icc, ← abs_le, abs_mul, h1, one_mul, abs_of_nonneg (by linarith)]
      linarith) (by
      have h2 : (b q₀).2 * (1 - min (δ / 2) 1) - (b q₀).2 = -((b q₀).2 * min (δ / 2) 1) := by
        ring
      rw [h2, abs_neg, abs_mul, h1, one_mul, abs_of_pos hδ']
      exact hδ2)
    refine ⟨q, hqr, by rw [hbq], ?_⟩
    intro hqq
    rw [mem_singleton_iff] at hqq
    rw [hqq] at hbq
    have h2 := congrArg Prod.snd hbq
    simp only at h2
    have h3 : (b q₀).2 * min (δ / 2) 1 = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h | h
    · rw [h, abs_zero] at h1
      exact zero_ne_one h1
    · exact hδ'.ne' h
  obtain ⟨u, hu, hfu⟩ := Punctured.exists_ker_of_frequently_eq hf hfreq
  exact hu (hinj u hfu (by rw [hg0, zero_apply]))

/-- **A boundary circle of a band is vertical where it is not at an extreme height.**  At a
point of a boundary line of the strip whose image lies at a height strictly between `-1` and
`1`, the derivative of the first coordinate of the band, read in the chart at that point,
vanishes in the direction of the boundary line, and the derivative of the height does not. -/
theorem apply_one_zero_of_abs_lt [T2Space F] (hb : IsBandOver I C b) {s₀ t₁ : ℝ}
    (ht₁ : |t₁| = 1) (hz : |(b (s₀, t₁)).2| < 1) {f' : ℝ × ℝ →L[ℝ] E} {g' : ℝ × ℝ →L[ℝ] ℝ}
    (hf : HasFDerivAt (fun q => extChartAt I (b (s₀, t₁)).1 (b q).1) f' (s₀, t₁))
    (hg : HasFDerivAt (fun q => (b q).2) g' (s₀, t₁))
    (hinj : ∀ u, f' u = 0 → g' u = 0 → u = 0) : f' (1, 0) = 0 ∧ g' (1, 0) ≠ 0 := by
  have hq₀ : |((s₀, t₁) : ℝ × ℝ).2| ≤ 1 := ht₁.le
  have ht₁0 : t₁ ≠ 0 := by
    intro h
    rw [h, abs_zero] at ht₁
    exact zero_ne_one ht₁
  have ht₁sq : t₁ * t₁ = 1 := by rw [← abs_mul_abs_self, ht₁, one_mul]
  have hzz := abs_lt.1 hz
  -- the half plane of the strip at the boundary point
  have hℓ : ∀ q : ℝ × ℝ, |q.2| ≤ 1 →
      (t₁ • ContinuousLinearMap.snd ℝ ℝ ℝ) (q - (s₀, t₁)) ≤ 0 := fun q hq => by
    have h1 : (t₁ • ContinuousLinearMap.snd ℝ ℝ ℝ) (q - (s₀, t₁)) = t₁ * q.2 - t₁ * t₁ := by
      simp only [smul_apply, ContinuousLinearMap.coe_snd', Prod.snd_sub,
        smul_eq_mul]
      ring
    have h2 : t₁ * q.2 ≤ |t₁| * |q.2| := by
      rw [← abs_mul]
      exact le_abs_self _
    rw [ht₁, one_mul] at h2
    rw [h1, ht₁sq]
    linarith
  have hpos : ∃ᶠ q in 𝓝 ((s₀, t₁) : ℝ × ℝ),
      extChartAt I (b (s₀, t₁)).1 (b q).1 = extChartAt I (b (s₀, t₁)).1 (b (s₀, t₁)).1 ∧
      (b (s₀, t₁)).2 < (b q).2 ∧ (t₁ • ContinuousLinearMap.snd ℝ ℝ ℝ) (q - (s₀, t₁)) ≤ 0 := by
    rw [Metric.nhds_basis_ball.frequently_iff]
    intro r hr
    obtain ⟨δ, hδ, hnear⟩ := hb.exists_near hq₀ hr
    have hm : 0 < min (δ / 2) ((1 - (b (s₀, t₁)).2) / 2) := lt_min (half_pos hδ) (by linarith)
    have hm1 : min (δ / 2) ((1 - (b (s₀, t₁)).2) / 2) ≤ (1 - (b (s₀, t₁)).2) / 2 :=
      min_le_right _ _
    have hm2 : min (δ / 2) ((1 - (b (s₀, t₁)).2) / 2) < δ :=
      (min_le_left _ _).trans_lt (half_lt_self hδ)
    obtain ⟨q, hq, hqr, hbq⟩ := hnear ((b (s₀, t₁)).2 + min (δ / 2) ((1 - (b (s₀, t₁)).2) / 2))
      ⟨by linarith, by linarith⟩ (by
        rw [add_sub_cancel_left, abs_of_pos hm]
        exact hm2)
    refine ⟨q, hqr, by rw [hbq], ?_, hℓ q hq⟩
    rw [hbq]
    simp only
    linarith
  have hneg : ∃ᶠ q in 𝓝 ((s₀, t₁) : ℝ × ℝ),
      extChartAt I (b (s₀, t₁)).1 (b q).1 = extChartAt I (b (s₀, t₁)).1 (b (s₀, t₁)).1 ∧
      (b q).2 < (b (s₀, t₁)).2 ∧ (t₁ • ContinuousLinearMap.snd ℝ ℝ ℝ) (q - (s₀, t₁)) ≤ 0 := by
    rw [Metric.nhds_basis_ball.frequently_iff]
    intro r hr
    obtain ⟨δ, hδ, hnear⟩ := hb.exists_near hq₀ hr
    have hm : 0 < min (δ / 2) (((b (s₀, t₁)).2 + 1) / 2) := lt_min (half_pos hδ) (by linarith)
    have hm1 : min (δ / 2) (((b (s₀, t₁)).2 + 1) / 2) ≤ ((b (s₀, t₁)).2 + 1) / 2 :=
      min_le_right _ _
    have hm2 : min (δ / 2) (((b (s₀, t₁)).2 + 1) / 2) < δ :=
      (min_le_left _ _).trans_lt (half_lt_self hδ)
    obtain ⟨q, hq, hqr, hbq⟩ := hnear ((b (s₀, t₁)).2 - min (δ / 2) (((b (s₀, t₁)).2 + 1) / 2))
      ⟨by linarith, by linarith⟩ (by
        rw [sub_sub_cancel_left, abs_neg, abs_of_pos hm]
        exact hm2)
    refine ⟨q, hqr, by rw [hbq], ?_, hℓ q hq⟩
    rw [hbq]
    simp only
    linarith
  obtain ⟨u, hfu, hgu, hℓu⟩ := Punctured.exists_ker_of_frequently_eq_of_le hf hg hinj
    (t₁ • ContinuousLinearMap.snd ℝ ℝ ℝ) hpos hneg
  -- the kernel vector is horizontal
  have hu2 : u.2 = 0 := by
    simp only [smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul]
      at hℓu
    exact (mul_eq_zero.1 hℓu).resolve_left ht₁0
  have hu : u = u.1 • ((1 : ℝ), (0 : ℝ)) := by
    ext
    · simp
    · simp [hu2]
  have hg1 : u.1 * g' (1, 0) = 1 := by
    rw [← smul_eq_mul, ← map_smul, ← hu]
    exact hgu
  have hu1 : u.1 ≠ 0 := left_ne_zero_of_mul_eq_one hg1
  refine ⟨?_, right_ne_zero_of_mul_eq_one hg1⟩
  have h1 : u.1 • f' (1, 0) = 0 := by
    rw [← map_smul, ← hu]
    exact hfu
  exact (smul_eq_zero.1 h1).resolve_left hu1

/-- The derivatives along a horizontal line of the strip of the first coordinate of a band,
read in a chart, and of the height. -/
theorem hasDerivAt_line {x : F} {s₀ t : ℝ} {f' : ℝ × ℝ →L[ℝ] E} {g' : ℝ × ℝ →L[ℝ] ℝ}
    (hf : HasFDerivAt (fun q => extChartAt I x (b q).1) f' (s₀, t))
    (hg : HasFDerivAt (fun q => (b q).2) g' (s₀, t)) :
    HasDerivAt (fun s : ℝ => extChartAt I x (b (s, t)).1) (f' (1, 0)) s₀ ∧
      HasDerivAt (fun s : ℝ => (b (s, t)).2) (g' (1, 0)) s₀ := by
  have hline : HasDerivAt (fun s : ℝ => (s, t)) ((1 : ℝ), (0 : ℝ)) s₀ :=
    HasDerivAt.prodMk (hasDerivAt_id s₀) (hasDerivAt_const s₀ t)
  exact ⟨HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, t)) s₀ hf hline,
    HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, t)) s₀ hg hline⟩

end IsBandOver

/-- A curve of a manifold whose derivative in the chart at one of its points vanishes has
vanishing derivative in every chart around that point. -/
theorem hasDerivAt_extChartAt_comp_zero [IsManifold I 1 F] {P : ℝ → F} {s : ℝ} {x : F}
    (hP : MDifferentiableAt 𝓘(ℝ, ℝ) I P s) (hx : P s ∈ (chartAt H x).source)
    (h0 : HasDerivAt (fun s' => extChartAt I (P s) (P s')) 0 s) :
    HasDerivAt (fun s' => extChartAt I x (P s')) 0 s := by
  obtain ⟨D, hD⟩ : ∃ D : ℝ →L[ℝ] E, D = mfderiv 𝓘(ℝ, ℝ) I P s := ⟨_, rfl⟩
  have h1 : HasFDerivAt (fun s' => extChartAt I (P s) (P s')) D s := by
    rw [hD]
    exact Punctured.hasFDerivAt_extChartAt_comp hP
  have h3 : HasFDerivAt (fun s' => extChartAt I (P s) (P s')) (0 : ℝ →L[ℝ] E) s := by
    simpa using h0.hasFDerivAt
  have h2 : D = 0 := h1.unique h3
  have h4 : HasMFDerivAt 𝓘(ℝ, ℝ) I P s D := by
    rw [hD]
    exact hP.hasMFDerivAt
  have h5 : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I x) (P s) :=
    mdifferentiableAt_extChartAt hx
  obtain ⟨D', hD'⟩ : ∃ D' : E →L[ℝ] E, D' = mfderiv I 𝓘(ℝ, E) (extChartAt I x) (P s) :=
    ⟨_, rfl⟩
  have h5' : HasMFDerivAt I 𝓘(ℝ, E) (extChartAt I x) (P s) D' := by
    rw [hD']
    exact h5.hasMFDerivAt
  have h9 : ∀ (A : E →L[ℝ] E) (B : ℝ →L[ℝ] E), B = 0 → A.comp B = 0 := fun A B h => by
    rw [h, ContinuousLinearMap.comp_zero]
  have h6 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (extChartAt I x ∘ P) s (D'.comp D) :=
    HasMFDerivAt.comp s h5' h4
  have h7 : HasFDerivAt (extChartAt I x ∘ P) (0 : ℝ →L[ℝ] E) s :=
    (hasMFDerivAt_iff_hasFDerivAt.1 h6).congr_fderiv (h9 D' D h2)
  exact h7.hasDerivAt

namespace IsBandOver

variable {C : Set F} {b : ℝ × ℝ → F × ℝ}

/-- **The boundary circles of a band lie at the extreme heights.**  A boundary circle with a
point at a height strictly between `-1` and `1` would be vertical from there up to the first
parameter at which it reaches the height `±1`, and there its velocity would vanish. -/
theorem abs_snd_eq_one [T2Space F] [IsManifold I ∞ F] (hb : IsBandOver I C b) {t₁ : ℝ}
    (ht₁ : |t₁| = 1) (s₀ : ℝ) : |(b (s₀, t₁)).2| = 1 := by
  by_contra hcon
  set γ : ℝ → ℝ := fun s => (b (s, t₁)).2 with hγ
  set P : ℝ → F := fun s => (b (s, t₁)).1 with hP
  have hγc : ContDiff ℝ ∞ γ := hb.contDiff_snd t₁
  have hPc : ContMDiff 𝓘(ℝ, ℝ) I ∞ P := hb.contMDiff_fst t₁
  have hle : ∀ s, |γ s| ≤ 1 := fun s => hb.abs_snd_le (q := (s, t₁)) ht₁.le
  -- where the height is not extreme the boundary circle is vertical
  have hvert : ∀ s, |γ s| < 1 →
      HasDerivAt (fun s' => extChartAt I (P s) (P s')) 0 s ∧ deriv γ s ≠ 0 := by
    intro s hs
    obtain ⟨f', g', hf, hg, hinj⟩ := hb.exists_hasFDerivAt (q₀ := (s, t₁)) ht₁.le
    obtain ⟨h1, h2⟩ := hb.apply_one_zero_of_abs_lt ht₁ hs hf hg hinj
    obtain ⟨h3, h4⟩ := hasDerivAt_line hf hg
    rw [h1] at h3
    exact ⟨h3, by rw [h4.deriv]; exact h2⟩
  -- the first parameter after `s₀` at an extreme height
  have hper : γ (s₀ + 1) = γ s₀ := congrArg Prod.snd (hb.periodic s₀ t₁)
  obtain ⟨c, hc, hc0⟩ := exists_deriv_eq_zero (f := γ) (lt_add_one s₀)
    hγc.continuous.continuousOn hper.symm
  have hcA : |γ c| = 1 := by
    by_contra h
    exact (hvert c (lt_of_le_of_ne (hle c) h)).2 hc0
  have hAc : IsCompact (Icc s₀ (s₀ + 1) ∩ {s | |γ s| = 1}) :=
    isCompact_Icc.inter_right
      (isClosed_eq (continuous_abs.comp hγc.continuous) continuous_const)
  obtain ⟨s₁, ⟨hs₁I, hs₁⟩, hmin⟩ := hAc.exists_isLeast ⟨c, ⟨hc.1.le, hc.2.le⟩, hcA⟩
  have hs₁' : |γ s₁| = 1 := hs₁
  have hs₀₁ : s₀ < s₁ := lt_of_le_of_ne hs₁I.1 fun h => by
    rw [← h] at hs₁'
    exact hcon hs₁'
  have hlt : ∀ s, s₀ ≤ s → s < s₁ → |γ s| < 1 := fun s h1 h2 =>
    lt_of_le_of_ne (hle s) fun h => not_le.2 h2 (hmin ⟨⟨h1, h2.le.trans hs₁I.2⟩, h⟩)
  -- in the chart at the image of `s₁` the circle is stationary on the left of `s₁`
  have hsrc : ∀ᶠ s in 𝓝 s₁, P s ∈ (chartAt H (P s₁)).source :=
    hPc.continuous.continuousAt.eventually
      ((chartAt H (P s₁)).open_source.mem_nhds (mem_chart_source H (P s₁)))
  obtain ⟨η, hη, hηs⟩ := Metric.eventually_nhds_iff.1 hsrc
  set a : ℝ := max s₀ (s₁ - η) with ha
  have has₁ : a < s₁ := max_lt hs₀₁ (by linarith)
  set φ : ℝ → E := fun s => extChartAt I (P s₁) (P s) with hφ
  have hφ0 : ∀ s ∈ Ioo a s₁, HasDerivAt φ 0 s := fun s hs =>
    hasDerivAt_extChartAt_comp_zero (hPc.mdifferentiableAt (by simp))
      (hηs (by
        have h1 := le_max_right s₀ (s₁ - η)
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hs.1, hs.2]))
      (hvert s (hlt s ((le_max_left _ _).trans hs.1.le) hs.2)).1
  have hconst : ∀ s ∈ Ioo a s₁, ∀ s' ∈ Ioo a s₁, φ s = φ s' := by
    intro s hs s' hs'
    have h1 := (convex_Ioo a s₁).norm_image_sub_le_of_norm_deriv_le (f := φ) (C := 0)
      (fun x hx => (hφ0 x hx).differentiableAt)
      (fun x hx => by rw [(hφ0 x hx).deriv, norm_zero]) hs' hs
    rw [zero_mul] at h1
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)
  -- the derivatives at `s₁`
  obtain ⟨f', g', hf, hg, hinj⟩ := hb.exists_hasFDerivAt (q₀ := (s₁, t₁)) ht₁.le
  obtain ⟨h3, h4⟩ := hasDerivAt_line hf hg
  have h3' : HasDerivAt φ (f' (1, 0)) s₁ := h3
  have hφs₁ : ∀ s ∈ Ioo a s₁, φ s = φ s₁ := by
    have hm : (a + s₁) / 2 ∈ Ioo a s₁ := ⟨by linarith, by linarith⟩
    have hlim : Filter.Tendsto φ (𝓝[<] s₁) (𝓝 (φ s₁)) :=
      h3'.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ s in 𝓝[<] s₁, φ ((a + s₁) / 2) = φ s := by
      filter_upwards [Ioo_mem_nhdsLT has₁] with s hs using hconst _ hm s hs
    have h5 : φ s₁ = φ ((a + s₁) / 2) :=
      tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev)
    intro s hs
    rw [h5]
    exact hconst s hs _ hm
  have hf0 : f' (1, 0) = 0 := by
    have h5 : HasDerivWithinAt φ 0 (Iic s₁) s₁ := by
      refine (hasDerivWithinAt_const s₁ (Iic s₁) (φ s₁)).congr_of_eventuallyEq ?_ rfl
      filter_upwards [Ioc_mem_nhdsLE has₁] with s hs
      rcases eq_or_lt_of_le hs.2 with h | h
      · rw [h]
      · exact hφs₁ s ⟨hs.1, h⟩
    exact (uniqueDiffWithinAt_Iic s₁).eq_deriv _ h3'.hasDerivWithinAt h5
  have hg0 : g' (1, 0) = 0 := by
    have hmax : IsLocalMax (fun s => γ s₁ * γ s) s₁ := Filter.Eventually.of_forall fun s => by
      change γ s₁ * γ s ≤ γ s₁ * γ s₁
      have h5 : γ s₁ * γ s ≤ |γ s₁| * |γ s| := by
        rw [← abs_mul]
        exact le_abs_self _
      have h6 : γ s₁ * γ s₁ = 1 := by rw [← abs_mul_abs_self, hs₁', one_mul]
      rw [hs₁', one_mul] at h5
      rw [h6]
      exact h5.trans (hle s)
    have h5 := hmax.hasDerivAt_eq_zero (h4.const_mul (γ s₁))
    have h6 : γ s₁ ≠ 0 := fun h => by
      rw [h, abs_zero] at hs₁'
      exact zero_ne_one hs₁'
    exact (mul_eq_zero.1 h5).resolve_left h6
  exact one_ne_zero (congrArg Prod.fst (hinj (1, 0) hf0 hg0))

/-- **One boundary circle of a band over `C` is the set `C` at the height `1`.** -/
theorem exists_top [T2Space F] [IsManifold I ∞ F] (hb : IsBandOver I C b) :
    ∃ t₁ : ℝ, |t₁| = 1 ∧ (∀ s, (b (s, t₁)).2 = 1) ∧ ∀ x ∈ C, ∃ s, b (s, t₁) = (x, 1) := by
  -- the height is constant on each boundary line
  have hconstline : ∀ t₁ : ℝ, |t₁| = 1 → ∀ s, (b (s, t₁)).2 = (b (0, t₁)).2 := by
    intro t₁ ht₁ s
    have hcont : Continuous fun s : ℝ => (b (s, t₁)).2 := (hb.contDiff_snd t₁).continuous
    have habs : ∀ s, |(b (s, t₁)).2| = 1 := hb.abs_snd_eq_one ht₁
    by_contra hne
    have h0 : (0 : ℝ) ∈ uIcc ((b (0, t₁)).2) ((b (s, t₁)).2) := by
      rcases eq_or_eq_neg_of_abs_eq (habs s) with h1 | h1 <;>
        rcases eq_or_eq_neg_of_abs_eq (habs 0) with h2 | h2
      · exact absurd (h1.trans h2.symm) hne
      · rw [h1, h2, mem_uIcc]
        norm_num
      · rw [h1, h2, mem_uIcc]
        norm_num
      · exact absurd (h1.trans h2.symm) hne
    obtain ⟨s', -, hs'⟩ := intermediate_value_uIcc (a := 0) (b := s) hcont.continuousOn h0
    have h1 := habs s'
    simp only at hs'
    rw [hs', abs_zero] at h1
    exact zero_ne_one h1
  have hx₀ : (b (0, 0)).1 ∈ C := (hb.mem_prod (q := (0, 0)) (by simp)).1
  -- the points at the heights `±1` come from the boundary lines
  have hbdry : ∀ x ∈ C, ∀ z : ℝ, |z| = 1 → ∃ s t, |t| = 1 ∧ b (s, t) = (x, z) := by
    intro x hx z hz
    have hmem : (x, z) ∈ C ×ˢ Icc (-1 : ℝ) 1 := ⟨hx, abs_le.1 hz.le⟩
    rw [hb.image_eq] at hmem
    obtain ⟨q, hq, hbq⟩ := hmem
    refine ⟨q.1, q.2, ?_, hbq⟩
    by_contra hne
    have h1 := hb.abs_snd_lt_one (lt_of_le_of_ne hq hne)
    rw [hbq] at h1
    exact h1.ne hz
  obtain ⟨s₁, t₁, ht₁, hb₁⟩ := hbdry _ hx₀ 1 abs_one
  have htop : ∀ s, (b (s, t₁)).2 = 1 := fun s => by
    rw [hconstline t₁ ht₁ s, ← hconstline t₁ ht₁ s₁, hb₁]
  refine ⟨t₁, ht₁, htop, fun x hx => ?_⟩
  obtain ⟨s, t, ht, hbst⟩ := hbdry x hx 1 abs_one
  rcases abs_eq_abs.1 (ht.trans ht₁.symm) with h | h
  · exact ⟨s, by rw [← h, hbst]⟩
  · -- otherwise both boundary lines lie at the height `1`, and none at the height `-1`
    exfalso
    have htop' : ∀ s', (b (s', t)).2 = 1 := fun s' => by
      rw [hconstline t ht s', ← hconstline t ht s, hbst]
    obtain ⟨s₂, t₂, ht₂, hb₂⟩ := hbdry _ hx₀ (-1) (by rw [abs_neg, abs_one])
    rcases abs_eq_abs.1 (ht₂.trans ht₁.symm) with h' | h'
    · have h1 := htop s₂
      rw [← h', hb₂] at h1
      norm_num at h1
    · have h1 := htop' s₂
      rw [h, ← h', hb₂] at h1
      norm_num at h1

end IsBandOver

/-- A curve of a manifold whose derivative in the chart at one of its points does not vanish
has nonzero differential there. -/
theorem mfderiv_ne_zero_of_hasDerivAt {P : ℝ → F} {s : ℝ} {v : E}
    (hP : MDifferentiableAt 𝓘(ℝ, ℝ) I P s)
    (h : HasDerivAt (fun s' => extChartAt I (P s) (P s')) v s) (hv : v ≠ 0) :
    mfderiv 𝓘(ℝ, ℝ) I P s ≠ 0 := by
  obtain ⟨D, hD⟩ : ∃ D : ℝ →L[ℝ] E, D = mfderiv 𝓘(ℝ, ℝ) I P s := ⟨_, rfl⟩
  have h1 : HasFDerivAt (fun s' => extChartAt I (P s) (P s')) D s := by
    rw [hD]
    exact Punctured.hasFDerivAt_extChartAt_comp hP
  have h2 : D = ContinuousLinearMap.toSpanSingleton ℝ v := h1.unique h.hasFDerivAt
  intro h0
  have h3 : D = 0 := hD.trans h0
  apply hv
  have h4 : D 1 = v := by rw [h2, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  rw [← h4, h3, zero_apply]

namespace IsBandOver

variable {C : Set F} {b : ℝ × ℝ → F × ℝ}

/-- **A set whose vertical band is a band is a smooth simple closed curve.**  If the image of
the band `b` is `C × [-1, 1]`, then for every `c ≠ 0` the set `C` is the image of a smooth
closed curve of period `c` with nowhere vanishing velocity which takes the same value at two
parameters only if they differ by a multiple of `c`. -/
theorem exists_curve [T2Space F] [IsManifold I ∞ F] (hb : IsBandOver I C b) {c : ℝ}
    (hc : c ≠ 0) :
    ∃ γ : ℝ → F, ContMDiff 𝓘(ℝ, ℝ) I ∞ γ ∧ Function.Periodic γ c ∧
      (∀ t, mfderiv 𝓘(ℝ, ℝ) I γ t ≠ 0) ∧
      (∀ s t, γ s = γ t → ∃ k : ℤ, t = s + k * c) ∧ range γ = C := by
  obtain ⟨t₁, ht₁, htop, hsurj⟩ := hb.exists_top
  have hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t : ℝ => (b (t / c, t₁)).1 :=
    (hb.contMDiff_fst t₁).comp (contDiff_id.div_const c).contMDiff
  refine ⟨fun t => (b (t / c, t₁)).1, hsm, fun t => ?_, fun t => ?_,
    fun s t hst => ?_, Subset.antisymm ?_ fun x hx => ?_⟩
  · change (b ((t + c) / c, t₁)).1 = (b (t / c, t₁)).1
    rw [add_div, div_self hc, hb.periodic]
  · obtain ⟨f', g', hf, hg, hinj⟩ := hb.exists_hasFDerivAt (q₀ := (t / c, t₁)) ht₁.le
    obtain ⟨h3, h4⟩ := hasDerivAt_line hf hg
    have hg1 : g' (1, 0) = 0 := by
      have h5 : (fun s : ℝ => (b (s, t₁)).2) = fun _ => (1 : ℝ) := funext htop
      rw [h5] at h4
      exact h4.unique (hasDerivAt_const _ _)
    have hf1 : f' (1, 0) ≠ 0 := fun h =>
      one_ne_zero (congrArg Prod.fst (hinj (1, 0) h hg1))
    have h5 : HasDerivAt (fun t : ℝ => t / c) c⁻¹ t := by
      simpa using (hasDerivAt_id t).div_const c
    have h6 := h3.scomp t h5
    exact mfderiv_ne_zero_of_hasDerivAt (hsm.mdifferentiableAt (by simp)) h6
      (smul_ne_zero (inv_ne_zero hc) hf1)
  · have h1 : b (s / c, t₁) = b (t / c, t₁) := Prod.ext hst (by rw [htop, htop])
    obtain ⟨k, hk⟩ := (hb.eq_imp _ t₁ _ t₁ ht₁.le ht₁.le h1).2
    refine ⟨k, ?_⟩
    field_simp at hk
    linarith
  · rintro _ ⟨t, rfl⟩
    exact (hb.mem_prod (q := (t / c, t₁)) ht₁.le).1
  · obtain ⟨s, hs⟩ := hsurj x hx
    refine ⟨s * c, ?_⟩
    change (b (s * c / c, t₁)).1 = x
    rw [mul_div_assoc, div_self hc, mul_one, hs]

end IsBandOver

/-- The image of the strip under a continuous map of period `1` in the first variable is
compact. -/
theorem isCompact_image_strip {X : Type*} [TopologicalSpace X] {b : ℝ × ℝ → X}
    (hbc : Continuous b) (hper : ∀ s t, b (s + 1, t) = b (s, t)) :
    IsCompact (b '' {q | |q.2| ≤ 1}) := by
  have himg : b '' {q | |q.2| ≤ 1} = b '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
    apply Subset.antisymm
    · rintro _ ⟨q, hq, rfl⟩
      refine ⟨(q.1 + (-⌊q.1⌋ : ℤ), q.2), ⟨⟨?_, ?_⟩, abs_le.1 hq⟩,
        Punctured.apply_add_intCast hper _ _ _⟩
      · have := Int.floor_le q.1
        push_cast
        linarith
      · have := Int.lt_floor_add_one q.1
        push_cast
        linarith
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨q, abs_le.2 hq.2, rfl⟩
  rw [himg]
  exact (isCompact_Icc.prod isCompact_Icc).image hbc

/-- **Every band of a family sweeping out `C × [-1, 1]` is a union of vertical segments**: it
is a band over the set of the first coordinates of its points. -/
theorem IsBandFamily.isBandOver [T2Space F] {C : Set F} {n : ℕ} {b : Fin n → ℝ × ℝ → F × ℝ}
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b) (hC : C ×ˢ Icc (-1 : ℝ) 1 = bandSet b) (i : Fin n) :
    IsBandOver I (Prod.fst '' (b i '' {q | |q.2| ≤ 1})) (b i) := by
  obtain ⟨hsm, hper, hder, hinj, -⟩ := hb
  refine ⟨hsm i, hper i, hder i, fun s t s' t' ht ht' h => (hinj i i s t s' t' ht ht' h).2,
    Subset.antisymm ?_ ?_⟩
  · rintro ⟨x, z⟩ ⟨⟨_, ⟨q₀, hq₀, rfl⟩, hx⟩, hz⟩
    simp only at hx hz
    -- the vertical segment through the point lies in the union of the bands
    have hclosed : ∀ j, IsClosed (b j '' {q | |q.2| ≤ 1}) := fun j =>
      (isCompact_image_strip (hsm j).continuous (hper j)).isClosed
    have hclosed' : IsClosed (⋃ j ∈ {j | j ≠ i}, b j '' {q | |q.2| ≤ 1}) :=
      (toFinite _).isClosed_biUnion fun j _ => hclosed j
    have hmem₀ : b i q₀ ∈ C ×ˢ Icc (-1 : ℝ) 1 := by
      rw [hC]
      exact ⟨i, q₀.1, q₀.2, hq₀, rfl⟩
    have hseg : IsPreconnected ((fun z : ℝ => (x, z)) '' Icc (-1 : ℝ) 1) :=
      isPreconnected_Icc.image _ (by fun_prop : Continuous fun z : ℝ => (x, z)).continuousOn
    have hcover : (fun z : ℝ => (x, z)) '' Icc (-1 : ℝ) 1 ⊆
        b i '' {q | |q.2| ≤ 1} ∪ ⋃ j ∈ {j | j ≠ i}, b j '' {q | |q.2| ≤ 1} := by
      rintro _ ⟨z', hz', rfl⟩
      have h1 : (x, z') ∈ bandSet b := by
        rw [← hC]
        exact ⟨by rw [← hx]; exact hmem₀.1, hz'⟩
      obtain ⟨j, s, t, ht, hj⟩ := h1
      by_cases hji : j = i
      · subst hji
        exact Or.inl ⟨(s, t), ht, hj⟩
      · exact Or.inr (mem_biUnion hji ⟨(s, t), ht, hj⟩)
    by_contra hcon
    have hne : ((fun z : ℝ => (x, z)) '' Icc (-1 : ℝ) 1 ∩
        ⋃ j ∈ {j | j ≠ i}, b j '' {q | |q.2| ≤ 1}).Nonempty := by
      rcases hcover ⟨z, hz, rfl⟩ with h | h
      · exact absurd h hcon
      · exact ⟨_, ⟨z, hz, rfl⟩, h⟩
    obtain ⟨y, -, ⟨q, hq, rfl⟩, hy⟩ := (isPreconnected_closed_iff.1 hseg) _ _ (hclosed i)
      hclosed' hcover ⟨b i q₀, ⟨(b i q₀).2, hmem₀.2, by rw [← hx]⟩, ⟨q₀, hq₀, rfl⟩⟩ hne
    obtain ⟨j, hj, q', hq', hqq⟩ := mem_iUnion₂.1 hy
    exact hj (hinj j i q'.1 q'.2 q.1 q.2 hq' hq hqq).1
  · rintro _ ⟨q, hq, rfl⟩
    have h1 : b i q ∈ C ×ˢ Icc (-1 : ℝ) 1 := by
      rw [hC]
      exact ⟨i, q.1, q.2, hq, rfl⟩
    exact ⟨⟨b i q, ⟨q, hq, rfl⟩, rfl⟩, h1.2⟩

/-- **A set whose vertical band is a framed link is a union of disjoint smooth closed
curves.**  If `C × [-1, 1]` is swept out by a family of `n` bands of the thickened surface,
then for every `c ≠ 0` the set `C` is the union of the images of `n` smooth closed curves of
period `c`, with nowhere vanishing velocities, injective modulo `c`, and with pairwise disjoint
images.  Nothing is assumed about the subset `C`. -/
theorem exists_curves_of_prod_Icc_eq_bandSet [T2Space F] [IsManifold I ∞ F] {C : Set F} {n : ℕ}
    {b : Fin n → ℝ × ℝ → F × ℝ} (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b)
    (hC : C ×ˢ Icc (-1 : ℝ) 1 = bandSet b) {c : ℝ} (hc : c ≠ 0) :
    ∃ γ : Fin n → ℝ → F, (∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i)) ∧
      (∀ i, Function.Periodic (γ i) c) ∧ (∀ i t, mfderiv 𝓘(ℝ, ℝ) I (γ i) t ≠ 0) ∧
      (∀ i j s t, γ i s = γ j t → i = j ∧ ∃ k : ℤ, t = s + k * c) ∧ C = ⋃ i, range (γ i) := by
  have hover := fun i => IsBandFamily.isBandOver hb hC i
  choose γ hsm hper hd hinj hr using fun i => (hover i).exists_curve hc
  have hzero : ∀ i x, x ∈ range (γ i) → (x, (0 : ℝ)) ∈ b i '' {q | |q.2| ≤ 1} := by
    intro i x hx
    rw [hr i] at hx
    rw [← (hover i).image_eq]
    exact ⟨hx, by norm_num, by norm_num⟩
  refine ⟨γ, hsm, hper, hd, fun i j s t hst => ?_, ?_⟩
  · obtain ⟨q, hq, hbq⟩ := hzero i _ (mem_range_self s)
    obtain ⟨q', hq', hbq'⟩ := hzero j _ (mem_range_self t)
    have hij : i = j := (hb.2.2.2.1 i j q.1 q.2 q'.1 q'.2 hq hq'
      (hbq.trans (by rw [hbq', hst]))).1
    subst hij
    exact ⟨rfl, hinj i s t hst⟩
  · apply Subset.antisymm
    · intro x hx
      have h1 : (x, (0 : ℝ)) ∈ bandSet b := by
        rw [← hC]
        exact ⟨hx, by norm_num, by norm_num⟩
      obtain ⟨i, s, t, ht, hi⟩ := h1
      refine mem_iUnion.2 ⟨i, ?_⟩
      rw [hr i]
      exact ⟨b i (s, t), ⟨(s, t), ht, rfl⟩, by rw [hi]⟩
    · intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      obtain ⟨q, hq, hbq⟩ := hzero i x hi
      have h1 : b i q ∈ C ×ˢ Icc (-1 : ℝ) 1 := by
        rw [hC]
        exact ⟨i, q.1, q.2, hq, rfl⟩
      rw [hbq] at h1
      exact h1.1

/-- **A set whose vertical band is a framed link is a union of disjoint loops.**  If
`C × [-1, 1]` is swept out by a family of `n` bands of the thickened surface, then `C` is the
union of the images of `n` loops with pairwise disjoint images. -/
theorem exists_isLoop_of_prod_Icc_eq_bandSet [T2Space F] [IsManifold I ∞ F] {n : ℕ}
    {b : Fin n → ℝ × ℝ → F × ℝ} (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b) {C : Set F}
    (hC : C ×ˢ Set.Icc (-1 : ℝ) 1 = bandSet b) :
    ∃ γ : Fin n → ℝ → F, (∀ i, KCF.IsLoop I (γ i)) ∧
      Pairwise (Function.onFun Disjoint fun i => Set.range (γ i)) ∧
      C = ⋃ i, Set.range (γ i) := by
  obtain ⟨γ, hsm, hper, hd, hinj, hr⟩ :=
    exists_curves_of_prod_Icc_eq_bandSet hb hC (one_ne_zero (α := ℝ))
  refine ⟨γ, fun i => ⟨hsm i, hper i, hd i, fun t t' h => ?_, fun t => ?_⟩, fun i j hij => ?_,
    hr⟩
  · obtain ⟨k, hk⟩ := (hinj i i t t' h).2
    exact ⟨k, by rw [hk, mul_one]⟩
  · exact isInteriorPoint_of_prod_Icc_eq_bandSet hb hC
      (hr ▸ mem_iUnion.2 ⟨i, mem_range_self t⟩)
  · change Disjoint (range (γ i)) (range (γ j))
    rw [Set.disjoint_left]
    rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
    exact hij (hinj j i t s ht).1.symm

/-- **A set whose vertical band is a framed link is a link.**  If `C × [-1, 1]` is swept out by
a family of `n` bands of the thickened surface, then `C` is the union of the components of a
link of the surface with `n` components. -/
theorem exists_link_carrier_eq_of_prod_Icc_eq_bandSet [T2Space F] [IsManifold I ∞ F]
    {C : Set F} {n : ℕ} {b : Fin n → ℝ × ℝ → F × ℝ} (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b)
    (hC : C ×ˢ Icc (-1 : ℝ) 1 = bandSet b) : ∃ K : Knot.Link I F n, K.carrier = C := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  obtain ⟨γ, hsm, hper, hd, hinj, hr⟩ := exists_curves_of_prod_Icc_eq_bandSet hb hC hpi
  refine ⟨⟨γ, hsm, hper, hd, fun i j s t hst => ⟨(hinj i j s t hst).1, ?_⟩⟩, hr.symm⟩
  obtain ⟨k, hk⟩ := (hinj i j s t hst).2
  exact ⟨-k, by rw [hk]; push_cast; ring⟩

variable [FiniteDimensional ℝ E] [T2Space F] [IsManifold I ∞ F] (o : Manifold.Orientation I F)
  (R : Type*) [CommRing R] (A : Rˣ) (C : Set F)

/-- **The class of an arbitrary subset of a surface.**  The class `Skein.curveClass o R A C` of
a subset `C` of the surface is the unit of the skein algebra unless the inward copy of `C` is
the union of the images of finitely many loops with pairwise disjoint images. -/
theorem curveClass_eq_one_or_exists_isLoop :
    curveClass o R A C = 1 ∨ ∃ (n : ℕ) (γ : Fin n → ℝ → F), (∀ i, KCF.IsLoop I (γ i)) ∧
      Pairwise (Function.onFun Disjoint fun i => Set.range (γ i)) ∧
      inwardCopy I C = ⋃ i, Set.range (γ i) := by
  by_cases h : ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → F × ℝ),
      IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b ∧ inwardCopy I C ×ˢ Icc (-1 : ℝ) 1 = bandSet b
  · obtain ⟨n, b, hb, hC⟩ := h
    exact Or.inr ⟨n, exists_isLoop_of_prod_Icc_eq_bandSet hb hC⟩
  · left
    unfold curveClass FramedLink.ofSet
    rw [dif_neg h]
    rfl

/-- The class `Skein.curveClass o R A C` of a subset `C` of the surface is the unit of the
skein algebra unless the inward copy of `C` is the union of the components of a link of the
surface. -/
theorem curveClass_eq_one_or_exists_link :
    curveClass o R A C = 1 ∨ ∃ (n : ℕ) (K : Knot.Link I F n), K.carrier = inwardCopy I C := by
  by_cases h : ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → F × ℝ),
      IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b ∧ inwardCopy I C ×ˢ Icc (-1 : ℝ) 1 = bandSet b
  · obtain ⟨n, b, hb, hC⟩ := h
    exact Or.inr ⟨n, exists_link_carrier_eq_of_prod_Icc_eq_bandSet hb hC⟩
  · left
    unfold curveClass FramedLink.ofSet
    rw [dif_neg h]
    rfl

end Skein


