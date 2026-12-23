/-
A peripheral loop of the punctured torus whose vertical band is a framed link is a smooth
simple closed curve.
-/
import Canon.Lemmas.Skein.Punctured.Cover
import Canon.Lemmas.Skein.Punctured.PeripheralCalc
import Canon.Lemmas.Skein.Punctured.PeripheralSep
import Canon.Surface.Peripheral
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Vertical bands over a peripheral loop

Let `C` be a peripheral loop of the once-punctured torus `F` such that `C × [-1, 1]` is a framed
link of `F × ℝ`.  The loop is connected, so the link is one band `b = (P, h)`, an embedded
annulus which is the union of the vertical segments over the points of `C`.  This file shows
that the two boundary circles of the annulus are `C × {1}` and `C × {-1}`, so that `C` is the
image of the smooth simple closed curve `s ↦ P (s, t₁)`:

* no interior point of the annulus lies at the height `±1`: the height would have a local
  extremum there, while the vertical segment through the point shows that the differential of
  the band is not injective;
* at a boundary point of the annulus at a height strictly between `-1` and `1` the boundary
  circle would be vertical, so nearby it would be a vertical segment, which is impossible for a
  band over a topological circle.

## Main results

* `Skein.Punctured.exists_isBandOver`: the framed link over a peripheral loop is one band.
* `Skein.Punctured.IsBandOver.exists_top`: one of the boundary circles of the band is
  `C × {1}`.
* `Skein.Punctured.exists_smooth_circle`: the loop is a smooth simple closed curve.
-/

open scoped Manifold ContDiff
open Set Topology

noncomputable section

namespace Skein.Punctured

/-! ### Charts -/

section Chart

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The differential of a map from a normed space to a manifold is the derivative of the map
read in the chart at the image point. -/
theorem hasFDerivAt_extChartAt_comp {f : E' → M} {x₀ : E'}
    (hf : MDifferentiableAt 𝓘(ℝ, E') I f x₀) :
    HasFDerivAt (fun x => extChartAt I (f x₀) (f x)) (mfderiv 𝓘(ℝ, E') I f x₀) x₀ := by
  have h := hf.hasMFDerivAt.2
  have h2 : writtenInExtChartAt 𝓘(ℝ, E') I x₀ f = fun x => extChartAt I (f x₀) (f x) := by
    funext x
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, Function.comp_def, id]
  rw [h2] at h
  have h3 : (extChartAt 𝓘(ℝ, E') x₀) x₀ = x₀ := by
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id]
  rw [h3] at h
  exact h.hasFDerivAt (by simp)

end Chart

/-! ### Bands over a subset of the punctured torus -/

/-- The map `b` is a **band over** the subset `C` of the punctured torus: it is smooth, has
the period `1` in the first variable, is an immersion on the strip `ℝ × [-1, 1]` and injective
there modulo the period, and the image of the strip is `C × [-1, 1]`. -/
structure IsBandOver (C : Set Surface.puncturedTorus)
    (b : ℝ × ℝ → Surface.puncturedTorus × ℝ) : Prop where
  /-- The band is smooth. -/
  contMDiff : ContMDiff 𝓘(ℝ, ℝ × ℝ) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞ b
  /-- The band has the period `1` in the first variable. -/
  periodic : ∀ s t, b (s + 1, t) = b (s, t)
  /-- The band is an immersion on the strip. -/
  injective_mfderiv : ∀ s t, |t| ≤ 1 → Function.Injective
    (mfderiv 𝓘(ℝ, ℝ × ℝ) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) b (s, t))
  /-- The band is injective on the strip modulo the period. -/
  eq_imp : ∀ s t s' t', |t| ≤ 1 → |t'| ≤ 1 → b (s, t) = b (s', t') →
    t = t' ∧ ∃ k : ℤ, s' = s + k
  /-- The image of the strip is the product of `C` and the interval of heights. -/
  image_eq : C ×ˢ Icc (-1 : ℝ) 1 = b '' {q | |q.2| ≤ 1}

/-- The unit circle of the punctured closed disc is connected. -/
theorem isConnected_unitCircle :
    IsConnected {z : ↥(Metric.closedBall (0 : ℂ) 1 \ {0}) | ‖(z : ℂ)‖ = 1} := by
  have hmem : ∀ θ : ℝ, (Circle.exp θ : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 \ {0} := fun θ => by
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff, Circle.norm_coe]
    · rw [mem_singleton_iff]
      exact Circle.coe_ne_zero _
  have hrange : {z : ↥(Metric.closedBall (0 : ℂ) 1 \ {0}) | ‖(z : ℂ)‖ = 1} =
      range fun θ : ℝ => (⟨Circle.exp θ, hmem θ⟩ : ↥(Metric.closedBall (0 : ℂ) 1 \ {0})) := by
    ext z
    constructor
    · intro hz
      obtain ⟨θ, hθ⟩ := Circle.exp_surjective ⟨(z : ℂ), mem_sphere_zero_iff_norm.2 hz⟩
      exact ⟨θ, Subtype.ext (congrArg Subtype.val hθ :)⟩
    · rintro ⟨θ, rfl⟩
      exact Circle.norm_coe _
  rw [hrange]
  exact isConnected_range (Continuous.subtype_mk
    (continuous_subtype_val.comp Circle.exp.continuous) _)

/-- **The framed link over a peripheral loop is one band.**  If `C` is a peripheral loop of the
punctured torus and `C × [-1, 1]` is swept out by a family of bands, then it is swept out by one
of them. -/
theorem exists_isBandOver {C : Set Surface.puncturedTorus} (hC : Surface.IsPeripheralLoop C)
    (hb : ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → Surface.puncturedTorus × ℝ),
      IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) b ∧ C ×ˢ Icc (-1 : ℝ) 1 = bandSet b) :
    ∃ b, IsBandOver C b := by
  obtain ⟨f, hf, hfC⟩ := hC
  obtain ⟨n, bs, ⟨hsm, hper, hder, hinj, -⟩, hset⟩ := hb
  -- the product of the loop and the interval is connected
  have hCconn : IsConnected C := by
    rw [← hfC]
    exact isConnected_unitCircle.image f hf.continuous.continuousOn
  have hconn : IsPreconnected (C ×ˢ Icc (-1 : ℝ) 1) :=
    (hCconn.isPreconnected.prod isPreconnected_Icc)
  -- the images of the strips are compact
  have himg : ∀ i, bs i '' {q | |q.2| ≤ 1} = bs i '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
    intro i
    apply Subset.antisymm
    · rintro _ ⟨q, hq, rfl⟩
      refine ⟨(q.1 + (-⌊q.1⌋ : ℤ), q.2), ⟨⟨?_, ?_⟩, abs_le.1 hq⟩,
        apply_add_intCast (hper i) _ _ _⟩
      · have := Int.floor_le q.1
        push_cast
        linarith
      · have := Int.lt_floor_add_one q.1
        push_cast
        linarith
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨q, abs_le.2 hq.2, rfl⟩
  have hclosed : ∀ i, IsClosed (bs i '' {q | |q.2| ≤ 1}) := fun i => by
    rw [himg i]
    exact ((isCompact_Icc.prod isCompact_Icc).image (hsm i).continuous).isClosed
  -- one band meets the product
  obtain ⟨x₀, hx₀⟩ := hCconn.nonempty
  have hp₀ : (x₀, (0 : ℝ)) ∈ bandSet bs := by
    rw [← hset]
    exact ⟨hx₀, by simp⟩
  obtain ⟨i₀, s₀, t₀, ht₀, hb₀⟩ := hp₀
  have hcover : C ×ˢ Icc (-1 : ℝ) 1 ⊆
      bs i₀ '' {q | |q.2| ≤ 1} ∪ ⋃ i ∈ {i | i ≠ i₀}, bs i '' {q | |q.2| ≤ 1} := by
    rw [hset]
    rintro x ⟨i, s, t, ht, rfl⟩
    by_cases hi : i = i₀
    · subst hi
      exact Or.inl ⟨(s, t), ht, rfl⟩
    · exact Or.inr (mem_biUnion hi ⟨(s, t), ht, rfl⟩)
  have hclosed' : IsClosed (⋃ i ∈ {i | i ≠ i₀}, bs i '' {q | |q.2| ≤ 1}) :=
    (toFinite _).isClosed_biUnion fun i _ => hclosed i
  have hdisj : C ×ˢ Icc (-1 : ℝ) 1 ∩ ⋃ i ∈ {i | i ≠ i₀}, bs i '' {q | |q.2| ≤ 1} = ∅ := by
    by_contra hne
    obtain ⟨y, -, ⟨q, hq, rfl⟩, hy⟩ := (isPreconnected_closed_iff.1 hconn) _ _ (hclosed i₀) hclosed'
      hcover ⟨_, by rw [hset]; exact ⟨i₀, s₀, t₀, ht₀, rfl⟩, ⟨(s₀, t₀), ht₀, rfl⟩⟩
      (nonempty_iff_ne_empty.2 hne)
    obtain ⟨i, hi, q', hq', hqq⟩ := mem_iUnion₂.1 hy
    exact hi (hinj i i₀ q'.1 q'.2 q.1 q.2 hq' hq hqq).1
  refine ⟨bs i₀, hsm i₀, hper i₀, hder i₀, fun s t s' t' ht ht' h =>
    (hinj i₀ i₀ s t s' t' ht ht' h).2, Subset.antisymm (fun y hy => ?_) ?_⟩
  · rcases hcover hy with h | h
    · exact h
    · have hmem : y ∈ C ×ˢ Icc (-1 : ℝ) 1 ∩ ⋃ i ∈ {i | i ≠ i₀}, bs i '' {q | |q.2| ≤ 1} :=
        ⟨hy, h⟩
      rw [hdisj] at hmem
      exact absurd hmem (notMem_empty y)
  · rintro _ ⟨q, hq, rfl⟩
    rw [hset]
    exact ⟨i₀, q.1, q.2, hq, rfl⟩

namespace IsBandOver

variable {C : Set Surface.puncturedTorus} {b : ℝ × ℝ → Surface.puncturedTorus × ℝ}

/-- The points of a band over `C` lie over `C`, at heights between `-1` and `1`. -/
theorem mem_prod (hb : IsBandOver C b) {q : ℝ × ℝ} (hq : |q.2| ≤ 1) :
    b q ∈ C ×ˢ Icc (-1 : ℝ) 1 := by
  rw [hb.image_eq]
  exact ⟨q, hq, rfl⟩

/-- The heights of the points of a band are at most `1` in absolute value. -/
theorem abs_snd_le (hb : IsBandOver C b) {q : ℝ × ℝ} (hq : |q.2| ≤ 1) : |(b q).2| ≤ 1 :=
  abs_le.2 (hb.mem_prod hq).2

/-- **The vertical segment through a point of a band.**  The points at nearby heights on the
vertical through the image of `q₀` are the images of points of the strip near `q₀`. -/
theorem exists_near (hb : IsBandOver C b) {q₀ : ℝ × ℝ} (hq₀ : |q₀.2| ≤ 1) {r : ℝ}
    (hr : 0 < r) :
    ∃ δ > 0, ∀ z ∈ Icc (-1 : ℝ) 1, |z - (b q₀).2| < δ →
      ∃ q : ℝ × ℝ, |q.2| ≤ 1 ∧ dist q q₀ < r ∧ b q = ((b q₀).1, z) := by
  obtain ⟨O, hO, hbO, hOr⟩ := exists_isOpen_forall_dist_lt hb.contMDiff.continuous hb.periodic
    hb.eq_imp hq₀ hr
  have hcont : Continuous fun z : ℝ => ((b q₀).1, z) := by fun_prop
  obtain ⟨δ, hδ, hδO⟩ := Metric.isOpen_iff.1 (hO.preimage hcont) (b q₀).2 hbO
  refine ⟨δ, hδ, fun z hz hzδ => ?_⟩
  have hmem : ((b q₀).1, z) ∈ C ×ˢ Icc (-1 : ℝ) 1 := ⟨(hb.mem_prod hq₀).1, hz⟩
  rw [hb.image_eq] at hmem
  obtain ⟨q', hq', hbq'⟩ := hmem
  obtain ⟨k, hk⟩ := hOr q' hq' (by
    rw [hbq']
    exact hδO (by rwa [Metric.mem_ball, Real.dist_eq]))
  exact ⟨(q'.1 + k, q'.2), hq', hk, by rw [apply_add_intCast hb.periodic, hbq']⟩

/-- **A band in a chart.**  At a point `q₀` of the strip, the first coordinate of the band read
in the chart at its value and the second coordinate are differentiable, and their derivatives
have no common nonzero kernel vector. -/
theorem exists_hasFDerivAt (hb : IsBandOver C b) {q₀ : ℝ × ℝ} (hq₀ : |q₀.2| ≤ 1) :
    ∃ (f' : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
      (g' : ℝ × ℝ →L[ℝ] ℝ),
      HasFDerivAt (fun q => extChartAt ((𝓡 1).prod (𝓡 1)) (b q₀).1 (b q).1) f' q₀ ∧
      HasFDerivAt (fun q => (b q).2) g' q₀ ∧ ∀ u, f' u = 0 → g' u = 0 → u = 0 := by
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) b q₀ :=
    hb.contMDiff.mdifferentiableAt (by simp)
  have h := hasFDerivAt_extChartAt_comp hmd
  have h2 : (fun q => extChartAt (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (b q₀) (b q)) =
      fun q => (extChartAt ((𝓡 1).prod (𝓡 1)) (b q₀).1 (b q).1, (b q).2) := by
    funext q
    simp only [extChartAt_prod, PartialEquiv.prod_coe, extChartAt_model_space_eq_id,
      PartialEquiv.refl_coe, id]
  rw [h2] at h
  obtain ⟨D, hD⟩ : ∃ D : ℝ × ℝ →L[ℝ]
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × ℝ,
      D = mfderiv 𝓘(ℝ, ℝ × ℝ) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) b q₀ := ⟨_, rfl⟩
  have hDinj : Function.Injective D := by
    rw [hD]
    exact hb.injective_mfderiv q₀.1 q₀.2 hq₀
  have h' : HasFDerivAt
      (fun q => (extChartAt ((𝓡 1).prod (𝓡 1)) (b q₀).1 (b q).1, (b q).2)) D q₀ := by
    rw [hD]
    exact h
  refine ⟨(ContinuousLinearMap.fst ℝ _ _).comp D, (ContinuousLinearMap.snd ℝ _ _).comp D,
    h'.fst, h'.snd, fun u h1 h2 => ?_⟩
  apply hDinj
  rw [map_zero]
  exact Prod.ext h1 h2

/-- The differential of a horizontal curve `s ↦ P (s, t)` of a band, from the derivative of the
band in the chart. -/
theorem mfderiv_fst_apply (hb : IsBandOver C b) (s₀ t : ℝ)
    {f' : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)}
    (hf : HasFDerivAt (fun q => extChartAt ((𝓡 1).prod (𝓡 1)) (b (s₀, t)).1 (b q).1) f'
      (s₀, t)) (a : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (fun s => (b (s, t)).1) s₀ a = a • f' (1, 0) := by
  have hsm : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞ fun s : ℝ => (b (s, t)).1 :=
    contMDiff_fst.comp (hb.contMDiff.comp (contDiff_id.prodMk contDiff_const).contMDiff)
  obtain ⟨D, hD⟩ : ∃ D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
      D = mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (fun s => (b (s, t)).1) s₀ := ⟨_, rfl⟩
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (fun s : ℝ => (b (s, t)).1) s₀ :=
    hsm.mdifferentiableAt (by simp)
  have h0 := hasFDerivAt_extChartAt_comp hmd
  have h1 : HasFDerivAt
      (fun s : ℝ => extChartAt ((𝓡 1).prod (𝓡 1)) (b (s₀, t)).1 (b (s, t)).1) D s₀ := by
    rw [hD]
    exact h0
  have h2 : HasFDerivAt ((fun q : ℝ × ℝ => extChartAt ((𝓡 1).prod (𝓡 1)) (b (s₀, t)).1 (b q).1) ∘
      fun s : ℝ => (s, t)) (f'.comp (ContinuousLinearMap.inl ℝ ℝ ℝ)) s₀ :=
    HasFDerivAt.comp s₀ hf (hasFDerivAt_prodMk_left (𝕜 := ℝ) s₀ t)
  have h3 : D = f'.comp (ContinuousLinearMap.inl ℝ ℝ ℝ) := h1.unique h2
  have h4 : D a = a • f' (1, 0) := by
    rw [h3, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, ← map_smul]
    congr 1
    ext <;> simp
  rw [← hD]
  exact h4

/-- **No interior point of a band lies at the extreme heights.** -/
theorem abs_snd_lt_one (hb : IsBandOver C b) {q₀ : ℝ × ℝ} (hq₀ : |q₀.2| < 1) :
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
    show (b q₀).2 * (b q).2 ≤ (b q₀).2 * (b q₀).2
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
  have hfreq : ∃ᶠ q in 𝓝[≠] q₀, extChartAt ((𝓡 1).prod (𝓡 1)) (b q₀).1 (b q).1 =
      extChartAt ((𝓡 1).prod (𝓡 1)) (b q₀).1 (b q₀).1 := by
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
  obtain ⟨u, hu, hfu⟩ := exists_ker_of_frequently_eq hf hfreq
  exact hu (hinj u hfu (by rw [hg0, zero_apply]))

/-- **A boundary circle of a band is vertical where it is not at an extreme height.**  At a
point of a boundary line of the strip whose image lies at a height strictly between `-1` and
`1`, the first coordinate of the band is stationary along the boundary line, and the height is
not. -/
theorem not_injective_mfderiv_fst (hb : IsBandOver C b) {s₀ t₁ : ℝ} (ht₁ : |t₁| = 1)
    (hz : |(b (s₀, t₁)).2| < 1) :
    ¬ Function.Injective
        (mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (fun s => (b (s, t₁)).1) s₀) ∧
      deriv (fun s => (b (s, t₁)).2) s₀ ≠ 0 := by
  have hq₀ : |((s₀, t₁) : ℝ × ℝ).2| ≤ 1 := ht₁.le
  obtain ⟨f', g', hf, hg, hinj⟩ := hb.exists_hasFDerivAt hq₀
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
      extChartAt ((𝓡 1).prod (𝓡 1)) (b (s₀, t₁)).1 (b q).1 =
        extChartAt ((𝓡 1).prod (𝓡 1)) (b (s₀, t₁)).1 (b (s₀, t₁)).1 ∧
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
      extChartAt ((𝓡 1).prod (𝓡 1)) (b (s₀, t₁)).1 (b q).1 =
        extChartAt ((𝓡 1).prod (𝓡 1)) (b (s₀, t₁)).1 (b (s₀, t₁)).1 ∧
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
  obtain ⟨u, hfu, hgu, hℓu⟩ := exists_ker_of_frequently_eq_of_le hf hg hinj
    (t₁ • ContinuousLinearMap.snd ℝ ℝ ℝ) hpos hneg
  -- the kernel vector is horizontal
  have hu2 : u.2 = 0 := by
    simp only [smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul] at hℓu
    exact (mul_eq_zero.1 hℓu).resolve_left ht₁0
  have hu : u = u.1 • ((1 : ℝ), (0 : ℝ)) := by
    ext
    · simp
    · simp [hu2]
  have hg1 : u.1 * g' (1, 0) = 1 := by
    rw [← smul_eq_mul, ← map_smul, ← hu]
    exact hgu
  have hu1 : u.1 ≠ 0 := left_ne_zero_of_mul_eq_one hg1
  have hf1 : f' (1, 0) = 0 := by
    have h1 : u.1 • f' (1, 0) = 0 := by
      rw [← map_smul, ← hu]
      exact hfu
    exact (smul_eq_zero.1 h1).resolve_left hu1
  constructor
  · intro hinj'
    have h1 := hb.mfderiv_fst_apply s₀ t₁ hf (1 : ℝ)
    have h2 := hb.mfderiv_fst_apply s₀ t₁ hf (0 : ℝ)
    rw [hf1, smul_zero] at h1 h2
    exact (one_ne_zero : (1 : ℝ) ≠ 0) (hinj' (h1.trans h2.symm))
  · have hline : HasDerivAt (fun s : ℝ => (s, t₁)) ((1 : ℝ), (0 : ℝ)) s₀ :=
      HasDerivAt.prodMk (hasDerivAt_id s₀) (hasDerivAt_const s₀ t₁)
    have h1 : HasDerivAt ((fun q : ℝ × ℝ => (b q).2) ∘ fun s : ℝ => (s, t₁)) (g' (1, 0)) s₀ :=
      HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, t₁)) s₀ hg hline
    have h2 : deriv (fun s : ℝ => (b (s, t₁)).2) s₀ = g' (1, 0) := h1.deriv
    rw [h2]
    exact right_ne_zero_of_mul_eq_one hg1

/-- **A level circle of a band is an immersed curve of the surface.**  If the height is
constant on a horizontal line `t = t₁` of the strip, then the first coordinate of the band
along this line has injective differential. -/
theorem injective_mfderiv_fst (hb : IsBandOver C b) {t₁ : ℝ} (ht₁ : |t₁| ≤ 1) {z : ℝ}
    (hconst : ∀ s, (b (s, t₁)).2 = z) (s₀ : ℝ) :
    Function.Injective
      (mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (fun s => (b (s, t₁)).1) s₀) := by
  have hq₀ : |((s₀, t₁) : ℝ × ℝ).2| ≤ 1 := ht₁
  obtain ⟨f', g', hf, hg, hinj⟩ := hb.exists_hasFDerivAt hq₀
  have hline : HasDerivAt (fun s : ℝ => (s, t₁)) ((1 : ℝ), (0 : ℝ)) s₀ :=
    HasDerivAt.prodMk (hasDerivAt_id s₀) (hasDerivAt_const s₀ t₁)
  have h1 : HasDerivAt ((fun q : ℝ × ℝ => (b q).2) ∘ fun s : ℝ => (s, t₁)) (g' (1, 0)) s₀ :=
    HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, t₁)) s₀ hg hline
  have h2 : ((fun q : ℝ × ℝ => (b q).2) ∘ fun s : ℝ => (s, t₁)) = fun _ => z := funext hconst
  rw [h2] at h1
  have hg1 : g' (1, 0) = 0 := h1.unique (hasDerivAt_const s₀ z)
  have hf1 : f' (1, 0) ≠ 0 := fun h => by
    have h3 := hinj (1, 0) h hg1
    exact one_ne_zero (congrArg Prod.fst h3)
  intro a a' haa
  rw [hb.mfderiv_fst_apply s₀ t₁ hf a, hb.mfderiv_fst_apply s₀ t₁ hf a'] at haa
  exact smul_left_injective ℝ hf1 haa

/-- **The boundary circles of a band over a peripheral loop lie at the extreme heights.** -/
theorem abs_snd_eq_one (hb : IsBandOver C b) (hC : Surface.IsPeripheralLoop C) {t₁ : ℝ}
    (ht₁ : |t₁| = 1) (s₀ : ℝ) : |(b (s₀, t₁)).2| = 1 := by
  by_contra hcon
  have hz : |(b (s₀, t₁)).2| < 1 :=
    lt_of_le_of_ne (hb.abs_snd_le (q := (s₀, t₁)) ht₁.le) hcon
  obtain ⟨f, hf, hfC⟩ := hC
  have hline : ContMDiff 𝓘(ℝ, ℝ) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞ fun s : ℝ => b (s, t₁) :=
    hb.contMDiff.comp (contDiff_id.prodMk contDiff_const).contMDiff
  -- the boundary curve and its lift to the plane
  have hsm : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞ fun s : ℝ => (b (s, t₁)).1 :=
    contMDiff_fst.comp hline
  obtain ⟨c, w, hc, hoff, hproj, -⟩ := exists_lift hsm fun s => by rw [hb.periodic]
  have hfun : (fun s => proj (c s)) = fun s => (b (s, t₁)).1 := funext hproj
  -- the height along the boundary line
  have hγ : ContDiff ℝ ∞ fun s : ℝ => (b (s, t₁)).2 := (contMDiff_snd.comp hline).contDiff
  -- near `s₀` the boundary curve stays off the extreme heights
  obtain ⟨η, hη, hηz⟩ : ∃ η > 0, ∀ s, |s - s₀| < η → |(b (s, t₁)).2| < 1 := by
    have hopen : IsOpen {s : ℝ | |(b (s, t₁)).2| < 1} :=
      isOpen_lt (continuous_abs.comp hγ.continuous) continuous_const
    obtain ⟨η, hη, hsub⟩ := Metric.isOpen_iff.1 hopen s₀ hz
    exact ⟨η, hη, fun s hs => hsub (by rwa [Metric.mem_ball, Real.dist_eq])⟩
  -- so its lift is constant there
  have hderiv : ∀ s ∈ Metric.ball s₀ η, deriv c s = 0 := fun s hs => by
    by_contra hne
    have h1 := (injective_mfderiv_proj_comp_iff hc hoff s).2 hne
    rw [hfun] at h1
    rw [Metric.mem_ball, Real.dist_eq] at hs
    exact (hb.not_injective_mfderiv_fst ht₁ (hηz s hs)).1 h1
  have hconst : ∀ s, |s - s₀| < η → (b (s, t₁)).1 = (b (s₀, t₁)).1 := fun s hs => by
    have h1 := (convex_ball s₀ η).norm_image_sub_le_of_norm_deriv_le (f := c) (C := 0)
      (fun x _ => hc.differentiable (by simp) x)
      (fun x hx => by rw [hderiv x hx, norm_zero]) (Metric.mem_ball_self hη)
      (by rwa [Metric.mem_ball, Real.dist_eq])
    rw [zero_mul] at h1
    have h2 : c s = c s₀ := sub_eq_zero.1 (norm_le_zero_iff.1 h1)
    rw [← hproj s, ← hproj s₀, h2]
  -- while the height takes all values near its value at `s₀`
  obtain ⟨ε, hε, hsurj⟩ : ∃ ε > 0, ∀ z, |z - (b (s₀, t₁)).2| < ε →
      ∃ s, |s - s₀| < η ∧ (b (s, t₁)).2 = z := by
    have hstrict : HasStrictDerivAt (fun s : ℝ => (b (s, t₁)).2)
        (deriv (fun s : ℝ => (b (s, t₁)).2) s₀) s₀ :=
      hγ.contDiffAt.hasStrictDerivAt (by simp)
    have hmap := hstrict.map_nhds_eq (hb.not_injective_mfderiv_fst ht₁ hz).2
    have hball : (fun s : ℝ => (b (s, t₁)).2) '' Metric.ball s₀ η ∈ 𝓝 ((b (s₀, t₁)).2) := by
      rw [← hmap]
      exact Filter.image_mem_map (Metric.ball_mem_nhds s₀ hη)
    obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.1 hball
    refine ⟨ε, hε, fun z hz => ?_⟩
    obtain ⟨s, hs, hsz⟩ := hεsub (by rwa [Metric.mem_ball, Real.dist_eq])
    exact ⟨s, by rwa [Metric.mem_ball, Real.dist_eq] at hs, hsz⟩
  exact false_of_vertical_boundary hf.isEmbedding hfC hb.contMDiff.continuous hb.periodic
    hb.eq_imp hb.image_eq ht₁ hη hε hconst hsurj

/-- **One boundary circle of a band over a peripheral loop is the loop at the height `1`.** -/
theorem exists_top (hb : IsBandOver C b) (hC : Surface.IsPeripheralLoop C) :
    ∃ t₁ : ℝ, |t₁| = 1 ∧ (∀ s, (b (s, t₁)).2 = 1) ∧ ∀ x ∈ C, ∃ s, b (s, t₁) = (x, 1) := by
  -- the height is constant on each boundary line
  have hconstline : ∀ t₁ : ℝ, |t₁| = 1 → ∀ s, (b (s, t₁)).2 = (b (0, t₁)).2 := by
    intro t₁ ht₁ s
    have hcont : Continuous fun s : ℝ => (b (s, t₁)).2 :=
      continuous_snd.comp (hb.contMDiff.continuous.comp (by fun_prop))
    have habs : ∀ s, |(b (s, t₁)).2| = 1 := hb.abs_snd_eq_one hC ht₁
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
  obtain ⟨x₀, hx₀⟩ : C.Nonempty := by
    obtain ⟨f, -, hfC⟩ := hC
    rw [← hfC]
    exact isConnected_unitCircle.nonempty.image f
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
  obtain ⟨s₁, t₁, ht₁, hb₁⟩ := hbdry x₀ hx₀ 1 abs_one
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
    obtain ⟨s₂, t₂, ht₂, hb₂⟩ := hbdry x₀ hx₀ (-1) (by rw [abs_neg, abs_one])
    rcases abs_eq_abs.1 (ht₂.trans ht₁.symm) with h' | h'
    · have h1 := htop s₂
      rw [← h', hb₂] at h1
      norm_num at h1
    · have h1 := htop' s₂
      rw [h, ← h', hb₂] at h1
      norm_num at h1

end IsBandOver

/-- **A peripheral loop with a framed vertical band is a smooth simple closed curve.**  If `C`
is a peripheral loop of the punctured torus and `C × [-1, 1]` is a framed link of the thickened
punctured torus, then `C` is the image of a smooth closed curve of period `1` which is an
immersion and injective modulo its period. -/
theorem exists_smooth_circle {C : Set Surface.puncturedTorus} (hC : Surface.IsPeripheralLoop C)
    (hb : ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → Surface.puncturedTorus × ℝ),
      IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) b ∧ C ×ˢ Icc (-1 : ℝ) 1 = bandSet b) :
    ∃ σ : ℝ → Surface.puncturedTorus, ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞ σ ∧
      (∀ s, σ (s + 1) = σ s) ∧
      (∀ s, Function.Injective (mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) σ s)) ∧
      (∀ s s', σ s = σ s' → ∃ k : ℤ, s' = s + k) ∧ range σ = C := by
  obtain ⟨b, hb⟩ := exists_isBandOver hC hb
  obtain ⟨t₁, ht₁, htop, hsurj⟩ := hb.exists_top hC
  refine ⟨fun s => (b (s, t₁)).1,
    contMDiff_fst.comp (hb.contMDiff.comp (contDiff_id.prodMk contDiff_const).contMDiff),
    fun s => congrArg Prod.fst (hb.periodic s t₁), fun s => hb.injective_mfderiv_fst ht₁.le htop s,
    fun s s' h => ?_, Subset.antisymm ?_ fun x hx => ?_⟩
  · have h1 : b (s, t₁) = b (s', t₁) := Prod.ext h (by rw [htop, htop])
    exact (hb.eq_imp s t₁ s' t₁ ht₁.le ht₁.le h1).2
  · rintro _ ⟨s, rfl⟩
    exact (hb.mem_prod (q := (s, t₁)) ht₁.le).1
  · obtain ⟨s, hs⟩ := hsurj x hx
    exact ⟨s, by simp only [hs]⟩

end Skein.Punctured
