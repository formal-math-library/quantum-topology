import Canon.Lemmas.Topology.Pseudogroup.SmoothCharts
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Foliations of the plane given by level curves

* `Topology.Pseudogroup.levelFoliation Φ`: the foliation of the plane whose one chart is the
  homeomorphism `Φ`, its leaves the level curves of the second coordinate of `Φ`.
* Four examples: `cuspCurves` and `cubicCurves` have cusped leaves, their chart respectively with
  smooth inverse and smooth; `kinkedCurves` has differentiable leaves whose slope is not
  continuous; `onceDifferentiableCurves` has a chart that is a `C¹` diffeomorphism and is not
  smooth.
-/

namespace Topology.Pseudogroup

open scoped _root_.Manifold _root_.Topology ContDiff
open Set Filter

/-- The atlas of the plane with the one chart `Φ`. -/
def levelAtlas (Φ : ℝ × ℝ ≃ₜ ℝ × ℝ) : (horizontal ℝ ℝ).Atlas (ℝ × ℝ) :=
  ⟨{Φ.toOpenPartialHomeomorph}, fun x => ⟨_, rfl, mem_univ x⟩, by
    rintro _ rfl _ rfl z -
    exact ⟨OpenPartialHomeomorph.refl ℝ, mem_univ _, mem_univ _,
      Eventually.of_forall fun q => congrArg Prod.snd (Φ.apply_symm_apply q)⟩⟩

/-- The foliation of the plane by the level curves of the second coordinate of `Φ`. -/
def levelFoliation (Φ : ℝ × ℝ ≃ₜ ℝ × ℝ) : (horizontal ℝ ℝ).Manifold (ℝ × ℝ) :=
  (levelAtlas Φ).toManifold

theorem mem_charts_levelFoliation (Φ : ℝ × ℝ ≃ₜ ℝ × ℝ) :
    Φ.toOpenPartialHomeomorph ∈ (levelFoliation Φ).charts :=
  Atlas.charts_subset_charts_toManifold _ rfl

/-- A plaque of any chart runs, near each of its points, in one level curve. -/
theorem eventually_level_eq {Φ : ℝ × ℝ ≃ₜ ℝ × ℝ} {ψ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)}
    (hψ : ψ ∈ (levelFoliation Φ).charts) {q : ℝ × ℝ} (hq : q ∈ ψ.target) :
    ∀ᶠ u in 𝓝 q.1, (u, q.2) ∈ ψ.target ∧
      (Φ (ψ.symm (u, q.2))).2 = (Φ (ψ.symm q)).2 := by
  obtain ⟨g, -, -, e⟩ :=
    (levelFoliation Φ).symm_trans_mem hψ (mem_charts_levelFoliation Φ) q ⟨hq, mem_univ _⟩
  have hc : Tendsto (fun u : ℝ => (u, q.2)) (𝓝 q.1) (𝓝 q) :=
    (continuous_id.prodMk continuous_const).tendsto q.1
  filter_upwards [hc.eventually e, hc.eventually (ψ.open_target.mem_nhds hq)] with u hu hu'
  exact ⟨hu', hu.trans e.self_of_nhds.symm⟩

/-- The derivative of an immersed plaque is not zero. -/
theorem exists_hasDerivAt_plaque {ψ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)}
    (h : ∀ p ∈ ψ.target,
      MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun u => ψ.symm (u, p.2)) p.1 ∧
        Function.Injective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun u => ψ.symm (u, p.2)) p.1))
    {q : ℝ × ℝ} (hq : q ∈ ψ.target) :
    ∃ a b : ℝ, (a, b) ≠ 0 ∧ HasDerivAt (fun u => (ψ.symm (u, q.2)).1) a q.1 ∧
      HasDerivAt (fun u => (ψ.symm (u, q.2)).2) b q.1 ∧
      (tangentMap 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun u => ψ.symm (u, q.2)) ⟨q.1, (1 : ℝ)⟩).2 = (a, b) := by
  obtain ⟨hd, hinj⟩ := h q hq
  rw [mdifferentiableAt_iff_differentiableAt] at hd
  refine ⟨_, _, fun h0 => ?_, hd.hasDerivAt.fst, hd.hasDerivAt.snd, ?_⟩
  · rw [mfderiv_eq_fderiv] at hinj
    have h1 : fderiv ℝ (fun u => ψ.symm (u, q.2)) q.1 1 = 0 :=
      (fderiv_apply_one_eq_deriv).trans h0
    exact one_ne_zero (α := ℝ) (hinj (h1.trans (map_zero _).symm))
  · show (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun u => ψ.symm (u, q.2)) q.1 (1 : ℝ) : ℝ × ℝ) = _
    rw [mfderiv_eq_fderiv]
    exact fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := fun u => ψ.symm (u, q.2)) (x := q.1)

/-- If the level curve through the origin has a cusp there, no chart around the origin has all
its plaques immersed. -/
theorem not_plaques_immersed_of_cusp {Φ : ℝ × ℝ ≃ₜ ℝ × ℝ}
    (hcusp : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), (Φ p).2 = (Φ 0).2 → 0 ≤ p.2 ∧ |p.1| ≤ |p.2|)
    {ψ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)} (hψ : ψ ∈ (levelFoliation Φ).charts)
    (h0 : (0 : ℝ × ℝ) ∈ ψ.source) :
    ¬ ∀ p ∈ ψ.target,
      MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun u => ψ.symm (u, p.2)) p.1 ∧
        Function.Injective
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun u => ψ.symm (u, p.2)) p.1) := by
  intro h
  set q := ψ 0 with hq
  have hqt : q ∈ ψ.target := ψ.map_source h0
  have hq0 : ψ.symm (q.1, q.2) = 0 := ψ.left_inv h0
  obtain ⟨a, b, hab, ha, hb, -⟩ := exists_hasDerivAt_plaque h hqt
  have hc : Tendsto (fun u => ψ.symm (u, q.2)) (𝓝 q.1) (𝓝 0) := by
    have h1 := (ha.continuousAt.prodMk hb.continuousAt).tendsto
    simpa [hq0, Prod.mk_zero_zero] using h1
  have hev : ∀ᶠ u in 𝓝 q.1, 0 ≤ (ψ.symm (u, q.2)).2 ∧
      |(ψ.symm (u, q.2)).1| ≤ |(ψ.symm (u, q.2)).2| := by
    filter_upwards [hc.eventually hcusp, eventually_level_eq hψ hqt] with u hu hu'
    exact hu (hu'.2.trans (congrArg (fun p => (Φ p).2) hq0))
  have hbz : b = 0 := IsLocalMin.hasDerivAt_eq_zero
    (hev.mono fun u hu => by simpa [hq0] using hu.1) hb
  refine hab (Prod.ext ?_ hbz)
  have hb' := hasDerivAt_iff_isLittleO.1 (hbz ▸ hb)
  simp only [smul_zero, sub_zero, hq0, Prod.snd_zero] at hb'
  refine ha.unique (hasDerivAt_iff_isLittleO.2 ?_)
  simp only [smul_zero, sub_zero, hq0, Prod.fst_zero]
  refine (Asymptotics.IsBigO.of_bound 1 ?_).trans_isLittleO hb'
  filter_upwards [hev] with u hu
  simpa using hu.2

/-- The cube takes arbitrarily negative values. -/
theorem tendsto_cube_atBot : Tendsto (fun x : ℝ => x ^ 3) atBot atBot := by
  refine (Odd.strictMono_pow (show Odd 3 by decide)).monotone.tendsto_atBot_atBot fun b =>
    ⟨min b (-1), ?_⟩
  have h := min_le_right b (-1)
  nlinarith [min_le_left b (-1), sq_nonneg (min b (-1) + 1),
    mul_nonneg (neg_nonneg.2 (h.trans (by norm_num : (-1 : ℝ) ≤ 0))) (sub_nonneg.2 h)]

/-- The cube, as a homeomorphism of the line. -/
noncomputable def cube : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective (fun x : ℝ => x ^ 3) (Odd.strictMono_pow (by decide))
    (Continuous.surjective (continuous_pow 3) (tendsto_pow_atTop three_ne_zero)
      tendsto_cube_atBot)).toHomeomorph

theorem cube_apply (x : ℝ) : cube x = x ^ 3 := rfl

theorem cube_symm_pow (x : ℝ) : cube.symm x ^ 3 = x := cube.apply_symm_apply x

/-- The chart with inverse `(u, c) ↦ (u³, c + u²)`, whose level curves are cusps. -/
noncomputable def cuspCurves : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun p := (cube.symm p.1, p.2 - cube.symm p.1 ^ 2)
  invFun q := (cube q.1, q.2 + q.1 ^ 2)
  left_inv p := by simp
  right_inv q := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The chart `(x, y) ↦ (x, y³ - x²)`, smooth, with cusps for level curves through the axis. -/
noncomputable def cubicCurves : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun p := (p.1, cube p.2 - p.1 ^ 2)
  invFun q := (q.1, cube.symm (q.2 + q.1 ^ 2))
  left_inv p := by simp
  right_inv q := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem cusp_cuspCurves : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ),
    (cuspCurves p).2 = (cuspCurves 0).2 → 0 ≤ p.2 ∧ |p.1| ≤ |p.2| := by
  have h0 : cube.symm 0 = 0 := by rw [cube.symm_apply_eq, cube_apply]; norm_num
  have hev : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), |cube.symm p.1| < 1 := by
    refine (isOpen_lt (by fun_prop) continuous_const).mem_nhds ?_
    simp [h0]
  filter_upwards [hev] with p hp heq
  have h1 : p.2 = cube.symm p.1 ^ 2 := by
    simp only [cuspCurves, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, Prod.fst_zero,
      Prod.snd_zero, h0] at heq
    linarith [sub_eq_zero.1 (heq.trans (by norm_num))]
  refine ⟨h1 ▸ sq_nonneg _, ?_⟩
  rw [h1, abs_pow]
  nth_rw 1 [← cube_symm_pow p.1]
  rw [abs_pow]
  exact pow_le_pow_of_le_one (abs_nonneg _) hp.le (by norm_num)

theorem cusp_cubicCurves : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ),
    (cubicCurves p).2 = (cubicCurves 0).2 → 0 ≤ p.2 ∧ |p.1| ≤ |p.2| := by
  have hev : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), |p.2| < 1 :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp)
  filter_upwards [hev] with p hp heq
  have h1 : p.2 ^ 3 = p.1 ^ 2 := by
    simp only [cubicCurves, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, cube_apply,
      Prod.fst_zero, Prod.snd_zero] at heq
    linarith
  have h2 : 0 ≤ p.2 := by
    by_contra h
    linarith [Odd.pow_neg (show Odd 3 by decide) (not_le.1 h), sq_nonneg p.1]
  refine ⟨h2, ?_⟩
  rw [← sq_le_sq, ← h1]
  exact pow_le_pow_of_le_one h2 (abs_lt.1 hp).2.le (by norm_num)

/-- The function `(x, c) ↦ c + x c² / (4 (x² + c²))`, taken as `c` at the origin. -/
noncomputable def kinkHeight (p : ℝ × ℝ) : ℝ := p.2 + p.1 * p.2 ^ 2 / (4 * (p.1 ^ 2 + p.2 ^ 2))

theorem abs_kinkHeight_sub_le (p : ℝ × ℝ) : |kinkHeight p - p.2| ≤ |p.1| / 4 := by
  rw [kinkHeight, add_sub_cancel_left, abs_div, abs_mul,
    abs_of_nonneg (sq_nonneg p.2),
    abs_of_nonneg (show (0 : ℝ) ≤ 4 * (p.1 ^ 2 + p.2 ^ 2) by positivity)]
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ p.1 ^ 2 + p.2 ^ 2 by positivity) with h | h
  · simp [← h]; positivity
  · rw [div_le_div_iff₀ (by positivity) four_pos]
    nlinarith [abs_nonneg p.1, sq_nonneg p.1, mul_nonneg (abs_nonneg p.1) (sq_nonneg p.1)]

theorem continuous_kinkHeight : Continuous kinkHeight := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  by_cases hp : p = 0
  · subst hp
    have h : Tendsto (fun p : ℝ × ℝ => kinkHeight p - p.2) (𝓝 0) (𝓝 0) :=
      squeeze_zero_norm abs_kinkHeight_sub_le
        (by simpa using ((continuous_fst.abs.div_const 4).tendsto (0 : ℝ × ℝ)))
    show Tendsto kinkHeight (𝓝 0) (𝓝 (kinkHeight 0))
    have h2 := h.add (continuous_snd.tendsto (0 : ℝ × ℝ))
    simp only [sub_add_cancel, Prod.snd_zero, add_zero] at h2
    rw [show kinkHeight 0 = 0 by simp [kinkHeight]]
    exact h2
  · refine continuousAt_snd.add (ContinuousAt.div (by fun_prop) (by fun_prop) fun h0 => hp ?_)
    have h1 : p.1 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
    have h2 : p.2 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
    exact Prod.ext h1 h2

theorem strictMono_kinkHeight (x : ℝ) : StrictMono fun c => kinkHeight (x, c) := by
  intro c d h
  by_cases hx : x = 0
  · simpa [kinkHeight, hx] using h
  have hx2 : 0 < x ^ 2 := by positivity
  have hc : 0 < x ^ 2 + c ^ 2 := by positivity
  have hd : 0 < x ^ 2 + d ^ 2 := by positivity
  have key : kinkHeight (x, d) - kinkHeight (x, c) = (d - c) *
      (1 + x ^ 3 * (c + d) / (4 * (x ^ 2 + c ^ 2) * (x ^ 2 + d ^ 2))) := by
    simp only [kinkHeight]
    field_simp
    ring
  have h2 : 0 < 1 + x ^ 3 * (c + d) / (4 * (x ^ 2 + c ^ 2) * (x ^ 2 + d ^ 2)) := by
    rw [one_add_div (by positivity)]
    refine div_pos ?_ (by positivity)
    nlinarith [mul_nonneg hx2.le (sq_nonneg (x + c)), mul_nonneg hx2.le (sq_nonneg (x + d)),
      mul_nonneg (sq_nonneg c) (sq_nonneg d), mul_pos hx2 hx2]
  have := mul_pos (sub_pos.2 h) h2
  rw [← key] at this
  linarith

theorem bijective_kinkMap :
    Function.Bijective fun p : ℝ × ℝ => (p.1, kinkHeight p) := by
  refine ⟨fun p q h => ?_, fun q => ?_⟩
  · simp only at h
    have h1 : p.1 = q.1 := (Prod.ext_iff.1 h).1
    refine Prod.ext h1 ((strictMono_kinkHeight q.1).injective ?_)
    show kinkHeight (q.1, p.2) = kinkHeight (q.1, q.2)
    rw [← h1, Prod.mk.eta]
    exact (Prod.ext_iff.1 h).2.trans (by rw [h1])
  · have hc : Continuous fun c => kinkHeight (q.1, c) :=
      continuous_kinkHeight.comp (continuous_const.prodMk continuous_id)
    have hb := fun c => abs_le.1 (abs_kinkHeight_sub_le (q.1, c))
    obtain ⟨c, hc'⟩ := hc.surjective
      (tendsto_atTop_mono (fun c => (show c - |q.1| / 4 ≤ kinkHeight (q.1, c) by
        linarith [(hb c).1])) (tendsto_atTop_add_const_right _ _ tendsto_id))
      (tendsto_atBot_mono (fun c => (show kinkHeight (q.1, c) ≤ c + |q.1| / 4 by
        linarith [(hb c).2])) (tendsto_atBot_add_const_right _ _ tendsto_id)) q.2
    exact ⟨(q.1, c), Prod.ext rfl hc'⟩

/-- The chart whose level curves are `y = c + x c² / (4 (x² + c²))`: they are differentiable and
their slope on the vertical axis is `1/4`, save `0` at the origin. -/
noncomputable def kinkedCurves : ℝ × ℝ ≃ₜ ℝ × ℝ :=
  ((Equiv.ofBijective _ bijective_kinkMap).toHomeomorphOfContinuousClosed
    (continuous_fst.prodMk continuous_kinkHeight) (by
      refine IsProperMap.isClosedMap (isProperMap_iff_tendsto_cocompact.2
        ⟨continuous_fst.prodMk continuous_kinkHeight, ?_⟩)
      rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, tendsto_comap_iff]
      refine tendsto_atTop_mono (fun p => ?_) (tendsto_comap.atTop_div_const two_pos)
      show ‖p‖ / 2 ≤ ‖((p.1, kinkHeight p) : ℝ × ℝ)‖
      have h := abs_le.1 (abs_kinkHeight_sub_le p)
      simp only [Prod.norm_def, Real.norm_eq_abs]
      rcases le_total |p.1| |p.2| with hle | hle
      · rw [max_eq_right hle]
        refine le_max_of_le_right ?_
        rcases abs_cases p.2 with h2 | h2 <;> rcases abs_cases (kinkHeight p) with h3 | h3 <;>
          linarith [abs_nonneg p.1]
      · rw [max_eq_left hle]
        exact le_max_of_le_left (by linarith [abs_nonneg p.1]))).symm

theorem kinkedCurves_symm_apply (q : ℝ × ℝ) : kinkedCurves.symm q = (q.1, kinkHeight q) := rfl

/-- No chart around the origin of the kinked foliation has immersed plaques with derivative
continuous on the chart. -/
theorem not_plaques_C1_kinkedCurves {ψ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)}
    (hψ : ψ ∈ (levelFoliation kinkedCurves).charts) (h0 : (0 : ℝ × ℝ) ∈ ψ.source) :
    ¬ ((∀ p ∈ ψ.target,
        MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun u => ψ.symm (u, p.2)) p.1 ∧
          Function.Injective
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun u => ψ.symm (u, p.2)) p.1)) ∧
      ContinuousOn
        (fun q : (ℝ × ℝ) × ℝ =>
          tangentMap 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun u => ψ.symm (u, q.1.2)) ⟨q.1.1, q.2⟩)
        (ψ.target ×ˢ Set.univ)) := by
  intro h
  set D : ℝ × ℝ → ℝ × ℝ := fun q =>
    (tangentMap 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun u => ψ.symm (u, q.2)) ⟨q.1, (1 : ℝ)⟩).2 with hD
  have hDc : ContinuousOn D ψ.target :=
    (continuous_snd.comp
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ)).continuous).comp_continuousOn
      (h.2.comp (f := fun q : ℝ × ℝ => (q, (1 : ℝ)))
        (continuous_id.prodMk continuous_const).continuousOn fun q hq => ⟨hq, mem_univ _⟩)
  have hK0 : kinkHeight 0 = 0 := by simp [kinkHeight]
  have slope : ∀ q ∈ ψ.target, (ψ.symm q).1 = 0 → ∀ s : ℝ,
      HasDerivAt (fun x => kinkHeight (x, (kinkedCurves (ψ.symm q)).2)) s 0 →
        (D q).2 = s * (D q).1 := by
    intro q hq hx s hs
    obtain ⟨a, b, -, ha, hb, hab⟩ := exists_hasDerivAt_plaque h.1 hq
    have hev : (fun u => (ψ.symm (u, q.2)).2) =ᶠ[𝓝 q.1]
        fun u => kinkHeight ((ψ.symm (u, q.2)).1, (kinkedCurves (ψ.symm q)).2) := by
      filter_upwards [eventually_level_eq hψ hq] with u hu
      have h2 := kinkedCurves_symm_apply (kinkedCurves (ψ.symm (u, q.2)))
      rw [Homeomorph.symm_apply_apply] at h2
      have h4 : (ψ.symm (u, q.2)).1 = (kinkedCurves (ψ.symm (u, q.2))).1 :=
        (Prod.ext_iff.1 h2).1
      rw [← hu.2, h4, Prod.mk.eta]
      exact (Prod.ext_iff.1 h2).2
    have h3 :=
      (hs.scomp_of_eq q.1 ha (by rw [Prod.mk.eta]; exact hx.symm)).congr_of_eventuallyEq hev
    show (D q).2 = s * (D q).1
    simp only [hD, hab]
    rw [hb.unique h3, smul_eq_mul, mul_comm]
  have hline : ∀ y : ℝ, (kinkedCurves (0, y)) = (0, y) := fun y => by
    rw [← Homeomorph.eq_symm_apply, kinkedCurves_symm_apply]
    simp [kinkHeight]
  have hcont : ContinuousAt (fun y : ℝ => ψ (0, y)) 0 :=
    (ψ.continuousAt h0).comp_of_eq (continuous_const.prodMk continuous_id).continuousAt rfl
  have hsrc : ∀ᶠ y : ℝ in 𝓝 0, ((0 : ℝ), y) ∈ ψ.source :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually (ψ.open_source.mem_nhds h0)
  have hq : ψ (0, 0) ∈ ψ.target := ψ.map_source h0
  have hDy : Tendsto (fun y : ℝ => D (ψ (0, y))) (𝓝 0) (𝓝 (D (ψ (0, 0)))) :=
    ((hDc.continuousAt (ψ.open_target.mem_nhds hq)).comp_of_eq hcont rfl).tendsto
  have hz : (D (ψ (0, 0))).2 = 0 := by
    have h2 := slope _ hq (by rw [ψ.left_inv (show ((0 : ℝ), (0 : ℝ)) ∈ ψ.source from h0)]) 0 (by
      rw [ψ.left_inv (show ((0 : ℝ), (0 : ℝ)) ∈ ψ.source from h0), hline]
      simpa [kinkHeight] using hasDerivAt_const (0 : ℝ) (0 : ℝ))
    simpa using h2
  have hne : ∀ᶠ y in 𝓝[≠] (0 : ℝ), (D (ψ (0, y))).2 = 1 / 4 * (D (ψ (0, y))).1 := by
    filter_upwards [hsrc.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hy0
    refine slope _ (ψ.map_source hy) (by rw [ψ.left_inv hy]) _ ?_
    rw [ψ.left_inv hy, hline]
    have hy0' : y ≠ 0 := hy0
    have h1 := (((hasDerivAt_id (0 : ℝ)).mul_const (y ^ 2)).fun_div
      ((((hasDerivAt_id (0 : ℝ)).fun_pow 2).add_const (y ^ 2)).const_mul 4)
      (by simp [hy0'])).const_add y
    refine HasDerivAt.congr_deriv (h1.congr_of_eventuallyEq (Eventually.of_forall fun x => rfl)) ?_
    simp only [id_eq]
    field_simp
    ring
  have hlim : (D (ψ (0, 0))).2 = 1 / 4 * (D (ψ (0, 0))).1 :=
    tendsto_nhds_unique_of_eventuallyEq
      ((continuous_snd.tendsto _).comp (hDy.mono_left nhdsWithin_le_nhds))
      (((continuous_const.mul continuous_fst).tendsto _).comp (hDy.mono_left nhdsWithin_le_nhds))
      hne
  obtain ⟨a, b, hab, -, -, hD0⟩ := exists_hasDerivAt_plaque h.1 hq
  have hD0' : D (ψ (0, 0)) = (a, b) := hD0
  rw [hD0'] at hz hlim
  simp only at hz hlim
  exact hab (Prod.ext (by simp only [Prod.fst_zero]; linarith) hz)

/-- The chart `(x, y) ↦ (x, y - x |x|)`. -/
noncomputable def onceDifferentiableCurves : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun p := (p.1, p.2 - p.1 * |p.1|)
  invFun q := (q.1, q.2 + q.1 * |q.1|)
  left_inv p := by simp
  right_inv q := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem hasDerivAt_mul_abs (x : ℝ) : HasDerivAt (fun x : ℝ => x * |x|) (2 * |x|) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have h := (hasDerivAt_id x).fun_mul (hasDerivAt_abs_neg hx)
    simpa [abs_of_neg hx, two_mul] using h
  · rw [hasDerivAt_iff_isLittleO]
    simpa using (Asymptotics.isLittleO_iff.2 fun ε hε => by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with y hy
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
      rw [Real.norm_eq_abs, abs_mul, abs_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hy.le (abs_nonneg y) :
        (fun y : ℝ => y * |y|) =o[𝓝 0] fun y => y)
  · have h := (hasDerivAt_id x).fun_mul (hasDerivAt_abs_pos hx)
    simpa [abs_of_pos hx, two_mul] using h

/-- No chart around the origin of the foliation by the curves `y = c + x |x|` has an inverse of
class `C^∞` and immersed plaques. -/
theorem not_contMDiffOn_symm_onceDifferentiableCurves
    {ψ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)}
    (hψ : ψ ∈ (levelFoliation onceDifferentiableCurves).charts) (h0 : (0 : ℝ × ℝ) ∈ ψ.source)
    (h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ ψ ψ.source) :
    ¬ ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ ψ.symm ψ.target := by
  intro h2
  set q := ψ 0 with hq
  have hqt : q ∈ ψ.target := ψ.map_source h0
  have hq0 : ψ.symm (q.1, q.2) = 0 := ψ.left_inv h0
  obtain ⟨a, b, hab, ha, hb, -⟩ := exists_hasDerivAt_plaque
    (plaques_immersed_of_contMDiffOn (h1.of_le (by simp)) (h2.of_le (by simp))).1 hqt
  set A := fun u => (ψ.symm (u, q.2)).1 with hA
  set B := fun u => (ψ.symm (u, q.2)).2 with hB
  have hsm : ContDiffAt ℝ ∞ (fun u => ψ.symm (u, q.2)) q.1 :=
    ((contMDiffOn_iff_contDiffOn.1 h2).contDiffAt (ψ.open_target.mem_nhds hqt)).comp
      (f := fun u : ℝ => (u, q.2)) q.1 (contDiffAt_id.prodMk contDiffAt_const)
  have h2inf : (2 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have hA2 : ContDiffAt ℝ 2 A q.1 := (hsm.fst).of_le h2inf
  have hB2 : ContDiffAt ℝ 2 B q.1 := (hsm.snd).of_le h2inf
  have hev : B =ᶠ[𝓝 q.1] fun u => A u * |A u| := by
    filter_upwards [eventually_level_eq hψ hqt] with u hu
    have h3 := hu.2.trans (congrArg (fun p => (onceDifferentiableCurves p).2) hq0)
    simp only [onceDifferentiableCurves, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk,
      Prod.fst_zero, Prod.snd_zero, abs_zero, mul_zero, sub_zero] at h3
    exact sub_eq_zero.1 h3
  have hA0 : A q.1 = 0 := by simp [hA, hq0]
  have hbz : b = 0 := by
    have h3 := ((hasDerivAt_mul_abs (A q.1)).comp q.1 ha).congr_of_eventuallyEq hev
    rw [hA0, abs_zero, mul_zero, zero_mul] at h3
    exact hb.unique h3
  have hane : a ≠ 0 := fun h3 => hab (Prod.ext h3 hbz)
  have hd : ∀ f : ℝ → ℝ, ContDiffAt ℝ 2 f q.1 → DifferentiableAt ℝ (deriv f) q.1 := fun f hf =>
    (((hf.fderiv_right (m := 1) (by norm_num)).clm_apply
      (contDiffAt_const (c := (1 : ℝ)))).differentiableAt one_ne_zero).congr_of_eventuallyEq
        (Eventually.of_forall fun u => fderiv_apply_one_eq_deriv.symm)
  have hdA := hd A hA2
  have hdB := hd B hB2
  have hne : ∀ᶠ u in 𝓝 q.1, deriv A u ≠ 0 :=
    hdA.continuousAt.eventually_ne (ha.deriv.symm ▸ hane)
  have hder : ∀ᶠ u in 𝓝 q.1, deriv B u = 2 * |A u| * deriv A u := by
    filter_upwards [hev.eventuallyEq_nhds, hA2.eventually (by simp)] with u hu hu'
    rw [hu.deriv_eq]
    exact ((hasDerivAt_mul_abs (A u)).comp u (hu'.differentiableAt (by norm_num)).hasDerivAt).deriv
  have habs : DifferentiableAt ℝ (fun u => |A u|) q.1 := by
    refine ((hdB.fun_div (hdA.const_mul 2) (by simp [ha.deriv, hane])) ).congr_of_eventuallyEq ?_
    filter_upwards [hder, hne] with u hu hu'
    rw [hu]
    field_simp
  have hloc : IsLocalMin (fun u => |A u|) q.1 := Eventually.of_forall fun u => by simp [hA0]
  have hmin : deriv (fun u => |A u|) q.1 = 0 := hloc.deriv_eq_zero
  have h4 := hasDerivAt_iff_isLittleO.1 (hmin ▸ habs.hasDerivAt)
  simp only [hA0, abs_zero, sub_zero, smul_zero] at h4
  exact hane (ha.unique (hasDerivAt_iff_isLittleO.2 (by
    simpa [hA0, Real.norm_eq_abs] using (Asymptotics.isLittleO_abs_left.1 h4))))

end Topology.Pseudogroup
