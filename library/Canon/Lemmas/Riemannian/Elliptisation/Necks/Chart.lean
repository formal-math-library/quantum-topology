/-
Necks as product charts `S² × ℝ → M`.
-/
import Canon.Lemmas.Riemannian.Elliptisation.Necks.Overlap
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Product charts of necks

A neck of quality `ε` gives a chart `S² × ℝ → M` onto the neck whose slices are the round spheres,
with a height that is nearly the axial coordinate near the middle, shifted by any constant.  In
these charts overlapping necks have slices that are nearly constant graphs in one another, in the
form that the topology of manifolds covered by necks and caps takes.

* `Riemannian.Surgery.neckHeight`, `neckChart`.
* `Riemannian.Surgery.IsNeck.isOpenEmbedding_neckChart`, `IsNeck.range_neckChart`.
* `Riemannian.Surgery.exists_neckChart_graphs`: overlapping necks in their charts.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff Real

set_option maxSynthPendingDepth 6

noncomputable section

namespace Riemannian.Surgery

open Coord (Space)

universe u

/-- The logarithm of the radius at height `t` in the chart of a neck of quality `ε` shifted by
`t₀`: a multiple of the arc tangent, with values in `(-1/ε, 1/ε)` and slope `1` at `t₀`. -/
def neckHeight (ε t₀ t : ℝ) : ℝ := 2 / (π * ε) * Real.arctan ((t - t₀) / (2 / (π * ε)))

/-- The chart `S² × ℝ → M` of a neck, with height shifted by `t₀`. -/
def neckChart {M : Type*} (ε t₀ : ℝ) (φ : Space 3 → M) (q : sphere (0 : Space 3) 1 × ℝ) : M :=
  φ (Real.exp (neckHeight ε t₀ q.2) • (q.1 : Space 3))

variable {ε t₀ : ℝ}

/-- The heights stay inside the neck. -/
theorem abs_neckHeight_lt (hε : 0 < ε) (t₀ t : ℝ) : |neckHeight ε t₀ t| < ε⁻¹ := by
  have ha : 0 < 2 / (π * ε) := by positivity
  have h : 2 / (π * ε) * (π / 2) = ε⁻¹ := by field_simp
  rw [neckHeight, abs_mul, abs_of_pos ha, ← h]
  exact mul_lt_mul_of_pos_left
    (abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩) ha

/-- The arc tangent of a number is no larger than it. -/
theorem abs_arctan_le (x : ℝ) : |Real.arctan x| ≤ |x| := by
  have h : ∀ y : ℝ, 0 ≤ y → Real.arctan y ≤ y := fun y hy => by
    have h1 := Real.le_tan (Real.arctan_nonneg.2 hy) (Real.arctan_lt_pi_div_two y)
    rwa [Real.tan_arctan] at h1
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (Real.arctan_nonneg.2 hx)]
    exact h x hx
  · have := h (-x) (by linarith)
    have h' := Real.arctan_nonneg.2 (show 0 ≤ -x by linarith)
    rw [Real.arctan_neg] at this h'
    rw [abs_of_nonpos hx, abs_of_nonpos (by linarith : Real.arctan x ≤ 0)]
    exact this

/-- The height is no further from the middle than the shifted parameter. -/
theorem abs_neckHeight_le (hε : 0 < ε) (t₀ t : ℝ) : |neckHeight ε t₀ t| ≤ |t - t₀| := by
  have ha : 0 < 2 / (π * ε) := by positivity
  rw [neckHeight, abs_mul, abs_of_pos ha]
  calc 2 / (π * ε) * |Real.arctan ((t - t₀) / (2 / (π * ε)))|
      ≤ 2 / (π * ε) * |(t - t₀) / (2 / (π * ε))| :=
        mul_le_mul_of_nonneg_left (abs_arctan_le _) ha.le
    _ = |t - t₀| := by rw [abs_div, abs_of_pos ha, mul_div_cancel₀ _ ha.ne']

/-- The parameter with a given height. -/
theorem neckHeight_tan (hε : 0 < ε) (t₀ : ℝ) {s : ℝ} (hs : |s| < ε⁻¹) :
    neckHeight ε t₀ (t₀ + 2 / (π * ε) * Real.tan (s / (2 / (π * ε)))) = s := by
  have ha : 0 < 2 / (π * ε) := by positivity
  have h : 2 / (π * ε) * (π / 2) = ε⁻¹ := by field_simp
  obtain ⟨h₁, h₂⟩ := abs_lt.1 hs
  rw [neckHeight, add_sub_cancel_left, mul_div_cancel_left₀ _ ha.ne',
    Real.arctan_tan ((lt_div_iff₀ ha).2 (by linarith)) ((div_lt_iff₀ ha).2 (by linarith)),
    mul_div_cancel₀ _ ha.ne']

/-- The height is a strictly increasing open embedding of the line. -/
theorem isOpenEmbedding_neckHeight (hε : 0 < ε) (t₀ : ℝ) :
    IsOpenEmbedding (neckHeight ε t₀) := by
  have ha : 2 / (π * ε) ≠ 0 := by positivity
  have harc : IsOpenEmbedding Real.arctan :=
    Real.tanPartialHomeomorph.symm.isOpenEmbedding rfl
  have h : neckHeight ε t₀ = Homeomorph.mulLeft₀ _ ha ∘ Real.arctan ∘
      (Homeomorph.subRight t₀).trans (Homeomorph.mulRight₀ _ (inv_ne_zero ha)) :=
    funext fun t => by simp [neckHeight, div_eq_mul_inv]
  rw [h]
  exact (Homeomorph.mulLeft₀ _ ha).isOpenEmbedding.comp (harc.comp
    ((Homeomorph.subRight t₀).trans (Homeomorph.mulRight₀ _ (inv_ne_zero ha))).isOpenEmbedding)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Space 3) M]
  [IsManifold (𝓡 3) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
    (fun x : M => TangentSpace (𝓡 3) x)} {Q : ℝ} {φ : Space 3 → M}

/-- Polar coordinates at a height of a neck lie in its shell. -/
theorem exp_neckHeight_smul_mem_shell (hε : 0 < ε) (t₀ t : ℝ) (v : sphere (0 : Space 3) 1) :
    Real.exp (neckHeight ε t₀ t) • (v : Space 3) ∈ shell 3 ε⁻¹ := by
  obtain ⟨h₁, h₂⟩ := abs_lt.1 (abs_neckHeight_lt hε t₀ t)
  rw [shell, mem_ofPred_eq, norm_smul, mem_sphere_zero_iff_norm.1 v.2, mul_one,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  exact ⟨Real.exp_lt_exp.2 h₁, Real.exp_lt_exp.2 h₂⟩

/-- **The chart of a neck is an open embedding.** -/
theorem IsNeck.isOpenEmbedding_neckChart (h : IsNeck g ε Q φ) (hε : ε < 2) (t₀ : ℝ) :
    IsOpenEmbedding (neckChart ε t₀ φ) := by
  have hε0 := h.quality_pos
  have hexp : IsOpenEmbedding fun t : ℝ =>
      (⟨Real.exp (neckHeight ε t₀ t), Real.exp_pos _⟩ : Ioi (0 : ℝ)) :=
    IsOpenEmbedding.of_comp _ isOpen_Ioi.isOpenEmbedding_subtypeVal
      (Real.isOpenEmbedding_exp.comp (isOpenEmbedding_neckHeight hε0 t₀))
  let pol : sphere (0 : Space 3) 1 × ℝ → shell 3 ε⁻¹ := fun q =>
    ⟨Real.exp (neckHeight ε t₀ q.2) • (q.1 : Space 3), exp_neckHeight_smul_mem_shell hε0 t₀ _ _⟩
  have hpol : IsOpenEmbedding pol :=
    IsOpenEmbedding.of_comp _ (isOpen_shell 3 ε⁻¹).isOpenEmbedding_subtypeVal
      ((isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp
        (homeomorphUnitSphereProd (Space 3)).symm.isOpenEmbedding).comp
          (IsOpenEmbedding.id.prodMap hexp))
  have hφ : IsOpenEmbedding fun z : shell 3 ε⁻¹ => φ z := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (continuousOn_iff_continuous_domRestrict.1 h.contMDiffOn.continuousOn)
      (injOn_iff_injective.1 h.injOn) (isOpenMap_iff_nhds_le.2 fun z => ?_)
    refine le_of_eq ?_
    rw [← h.map_nhds hε z.2, show (fun z : shell 3 ε⁻¹ => φ z) = φ ∘ Subtype.val from rfl,
      ← Filter.map_map, (isOpen_shell 3 ε⁻¹).isOpenEmbedding_subtypeVal.map_nhds_eq]
  exact hφ.comp hpol

omit [TopologicalSpace M] [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M] in
/-- The points of a neck in its chart. -/
theorem neckChart_tan (hε : 0 < ε) (t₀ : ℝ) {s : ℝ} (hs : |s| < ε⁻¹) (φ : Space 3 → M)
    (v : sphere (0 : Space 3) 1) :
    neckChart ε t₀ φ (v, t₀ + 2 / (π * ε) * Real.tan (s / (2 / (π * ε)))) =
      φ (Real.exp s • (v : Space 3)) := by
  rw [neckChart, neckHeight_tan hε t₀ hs]

/-- The chart covers the neck. -/
theorem IsNeck.range_neckChart (h : IsNeck g ε Q φ) (t₀ : ℝ) :
    range (neckChart ε t₀ φ) = φ '' shell 3 ε⁻¹ := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨q, rfl⟩
    exact ⟨_, exp_neckHeight_smul_mem_shell h.quality_pos t₀ _ _, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    have hz0 : 0 < ‖z‖ := norm_pos_iff.2 (ne_zero_of_mem_shell hz)
    have hv : ‖z‖⁻¹ • z ∈ sphere (0 : Space 3) 1 := mem_sphere_zero_iff_norm.2 (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz0.ne'])
    refine ⟨(⟨_, hv⟩, _), (neckChart_tan h.quality_pos t₀ (s := Real.log ‖z‖) ?_ φ _).trans ?_⟩
    · exact abs_lt.2 ⟨(Real.lt_log_iff_exp_lt hz0).2 hz.1, (Real.log_lt_iff_lt_exp hz0).2 hz.2⟩
    · rw [Real.exp_log hz0, smul_inv_smul₀ hz0.ne']

/-- The tangent doubles distances at most up to `π / 4`. -/
theorem abs_tan_sub_tan_le {x y : ℝ} (hx : |x| ≤ π / 4) (hy : |y| ≤ π / 4) :
    |Real.tan x - Real.tan y| ≤ 2 * |x - y| := by
  have hcos : ∀ z ∈ Icc (-(π / 4)) (π / 4), √2 / 2 ≤ Real.cos z := fun z hz => by
    rw [← Real.cos_abs z, ← Real.cos_pi_div_four]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg z) (by linarith [Real.pi_pos])
      (abs_le.2 hz)
  have h2 : (0 : ℝ) < √2 / 2 := by positivity
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (-(π / 4)) (π / 4)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.tan)
      (f' := fun z => 1 / Real.cos z ^ 2) (C := 2)
      (fun z hz => (Real.hasDerivAt_tan (h2.trans_le (hcos z hz)).ne').hasDerivWithinAt)
      (fun z hz => by
        rw [Real.norm_of_nonneg (by positivity),
          div_le_iff₀ (pow_pos (h2.trans_le (hcos z hz)) 2)]
        have := pow_le_pow_left₀ h2.le (hcos z hz) 2
        rw [div_pow, Real.sq_sqrt zero_le_two] at this
        linarith)
      (abs_le.1 hy) (abs_le.1 hx)

/-- **Overlapping necks in their charts.** If two good necks, in charts shifted by at most `L`,
share a point of heights at most `L`, then the part of the second up to height `L` lies in the
first and its slices there are graphs which vary by at most `η`. -/
theorem exists_neckChart_graphs {L η : ℝ} (hL : 0 ≤ L) (hη : 0 < η) :
    ∃ ε₀ > 0, ∀ {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace (Space 3) M]
      [IsManifold (𝓡 3) ∞ M] (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
        (fun x : M => TangentSpace (𝓡 3) x)) (ε Q Q' : ℝ) (φ ψ : Space 3 → M) (t t' : ℝ),
      ε ≤ ε₀ → IsNeck g ε Q φ → IsNeck g ε Q' ψ → |t| ≤ L → |t'| ≤ L →
      ∀ p q, |p.2| ≤ L → |q.2| ≤ L → neckChart ε t φ p = neckChart ε t' ψ q →
      (∀ q', |q'.2| ≤ L → neckChart ε t' ψ q' ∈ range (neckChart ε t φ)) ∧
      ∀ s, |s| ≤ L → ∃ u : sphere (0 : Space 3) 1 → ℝ, Continuous u ∧
        (∀ v w, |u v - u w| ≤ η) ∧
        (range fun v => neckChart ε t' ψ (v, s)) = range fun v => neckChart ε t φ (v, u v) := by
  obtain ⟨ε₁, hε₁, hov⟩ := exists_band_overlap.{u} (show 0 ≤ 2 * L by linarith) (half_pos hη)
  refine ⟨min ε₁ (1 / (4 * (10 * L + η + 1))), lt_min hε₁ (by positivity), ?_⟩
  intro M _ _ _ _ g ε Q Q' φ ψ t t' hεε hA hB ht ht' p q hp hq hpq
  have hε := hA.quality_pos
  set a := 2 / (π * ε) with ha_def
  have ha : 0 < a := by positivity
  have hbig : 4 * (10 * L + η + 1) ≤ ε⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hε]
    simpa [one_div] using hεε.trans (min_le_right _ _)
  have haε : a * (π / 2) = ε⁻¹ := by rw [ha_def]; field_simp
  have hheight : ∀ t₁ r : ℝ, |t₁| ≤ L → |r| ≤ L → |neckHeight ε t₁ r| ≤ 2 * L := fun t₁ r h₁ h₂ => by
    refine (abs_neckHeight_le hε t₁ r).trans ((abs_sub _ _).trans ?_)
    linarith
  have hnorm : ∀ (t₁ : ℝ) (r : sphere (0 : Space 3) 1 × ℝ),
      ‖Real.exp (neckHeight ε t₁ r.2) • (r.1 : Space 3)‖ = Real.exp (neckHeight ε t₁ r.2) :=
    fun t₁ r => by
      rw [norm_smul, mem_sphere_zero_iff_norm.1 r.1.2, mul_one,
        Real.norm_of_nonneg (Real.exp_pos _).le]
  have hne : ∀ (t₁ : ℝ) (r : sphere (0 : Space 3) 1 × ℝ),
      Real.exp (neckHeight ε t₁ r.2) • (r.1 : Space 3) ≠ 0 := fun t₁ r =>
    smul_ne_zero (Real.exp_pos _).ne' (ne_zero_of_mem_unit_sphere r.1)
  obtain ⟨-, hin, hgr⟩ := hov g ε Q Q' φ ψ (hεε.trans (min_le_left _ _)) hA hB _ _
    (hne t p) (hne t' q) (by rw [hnorm, Real.log_exp]; exact hheight t _ ht hp)
    (by rw [hnorm, Real.log_exp]; exact hheight t' _ ht' hq) hpq
  refine ⟨fun q' hq' => ?_, fun s hs => ?_⟩
  · rw [hA.range_neckChart t]
    exact hin _ (hne t' q') (by rw [hnorm, Real.log_exp]; exact hheight t' _ ht' hq')
  obtain ⟨u, hu, hub, hosc, hrange⟩ := hgr (Real.exp (neckHeight ε t' s)) (Real.exp_pos _)
    (by rw [Real.log_exp]; exact hheight t' s ht' hs)
  have hua : ∀ v, |u v / a| ≤ π / 4 := fun v => by
    rw [abs_div, abs_of_pos ha, div_le_iff₀ ha]
    nlinarith [hub v]
  have hlt : ∀ v, |u v| < ε⁻¹ := fun v => by linarith [hub v]
  refine ⟨fun v => t + a * Real.tan (u v / a),
    continuous_const.add (continuous_const.mul ?_), fun v w => ?_, ?_⟩
  · refine Real.continuousOn_tan_Ioo.comp_continuous (hu.div_const a) fun v => ?_
    obtain ⟨h₁, h₂⟩ := abs_le.1 (hua v)
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  · rw [show t + a * Real.tan (u v / a) - (t + a * Real.tan (u w / a)) =
      a * (Real.tan (u v / a) - Real.tan (u w / a)) by ring, abs_mul, abs_of_pos ha]
    calc a * |Real.tan (u v / a) - Real.tan (u w / a)|
        ≤ a * (2 * |u v / a - u w / a|) :=
          mul_le_mul_of_nonneg_left (abs_tan_sub_tan_le (hua v) (hua w)) ha.le
      _ = 2 * |u v - u w| := by
          rw [← sub_div, abs_div, abs_of_pos ha]
          field_simp
      _ ≤ η := by linarith [hosc v w]
  · rw [show (fun v => neckChart ε t φ (v, t + a * Real.tan (u v / a))) =
      fun v : sphere (0 : Space 3) 1 => φ (Real.exp (u v) • (v : Space 3)) from
        funext fun v => neckChart_tan hε t (hlt v) φ v, hrange]
    ext y
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨_, mem_sphere_zero_iff_norm.2 (hnorm t' (v, s)), rfl⟩
    · rintro ⟨z, hz, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hz
      refine ⟨⟨(Real.exp (neckHeight ε t' s))⁻¹ • z, mem_sphere_zero_iff_norm.2 ?_⟩, ?_⟩
      · rw [norm_smul, hz, norm_inv, Real.norm_of_nonneg (Real.exp_pos _).le,
          inv_mul_cancel₀ (Real.exp_pos _).ne']
      · show ψ _ = ψ z
        rw [smul_inv_smul₀ (Real.exp_pos _).ne']

end Riemannian.Surgery
