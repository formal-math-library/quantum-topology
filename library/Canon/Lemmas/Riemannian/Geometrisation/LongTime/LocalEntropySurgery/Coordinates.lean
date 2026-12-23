/-
A cutoff and a bound of the entropy in a parametrisation by the unit ball.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.Port.Manifold.Interior.Inverse
import Canon.Lemmas.Riemannian.Geometrisation.DefectHistory
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.LocalLogSobolev
import Canon.Lemmas.Riemannian.Global.Scaling
import Canon.Lemmas.Riemannian.Elliptisation.Spherical.DevelopingChart
import Canon.Lemmas.Riemannian.Geometrisation.NormalCoordinates.Immersion
import Canon.Lemmas.Riemannian.Surgery.Existence.FamilyFlow
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.FlowExhaustion

/-!
# A cutoff and the local entropy bound in coordinates

A fixed bump of the unit ball, carried to a manifold by a parametrisation, is a cutoff whose
gradient and Laplacian are bounded by the ellipticity and the first derivatives of the metric in
these coordinates, scale invariantly. The functions supported in the parametrised region have
entropy bounded below by their mass alone, whatever the scale.

* `Riemannian.Coord.exists_bump_bounds`: the bump and its bounds.
* `Riemannian.Surgery.exists_bump_transfer`: carried to a manifold.
* `Riemannian.Surgery.lap_eq_pullback`, `gradInner_eq_pullback`: its gradient and Laplacian there
  are those in the coordinates.
* `Riemannian.Surgery.exists_le_entropySq_of_scaled_parametrisation`: the entropy bound.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter MeasureTheory

noncomputable section

universe u

set_option maxSynthPendingDepth 3

namespace Riemannian

namespace Coord

/-- **A bump with bounded gradient and Laplacian** in every metric between `r²/2` and `2 r²` times
the Euclidean one with derivative at most `K r²`. -/
theorem exists_bump_bounds (n : ℕ) :
    ∃ b : Space n → ℝ, ContDiff ℝ ∞ b ∧ (∀ z, b z ∈ Icc 0 1) ∧ b 0 = 1 ∧
      tsupport b ⊆ Metric.closedBall 0 (1 / 2) ∧
      ∀ K : ℝ, 0 ≤ K → ∃ A : ℝ, 0 ≤ A ∧
        ∀ {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {r : ℝ} {y : Space n},
          IsMetricOn g U → y ∈ U → 0 < r → (∀ v, r ^ 2 / 2 * ‖v‖ ^ 2 ≤ g y v v) →
          ‖fderiv ℝ g y‖ ≤ K * r ^ 2 →
            gradInner g b b y ≤ A / r ^ 2 ∧ |lap g (fun z => b z ^ 2 / 2) y| ≤ A / r ^ 2 := by
  let β : ContDiffBump (0 : Space n) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hb : ContDiff ℝ ∞ β := β.contDiff
  have hb2 : ContDiff ℝ ∞ fun z => β z ^ 2 / 2 := (hb.pow 2).div_const 2
  obtain ⟨B₁, hB₁⟩ := (hb.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (β.hasCompactSupport.fderiv ℝ)
  have hcs : HasCompactSupport fun z => β z ^ 2 / 2 :=
    (β.hasCompactSupport.comp_left (g := fun s : ℝ => s ^ 2 / 2) (by simp) :)
  obtain ⟨C₁, hC₁⟩ := (hb2.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hcs.fderiv ℝ)
  obtain ⟨C₂, hC₂⟩ := ((hb2.fderiv_right (m := ∞) (by simp)).continuous_fderiv
    (by simp)).bounded_above_of_compact_support ((hcs.fderiv ℝ).fderiv ℝ)
  have hB₁0 : 0 ≤ B₁ := (norm_nonneg _).trans (hB₁ 0)
  have hC₁0 : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ 0)
  have hC₂0 : 0 ≤ C₂ := (norm_nonneg _).trans (hC₂ 0)
  refine ⟨β, hb, fun z => ⟨β.nonneg, β.le_one⟩, β.one_of_mem_closedBall (by simp [β]),
    β.tsupport_eq.subset, fun K hK => ⟨2 * B₁ ^ 2 + n * (2 * (C₂ + 3 * K * C₁)), by positivity,
      fun {g U r y} hg hy hr hlo hd => ?_⟩⟩
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hgr : ∀ v, ‖v‖ ^ 2 ≤ 2 / r ^ 2 * g y v v := fun v => by
    rw [div_mul_eq_mul_div, le_div_iff₀ hr2]
    linarith [hlo v]
  refine ⟨?_, ?_⟩
  · refine (gradInner_self_le hg hy (S := 2 * B₁ ^ 2 / r ^ 2) (by positivity) fun v => ?_).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hr2.le)
    have h1 : |fderiv ℝ β y v| ≤ B₁ * ‖v‖ :=
      ((fderiv ℝ β y).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hB₁ y) (norm_nonneg v))
    calc fderiv ℝ β y v ^ 2 = |fderiv ℝ β y v| ^ 2 := (sq_abs _).symm
      _ ≤ (B₁ * ‖v‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ ≤ B₁ ^ 2 * (2 / r ^ 2 * g y v v) := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_left (hgr v) (sq_nonneg _)
      _ = _ := by ring
  · have hk : 0 < (r ^ 2)⁻¹ := inv_pos.2 hr2
    have hΓ : ∀ v, ‖christoffel g y v v‖ ≤ 3 * K * ‖v‖ * ‖v‖ := fun v => by
      have hs := hg.smul hk
      rw [← hg.christoffel_smul hk hy]
      refine norm_christoffel_le (hs.isInvertible hy) (fun w => ?_) ?_ v v
      · show _ ≤ (r ^ 2)⁻¹ * g y w w
        rw [le_inv_mul_iff₀ hr2]
        linarith [hlo w]
      · rw [fderiv_fun_const_smul ((hg.contDiffAt hy).differentiableAt (by simp)), norm_smul,
          Real.norm_of_nonneg hk.le, inv_mul_le_iff₀ hr2, mul_comm]
        exact hd
    refine (abs_lap_le hg hy (B := 2 * (C₂ + 3 * K * C₁) / r ^ 2) fun v => ?_).trans ?_
    · rw [sum_hess_eq hg hb2.contDiffOn hy]
      set f : Space n → ℝ := fun z => β z ^ 2 / 2
      have h1 : |fderiv ℝ (fderiv ℝ f) y v v| ≤ C₂ * ‖v‖ * ‖v‖ :=
        ((fderiv ℝ (fderiv ℝ f) y).le_opNorm₂ v v).trans (by gcongr; exact hC₂ y)
      have h2 : |fderiv ℝ f y (christoffel g y v v)| ≤ C₁ * (3 * K * ‖v‖ * ‖v‖) :=
        ((fderiv ℝ f y).le_opNorm _).trans (mul_le_mul (hC₁ y) (hΓ v) (norm_nonneg _) hC₁0)
      calc _ ≤ _ := abs_sub _ _
        _ ≤ C₂ * ‖v‖ * ‖v‖ + C₁ * (3 * K * ‖v‖ * ‖v‖) := add_le_add h1 h2
        _ = (C₂ + 3 * K * C₁) * ‖v‖ ^ 2 := by ring
        _ ≤ (C₂ + 3 * K * C₁) * (2 / r ^ 2 * g y v v) :=
            mul_le_mul_of_nonneg_left (hgr v) (by positivity)
        _ = _ := by ring
    · rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hr2.le

end Coord

namespace Surgery

open Coord (Space)

/-- A parametrisation with the metric below bounded away from zero is an immersion. -/
theorem injective_mfderiv_of_le_pullback {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Space n) M] [IsManifold (𝓡 n) ∞ M]
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x))
    {φ : Space n → M} {r : ℝ} (hr : 0 < r) {z : Space n}
    (hlo : ∀ v, r ^ 2 / 2 * ‖v‖ ^ 2 ≤ pullback g φ z v v) :
    Function.Injective (mfderiv (𝓡 n) (𝓡 n) φ z) := by
  let A : Space n →L[ℝ] Space n := mfderiv (𝓡 n) (𝓡 n) φ z
  show Function.Injective A
  refine (injective_iff_map_eq_zero A).2 fun v hv => by_contra fun h0 => ?_
  let B : Space n →L[ℝ] Space n →L[ℝ] ℝ := g.inner (φ z)
  have h1 : r ^ 2 / 2 * ‖v‖ ^ 2 ≤ B (A v) (A v) := hlo v
  simp only [hv, map_zero] at h1
  nlinarith [pow_pos (norm_pos_iff.2 h0) 2, pow_pos hr 2]

/-- **The local bound of the entropy, at any scale.** -/
theorem exists_le_entropySq_of_scaled_parametrisation (n : ℕ) (hn : 1 ≤ n) (τmax R₁ : ℝ) :
    ∃ C : ℝ, ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (Space n) M]
      [IsManifold (𝓡 n) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
      (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x))
      (φ : Space n → M) (r : ℝ), 0 < r → ContMDiffOn (𝓡 n) (𝓡 n) ∞ φ (Metric.ball 0 1) →
      InjOn φ (Metric.ball 0 1) →
      (∀ y ∈ Metric.ball (0 : Space n) 1, ∀ v, r ^ 2 / 2 * ‖v‖ ^ 2 ≤ pullback g φ y v v ∧
        pullback g φ y v v ≤ 2 * r ^ 2 * ‖v‖ ^ 2) →
      (∀ y ∈ Metric.ball (0 : Space n) 1, -R₁ ≤ r ^ 2 * Coord.scal (pullback g φ) y) →
      ∀ τ ∈ Ioc 0 (τmax * r ^ 2), ∀ w : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ w →
        tsupport w ⊆ φ '' Metric.ball 0 1 →
        -C * (∫ x, w x ^ 2 ∂(Riemannian.volumeMeasure g)) +
          Real.negMulLog (∫ x, w x ^ 2 ∂(Riemannian.volumeMeasure g)) ≤
            Global.entropySq g τ w := by
  obtain ⟨C, hC⟩ := exists_le_entropySq_of_parametrisation.{u} (n := n) hn one_pos τmax R₁
  refine ⟨C, fun M _ _ _ _ _ _ _ g φ r hr hφ hinj hell hR τ hτ w hw hsupp => ?_⟩
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hk : 0 < (r ^ 2)⁻¹ := inv_pos.2 hr2
  have hd : ∀ y ∈ Metric.ball (0 : Space n) 1, Function.Injective (mfderiv (𝓡 n) (𝓡 n) φ y) :=
    fun y hy => injective_mfderiv_of_le_pullback g hr fun v => (hell y hy v).1
  set g₁ := scaleMetric g (r ^ 2)⁻¹
  have hback : scaleMetric g₁ (r ^ 2) = g := by
    rw [scaleMetric, dif_pos hr2]
    obtain ⟨i, _, _, _, _⟩ := g
    congr 1
    funext x
    ext v w
    simp [g₁, scaleMetric, hk, hr.ne']
  have key := Global.le_entropySq_scaleMetric g₁ (c := r ^ 2) hr2 (τ := τ / r ^ 2) (μ := -C)
    (div_pos hτ.1 hr2)
    (P := fun v => tsupport v ⊆ φ '' Metric.ball 0 1)
    (fun v hv hsv => hC M g₁ φ hφ hinj (fun y hy u => ?_) (τ / r ^ 2)
      ⟨div_pos hτ.1 hr2, (div_le_iff₀ hr2).2 hτ.2⟩ v hv hsv fun x hx => ?_)
    (fun a v hv => tsupport_mul_subset_right.trans hv) hw hsupp
  · rwa [hback, mul_div_cancel₀ _ hr2.ne'] at key
  · have he : comapForm φ g₁ y u u = (r ^ 2)⁻¹ * pullback g φ y u u := by
      exact scaleMetric_inner hk (φ y) _ _
    rw [he]
    obtain ⟨h1, h2⟩ := hell y hy u
    constructor
    · rw [← mul_assoc, ← div_eq_mul_inv, div_mul_eq_mul_div, le_div_iff₀ hr2]
      linarith
    · rw [inv_mul_le_iff₀ hr2]
      linarith
  · obtain ⟨z, hz, rfl⟩ := hsv (subset_tsupport v hx)
    rw [Global.scal_scaleMetric hk, inv_inv, ← scal_pullback_of_contMDiffOn g Metric.isOpen_ball hφ
      hd hz]
    exact hR z hz

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space n) M]
  [IsManifold (𝓡 n) ∞ M] {φ : Space n → M} {U : Set (Space n)}

/-- An injective parametrisation by an open set carries a function with compact support in it to
the manifold. -/
theorem exists_bump_transfer [T2Space M] (hU : IsOpen U) (hφ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ φ U)
    (hinj : InjOn φ U) (hd : ∀ z ∈ U, Function.Injective (mfderiv (𝓡 n) (𝓡 n) φ z))
    {b : Space n → ℝ} (hb : ContDiff ℝ ∞ b) (hcb : IsCompact (tsupport b)) (hbU : tsupport b ⊆ U) :
    ∃ η : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ η ∧ (∀ z ∈ U, η (φ z) = b z) ∧
      tsupport η ⊆ φ '' tsupport b ∧ ∀ p, η p = 0 ∨ ∃ z ∈ U, φ z = p ∧ η p = b z := by
  have hbij : ∀ z ∈ U, Function.Bijective (mfderiv (𝓡 n) (𝓡 n) φ z) := fun z hz => by
    let A : Space n →L[ℝ] Space n := mfderiv (𝓡 n) (𝓡 n) φ z
    exact ⟨hd z hz, (LinearMap.injective_iff_surjective (f := (A : Space n →ₗ[ℝ] Space n))).1
      (hd z hz)⟩
  obtain ⟨e, hes, het, hee, -, hes'⟩ := Manifold.exists_openPartialHomeomorph_of_injOn hU hinj
    fun z hz => Port.isLocalDiffeomorphAt_of_bijective_mfderiv_of_isInteriorPoint
      BoundarylessManifold.isInteriorPoint (hU.mem_nhds hz) hφ (hbij z hz)
  have hK : IsClosed (φ '' tsupport b) :=
    (hcb.image_of_continuousOn (hφ.continuousOn.mono hbU)).isClosed
  set η : M → ℝ := e.target.indicator (b ∘ e.symm) with hηdef
  have hval : ∀ z ∈ U, η (φ z) = b z := fun z hz => by
    rw [← hee, hηdef, indicator_of_mem (e.map_source (hes ▸ hz)), Function.comp_apply,
      e.left_inv (hes ▸ hz)]
  have hoff : ∀ p ∉ φ '' tsupport b, η p = 0 := fun p hp => indicator_apply_eq_zero.2 fun hpt => by
    show b (e.symm p) = 0
    refine image_eq_zero_of_notMem_tsupport fun hs => hp ⟨e.symm p, hs, ?_⟩
    rw [← hee]
    exact e.right_inv hpt
  have hoff' : ∀ p ∉ φ '' tsupport b, η =ᶠ[𝓝 p] fun _ => 0 := fun p hp =>
    mem_of_superset (hK.isOpen_compl.mem_nhds hp) hoff
  refine ⟨η, fun p => ?_, hval, closure_minimal (fun p hp => by_contra fun h => hp (hoff p h)) hK,
    fun p => ?_⟩
  · by_cases hp : p ∈ φ '' tsupport b
    · obtain ⟨z, hz, rfl⟩ := hp
      have hpt : φ z ∈ e.target := het ▸ mem_image_of_mem φ (hbU hz)
      exact ((hb.contMDiff _).comp (φ z) (hes'.contMDiffAt (e.open_target.mem_nhds hpt))
        ).congr_of_eventuallyEq
          (mem_of_superset (e.open_target.mem_nhds hpt) fun q hq => indicator_of_mem hq _)
    · exact contMDiffAt_const.congr_of_eventuallyEq (hoff' p hp)
  · by_cases hp : p ∈ φ '' tsupport b
    · obtain ⟨z, hz, rfl⟩ := hp
      exact Or.inr ⟨z, hbU hz, rfl, hval z (hbU hz)⟩
    · exact Or.inl (hoff p hp)

variable (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x))
  {η : M → ℝ} {b : Space n → ℝ}

/-- The Laplacian of a function read through an immersion is that of the pullback metric. -/
theorem lap_eq_pullback (hU : IsOpen U) (hφ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ φ U)
    (hd : ∀ z ∈ U, Function.Injective (mfderiv (𝓡 n) (𝓡 n) φ z))
    (hη : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ η) (hb : ∀ z ∈ U, η (φ z) = b z) {z : Space n} (hz : z ∈ U) :
    Global.lap g η (φ z) = Coord.lap (pullback g φ) b z := by
  set e := chartAt (Space n) (φ z)
  have he : e ∈ atlas (Space n) M := chart_mem_atlas _ _
  have hye : φ z ∈ e.source := mem_chart_source _ _
  obtain ⟨hτ, hp⟩ := pullsBackNear_pullback_of_contMDiffOn g hU hφ hz he hye
  refine (Coord.lap_pullback (isMetricOn_pullback_of_injective_mfderiv g hU hφ hd)
    (isMetricOn_chartMetric g he) hz (e.map_source hye) (hτ.of_le (WithTop.coe_le_coe.2 le_top))
    hp (f' := η ∘ e.symm) (((Global.contDiffOn_comp_symm he hη).contDiffAt
      (e.open_target.mem_nhds (e.map_source hye))).of_le (WithTop.coe_le_coe.2 le_top)) ?_).symm
  filter_upwards [(hφ.continuousOn.continuousAt (hU.mem_nhds hz)).preimage_mem_nhds
    (e.open_source.mem_nhds hye), hU.mem_nhds hz] with w hw hwU
  show b w = η (e.symm (e (φ w)))
  rw [e.left_inv hw, hb w hwU]

/-- The gradient of a function read through an immersion is that of the pullback metric. -/
theorem gradInner_eq_pullback (hU : IsOpen U) (hφ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ φ U)
    (hd : ∀ z ∈ U, Function.Injective (mfderiv (𝓡 n) (𝓡 n) φ z))
    (hη : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ η) (hb : ∀ z ∈ U, η (φ z) = b z) {z : Space n} (hz : z ∈ U) :
    Global.gradInner g η η (φ z) = Coord.gradInner (pullback g φ) b b z := by
  set e := chartAt (Space n) (φ z)
  have he : e ∈ atlas (Space n) M := chart_mem_atlas _ _
  have hye : φ z ∈ e.source := mem_chart_source _ _
  obtain ⟨hτ, hp⟩ := pullsBackNear_pullback_of_contMDiffOn g hU hφ hz he hye
  have hd' : DifferentiableAt ℝ (η ∘ e.symm) (e (φ z)) :=
    Coord.differentiableAt_of_contDiffOn e.open_target (Global.contDiffOn_comp_symm he hη)
      (e.map_source hye)
  have hev : b =ᶠ[𝓝 z] (η ∘ e.symm) ∘ (e ∘ φ) := by
    filter_upwards [(hφ.continuousOn.continuousAt (hU.mem_nhds hz)).preimage_mem_nhds
      (e.open_source.mem_nhds hye), hU.mem_nhds hz] with w hw hwU
    show b w = η (e.symm (e (φ w)))
    rw [e.left_inv hw, hb w hwU]
  exact (Coord.gradInner_pullback (isMetricOn_pullback_of_injective_mfderiv g hU hφ hd) hz
    (hτ.differentiableAt (by simp)) hp hd' hd' hev hev).symm

end Surgery

end Riemannian
