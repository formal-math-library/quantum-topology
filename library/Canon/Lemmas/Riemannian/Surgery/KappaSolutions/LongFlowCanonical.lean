/-
Canonical neighbourhoods in non-collapsed flows of nonnegative curvature with a long past.
-/
import Canon.Lemmas.Riemannian.Global.Scaling
import Canon.Lemmas.Riemannian.Surgery.Existence.SpatialControl
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.CanonicalScaling
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.Compactness.BoundedCurvature
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.LimitCanonical
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.LongFlowLimit
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.Structure
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.VolumeRatioZero

/-!
# Canonical neighbourhoods in flows of nonnegative curvature with a long past

Let a flow of nonnegative curvature in dimension three live on `[-b, 0]`, obey there the bound
`(t + b) R ≤ b R(·, 0)` of the trace Harnack inequality, be non-collapsed below the scale `ρ` and
have bounded curvature at the time `0`. Where `R b` and `R ρ²` are large at the time `0` it looks
like a kappa solution: rescaled to `R = 1` such flows have kappa solutions as limits, first when
`|dR|² ≤ C R³` at the larger curvatures of the slice, and a point that is almost the largest among
those violating this bound shows that it always holds.

* `Riemannian.KappaSolutions.IsNoncollapsedPast`: the flows, with their rescalings.
* `Riemannian.KappaSolutions.exists_isKappaSolution_limit`: the limits.
* `Riemannian.KappaSolutions.exists_gradInner_scal_le_of_past`: the gradient bound.
* `Riemannian.KappaSolutions.exists_isCanonicalAt_of_past`: the canonical neighbourhoods.
-/

open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

universe u

noncomputable section

namespace Riemannian.KappaSolutions

open Coord (Space)

section Past

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
  [MeasurableSpace M] [BorelSpace M]

/-- A flow of nonnegative curvature on `[-b, 0]` with `(t + b) R ≤ b R(·, 0)`, complete and of
bounded curvature at the time `0` and `κ`-non-collapsed below the scale `ρ`. -/
structure IsNoncollapsedPast (κ ρ b : ℝ)
    (g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)) :
    Prop where
  /-- It is a Ricci flow. -/
  flow : IsRicciFlowOn g (Icc (-b) 0)
  /-- The last slice is complete. -/
  isComplete : IsComplete (g 0)
  /-- The curvature is nonnegative. -/
  nonneg : ∀ t ∈ Icc (-b) 0, HasNonnegSectionalCurvature (g t)
  /-- The bound of the trace Harnack inequality. -/
  harnack : ∀ y, ∀ t ∈ Icc (-b) 0,
    Global.scal (g t) y * (t + b) ≤ Global.scal (g 0) y * b
  /-- The curvature of the last slice is bounded. -/
  bounded : ∃ B, ∀ y, Global.scal (g 0) y ≤ B
  /-- Balls of radius at most `ρ` are not collapsed. -/
  noncollapsed : ∀ t ∈ Icc (-b) 0, ∀ (y : M) (r : ℝ), 0 < r → r ≤ ρ →
    (∀ z ∈ ball (g t) y r, curvatureNorm (g t) z ≤ (r ^ 2)⁻¹) →
    ENNReal.ofReal (κ * r ^ 3) ≤ Riemannian.volumeMeasure (g t) (ball (g t) y r)

variable {κ ρ b : ℝ}
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)}

theorem IsNoncollapsedPast.zero_mem (h : IsNoncollapsedPast κ ρ b g) : (0 : ℝ) ∈ Icc (-b) 0 := by
  obtain ⟨t, ht⟩ := h.flow.nontrivial.nonempty
  exact ⟨ht.1.trans ht.2, le_rfl⟩

/-- The rescaling by `Q` multiplies `b` by `Q` and `ρ` by `√Q`. -/
theorem IsNoncollapsedPast.rescale (h : IsNoncollapsedPast κ ρ b g) {Q : ℝ} (hQ : 0 < Q) :
    IsNoncollapsedPast κ (√Q * ρ) (Q * b) (fun t => scaleMetric (g (Q⁻¹ * t)) Q) := by
  have hmem : ∀ t ∈ Icc (-(Q * b)) 0, Q⁻¹ * t ∈ Icc (-b) 0 := fun t ht => by
    rw [inv_mul_eq_div, mem_Icc, le_div_iff₀ hQ, div_le_iff₀ hQ, zero_mul]
    exact ⟨by linarith [ht.1, mul_comm b Q], ht.2⟩
  refine ⟨?_, ?_, fun t ht => (h.nonneg _ (hmem t ht)).scaleMetric hQ, fun y t ht => ?_, ?_,
    fun t ht y r hr hrρ hball => ?_⟩
  · have h1 := h.flow.rescale (inv_pos.2 hQ)
    rw [inv_inv] at h1
    convert h1 using 1
    ext t
    simp only [mem_preimage, mem_Icc, inv_mul_eq_div, le_div_iff₀ hQ, div_le_iff₀ hQ, zero_mul]
    rw [neg_mul, mul_comm b]
  · simp only [mul_zero]
    exact h.isComplete.scaleMetric hQ
  · rw [Global.scal_scaleMetric hQ, Global.scal_scaleMetric hQ, mul_zero]
    calc Q⁻¹ * Global.scal (g (Q⁻¹ * t)) y * (t + Q * b)
        = Global.scal (g (Q⁻¹ * t)) y * (Q⁻¹ * t + b) := by field_simp
      _ ≤ Global.scal (g 0) y * b := h.harnack y _ (hmem t ht)
      _ = Q⁻¹ * Global.scal (g 0) y * (Q * b) := by field_simp
  · obtain ⟨B, hB⟩ := h.bounded
    refine ⟨Q⁻¹ * B, fun y => ?_⟩
    rw [Global.scal_scaleMetric hQ, mul_zero]
    exact mul_le_mul_of_nonneg_left (hB y) (inv_pos.2 hQ).le
  · have hs : 0 < √Q := Real.sqrt_pos.2 hQ
    obtain ⟨s, rfl⟩ : ∃ s, r = √Q * s := ⟨r / √Q, by field_simp⟩
    have hs0 : 0 < s := pos_of_mul_pos_right hr hs.le
    simp only [ball_scaleMetric hQ] at hball ⊢
    rw [volumeMeasure_scaleMetric hQ, Measure.smul_apply, smul_eq_mul]
    have hsol := h.noncollapsed _ (hmem t ht) y s hs0 (le_of_mul_le_mul_left hrρ hs) fun z hz => by
      have h1 := hball z hz
      rw [curvatureNorm_scaleMetric hQ, mul_pow, Real.sq_sqrt hQ.le, mul_inv] at h1
      exact le_of_mul_le_mul_left h1 (inv_pos.2 hQ)
    calc ENNReal.ofReal (κ * (√Q * s) ^ 3)
        = ENNReal.ofReal (√Q ^ 3) * ENNReal.ofReal (κ * s ^ 3) := by
          rw [← ENNReal.ofReal_mul (by positivity), mul_pow]
          congr 1
          ring
      _ ≤ _ := by gcongr

omit [MeasurableSpace M] [BorelSpace M] in
/-- The cube of the scale comes out of `|dR|²`. -/
theorem gradInner_scal_scaleMetric {Q : ℝ} (hQ : 0 < Q)
    (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)) (x : M) :
    Global.gradInner (scaleMetric g Q) (Global.scal (scaleMetric g Q))
        (Global.scal (scaleMetric g Q)) x =
      Q⁻¹ ^ 3 * Global.gradInner g (Global.scal g) (Global.scal g) x := by
  rw [show Global.scal (scaleMetric g Q) = fun y => Q⁻¹ * Global.scal g y from
      funext fun y => Global.scal_scaleMetric hQ y, Global.gradInner_scaleMetric _ hQ,
    Global.gradInner_const_mul_self _ (Global.contMDiff_scal g)]
  ring

end Past

/-- **Kappa solutions as limits.** Flows with longer and longer pasts, non-collapsed below larger
and larger scales, with `R = 1` at the base points and `|dR|² ≤ C₁ R³` where `R > 2`, have a
subsequence whose last slices converge to that of a kappa solution. -/
theorem exists_isKappaSolution_limit {κ C₁ : ℝ} (hκ : 0 < κ) (hC₁ : 0 ≤ C₁)
    (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)] [∀ i, T2Space (M i)]
    [∀ i, ConnectedSpace (M i)] [∀ i, ChartedSpace (Space 3) (M i)]
    [∀ i, IsManifold (𝓡 3) ∞ (M i)] [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]
    (g : ∀ i, ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
      (fun x : M i => TangentSpace (𝓡 3) x))
    (x : ∀ i, M i) {b ρ : ℕ → ℝ} (hb : Tendsto b atTop atTop) (hρ : Tendsto ρ atTop atTop)
    (h : ∀ i, IsNoncollapsedPast κ (ρ i) (b i) (g i)) (hρ1 : ∀ i, 1 ≤ ρ i)
    (hor : ∀ i, Manifold.IsOrientableB (𝓡 3) (M i))
    (hx : ∀ i, Global.scal (g i 0) (x i) = 1)
    (hgrad : ∀ i z, 2 < Global.scal (g i 0) z →
      Global.gradInner (g i 0) (Global.scal (g i 0)) (Global.scal (g i 0)) z ≤
        C₁ * Global.scal (g i 0) z ^ 3) :
    ∃ (φ : ℕ → ℕ) (H : Type) (_ : MetricSpace H) (_ : ConnectedSpace H) (_ : ProperSpace H)
      (_ : ChartedSpace (Space 3) H) (_ : IsManifold (𝓡 3) ∞ H)
      (_ : MeasurableSpace H) (_ : BorelSpace H)
      (hH : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
        (fun y : H => TangentSpace (𝓡 3) y)) (p : H) (F : ∀ i, H → M (φ i)),
      StrictMono φ ∧ IsKappaSolution κ hH ∧ Manifold.IsOrientableB (𝓡 3) H ∧
      (letI : RiemannianBundle (fun y : H => TangentSpace (𝓡 3) y) := ⟨(hH 0).toRiemannianMetric⟩
        ∀ a c : H, Manifold.riemannianEDist (𝓡 3) a c = ENNReal.ofReal (dist a c)) ∧
      Global.scal (hH 0) p = 1 ∧
      IsPointedLimit atTop (fun i => g (φ i) 0) (fun i => x (φ i)) (hH 0) p F := by
  set r₀ := min (1 / 5) (1 / (√C₁ * 2 + 1))
  have hr₀ : 0 < r₀ := lt_min (by norm_num) (by positivity)
  have hr₀5 : r₀ ≤ 1 / 5 := min_le_left _ _
  have hsmall : √C₁ * r₀ * √(3 : ℝ) ≤ 1 := by
    have h3 : √(3 : ℝ) ≤ 2 := by rw [Real.sqrt_le_left zero_le_two]; norm_num
    have h1 := mul_le_mul_of_nonneg_left (min_le_right (1 / 5) (1 / (√C₁ * 2 + 1)))
      (show 0 ≤ √C₁ * 2 by positivity)
    have h2 : √C₁ * 2 * (1 / (√C₁ * 2 + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]
      linarith
    calc √C₁ * r₀ * √(3 : ℝ) ≤ √C₁ * r₀ * 2 :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = √C₁ * 2 * r₀ := by ring
      _ ≤ 1 := h1.trans h2
  obtain ⟨φ, H, iH, iCo, iP, iC, iM, iMe, iB, hH, p, F, hφ, hd, horH, hflow, hprop, hlim⟩ :=
    exists_longFlowLimit (fun _ _ => hasZeroVolumeRatio_three) hr₀
      (mul_pos hκ (pow_pos hr₀ 3)) M g x hb hρ (fun i => (h i).flow)
      (fun i => (h i).isComplete) (fun i => (h i).nonneg) (fun i => (h i).harnack) hor
      (fun i => (h i).noncollapsed 0 (h i).zero_mem (x i) r₀ hr₀
        ((hr₀5.trans (by norm_num)).trans (hρ1 i)) fun z hz => by
          have hnn := (h i).nonneg 0 (h i).zero_mem
          have h12 : Global.scal (g i 0) z ≤ 4 * 3 := Surgery.le_four_mul_of_gradInner_le
            ((Global.contMDiff_scal (g := g i 0)).of_le (by simp)) hC₁ three_pos
            (fun y hy => hgrad i y (by linarith)) (by rw [hx]; norm_num) hz hsmall
          refine (hnn.curvatureNorm_le z).trans ?_
          have h3 : √(3 : ℝ) ≤ 2 := by rw [Real.sqrt_le_left zero_le_two]; norm_num
          have h4 : r₀ ^ 2 ≤ (24 : ℝ)⁻¹ :=
            (pow_le_pow_left₀ hr₀.le hr₀5 2).trans (by norm_num)
          calc √3 * Global.scal (g i 0) z ≤ 2 * (4 * 3) :=
                mul_le_mul h3 h12 (hnn.scal_nonneg z) zero_le_two
            _ ≤ (r₀ ^ 2)⁻¹ := by
                rw [le_inv_comm₀ (by norm_num) (pow_pos hr₀ 2)]
                norm_num at h4 ⊢
                linarith)
      (fun i => (h i).noncollapsed)
  have hF := hlim 0 le_rfl
  have hp : Global.scal (hH 0) p = 1 := tendsto_nhds_unique (hF.tendsto_scal p)
    (tendsto_const_nhds.congr' (hF.base.mono fun i hi => by simp only [hi, hx]))
  obtain ⟨B, hB⟩ := exists_scal_le_of_ancient (hasCylinderRigidity κ) hκ hflow
    (fun t ht => (hprop t ht).1)
    (fun t ht => (hprop t ht).2.1) (fun t ht => (hprop t ht).2.2.1)
    (fun t ht => (hprop t ht).2.2.2)
  exact ⟨φ, H, iH, iCo, iP, iC, iM, iMe, iB, hH, p, F, hφ,
    .of_flow hκ hflow (fun t ht => (hprop t ht).1) (fun t ht => (hprop t ht).2.1)
      (fun t ht y => ((hprop t ht).2.2.1 y).trans (hB y)) (x₀ := p) (hp ▸ one_pos)
      (fun t ht => (hprop t ht).2.2.2), horH, hd, hp, hF⟩

/-- **The gradient bound.** Where `R b` and `R ρ²` are large, `|dR|² ≤ C R³`. -/
theorem exists_gradInner_scal_le_of_past {κ : ℝ} (hκ : 0 < κ) :
    ∃ C L : ℝ, 0 < C ∧ 0 < L ∧ ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
      [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
      (g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x))
      (ρ b : ℝ), Manifold.IsOrientableB (𝓡 3) M → 0 < ρ → IsNoncollapsedPast κ ρ b g →
      ∀ x, L ≤ Global.scal (g 0) x * b → L ≤ Global.scal (g 0) x * ρ ^ 2 →
        Global.gradInner (g 0) (Global.scal (g 0)) (Global.scal (g 0)) x ≤
          C * Global.scal (g 0) x ^ 3 := by
  obtain ⟨C, hC, hbd⟩ := exists_derivative_bounds_three.{0} κ
  by_contra! hno
  have hseq : ∀ i : ℕ, ∃ (M : Type u) (_ : TopologicalSpace M) (_ : T2Space M)
      (_ : ConnectedSpace M) (_ : ChartedSpace (Space 3) M) (_ : IsManifold (𝓡 3) ∞ M)
      (_ : MeasurableSpace M) (_ : BorelSpace M)
      (g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x))
      (ρ b : ℝ) (y : M), Manifold.IsOrientableB (𝓡 3) M ∧ (i : ℝ) + 1 ≤ b ∧
      √((i : ℝ) + 1) ≤ ρ ∧ IsNoncollapsedPast κ ρ b g ∧ Global.scal (g 0) y = 1 ∧
      C + 1 < Global.gradInner (g 0) (Global.scal (g 0)) (Global.scal (g 0)) y ∧
      ∀ z, 2 < Global.scal (g 0) z →
        Global.gradInner (g 0) (Global.scal (g 0)) (Global.scal (g 0)) z ≤
          (C + 1) * Global.scal (g 0) z ^ 3 := by
    intro i
    obtain ⟨M, _, _, _, _, _, _, _, g, ρ, b, hor, hρ, h, x, hxb, hxρ, hxC⟩ :=
      hno (C + 1) ((i : ℝ) + 1) (by linarith) (by positivity)
    have hi : (0 : ℝ) < i + 1 := by positivity
    have hnn := h.nonneg 0 h.zero_mem
    have hx0 : 0 < Global.scal (g 0) x :=
      pos_of_mul_pos_left (hi.trans_le hxρ) (sq_nonneg ρ)
    obtain ⟨B, hB⟩ := h.bounded
    set S := Global.scal (g 0) '' {z | Global.scal (g 0) x ≤ Global.scal (g 0) z ∧
      (C + 1) * Global.scal (g 0) z ^ 3 <
        Global.gradInner (g 0) (Global.scal (g 0)) (Global.scal (g 0)) z}
    have hS : BddAbove S := ⟨B, by rintro _ ⟨z, -, rfl⟩; exact hB z⟩
    have hSx : Global.scal (g 0) x ∈ S := mem_image_of_mem _ ⟨le_rfl, hxC⟩
    obtain ⟨_, ⟨y, ⟨hxy, hyC⟩, rfl⟩, hy⟩ := exists_lt_of_lt_csSup ⟨_, hSx⟩
      (show sSup S / 2 < sSup S by linarith [le_csSup hS hSx])
    set Q := Global.scal (g 0) y
    have hQ : 0 < Q := hx0.trans_le hxy
    refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, _, _, _, y, hor, ?_, ?_, h.rescale hQ, ?_, ?_, fun z hz => ?_⟩
    · have hb0 : 0 ≤ b := neg_nonpos.1 h.zero_mem.1
      exact hxb.trans (mul_le_mul_of_nonneg_right hxy hb0)
    · rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hQ.le]
      exact hxρ.trans (mul_le_mul_of_nonneg_right hxy (sq_nonneg ρ))
    · simp only [mul_zero]
      rw [Global.scal_scaleMetric hQ, inv_mul_cancel₀ hQ.ne']
    · simp only [mul_zero, gradInner_scal_scaleMetric hQ]
      rw [inv_pow, lt_inv_mul_iff₀ (pow_pos hQ 3), mul_comm]
      exact hyC
    · simp only [mul_zero, gradInner_scal_scaleMetric hQ, Global.scal_scaleMetric hQ] at hz ⊢
      rw [mul_pow, mul_left_comm]
      refine mul_le_mul_of_nonneg_left (le_of_not_gt fun hzC => ?_)
        (pow_nonneg (inv_nonneg.2 hQ.le) 3)
      have h2 : 2 * Q < Global.scal (g 0) z := by
        rw [lt_inv_mul_iff₀ hQ] at hz
        linarith
      linarith [le_csSup hS (mem_image_of_mem (Global.scal (g 0))
        (show z ∈ {z | _ ∧ _} from ⟨by linarith, hzC⟩))]
  choose M iT iH iC iCh iM iMe iB g ρ b y hor hb hρ h h1 hviol hgrad using hseq
  have htop : Tendsto (fun i : ℕ => (i : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  obtain ⟨φ, H, _, _, _, _, _, _, _, hH, p, F, hφ, hK, horH, hd, hp, hF⟩ :=
    exists_isKappaSolution_limit hκ (C₁ := C + 1) (by linarith) M g y
      (tendsto_atTop_mono hb htop) (tendsto_atTop_mono hρ (Real.tendsto_sqrt_atTop.comp htop)) h
      (fun i => (Real.one_le_sqrt.2 (by simp)).trans (hρ i)) hor h1 hgrad
  have hle := (hbd H hH hK horH 0 le_rfl p).1
  rw [hp, one_pow, mul_one] at hle
  have hge : C + 1 ≤ Global.gradInner (hH 0) (Global.scal (hH 0)) (Global.scal (hH 0)) p :=
    ge_of_tendsto (hF.tendsto_gradInner_scal p) (hF.base.mono fun i hi => by
      rw [hi]
      exact (hviol (φ i)).le)
  linarith

/-- **Canonical neighbourhoods.** For every `ε` there are `C` and `L` such that in every oriented
flow with a long non-collapsed past the points with `R b ≥ L` and `R ρ² ≥ L` at the last time have
canonical neighbourhoods with the constants `ε`, `C`. -/
theorem exists_isCanonicalAt_of_past {κ ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε) :
    ∃ C L : ℝ, 1 ≤ C ∧ 0 < L ∧ ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
      [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
      (g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x))
      (ρ b : ℝ), Manifold.IsOrientableB (𝓡 3) M → 0 < ρ → IsNoncollapsedPast κ ρ b g →
      ∀ x, L ≤ Global.scal (g 0) x * b → L ≤ Global.scal (g 0) x * ρ ^ 2 →
        Surgery.IsCanonicalAt (g 0) ε C x := by
  obtain ⟨C, hC, hcan⟩ := exists_eventually_isCanonicalAt.{u, 0} (hasPrecompactness κ)
    (hasCylinderRigidity κ) hε
  obtain ⟨C₁, L₁, hC₁, hL₁, hgradC⟩ := exists_gradInner_scal_le_of_past.{u} hκ
  by_contra! hno
  have hseq : ∀ i : ℕ, ∃ (M : Type u) (_ : TopologicalSpace M) (_ : T2Space M)
      (_ : ConnectedSpace M) (_ : ChartedSpace (Space 3) M) (_ : IsManifold (𝓡 3) ∞ M)
      (_ : MeasurableSpace M) (_ : BorelSpace M)
      (g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x))
      (ρ b : ℝ) (y : M), Manifold.IsOrientableB (𝓡 3) M ∧ (i : ℝ) + 1 ≤ b ∧
      √((i : ℝ) + 1) ≤ ρ ∧ IsNoncollapsedPast κ ρ b g ∧ Global.scal (g 0) y = 1 ∧
      ¬ Surgery.IsCanonicalAt (g 0) ε ((i : ℝ) + 1) y ∧
      ∀ z, 2 < Global.scal (g 0) z →
        Global.gradInner (g 0) (Global.scal (g 0)) (Global.scal (g 0)) z ≤
          C₁ * Global.scal (g 0) z ^ 3 := by
    intro i
    obtain ⟨M, _, _, _, _, _, _, _, g, ρ, b, hor, hρ, h, x, hxb, hxρ, hxC⟩ :=
      hno ((i : ℝ) + 1) (max L₁ ((i : ℝ) + 1)) (by simp) (lt_max_of_lt_left hL₁)
    set Q := Global.scal (g 0) x
    have hQ : 0 < Q :=
      pos_of_mul_pos_left ((lt_max_of_lt_left hL₁).trans_le hxρ) (sq_nonneg ρ)
    refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, _, _, _, x, hor, (le_max_right _ _).trans hxb, ?_,
      h.rescale hQ, ?_, fun hcanQ => hxC ?_, fun z hz => ?_⟩
    · rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hQ.le]
      exact (le_max_right _ _).trans hxρ
    · simp only [mul_zero]
      rw [Global.scal_scaleMetric hQ, inv_mul_cancel₀ hQ.ne']
    · simp only [mul_zero] at hcanQ
      exact hcanQ.of_scaleMetric hQ
    · simp only [mul_zero, gradInner_scal_scaleMetric hQ, Global.scal_scaleMetric hQ] at hz ⊢
      rw [mul_pow, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (inv_nonneg.2 hQ.le) 3)
      have hzQ : Q ≤ Global.scal (g 0) z := by
        rw [lt_inv_mul_iff₀ hQ] at hz
        linarith
      exact hgradC M g ρ b hor hρ h z
        (((le_max_left _ _).trans hxb).trans
          (mul_le_mul_of_nonneg_right hzQ (neg_nonpos.1 h.zero_mem.1)))
        (((le_max_left _ _).trans hxρ).trans (mul_le_mul_of_nonneg_right hzQ (sq_nonneg ρ)))
  choose M iT iH iC iCh iM iMe iB g ρ b y hor hb hρ h h1 hviol hgrad using hseq
  have htop : Tendsto (fun i : ℕ => (i : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  obtain ⟨φ, H, _, _, _, _, _, _, _, hH, p, F, hφ, hK, horH, hd, hp, hF⟩ :=
    exists_isKappaSolution_limit hκ hC₁.le M g y
      (tendsto_atTop_mono hb htop) (tendsto_atTop_mono hρ (Real.tendsto_sqrt_atTop.comp htop)) h
      (fun i => (Real.one_le_sqrt.2 (by simp)).trans (hρ i)) hor h1 hgrad
  obtain ⟨i, hi, hiC⟩ := ((hcan (fun i => hor (φ i)) hK hd hF hp).and
    (hφ.tendsto_atTop.eventually
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop C))).exists
  exact hviol (φ i) (hi.mono (by rw [h1]; exact one_pos) le_rfl (by linarith))

end Riemannian.KappaSolutions
