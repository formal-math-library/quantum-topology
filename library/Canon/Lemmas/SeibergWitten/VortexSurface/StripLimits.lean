/-
Continuous functions on a strip as fields along a holomorphic curve.
-/
import Canon.Lemmas.Manifold.CompactCutoff
import Canon.Lemmas.SeibergWitten.MovingPath.SolutionMean
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveNorm
import Canon.Lemmas.SeibergWitten.VortexSurface.StripLift
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# Continuous functions on a strip

Smooth functions on a strip are fields along the curve over it. Continuous functions with compact
support are uniform limits of smooth ones, and the norms in mean square of the fields converge.

## Main result

* `SeibergWitten.VortexSurface.IsStripLift.exists_tendsto`
-/

open Complex Filter MeasureTheory SeibergWitten.DiscSurface SeibergWitten.LargeField Set Topology
open FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {g : ℕ}

/-- The size of a linear map on vectors with small coordinates. -/
private theorem norm_apply_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : EuclideanSpace ℂ (Fin g) →L[ℝ] F) {w : EuclideanSpace ℂ (Fin g)} {M : ℝ}
    (hw : ∀ i, ‖w i‖ ≤ M) {x : Fin g × Fin 2 → F}
    (hx : ∀ j, w j.1 ≠ 0 → T (EuclideanSpace.single j.1 (![1, I] j.2)) = x j) :
    ‖T w‖ ≤ M * ∑ j, ‖x j‖ := by
  have h1 : w = ∑ j : Fin g × Fin 2, (![(w j.1).re, (w j.1).im] j.2 : ℝ) •
      EuclideanSpace.single j.1 (![1, I] j.2 : ℂ) := by
    refine PiLp.ext fun i => ?_
    simp [Fintype.sum_prod_type, Pi.single_apply, Finset.sum_add_distrib, Complex.re_add_im]
  have h2 (z : ℂ) : ∀ s, ‖(![z.re, z.im] s : ℝ)‖ ≤ ‖z‖ :=
    Fin.forall_fin_two.2 ⟨abs_re_le_norm z, abs_im_le_norm z⟩
  rw [h1, map_sum, Finset.mul_sum]
  refine norm_sum_le_of_le _ fun j _ => ?_
  rw [map_smul, norm_smul]
  obtain h3 | h3 := eq_or_ne (w j.1) 0
  · exact (mul_nonpos_of_nonpos_of_nonneg ((h2 _ _).trans_eq (by rw [h3, norm_zero]))
      (norm_nonneg _)).trans (mul_nonneg ((norm_nonneg _).trans (hw j.1)) (norm_nonneg _))
  · rw [hx j h3]
    exact mul_le_mul_of_nonneg_right ((h2 _ _).trans (hw j.1)) (norm_nonneg _)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {K : ℝ}
  {W : Fin g → Set ℂ} {π : ℝ × Y → ℂ}

/-- The fields of uniformly close functions with the same support are close in mean square. -/
private theorem tendsto_curveIntegral_field (hS : IsCurveSetting he u v Ω σ P B d foot R)
    (hW : ∀ i, IsOpen (W i)) {Λ : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]}
    (hΩ : ∀ i t y, σ t y = 0 → π (t, y) ∈ W i → (t, y) ∈ interior Ω)
    (h : ∀ b : ℂ → EuclideanSpace ℂ (Fin g), (∀ i, IsPlaneTest (W i) fun z => b z i) →
      ∃ f : ℝ → Y → ℍ[ℝ], IsTestField univ f ∧
        (∀ t y, σ t y = 0 → f t y = Λ (t, y) (b (π (t, y)))) ∧
        ∀ Ω' : Set (ℝ × Y), (∀ p : ℝ × Y, ‖σ p.1 p.2‖ < d → π (foot p) ∈ tsupport b → p ∈ Ω') →
          IsTestField Ω' (spread σ d foot f))
    {a : ℂ → EuclideanSpace ℂ (Fin g)} (hac : ∀ i, HasCompactSupport fun z => a z i)
    (haW : ∀ i, tsupport (fun z => a z i) ⊆ W i) {M : ℝ} (hM : ∀ z i, ‖a z i‖ ≤ M)
    {b : ℕ → ℂ → EuclideanSpace ℂ (Fin g)} (hb : ∀ n i, IsPlaneTest (W i) fun z => b n z i)
    (h0 : ∀ n z i, a z i = 0 → b n z i = 0) (hbM : ∀ n z i, ‖b n z i‖ ≤ M)
    (hba : ∀ n z i, ‖b n z i - a z i‖ ≤ 1 / (n + 1)) :
    Tendsto (fun n => curveIntegral e σ foot fun t y => ‖Λ (t, y) (b n (π (t, y)))‖ ^ 2) atTop
      (𝓝 (curveIntegral e σ foot fun t y => ‖Λ (t, y) (a (π (t, y)))‖ ^ 2)) := by
  have hn := contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (hS.field_ne_zero y)
  -- the fields of the constant functions
  choose χ χ1 χ2 χ3 χ4 _ using fun i =>
    Manifold.exists_contMDiff_eq_one_nhdsSet 𝓘(ℝ, ℂ) (hac i).isCompact (hW i) (haW i)
  choose η η1 η2 η3 using fun j : Fin g × Fin 2 =>
    h (fun z => χ j.1 z • EuclideanSpace.single j.1 (![1, I] j.2)) fun i => by
      obtain rfl | hi := eq_or_ne i j.1
      · exact ⟨(χ1 _).contDiff.smul contDiff_const, (χ2 _).smul_right,
          (tsupport_smul_subset_left _ _).trans (χ3 _)⟩
      · simp only [PiLp.smul_apply, PiLp.single_apply, if_neg hi, smul_zero]
        exact ⟨contDiff_const, .zero, by simp [tsupport]⟩
  have hE (j : Fin g × Fin 2) := η3 j univ fun _ _ _ => mem_univ _
  obtain ⟨Z, hZ⟩ : ∃ Z : Set (ℝ × Y), Z = {p : ℝ × Y | σ p.1 p.2 = 0} ∩
    ⋃ j, tsupport fun p : ℝ × Y => spread σ d foot (η j) p.1 p.2 := ⟨_, rfl⟩
  have h1 : IsClosed Z := hZ ▸ (isClosed_eq hS.isNormalSection.contMDiff.continuous
    continuous_const).inter (isClosed_iUnion_of_finite fun i => isClosed_tsupport _)
  have h2 : Z ⊆ Ω := hZ ▸ fun p hp => by
    obtain ⟨j, h2⟩ := mem_iUnion.1 hp.2
    have h3 := (η3 j {p | ‖σ p.1 p.2‖ < d → π (foot p) ∈ W j.1}
      fun p _ hp' _ => χ3 _ (tsupport_smul_subset_left _ _ hp')).2.2 h2 (by
        rw [show σ p.1 p.2 = 0 from hp.1, norm_zero]
        exact hS.isRetraction.pos)
    rw [hS.isRetraction.eq_self p hp.1] at h3
    exact interior_subset (hΩ j.1 p.1 p.2 hp.1 h3)
  have hle {x : ℝ → Y → ℍ[ℝ]} {w : ℝ → Y → EuclideanSpace ℂ (Fin g)} {C : ℝ}
      (hx : ∀ t y, σ t y = 0 → x t y = Λ (t, y) (w t y)) (hw : ∀ t y i, ‖w t y i‖ ≤ C)
      (hwa : ∀ t y i, a (π (t, y)) i = 0 → w t y i = 0) (t : ℝ) (y : Y) :
      ‖spread σ d foot x t y‖ ≤ C * ∑ j, ‖spread σ d foot (η j) t y‖ := by
    obtain h3 | h3 := lt_or_ge ‖σ t y‖ d
    · have h4 := hS.isRetraction.eq_zero (t, y) h3
      simp only [spread, norm_smul, ← Finset.mul_sum]
      rw [mul_left_comm, hx _ _ h4]
      refine mul_le_mul_of_nonneg_left (norm_apply_le _ (hw _ _) fun j hj => ?_) (norm_nonneg _)
      rw [η2 j _ _ h4, (χ4 j.1).self_of_nhdsSet _ (subset_tsupport _ fun h5 => hj (hwa _ _ _ h5)),
        one_smul]
    · simp [spread, tubeCutoff_eq_zero hS.isRetraction.pos
        (show 2 * d / 3 ≤ ‖σ t y‖ by linarith [hS.isRetraction.pos])]
  choose f f1 f2 f3 using fun n => h (b n) (hb n)
  obtain ⟨G, hG⟩ : ∃ G : ℝ → Y → ℍ[ℝ], G = spread σ d foot fun t y => Λ (t, y) (a (π (t, y))) :=
    ⟨_, rfl⟩
  have h3 (n : ℕ) (t : ℝ) (y : Y) : ‖spread σ d foot (f n) t y - G t y‖ ≤
      1 / (n + 1) * ∑ j, ‖spread σ d foot (η j) t y‖ := by
    rw [hG, spread, spread, ← smul_sub]
    exact hle (x := fun t y => f n t y - Λ (t, y) (a (π (t, y))))
      (w := fun t y => b n (π (t, y)) - a (π (t, y))) (fun t y h3 => by rw [f2 n t y h3, map_sub])
        (fun t y => hba n _) (fun t y i h3 => by simp [h3, h0 n _ i h3]) t y
  have h4 (t : ℝ) (y : Y) : ‖G t y‖ ≤ M * ∑ j, ‖spread σ d foot (η j) t y‖ :=
    hG ▸ hle (fun _ _ _ => rfl) (fun t y => hM _) (fun _ _ _ => id) t y
  have h5 (n : ℕ) : IsCompactPath (spread σ d foot (f n)) :=
    (f3 n univ fun _ _ _ => mem_univ _).isCompactPath
  have h6 (C : ℝ) : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) * C) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const C
  have h7 : IsCompactPath G := by
    choose C hC using fun j => (hE j).2.1.exists_bound_of_continuous (hE j).1.continuous
    refine .of_eq_zero (f := fun t y => ∑ j, ‖spread σ d foot (η j) t y‖)
      (.sum .univ fun j _ => (hE j).isCompactPath.of_eq_zero (hE j).1.continuous.norm
        fun t y h => by rw [h, norm_zero]) (TendstoUniformly.continuous
          (F := fun n (p : ℝ × Y) => spread σ d foot (f n) p.1 p.2) (p := atTop)
            (Metric.tendstoUniformly_iff.2 fun ε hε => ?_) (.of_forall fun n => (h5 n).1))
              fun t y h7 => ?_
    · filter_upwards [(h6 (∑ j, C j)).eventually (gt_mem_nhds hε)] with n hn p
      rw [dist_comm, dist_eq_norm]
      exact ((h3 n p.1 p.2).trans (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun j _ => hC j p) (by positivity))).trans_lt hn
    · exact norm_le_zero_iff.1 ((h4 t y).trans_eq (by rw [h7, mul_zero]))
  -- the norms in mean square
  have hEZ (j : Fin g × Fin 2) (t : ℝ) (y : Y) (h0 : σ t y = 0)
      (hj : spread σ d foot (η j) t y ≠ 0) : (t, y) ∈ Z :=
    hZ ▸ ⟨h0, mem_iUnion.2 ⟨j, subset_tsupport (fun p : ℝ × Y => spread σ d foot (η j) p.1 p.2) hj⟩⟩
  have hxZ {x : ℝ → Y → ℍ[ℝ]} {C : ℝ} (hx : ∀ t y, ‖x t y‖ ≤ C * ∑ j, ‖spread σ d foot (η j) t y‖)
      (t : ℝ) (y : Y) (h0 : σ t y = 0) (hxt : x t y ≠ 0) : (t, y) ∈ Z := by
    by_contra h8
    refine hxt (norm_le_zero_iff.1 ((hx t y).trans_eq (mul_eq_zero_of_right _
      (Finset.sum_eq_zero fun j _ => norm_eq_zero.2 ?_))))
    by_contra h9
    exact h8 (hEZ j t y h0 h9)
  have h8 (n : ℕ) := hxZ (hle (f2 n) (fun t y => hbM n _) fun t y => h0 n _)
  have h9 (n : ℕ) : √(curveIntegral e σ foot fun t y => ‖spread σ d foot (f n) t y - G t y‖ ^ 2) ≤
      1 / (n + 1) * ∑ j, √(curveIntegral e σ foot fun t y => ‖spread σ d foot (η j) t y‖ ^ 2) := by
    refine (sqrt_curveIntegral_le_sum hn hn1 hS.contMDiff hS.exists_norm_pathDerivs_le
      hS.dotProduct_self hS.isNormalSection hS.isRetraction hS.exists_norm_le h1 h2
      (f := fun j t y => (1 / ((n : ℝ) + 1)) • spread σ d foot (η j) t y)
      (fun j => (hE j).isCompactPath.of_eq_zero ((hE j).1.continuous.fun_const_smul _)
        fun t y h => by rw [h, smul_zero]) ((h5 n).sub h7)
      (fun j t y h0 hj => hEZ j t y h0 (right_ne_zero_of_smul hj))
      fun t y _ => (h3 n t y).trans_eq ?_).trans_eq ?_
    · simp only [norm_smul, Finset.mul_sum, Real.norm_of_nonneg (show 0 ≤ 1 / ((n : ℝ) + 1) by
        positivity)]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [curveIntegral_norm_smul_sq hn hn1 hS.contMDiff hS.exists_norm_pathDerivs_le
        hS.dotProduct_self hS.isNormalSection hS.isRetraction hS.exists_norm_le h1 h2
          (hE j).isCompactPath (hEZ j), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have h10 : Tendsto (fun n => √(curveIntegral e σ foot fun t y => ‖spread σ d foot (f n) t y‖ ^ 2))
      atTop (𝓝 √(curveIntegral e σ foot fun t y => ‖G t y‖ ^ 2)) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun n => (abs_sub_le_iff.2 ⟨?_, ?_⟩).trans (h9 n)) (h6 _))
    · rw [sub_le_iff_le_add']
      exact sqrt_curveIntegral_le_add hn hn1 hS.contMDiff hS.exists_norm_pathDerivs_le
        hS.dotProduct_self hS.isNormalSection hS.isRetraction hS.exists_norm_le h1 h2
          h7 ((h5 n).sub h7) (h5 n) (hxZ h4) (hxZ (h3 n))
            fun t y _ => norm_le_norm_add_norm_sub' _ _
    · rw [sub_le_iff_le_add']
      exact sqrt_curveIntegral_le_add hn hn1 hS.contMDiff hS.exists_norm_pathDerivs_le
        hS.dotProduct_self hS.isNormalSection hS.isRetraction hS.exists_norm_le h1 h2
          (h5 n) ((h5 n).sub h7) h7 (h8 n) (hxZ (h3 n))
            fun t y _ => norm_le_norm_add_norm_sub _ _
  have h11 {x : ℝ → Y → ℍ[ℝ]} (hx : IsCompactPath x)
      (hxZ : ∀ t y, σ t y = 0 → x t y ≠ 0 → (t, y) ∈ Z) :=
    Real.sq_sqrt (hx.curveIntegral_norm_sq_nonneg hn hn1 hS.contMDiff hS.exists_norm_pathDerivs_le
      hS.dotProduct_self hS.isNormalSection hS.isRetraction hS.exists_norm_le h1 h2 hxZ)
  have h12 := h10.pow 2
  rw [h11 h7 (hxZ h4), funext fun n => h11 (h5 n) (h8 n), hG] at h12
  convert h12 using 1
  · exact funext fun n => hS.curveIntegral_congr fun t y h0 => by
      rw [spread_of_eq_zero hS.isRetraction h0, f2 n t y h0]
  · exact congrArg 𝓝 (hS.curveIntegral_congr fun t y h0 => by
      rw [spread_of_eq_zero hS.isRetraction h0])

variable {L L' : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]}
  {A A' C : ℂ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}

/-- Continuous functions on the strip are limits of smooth ones, also as fields along the curve. -/
theorem IsStripLift.exists_tendsto (h : IsStripLift he u v Ω σ P B d foot K W π L L' A A' C)
    (hS : IsCurveSetting he u v Ω σ P B d foot R) (hW : ∀ i, IsOpen (W i))
    {a : ℂ → EuclideanSpace ℂ (Fin g)} (ha : Continuous a) (hac : HasCompactSupport a)
    (haW : ∀ i, tsupport (fun z => a z i) ⊆ W i) :
    ∃ b : ℕ → ℂ → EuclideanSpace ℂ (Fin g), (∀ n i, IsPlaneTest (W i) fun z => b n z i) ∧
      (∀ n z, a z = 0 → b n z = 0) ∧
      Tendsto (fun n => ∫ z, ‖b n z‖ ^ 2) atTop (𝓝 (∫ z, ‖a z‖ ^ 2)) ∧
      Tendsto (fun n => curveIntegral e σ foot fun t y => ‖L (t, y) (b n (π (t, y)))‖ ^ 2) atTop
        (𝓝 (curveIntegral e σ foot fun t y => ‖L (t, y) (a (π (t, y)))‖ ^ 2)) ∧
      Tendsto (fun n => curveIntegral e σ foot fun t y => ‖L' (t, y) (b n (π (t, y)))‖ ^ 2) atTop
        (𝓝 (curveIntegral e σ foot fun t y => ‖L' (t, y) (a (π (t, y)))‖ ^ 2)) := by
  have hac' (i : Fin g) : HasCompactSupport fun z => a z i :=
    hac.comp_left (g := fun w : EuclideanSpace ℂ (Fin g) => w i) rfl
  obtain ⟨b, h1, h2, h3⟩ : ∃ b : ℕ → ℂ → EuclideanSpace ℂ (Fin g),
      (∀ n i, ContDiff ℝ ∞ fun z => b n z i) ∧ (∀ n z i, ‖b n z i - a z i‖ ≤ 1 / (n + 1)) ∧
        ∀ n z i, a z i = 0 → b n z i = 0 := by
    choose b h1 h2 h3 using fun (n : ℕ) (i : Fin g) =>
      ((PiLp.continuous_apply 2 (fun _ => ℂ) i).comp ha).exists_contDiff_approx ⊤
        (continuous_const (y := 1 / ((n : ℝ) + 1))) fun _ => by positivity
    refine ⟨fun n z => .toLp 2 fun i => b n i z, h1, fun n z i =>
      (dist_eq_norm _ _).symm.trans_le (h2 n i z).le, fun n z i h4 => ?_⟩
    by_contra h5
    exact h3 n i h5 h4
  obtain ⟨M, hM⟩ : ∃ M, ∀ z i, ‖a z i‖ ≤ M ∧ ∀ n, ‖b n z i‖ ≤ M := by
    obtain ⟨M, hM⟩ := hac.exists_bound_of_continuous ha
    refine ⟨M + 1, fun z i => ?_⟩
    have h4 := (PiLp.norm_apply_le (a z) i).trans (hM z)
    refine ⟨by linarith, fun n => ?_⟩
    have h5 : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by simp)
    linarith [norm_sub_norm_le (b n z i) (a z i), h2 n z i]
  have h4 (n : ℕ) (i : Fin g) : Function.support (fun z => b n z i) ⊆
      Function.support fun z => a z i := fun z hz h0 => hz (h3 n z i h0)
  have h5 (n : ℕ) (i : Fin g) : IsPlaneTest (W i) fun z => b n z i :=
    ⟨h1 n i, (hac' i).mono (h4 n i), (closure_mono (h4 n i)).trans (haW i)⟩
  refine ⟨b, h5, fun n z h0 => PiLp.ext fun i => h3 n z i (by rw [h0]; rfl), ?_, ?_, ?_⟩
  · simp only [EuclideanSpace.norm_sq_eq]
    refine tendsto_integral_of_dominated_convergence
      ((tsupport a).indicator fun _ => ∑ _ : Fin g, M ^ 2) (fun n => ?_) ?_ (fun n => ?_) ?_
    · exact (continuous_finsetSum _ fun i _ =>
        (h1 n i).continuous.norm.pow 2).aestronglyMeasurable
    · exact (integrable_indicator_iff (isClosed_tsupport a).measurableSet).2
        (integrableOn_const hac.isCompact.measure_ne_top)
    · refine .of_forall fun z => ?_
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)]
      by_cases hz : z ∈ tsupport a
      · rw [indicator_of_mem hz]
        exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ((hM z i).2 n) 2
      · have h6 := image_eq_zero_of_notMem_tsupport hz
        rw [indicator_of_notMem hz]
        exact (Finset.sum_eq_zero fun i _ => by simp [h3 n z i (by simp [h6])]).le
    · refine .of_forall fun z => tendsto_finsetSum _ fun i _ => Tendsto.pow (Tendsto.norm ?_) 2
      exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
        (fun n => h2 n z i) tendsto_one_div_add_atTop_nhds_zero_nat)
  · exact tendsto_curveIntegral_field hS hW h.mem_interior (fun b hb => by
      obtain ⟨η, w, h7, -, -, h8, h9⟩ := h.exists_field b hb
      exact ⟨η, h7, fun t y h0 => (h8 t y h0).1, h9⟩) hac' haW (fun z i => (hM z i).1) h5 h3
        (fun n z i => (hM z i).2 n) h2
  · exact tendsto_curveIntegral_field hS hW h.mem_interior (fun b hb => by
      obtain ⟨w, h7, -, h8, h9⟩ := h.exists_conormal b hb
      exact ⟨w, h7, h8, h9⟩) hac' haW (fun z i => (hM z i).1) h5 h3
        (fun n z i => (hM z i).2 n) h2

end SeibergWitten.VortexSurface
