/-
Crossing of axes is invariant under automorphisms of a cocompact Fuchsian group.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.ScottSwarup.Core.CrossingAxes
import Canon.Lemmas.LowDimensionalTopology.Lerf.ScottSwarup.Periods
import Canon.Lemmas.GroupTheory.WordHyperbolicSurface

/-!
# Automorphisms preserve crossing

Let a group act properly and coboundedly on the hyperbolic plane.  An automorphism `ψ` carries the
orbit points near an axis of `g` near an axis of `ψ g`.  If the axes of `g` and `h` cross, far
points of the second lie on both sides of the first.  If they went to one side of the axis of
`ψ g`, a chain of short steps deep in that side would join them, and `ψ⁻¹` would make of it a
chain of short steps that crosses the axis of `g` far from it.  Hence the images cross.

## Main results

* `LowDimensionalTopology.Lerf.exists_dist_axis_image_le`: points near an axis go near the axis of the image.
* `LowDimensionalTopology.Lerf.IsAxis.range_eq_range`: an element has one axis.
* `LowDimensionalTopology.Lerf.Crosses.map`: automorphisms preserve crossing.
-/

open Set Real
open scoped MatrixGroups UpperHalfPlane

noncomputable section

namespace LowDimensionalTopology.Lerf

/-- A homomorphism carries the orbit points near an axis near the axis of the image. -/
theorem exists_dist_axis_image_le {G H X Y : Type*} [Group G] [Group H] [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (ρ : G →* (X ≃ᵢ X)) {o : X}
    (hfin : ∀ r : ℝ, {g : G | dist o (ρ g o) ≤ r}.Finite) (σ : H →* (Y ≃ᵢ Y)) (p : Y)
    (ψ : G →* H) {g : G} {γ : ℝ → X} {γ' : ℝ → Y} {ℓ ℓ' : ℝ} (hγ : IsAxis (ρ g) γ ℓ)
    (hγ' : IsAxis (σ (ψ g)) γ' ℓ') (E : ℝ) :
    ∃ M : ℝ, ∀ s u, dist (ρ s o) (γ u) ≤ E → ∃ u', dist (σ (ψ s) p) (γ' u') ≤ M := by
  obtain ⟨M, hM⟩ := ((hfin (dist o (γ 0) + (E + ℓ))).image
    fun s => dist (σ (ψ s) p) (γ' 0)).bddAbove
  refine ⟨M, fun s u hs => ?_⟩
  set n := ⌊u / ℓ⌋
  have h1 : dist (ρ (g ^ (-n) * s) o) (γ 0) ≤ E + ℓ := by
    have h2 : dist (ρ (g ^ (-n) * s) o) (γ (u + (-n : ℤ) * ℓ)) = dist (ρ s o) (γ u) := by
      rw [← hγ.zpow_apply (-n) u, map_mul, map_zpow, IsometryEquiv.mul_apply, IsometryEquiv.dist_eq]
    have h3 : dist (γ (u + (-n : ℤ) * ℓ)) (γ 0) ≤ ℓ := by
      have h4 := Int.floor_le (u / ℓ)
      have h5 := Int.lt_floor_add_one (u / ℓ)
      rw [le_div_iff₀ hγ.pos] at h4
      rw [div_lt_iff₀ hγ.pos] at h5
      rw [hγ.dist_eq, sub_zero, abs_le]
      push_cast
      constructor <;> linarith [hγ.pos]
    linarith [dist_triangle (ρ (g ^ (-n) * s) o) (γ (u + (-n : ℤ) * ℓ)) (γ 0)]
  have hle : dist (σ (ψ (g ^ (-n) * s)) p) (γ' 0) ≤ M :=
    hM ⟨_, by
      show dist o _ ≤ _
      linarith [dist_triangle_right o (ρ (g ^ (-n) * s) o) (γ 0)], rfl⟩
  refine ⟨0 + (n : ℤ) * ℓ', le_of_eq_of_le ?_ hle⟩
  rw [← hγ'.zpow_apply n 0, map_mul, map_zpow, map_mul, map_zpow, zpow_neg, IsometryEquiv.mul_apply]
  conv_lhs => rw [← IsometryEquiv.apply_inv_self (σ (ψ g) ^ n) (σ (ψ s) p)]
  exact IsometryEquiv.dist_eq _ _ _

/-- Every line of the plane is a moved imaginary axis. -/
theorem exists_eq_smul_imAxis {γ : ℝ → ℍ} (hγ : ∀ s t, dist (γ s) (γ t) = |s - t|) :
    ∃ (Q : SL(2, ℝ)) (τ : ℝ), τ ^ 2 = 1 ∧ ∀ t, γ t = Q • UpperHalfPlane.imAxis (τ * t) := by
  obtain ⟨M, hM⟩ := MulAction.exists_smul_eq SL(2, ℝ) UpperHalfPlane.I (γ 0)
  obtain ⟨θ, hθ⟩ := Teichmuller.exists_rot_re_eq_zero (M⁻¹ • γ 1)
  set P := Teichmuller.rot θ * M⁻¹ with hP
  set τ := log (P • γ 1).im with hτ
  have h1 : P • γ 1 = UpperHalfPlane.imAxis τ :=
    UpperHalfPlane.eq_imAxis_of_re_eq_zero (by rw [hP, mul_smul]; exact hθ)
  have h0 : P • γ 0 = UpperHalfPlane.imAxis 0 := by
    rw [hP, mul_smul, ← hM, inv_smul_smul, Teichmuller.rot_smul_I]
    exact UpperHalfPlane.ext (Complex.ext (by simp [UpperHalfPlane.imAxis])
      (by simp [UpperHalfPlane.imAxis]))
  have hτ1 : |τ| = 1 := by
    have h := dist_smul P (γ 0) (γ 1)
    rw [h0, h1, UpperHalfPlane.isometry_imAxis.dist_eq, Real.dist_eq, hγ] at h
    simpa using h
  refine ⟨P⁻¹, τ, by rw [← sq_abs, hτ1, one_pow], fun t => ?_⟩
  rw [eq_inv_smul_iff]
  obtain ⟨hre, him⟩ := Teichmuller.re_sq_eq_and_im_eq_of_dist (a := UpperHalfPlane.imAxis 0)
    (b := UpperHalfPlane.imAxis τ) (z := UpperHalfPlane.imAxis (τ * t)) (w := P • γ t) rfl rfl
    (fun h => by
      have h' : (0 : ℝ) = τ := Real.exp_injective (by simpa using h)
      simp [← h'] at hτ1)
    (by rw [← h0, dist_smul, h0, UpperHalfPlane.isometry_imAxis.dist_eq, Real.dist_eq, hγ,
      zero_sub, zero_sub, abs_neg, abs_neg, abs_mul, hτ1, one_mul])
    (by rw [← h1, dist_smul, h1, UpperHalfPlane.isometry_imAxis.dist_eq, Real.dist_eq, hγ,
      show τ - τ * t = τ * (1 - t) by ring, abs_mul, hτ1, one_mul])
  exact UpperHalfPlane.ext (Complex.ext (by simpa using hre) (by simpa using him))

/-- A line lies on the axis of slope zero in some coordinates, and fills it. -/
theorem exists_axisCoord_re_eq_zero_iff {γ : ℝ → ℍ}
    (hγ : ∀ s t, dist (γ s) (γ t) = |s - t|) :
    ∃ P : SL(2, ℝ), ∀ z, (axisCoord (P • z)).re = 0 ↔ z ∈ range γ := by
  obtain ⟨Q, τ, hτ, hQ⟩ := exists_eq_smul_imAxis hγ
  refine ⟨Q⁻¹, fun z => ⟨fun h => ?_, ?_⟩⟩
  · have hz : (Q⁻¹ • z).re = 0 :=
      (div_eq_zero_iff.1 h).resolve_right (Q⁻¹ • z).im_pos.ne'
    refine ⟨τ * log (Q⁻¹ • z).im, ?_⟩
    rw [hQ, ← mul_assoc, ← sq, hτ, one_mul, ← UpperHalfPlane.eq_imAxis_of_re_eq_zero hz,
      smul_inv_smul]
  · rintro ⟨t, rfl⟩
    simp [hQ, axisCoord]

/-- The slope is at most the hyperbolic sine of the distance to the axis. -/
theorem abs_axisCoord_re_le {z a : ℍ} (ha : a.re = 0) :
    |(axisCoord z).re| ≤ sinh (dist a z) := by
  rw [← abs_of_nonneg (sinh_nonneg_iff.2 (dist_nonneg (x := a) (y := z))), ← sq_le_sq, sinh_sq,
    le_sub_iff_add_le, Teichmuller.dist_axis_eq ha]
  show (z.re / z.im) ^ 2 + 1 ≤ _
  have hz := z.im_pos
  have has := a.im_pos
  rw [div_pow, div_add_one (by positivity), div_pow,
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (z.re ^ 2 + z.im ^ 2 - a.im ^ 2), sq_nonneg z.im]

/-- A point is within its slope of the axis. -/
theorem exists_dist_axis_le (z : ℍ) :
    ∃ a : ℍ, a.re = 0 ∧ dist a z ≤ |(axisCoord z).re| := by
  set s := √(z.re ^ 2 + z.im ^ 2)
  have hz := z.im_pos
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs2 : s ^ 2 = z.re ^ 2 + z.im ^ 2 := Real.sq_sqrt (by positivity)
  refine ⟨UpperHalfPlane.mk ⟨0, s⟩ hs, rfl, (self_le_sinh_iff.2 dist_nonneg).trans ?_⟩
  rw [← abs_of_nonneg (sinh_nonneg_iff.2 dist_nonneg), ← sq_le_sq, sinh_sq, sub_le_iff_le_add,
    Teichmuller.dist_axis_eq rfl]
  show _ ≤ (z.re / z.im) ^ 2 + 1
  refine le_of_eq ?_
  show ((z.re ^ 2 + s ^ 2 + z.im ^ 2) / (2 * s * z.im)) ^ 2 = _
  field_simp
  rw [hs2]
  ring

/-- The slope is continuous. -/
theorem continuous_axisCoord_re : Continuous fun z : ℍ => (axisCoord z).re :=
  Complex.continuous_re.comp continuous_axisCoord

/-- Of two points with slopes of different signs each is near the axis. -/
theorem exists_dist_axis_le_dist {a b : ℍ}
    (h : (axisCoord a).re * (axisCoord b).re ≤ 0) :
    ∃ c : ℍ, c.re = 0 ∧ dist a c ≤ dist a b := by
  obtain ⟨f, hf0, hf1, hf⟩ := UpperHalfPlane.exists_segment_dist a b
  have hcont : ContinuousOn (fun t => (axisCoord (f t)).re) (Icc 0 (dist a b)) :=
    continuous_axisCoord_re.comp_continuousOn (Metric.continuousOn_iff.2 fun y hy ε hε =>
      ⟨ε, hε, fun x hx hxy => by rw [hf x hx y hy]; exact hxy⟩)
  obtain ⟨t, ht, ht0⟩ : ∃ t ∈ Icc 0 (dist a b), (axisCoord (f t)).re = 0 := by
    rw [← hf0, ← hf1] at h
    rw [hf0] at h
    rcases mul_nonpos_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact intermediate_value_Icc' dist_nonneg hcont ⟨h2, by simpa [hf0] using h1⟩
    · exact intermediate_value_Icc dist_nonneg hcont ⟨by simpa [hf0] using h1, h2⟩
  refine ⟨f t, (div_eq_zero_iff.1 ht0).resolve_right (f t).im_pos.ne', ?_⟩
  have e := hf 0 ⟨le_rfl, dist_nonneg⟩ t ht
  rw [hf0, zero_sub, abs_neg, abs_of_nonneg ht.1] at e
  rw [e]
  exact ht.2

/-- Two points of slope beyond `N` on one side are joined by short steps through such points. -/
theorem exists_chain_axisCoord {σ N : ℝ} {z w : ℍ} (hz : N ≤ σ * (axisCoord z).re)
    (hw : N ≤ σ * (axisCoord w).re) :
    ∃ (k : ℕ) (f : ℕ → ℍ), 0 < k ∧ f 0 = z ∧ f k = w ∧
      (∀ i < k, dist (f i) (f (i + 1)) ≤ 1) ∧ ∀ i ≤ k, N ≤ σ * (axisCoord (f i)).re := by
  set c : ℝ → ℂ := ⇑(AffineMap.lineMap (k := ℝ) (z : ℂ) (w : ℂ))
  have hcim : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (c t).im := fun t ht =>
    (convex_halfSpace_im_gt 0).lineMap_mem z.im_pos w.im_pos ht
  have hcval : ∀ t, (c t).re = (1 - t) * z.re + t * w.re ∧
      (c t).im = (1 - t) * z.im + t * w.im := fun t => by
    simp [c, AffineMap.lineMap_apply_module]
  set F : ℝ → ℍ := fun t => UpperHalfPlane.ofComplex (c t)
  have hF : ∀ t ∈ Icc (0 : ℝ) 1, (F t : ℂ) = c t := fun t ht => by
    simp [F, UpperHalfPlane.ofComplex_apply_of_im_pos (hcim t ht)]
  have hcont : ContinuousOn F (Icc 0 1) := by
    rw [UpperHalfPlane.isEmbedding_coe.isInducing.continuousOn_iff]
    exact (AffineMap.lineMap_continuous.continuousOn).congr hF
  obtain ⟨ε, hε, hunif⟩ :=
    Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous hcont) 1
      one_pos
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  have hmem : ∀ i : ℕ, i ≤ k + 1 → (i : ℝ) / (k + 1) ∈ Icc (0 : ℝ) 1 := fun i hi =>
    ⟨by positivity, by rw [div_le_one (by positivity)]; exact_mod_cast hi⟩
  refine ⟨k + 1, fun i => F (i / (k + 1)), k.succ_pos, ?_, ?_, fun i hi => ?_, fun i hi => ?_⟩
  · simp [F, c, UpperHalfPlane.ofComplex_apply]
  · have h1 : ((k + 1 : ℕ) : ℝ) / (k + 1) = 1 := by push_cast; rw [div_self]; positivity
    simp only [F, c, h1, AffineMap.lineMap_apply_one]
    exact UpperHalfPlane.ofComplex_apply w
  · refine (hunif _ (hmem i hi.le) _ (hmem (i + 1) hi) ?_).le
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos (show (0 : ℝ) < k + 1 by positivity)]
    simpa using hk
  · set t := (i : ℝ) / (k + 1)
    obtain ⟨h0, h1⟩ := hmem i hi
    have hre : (F t).re = (c t).re := by rw [← UpperHalfPlane.coe_re, hF t ⟨h0, h1⟩]
    have him : (F t).im = (c t).im := by rw [← UpperHalfPlane.coe_im, hF t ⟨h0, h1⟩]
    change N ≤ σ * (z.re / z.im) at hz
    change N ≤ σ * (w.re / w.im) at hw
    show N ≤ σ * ((F t).re / (F t).im)
    rw [← mul_div_assoc, le_div_iff₀ (F t).im_pos, hre, him, (hcval t).1, (hcval t).2]
    rw [← mul_div_assoc, le_div_iff₀ z.im_pos] at hz
    rw [← mul_div_assoc, le_div_iff₀ w.im_pos] at hw
    nlinarith [mul_le_mul_of_nonneg_left hz (sub_nonneg.2 h1), mul_le_mul_of_nonneg_left hw h0]

/-- Along a line the slope is a combination of two exponentials. -/
theorem exists_axisCoord_re_eq_exp {η : ℝ → ℍ} (hη : ∀ s t, dist (η s) (η t) = |s - t|) :
    ∃ A B τ : ℝ, τ ^ 2 = 1 ∧
      ∀ t, (axisCoord (η t)).re = A * exp (τ * t) + B * exp (-(τ * t)) := by
  obtain ⟨Q, τ, hτ, hQ⟩ := exists_eq_smul_imAxis hη
  refine ⟨Q 0 0 * Q 1 0, Q 0 1 * Q 1 1, τ, hτ, fun t => ?_⟩
  rw [hQ, (axisCoord_smul Q _).1, UpperHalfPlane.re_imAxis, UpperHalfPlane.im_imAxis, exp_neg]
  field_simp
  ring

/-- A line inside another is the whole of it. -/
theorem range_eq_range_of_subset {X : Type*} [PseudoMetricSpace X] {γ η : ℝ → X}
    (hγ : ∀ s t, dist (γ s) (γ t) = |s - t|) (hη : ∀ s t, dist (η s) (η t) = |s - t|)
    (hsub : range η ⊆ range γ) : range η = range γ := by
  choose v hv using fun t => hsub (mem_range_self t)
  have hiso : Isometry v := Isometry.of_dist_eq fun a b => by
    rw [Real.dist_eq, ← hγ, hv, hv, hη, Real.dist_eq]
  refine hsub.antisymm ?_
  rintro _ ⟨u, rfl⟩
  obtain ⟨t, rfl⟩ := hiso.surjective_real u
  exact ⟨t, (hv t).symm⟩

/-- A line that meets the axis, but is not the axis, goes far to both sides of it. -/
theorem exists_axisCoord_tendsto_both {η : ℝ → ℍ} (hη : ∀ s t, dist (η s) (η t) = |s - t|)
    (hzero : ∃ t, (axisCoord (η t)).re = 0) (hne : ∃ t, (axisCoord (η t)).re ≠ 0) (R : ℝ) :
    ∃ T, ∀ t, T ≤ t → R < |(axisCoord (η t)).re| ∧ R < |(axisCoord (η (-t))).re| ∧
      (axisCoord (η t)).re * (axisCoord (η (-t))).re < 0 := by
  obtain ⟨A, B, τ, hτ, hval⟩ := exists_axisCoord_re_eq_exp hη
  obtain ⟨t₀, ht₀⟩ := hzero
  rw [hval] at ht₀
  have hA : A ≠ 0 := by
    intro hA
    obtain ⟨t, ht⟩ := hne
    have hB : B = 0 := by simpa [hA, exp_ne_zero] using ht₀
    exact ht (by simp [hval, hA, hB])
  have hAB : A * B < 0 := by
    have h1 : A * B * exp (-(τ * t₀)) = -(A ^ 2 * exp (τ * t₀)) := by linear_combination A * ht₀
    nlinarith [exp_pos (-(τ * t₀)), exp_pos (τ * t₀),
      mul_pos (pow_two_pos_of_ne_zero hA) (exp_pos (τ * t₀))]
  have hB : B ≠ 0 := right_ne_zero_of_mul hAB.ne
  have hpos : 0 < min |A| |B| := lt_min (abs_pos.2 hA) (abs_pos.2 hB)
  refine ⟨max 0 ((|R| + |A| + |B| + 1) / min |A| |B|), fun t ht => ?_⟩
  have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
  have ht1 := (le_max_right _ _).trans ht
  rw [div_le_iff₀ hpos] at ht1
  set e := exp t
  have he : t + 1 ≤ e := add_one_le_exp t
  have he' : exp (-t) ≤ 1 := exp_le_one_iff.2 (by linarith)
  have he0 := exp_pos (-t)
  have hbigA : |R| + |B| < |A| * e := by
    nlinarith [mul_le_mul_of_nonneg_left he (abs_nonneg A),
      mul_le_mul_of_nonneg_left (min_le_left |A| |B|) ht0, abs_nonneg A, abs_nonneg B]
  have hbigB : |R| + |A| < |B| * e := by
    nlinarith [mul_le_mul_of_nonneg_left he (abs_nonneg B),
      mul_le_mul_of_nonneg_left (min_le_right |A| |B|) ht0, abs_nonneg A, abs_nonneg B]
  have key : ∀ C C' : ℝ, C * C' < 0 → |R| + |C'| < |C| * e →
      R < |C * e + C' * exp (-t)| ∧ 0 < C * (C * e + C' * exp (-t)) := by
    intro C C' hCC hbig
    have hC' : |C' * exp (-t)| ≤ |C'| := by
      rw [abs_mul, abs_of_pos he0]
      exact mul_le_of_le_one_right (abs_nonneg _) he'
    have hC := abs_le.1 hC'
    have hR := le_abs_self R
    have hR0 := abs_nonneg R
    have hn := abs_nonneg C'
    rcases lt_trichotomy C 0 with h | h | h
    · rw [abs_of_neg h] at hbig
      have hs : C * e + C' * exp (-t) < 0 := by linarith
      rw [abs_of_neg hs]
      exact ⟨by linarith, mul_pos_of_neg_of_neg h hs⟩
    · simp [h] at hCC
    · rw [abs_of_pos h] at hbig
      have hs : 0 < C * e + C' * exp (-t) := by linarith
      rw [abs_of_pos hs]
      exact ⟨by linarith, mul_pos h hs⟩
  obtain ⟨a1, a2⟩ := key A B hAB hbigA
  obtain ⟨b1, b2⟩ := key B A (by linarith) hbigB
  rcases sq_eq_one_iff.1 hτ with rfl | rfl
  · simp only [hval, one_mul, neg_neg]
    refine ⟨a1, by rwa [add_comm], ?_⟩
    rw [add_comm (A * exp (-t))]
    nlinarith [mul_pos a2 b2]
  · simp only [hval, neg_mul, one_mul, neg_neg]
    refine ⟨by rwa [add_comm], a1, ?_⟩
    rw [add_comm (A * exp (-t))]
    nlinarith [mul_pos a2 b2]

/-- An element has one axis. -/
theorem IsAxis.range_eq_range {f : ℍ ≃ᵢ ℍ} {γ γ' : ℝ → ℍ} {ℓ ℓ' : ℝ} (hγ : IsAxis f γ ℓ)
    (hγ' : IsAxis f γ' ℓ') : range γ = range γ' := by
  obtain ⟨P, hP⟩ := exists_axisCoord_re_eq_zero_iff hγ.dist_eq
  obtain ⟨A, B, τ, hτ, hval⟩ := exists_axisCoord_re_eq_exp (η := fun t => P • γ' t)
    fun s t => by rw [dist_smul, hγ'.dist_eq]
  set R := dist (γ 0) (γ' 0) + ℓ'
  have hbd : ∀ t, |A * exp (τ * t) + B * exp (-(τ * t))| ≤ sinh R := by
    intro t
    rw [← hval]
    set n := ⌊t / ℓ'⌋
    have h0 : (P • γ ((0 : ℝ) + n * ℓ)).re = 0 :=
      (div_eq_zero_iff.1 ((hP _).2 ⟨_, rfl⟩)).resolve_right (UpperHalfPlane.im_pos _).ne'
    refine (abs_axisCoord_re_le h0).trans (sinh_le_sinh.2 ?_)
    have h1 : t = (t - n * ℓ') + n * ℓ' := by ring
    rw [dist_smul, h1, ← hγ'.zpow_apply, ← hγ.zpow_apply, IsometryEquiv.dist_eq]
    refine (dist_triangle _ (γ' 0) _).trans (add_le_add le_rfl ?_)
    have h4 := Int.floor_le (t / ℓ')
    have h5 := Int.lt_floor_add_one (t / ℓ')
    rw [le_div_iff₀ hγ'.pos] at h4
    rw [div_lt_iff₀ hγ'.pos] at h5
    rw [hγ'.dist_eq, zero_sub, abs_neg, abs_le]
    constructor <;> linarith [hγ'.pos]
  have hcoef : ∀ C C' : ℝ, (∀ s, 0 ≤ s → |C * exp s + C' * exp (-s)| ≤ sinh R) → C = 0 := by
    intro C C' h
    by_contra hC
    have hs : 0 ≤ (sinh R + |C'| + 1) / |C| := by
      have := (abs_nonneg _).trans (h 0 le_rfl)
      positivity
    have h1 := h _ hs
    have h2 := add_one_le_exp ((sinh R + |C'| + 1) / |C|)
    have h3 : |C' * exp (-((sinh R + |C'| + 1) / |C|))| ≤ |C'| := by
      rw [abs_mul, abs_of_pos (exp_pos _)]
      exact mul_le_of_le_one_right (abs_nonneg _) (exp_le_one_iff.2 (by linarith))
    have h4 := mul_le_mul_of_nonneg_left h2 (abs_nonneg C)
    have h5 := abs_sub_abs_le_abs_add (C * exp ((sinh R + |C'| + 1) / |C|))
      (C' * exp (-((sinh R + |C'| + 1) / |C|)))
    rw [abs_mul C, abs_of_pos (exp_pos _)] at h5
    rw [mul_add, mul_div_cancel₀ _ (abs_ne_zero.2 hC)] at h4
    linarith [abs_pos.2 hC]
  have hτs : ∀ s, τ * (τ * s) = s := fun s => by rw [← mul_assoc, ← sq, hτ, one_mul]
  have hA : A = 0 := hcoef A B fun s _ => by simpa [hτs] using hbd (τ * s)
  have hB : B = 0 := hcoef B A fun s _ => by simpa [hτs, add_comm] using hbd (τ * -s)
  refine (range_eq_range_of_subset hγ.dist_eq hγ'.dist_eq ?_).symm
  rintro _ ⟨t, rfl⟩
  exact (hP _).1 (by simp [hval, hA, hB])

variable {G : Type*} [Group G]

/-- **Automorphisms preserve crossing.**  In a group that acts properly and coboundedly on the
plane, if axes of `g` and `h` cross, so do axes of their images under an automorphism. -/
theorem Crosses.map {ρ : G →* (ℍ ≃ᵢ ℍ)} {o : ℍ} {D : ℝ}
    (hD : ∀ x : ℍ, ∃ g : G, dist x (ρ g o) ≤ D)
    (hfin : ∀ r : ℝ, {g : G | dist o (ρ g o) ≤ r}.Finite) (ψ : G ≃* G) {g h : G}
    {γ η γ' η' : ℝ → ℍ} {ℓ m ℓ' m' : ℝ} (hγ : IsAxis (ρ g) γ ℓ) (hη : IsAxis (ρ h) η m)
    (hγ' : IsAxis (ρ (ψ g)) γ' ℓ') (hη' : IsAxis (ρ (ψ h)) η' m') (hc : Crosses γ η) :
    Crosses γ' η' := by
  obtain ⟨P, hP⟩ := exists_axisCoord_re_eq_zero_iff hγ.dist_eq
  obtain ⟨P', hP'⟩ := exists_axisCoord_re_eq_zero_iff hγ'.dist_eq
  have hon : ∀ {P : SL(2, ℝ)} {γ : ℝ → ℍ},
      (∀ z, (axisCoord (P • z)).re = 0 ↔ z ∈ range γ) → ∀ u, (P • γ u).re = 0 :=
    fun hP u => (div_eq_zero_iff.1 ((hP _).2 ⟨u, rfl⟩)).resolve_right (UpperHalfPlane.im_pos _).ne'
  have hoff : ∀ {P : SL(2, ℝ)} {γ : ℝ → ℍ},
      (∀ z, (axisCoord (P • z)).re = 0 ↔ z ∈ range γ) → ∀ a : ℍ, a.re = 0 →
        ∃ u, γ u = P⁻¹ • a :=
    fun {P γ} hP a ha => (hP (P⁻¹ • a)).1 (by simp [axisCoord, ha])
  set side : ℝ → ℝ := fun t => (axisCoord (P' • η' t)).re
  -- it suffices that the image has points on both sides
  suffices hboth : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∃ t, σ * side t < 0 by
    obtain ⟨t₁, h₁⟩ := hboth 1 (Or.inl rfl)
    obtain ⟨t₂, h₂⟩ := hboth (-1) (Or.inr rfl)
    have hcont : Continuous side :=
      continuous_axisCoord_re.comp ((isometry_smul ℍ P').continuous.comp
      (Isometry.of_dist_eq fun s t => by rw [hη'.dist_eq, Real.dist_eq]).continuous)
    obtain ⟨t, -, ht⟩ := intermediate_value_uIcc hcont.continuousOn
      (show (0 : ℝ) ∈ uIcc (side t₁) (side t₂) from mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩))
    refine ⟨fun he => ?_, η' t, (hP' _).1 ht, ⟨t, rfl⟩⟩
    have h0 := (hP' (η' t₁)).2 (he ▸ ⟨t₁, rfl⟩)
    simp only [side, h0] at h₁
    linarith
  intro σ hσ
  by_contra hcon
  push Not at hcon
  obtain ⟨s₀, hs₀⟩ := hD (η 0)
  set d := dist (ρ (ψ s₀) o) (η' 0)
  set E := max D d
  obtain ⟨A, hA0, hA⟩ :=
    exists_dist_hom_le ρ UpperHalfPlane.exists_segment_dist hD hfin ρ ψ.symm.toMonoidHom o
  set J := A * (2 * E + 3)
  obtain ⟨M, hM⟩ := exists_dist_axis_image_le ρ hfin ρ o ψ.toMonoidHom hγ hγ' J
  set N := sinh (M + E) + 1
  obtain ⟨M₂, hM₂⟩ := exists_dist_axis_image_le ρ hfin ρ o ψ.symm.toMonoidHom (g := ψ g)
    hγ' (γ' := γ) (ℓ' := ℓ) (by simpa using hγ) (N + d)
  have hzero : ∃ t, (axisCoord (P • η t)).re = 0 := by
    obtain ⟨z, hz, t, rfl⟩ := hc.2
    exact ⟨t, (hP _).2 hz⟩
  have hne : ∃ t, (axisCoord (P • η t)).re ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsub : ∀ t, η t ∈ range γ := fun t => (hP _).1 (hall t)
    exact hc.1 (range_eq_range_of_subset hγ.dist_eq hη.dist_eq
      (range_subset_iff.2 hsub)).symm
  obtain ⟨T, hT⟩ := exists_axisCoord_tendsto_both (η := fun t => P • η t)
    (fun s t => by rw [dist_smul, hη.dist_eq]) hzero hne (max (sinh D) (sinh (M₂ + D)))
  obtain ⟨n, hn⟩ := exists_nat_ge (T / m)
  rw [div_le_iff₀ hη.pos] at hn
  obtain ⟨hfar, hfar', hsign⟩ := hT _ hn
  -- the two far orbit points and their images
  have hfwd : ∀ {f : ℍ ≃ᵢ ℍ} {c : ℝ → ℍ} {l : ℝ}, IsAxis f c l → ∀ z : ℍ,
      dist ((f ^ n) z) (c (n * l)) = dist z (c 0) ∧
        dist ((f ^ n)⁻¹ z) (c (-(n * l))) = dist z (c 0) := fun {f c l} hf z => by
    constructor
    · rw [show (n : ℝ) * l = 0 + n * l by ring, ← hf.pow_apply, IsometryEquiv.dist_eq]
    · rw [show -((n : ℝ) * l) = 0 - n * l by ring, ← hf.inv_pow_apply, IsometryEquiv.dist_eq]
  set xp := h ^ n * s₀
  set xm := (h ^ n)⁻¹ * s₀
  have hxp : dist (ρ xp o) (η (n * m)) ≤ D := by
    simp only [xp, map_mul, map_pow, IsometryEquiv.mul_apply, (hfwd hη _).1]
    rwa [dist_comm]
  have hxm : dist (ρ xm o) (η (-(n * m))) ≤ D := by
    simp only [xm, map_mul, map_inv, map_pow, IsometryEquiv.mul_apply, (hfwd hη _).2]
    rwa [dist_comm]
  have hxp' : dist (ρ (ψ xp) o) (η' (n * m')) ≤ d := by
    simp only [xp, map_mul, map_pow, IsometryEquiv.mul_apply, (hfwd hη' _).1, d, le_refl]
  have hxm' : dist (ρ (ψ xm) o) (η' (-(n * m'))) ≤ d := by
    simp only [xm, map_mul, map_inv, map_pow, IsometryEquiv.mul_apply, (hfwd hη' _).2, d, le_refl]
  have hdeep : ∀ x t t', dist (ρ x o) (η t) ≤ D → dist (ρ (ψ x) o) (η' t') ≤ d →
      max (sinh D) (sinh (M₂ + D)) < |(axisCoord (P • η t)).re| →
        N ≤ σ * side t' ∧ 0 < (axisCoord (P • ρ x o)).re * (axisCoord (P • η t)).re := by
    intro x t t' hx hx' hbig
    rw [max_lt_iff] at hbig
    refine ⟨?_, ?_⟩
    · have habs : |side t'| = σ * side t' := by
        have := hcon t'
        rcases hσ with rfl | rfl
        · rw [one_mul] at this ⊢; exact abs_of_nonneg this
        · rw [neg_one_mul] at this ⊢; exact abs_of_nonpos (by linarith)
      by_contra hlt
      obtain ⟨a, ha, had⟩ := exists_dist_axis_le (P' • η' t')
      obtain ⟨u', hu'⟩ := hoff hP' a ha
      rw [← smul_inv_smul P' a, dist_smul, ← hu', dist_comm] at had
      have h1 : dist (ρ (ψ x) o) (γ' u') ≤ N + d := by
        have := dist_triangle (ρ (ψ x) o) (η' t') (γ' u')
        have h2 : |side t'| < N := habs ▸ not_le.1 hlt
        linarith
      obtain ⟨u, hu⟩ := hM₂ _ u' h1
      simp only [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] at hu
      have h3 : dist (P • γ u) (P • η t) ≤ M₂ + D := by
        rw [dist_smul]
        linarith [dist_triangle_left (γ u) (η t) (ρ x o)]
      exact absurd (((abs_axisCoord_re_le (hon hP u)).trans (sinh_le_sinh.2 h3))) (not_le.2 hbig.2)
    · by_contra hle
      obtain ⟨a, ha, had⟩ := exists_dist_axis_le_dist (a := P • η t) (b := P • ρ x o)
        (by linarith [not_lt.1 hle])
      refine absurd ((abs_axisCoord_re_le ha).trans (sinh_le_sinh.2 ?_)) (not_le.2 hbig.1)
      rw [dist_comm]
      refine had.trans ?_
      rwa [dist_smul, dist_comm]
  obtain ⟨hNp, hsp⟩ := hdeep xp _ _ hxp hxp' (max_lt_iff.2 (max_lt_iff.1 hfar))
  obtain ⟨hNm, hsm⟩ := hdeep xm _ _ hxm hxm' (max_lt_iff.2 (max_lt_iff.1 hfar'))
  obtain ⟨k, f, hk, hf0, hfk, hstep, hfar⟩ :=
    exists_chain_axisCoord (z := P' • η' (-(n * m'))) (w := P' • η' (n * m')) hNm hNp
  choose near hnear using hD
  let c : ℕ → G := fun i => if i = 0 then ψ xm else if i = k then ψ xp else near (P'⁻¹ • f i)
  have hc' : ∀ i, dist (P'⁻¹ • f i) (ρ (c i) o) ≤ E := by
    intro i
    simp only [c]
    split_ifs with h0 h1
    · subst h0
      rw [hf0, inv_smul_smul, dist_comm]
      exact hxm'.trans (le_max_right _ _)
    · subst h1
      rw [hfk, inv_smul_smul, dist_comm]
      exact hxp'.trans (le_max_right _ _)
    · exact (hnear _).trans (le_max_left _ _)
  set v : ℕ → ℝ := fun i => (axisCoord (P • ρ (ψ.symm (c i)) o)).re
  have hv : v 0 * v k < 0 := by
    simp only [v, c, if_pos, hk.ne', if_false, MulEquiv.symm_apply_apply]
    nlinarith [mul_pos hsp hsm]
  obtain ⟨i, hi, hcross⟩ : ∃ i < k, v i * v (i + 1) ≤ 0 := by
    by_contra hno
    push Not at hno
    have hall : ∀ i ≤ k, 0 < v 0 * v i := by
      intro i
      induction i with
      | zero => exact fun _ => mul_self_pos.2 fun h0 => by simp [h0] at hv
      | succ i ih =>
        refine fun hi => pos_of_mul_pos_left ?_ (mul_self_nonneg (v i))
        linarith [mul_pos (ih (by omega)) (hno i (by omega)),
          show v 0 * v i * (v i * v (i + 1)) = v 0 * v (i + 1) * (v i * v i) by ring]
    linarith [hall k le_rfl]
  obtain ⟨a, ha, had⟩ := exists_dist_axis_le_dist hcross
  obtain ⟨u, hu⟩ := hoff hP a ha
  rw [← smul_inv_smul P a, dist_smul, dist_smul, ← hu] at had
  have hJ : dist (ρ (ψ.symm (c i)) o) (γ u) ≤ J := by
    refine had.trans ((hA _ _).trans (mul_le_mul_of_nonneg_left ?_ hA0))
    have h1 := dist_triangle4 (ρ (c i) o) (P'⁻¹ • f i) (P'⁻¹ • f (i + 1)) (ρ (c (i + 1)) o)
    rw [dist_smul, dist_comm (ρ (c i) o) (P'⁻¹ • f i)] at h1
    linarith [hc' i, hc' (i + 1), hstep i hi]
  obtain ⟨u', hu'⟩ := hM _ u hJ
  simp only [MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply] at hu'
  have h2 : dist (P' • γ' u') (f i) ≤ M + E := by
    rw [← smul_inv_smul P' (f i), dist_smul]
    linarith [dist_triangle_right (γ' u') (P'⁻¹ • f i) (ρ (c i) o), hc' i,
      dist_comm (γ' u') (ρ (c i) o)]
  have h3 := (abs_axisCoord_re_le (hon hP' u')).trans (sinh_le_sinh.2 h2)
  have h4 : σ * (axisCoord (f i)).re ≤ |(axisCoord (f i)).re| := by
    rcases hσ with rfl | rfl
    · rw [one_mul]; exact le_abs_self _
    · rw [neg_one_mul]; exact neg_le_abs _
  linarith [hfar i hi.le]

end LowDimensionalTopology.Lerf
