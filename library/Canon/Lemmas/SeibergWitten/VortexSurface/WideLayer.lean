/-
Functions in the layers of a wide strip where functions are cut off.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.BehindCut
import Canon.Lemmas.SeibergWitten.VortexSurface.WideBordered

/-!
# The equations in the layers of a wide strip

The linearised Seiberg-Witten equations near a holomorphic curve determine the products with the
modes of the second type in the layers off `[0, 1] × ℝ` of the wide strip of the curve, up to small
errors.

## Main result

* `SeibergWitten.VortexSurface.WideCurve.IsWide.exists_layer`
-/

open Complex FloerAnalysis Manifold MeasureTheory
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot SeibergWitten.DiscSurface
open SeibergWitten.VortexLine Set
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {g n : ℕ} {K K₁ κ A r ℓ α β h κ₀ : ℝ} {f : ℂ → ℝ}
  {p q q' : Fin g → Bool → ℝ} {X : WideCurve Y g} {η η₂ : Fin g → ℝ → ℝ} {τ τ₂ : ℂ → ℝ}
  {Z₀ : Set (ℝ × Y)} {G : Fin n → ℝ → ℝ → Y → SpinorPair}
  {Start : ℝ → ℝ → (ℝ → Y → ℍ[ℝ]) → (ℝ → Y → ℍ[ℝ]) → Prop}

/-- The norms of solutions in the layers. -/
private theorem layer_le {k B C ε ε₀ ε₁ h x y b d n t t' W E : ℝ} (hk : 0 ≤ k) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (hε : 0 ≤ ε) (hεs : 50 * (1 + k + B) * ε ≤ min ε₀ (min ε₁ 1)) (hh : 0 ≤ h)
    (ht' : 0 ≤ t') (ht : (5 + 25 * k + B + C) * t' = t) (hx : x ≤ ε * h + t')
    (hd : d ≤ ε * h + t') (hy : y ≤ h + d) (hb : b ≤ y / 4 + B * x) (hn : n ≤ 3 / 2 * k * x)
    (hW : 0 ≤ W) (hE : E ≤ W * ((1 + 10 * k) * ε * (x + y) + C * t') + 3 / 2 * k * d * W) :
    n ≤ ε₁ * h + t ∧ b ≤ h / 2 + t ∧ E ≤ W * (ε₀ * h + t) := by
  obtain ⟨e0, e1, e2⟩ : 50 * (1 + k + B) * ε ≤ ε₀ ∧ 50 * (1 + k + B) * ε ≤ ε₁ ∧
    50 * (1 + k + B) * ε ≤ 1 := by simpa using hεs
  have k0 : 0 ≤ k * ε := by positivity
  have k1 : 0 ≤ B * ε := by positivity
  have k2 := mul_nonneg hk ht'
  have k3 := mul_nonneg hB ht'
  have k4 := mul_nonneg hC ht'
  refine ⟨?_, ?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left hx hk
    have h2 := mul_le_mul_of_nonneg_right (show 3 / 2 * (k * ε) ≤ ε₁ by linarith) hh
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hx hB
    have h2 := mul_le_mul_of_nonneg_right (show ε / 4 + B * ε ≤ 1 / 4 by linarith) hh
    linarith
  · refine hE.trans ?_
    have h1 : x + y ≤ 2 * h + 2 * t' := by
      have := mul_le_mul_of_nonneg_right (show ε ≤ 1 / 2 by linarith) hh
      linarith
    have h2 : (1 + 10 * k) * ε * (x + y) ≤ (1 + 10 * k) * ε * (2 * h + 2 * t') := by gcongr
    have h3 := mul_le_mul_of_nonneg_left hd hk
    have h4 : (1 + 10 * k) * ε * (x + y) + C * t' + 3 / 2 * k * d ≤ ε₀ * h + t := by
      have h5 := mul_le_mul_of_nonneg_right
        (show 2 * ((1 + 10 * k) * ε) + 3 / 2 * (k * ε) ≤ ε₀ by linarith) hh
      have h6 := mul_le_mul_of_nonneg_right (show 2 * ((1 + 10 * k) * ε) ≤ 1 by linarith) ht'
      linarith
    linarith [mul_le_mul_of_nonneg_left h4 hW]

namespace WideCurve

/-- **The equations in the layers.** For each path `h` that is zero on `[0, 1] × ℝ` and where the
cut-off function `η` is zero there is a function `a` on the strip whose mode is small, and the
linearised equations tested with this mode determine the product with `h`, up to a rest term `b`. -/
theorem IsWide.exists_layer (hX : X.IsWide he u K κ A r ℓ α β h p q q') (hK : 0 < K) (hr : 0 < r)
    (hf : IsProfile κ₀ f) (hκ₀ : 0 < κ₀) (hS : X.IsStartClass he u κ₀ f K₁ r q q' Z₀ G Start)
    (hη : IsEdgeCutoff p q η) (hη₂ : X.IsWideCutoff r q' η₂ τ₂)
    {χ χ₂ P : SquarePaths (IntervalFunctions g α β) →L[ℝ] SquarePaths (IntervalFunctions g α β)}
    (hχ : ∀ x y, ⟪χ x, y⟫ = ⟪x, χ y⟫)
    (hχ1 : ∀ a x, IsPlanePath a x → IsPlanePath (cutStrip η τ a) (χ x)) (hχ₂ : ∀ x, ‖χ₂ x‖ ≤ ‖x‖)
    (hχ₂1 : ∀ a x, IsPlanePath a x → IsPlanePath (cutStrip η₂ τ₂ a) (χ₂ x))
    (hP : ∀ x y, (∀ z, ⟪x, χ z⟫ = 0) → ⟪x, y⟫ = ⟪x, P y⟫) (hP1 : ∀ x, ‖P x‖ ≤ ‖x‖)
    {B ε₀ ε₁ ε₂ C : ℝ} (hB : 0 ≤ B) (hε₂ : 0 < ε₂)
    (hεs : 50 * (1 + √K + B) * ε₂ ≤ min ε₀ (min ε₁ 1))
    (hcut : ∀ a : ℂ → EuclideanSpace ℂ (Fin g), IsStripTest α β a →
      let E := ∫ z in {z : ℂ | z.re ∈ Icc α β}, (‖wideOperator X.S X.m X.c a z‖ ^ 2 + ‖a z‖ ^ 2)
      ∫ z in {z : ℂ | z.re ∈ Icc α β}, ∑ j, deriv (η₂ j) z.re ^ 2 * ‖a z j‖ ^ 2 ≤
        ε₂ ^ 2 * E + C * ∑ j, ∫ z in {z : ℂ | z.re ∈ Icc α β \ Ioo (q j false) (q j true)},
          ‖wideOperator X.S X.m X.c a z j‖ ^ 2 ∧
      ∫ z in {z : ℂ | z.re ∈ Icc α β}, ‖fderiv ℝ τ₂ z‖ ^ 2 * ‖a z‖ ^ 2 ≤ ε₂ ^ 2 * E)
    (hrest : ∀ a (x y : SquarePaths (IntervalFunctions g α β)), IsStripTest α β a →
      IsPlanePath a x → IsPlanePath (wideOperator X.S X.m X.c a) y →
        ∃ b : SquarePaths (IntervalFunctions g α β), IsPlanePath (X.rest p a) b ∧
          ‖b‖ ≤ ‖y‖ / 4 + B * ‖x‖)
    (hlayer : ∀ h : SquarePaths (IntervalFunctions g α β),
      (changeInterval α β 0 1).compLpL 2 volume h = 0 → ∀ t > 0,
        ∃ (a₀ a : ℂ → EuclideanSpace ℂ (Fin g)) (y₀ x y : SquarePaths (IntervalFunctions g α β)),
          IsStripTest α β a₀ ∧ IsPlanePath (wideOperator X.S X.m X.c a₀) y₀ ∧ ‖y₀ - h‖ ≤ t ∧
          IsStripTest α β a ∧ IsPlanePath a x ∧ IsPlanePath (wideOperator X.S X.m X.c a) y ∧
          ‖x‖ ≤ ε₂ * ‖h‖ + t ∧ ‖y - h‖ ≤ ε₂ * ‖h‖ + t ∧
          (∀ z : ℂ, z.re ∈ Icc ℓ (1 - ℓ) → a z = 0) ∧ ∀ z : ℂ, z.re ∉ Ioo 0 1 →
            wideOperator X.S X.m X.c a z = wideOperator X.S X.m X.c a₀ z) :
    ∃ δ ρ₀ : ℝ, 0 < δ ∧
    ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : (ℝ → Y → SpinorPair) → H}
      {ρ : ℝ} {A' φ : ℝ → Y → ℍ[ℝ]} {T : SquarePaths (IntervalFunctions g α β) →L[ℝ] H}
      {h : SquarePaths (IntervalFunctions g α β)}, ρ₀ ≤ ρ → Start δ ρ A' φ →
      X.IsComodeMap he u κ₀ f K r ρ q' ι T → (changeInterval α β 0 1).compLpL 2 volume h = 0 →
      P h = 0 → ∀ t > 0, ∃ (a : ℂ → EuclideanSpace ℂ (Fin g))
        (b : SquarePaths (IntervalFunctions g α β)), IsStripTest α β a ∧
        IsPlanePath (X.rest p a) b ∧ ‖ι (X.mode he u κ₀ f ρ (cutStrip η₂ τ₂ a))‖ ≤ ε₁ * ‖h‖ + t ∧
        ‖b‖ ≤ ‖h‖ / 2 + t ∧ ∀ (V : ℝ → Y → SpinorPair) (v : Fin n → ℝ),
          IsTestField univ V → let l := ι (borderedHessian he u A' φ (fun i => G i ρ) V v)
          |⟪l, ι (X.mode he u κ₀ f ρ (cutStrip η₂ τ₂ a))⟫ - ⟪ι V, T (χ₂ (h + b))⟫| ≤
            (‖ι V‖ + ‖l‖) * (ε₀ * ‖h‖ + t) := by
  obtain ⟨δ, ρ₁, hδ, h1⟩ := hX.exists_abs_inner_bordered_sub_le hK.le hr hf hκ₀ hS hη₂
    (B := 1 + B) (by positivity) hε₂ hcut
  obtain ⟨C₂, hC₂, h2⟩ := hX.exists_pathMean_mode_edge_le hf hκ₀
  obtain ⟨C₀, -, h0⟩ := hX.exists_abs_integral_mode_sub_le hf hκ₀
  refine ⟨δ, max ρ₁ (max 1 (C₂ / K)), hδ, fun {H _ _ ι ρ A' φ T h} hρ hSt hT hh hPh t ht => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨r1, r2, r3⟩ := hρ
  have hρ0 : 0 < ρ := one_pos.trans_le r2
  have hR : 0 < 5 + 25 * √K + B + 5 * √K * √|C| := by positivity
  obtain ⟨t', ht'⟩ : ∃ t', t' = t / (5 + 25 * √K + B + 5 * √K * √|C|) := ⟨_, rfl⟩
  have ht0 : 0 < t' := ht' ▸ div_pos ht hR
  obtain ⟨a₀, a, y₀, x, y, ha₀, hy₀, n1, ha, hx, hy, n2, n3, ha0, hop⟩ := hlayer h hh t' ht0
  obtain ⟨b, hb, n4⟩ := hrest a x y ha hx hy
  have hq (j : Fin g) : q j false < 0 ∧ 1 < q j true ∧ α < q' j false - r / 2 ∧
      q' j true + r / 2 < β := by
    have h3 := hX.hasBarriers.left j
    have h4 := hX.hasBarriers.right j
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  -- the values behind the edges
  have hD : ∑ j, ∫ z in {z : ℂ | z.re ∈ Icc α β \ Ioo (q j false) (q j true)},
      ‖wideOperator X.S X.m X.c a z j‖ ^ 2 ≤ min t' ‖y‖ ^ 2 := by
    have h3 := (sum_integral_le_of_isEdgeCutoff hη hχ hχ1 hP
      (aestronglyMeasurable_wideOperator _ _ _ ha.contDiff) hy).trans
        (pow_le_pow_left₀ (norm_nonneg _) (hP1 y) 2)
    have h4 := (sum_integral_le_of_isEdgeCutoff hη hχ hχ1 hP
      (aestronglyMeasurable_wideOperator _ _ _ ha₀.contDiff) hy₀)
    have h5 : ‖P y₀‖ ≤ t' := by
      rw [← sub_zero (P y₀), ← hPh, ← map_sub]
      exact (hP1 _).trans n1
    have h6 : ∑ j, ∫ z in {z : ℂ | z.re ∈ Icc α β \ Ioo (q j false) (q j true)},
        ‖wideOperator X.S X.m X.c a z j‖ ^ 2 = ∑ j, ∫ z in {z : ℂ | z.re ∈ Icc α β \
          Ioo (q j false) (q j true)}, ‖wideOperator X.S X.m X.c a₀ z j‖ ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => setIntegral_congr_fun
        ((measurableSet_Icc.diff measurableSet_Ioo).preimage measurable_re) fun z hz => ?_
      simp only [hop z fun h7 => hz.2 ⟨(hq j).1.trans h7.1, h7.2.trans (hq j).2.1⟩]
    rcases min_choice t' ‖y‖ with h7 | h7 <;> rw [h7]
    · rw [h6]
      exact h4.trans (pow_le_pow_left₀ (norm_nonneg _) h5 2)
    · exact h3
  -- the norm of the mode
  have hc := isPlaneTest_cutStrip (a := a) hr (fun j => (hη₂.edge j).1)
    (fun j => (hη₂.edge j).2.2.2) hη₂.contDiff hη₂.disjoint ha.contDiff ha.hasCompactSupport
  have n5 : ‖ι (X.mode he u κ₀ f ρ (cutStrip η₂ τ₂ a))‖ ≤ 3 / 2 * √K * ‖x‖ := by
    obtain ⟨im, -⟩ := h0 ρ _ _ r2 hc hc
    have h3 := h2 ρ _ r2 hc fun z hz => PiLp.ext fun j => by simp [cutStrip, ha0 z hz]
    have h4 := hx.integral_norm_cutStrip_sq_le (fun j => (hη₂.edge j).2.1) (fun j s hs =>
      (hη₂.edge j).2.2.2 s fun h4 => hs ⟨(hq j).2.2.1.le.trans h4.1, h4.2.trans (hq j).2.2.2.le⟩)
      hη₂.mem_Icc ((contDiff_piLp 2).2 fun j => (hc j).contDiff).continuous
      (ha.hasCompactSupport.mono fun z hz h5 => hz (PiLp.ext fun j => by simp [cutStrip, h5]))
    have h5 : ‖ι (X.mode he u κ₀ f ρ (cutStrip η₂ τ₂ a))‖ ^ 2 =
        pathMean e (X.mode he u κ₀ f ρ (cutStrip η₂ τ₂ a)) ^ 2 := by
      rw [pathMean_sq, ← real_inner_self_eq_norm_sq, hT.inner_eq _ _ im im]
      simp only [real_inner_self_eq_norm_sq]
    have h6 : K + C₂ / ρ ≤ 2 * K := by
      have h6 : C₂ / ρ ≤ K := by
        rw [div_le_iff₀ hρ0]
        rwa [div_le_iff₀ hK, mul_comm] at r3
      linarith
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [h5, mul_pow, mul_pow, Real.sq_sqrt hK.le]
    refine h3.trans ((mul_le_mul h6 h4 (integral_nonneg fun _ => sq_nonneg _)
      (by positivity)).trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have ht1 : (5 + 25 * √K + B + 5 * √K * √|C|) * t' = t := by
    rw [ht', mul_div_cancel₀ _ hR.ne']
  have n6 : ‖y‖ ≤ ‖h‖ + ‖y - h‖ := by
    have h3 := norm_add_le h (y - h)
    rwa [add_sub_cancel] at h3
  have hC0 : 0 ≤ 5 * √K * √|C| := by positivity
  have key {W E : ℝ} := layer_le (W := W) (E := E) (Real.sqrt_nonneg K) hB hC0 hε₂.le hεs
    (norm_nonneg h) ht0.le ht1 n2 n3 n6 n4 n5
  obtain ⟨k1, k2, -⟩ := key (W := 0) (E := 0) le_rfl (by simp)
  refine ⟨a, b, ha, hb, k1, k2, fun V v hV => ?_⟩
  intro l
  have hW : 0 ≤ ‖ι V‖ + ‖l‖ := add_nonneg (norm_nonneg _) (norm_nonneg l)
  refine (key hW ?_).2.2
  have k3 := h1 r1 hSt hT (v := v) hV ha hx hy hb (n4.trans ?_) (hχ₂1 _ _ (hy.add hb))
    (le_min ht0.le (norm_nonneg y)) (min_le_right _ _) hD
  · have k4 : ⟪ι V, T (χ₂ (h + b))⟫ = ⟪ι V, T (χ₂ (y + b))⟫ - ⟪ι V, T (χ₂ (y - h))⟫ := by
      rw [← inner_sub_right, ← map_sub, ← map_sub, add_sub_sub_cancel, add_comm]
    have k5 : |⟪ι V, T (χ₂ (y - h))⟫| ≤ 3 / 2 * √K * ‖y - h‖ * (‖ι V‖ + ‖l‖) := by
      have k5 : √(2 * K) ≤ 3 / 2 * √K := by
        refine (Real.sqrt_le_left (by positivity)).2 ?_
        rw [mul_pow, Real.sq_sqrt hK.le]
        linarith
      have k6 := (hT.norm_apply_le (χ₂ (y - h))).trans (mul_le_mul k5 (hχ₂ _) (norm_nonneg _)
        (mul_nonneg (by norm_num) (Real.sqrt_nonneg K)))
      rw [mul_comm _ (‖ι V‖ + ‖l‖)]
      refine (abs_real_inner_le_norm _ _).trans (mul_le_mul ?_ k6 (norm_nonneg _) hW)
      exact le_add_of_nonneg_right (norm_nonneg l)
    rw [k4, sub_sub_eq_add_sub, add_sub_right_comm]
    refine (abs_add_le _ _).trans (add_le_add (k3.trans (mul_le_mul_of_nonneg_left ?_ hW)) k5)
    exact add_le_add_right (mul_le_mul_of_nonneg_left (min_le_left _ _) hC0) _
  · linarith [norm_nonneg x, norm_nonneg y, mul_nonneg hB (norm_nonneg y)]

end WideCurve

end SeibergWitten.VortexSurface
