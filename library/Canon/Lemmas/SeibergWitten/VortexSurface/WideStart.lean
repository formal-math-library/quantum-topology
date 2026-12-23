/-
Variations beside the modes of functions on a wide strip.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.WideModes

/-!
# Variations beside modes

Near a holomorphic curve the linearised Seiberg-Witten equations are bounded below, also beside the
mode of a normal field of the curve.

## Main results

* `SeibergWitten.VortexSurface.WideCurve.IsWide.exists_pathMean_le_unitMode`,
  `SeibergWitten.VortexSurface.WideCurve.IsWide.exists_pathMean_le_mode`: the bounds.
* `SeibergWitten.VortexSurface.WideCurve.IsWide.exists_pathMean_pathHessian_le`: the equations with
  the further fields bound those without them.
* `SeibergWitten.VortexSurface.WideCurve.IsStartClass.inner_column_mode`: the further fields are
  orthogonal to the modes.
* `SeibergWitten.VortexSurface.WideCurve.IsWide.exists_pathMean_mode_edge_le`: the norms of the
  modes near the edges.
-/

open Manifold MeasureTheory FurtherProofs.MonopoleKnot SeibergWitten.DiscSurface
open SeibergWitten.LargeField SeibergWitten.VortexLine Set
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface.WideCurve

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {g n : ℕ} {K K₁ κ A r ℓ α β h κ₀ : ℝ} {f : ℂ → ℝ}
  {p q q' : Fin g → Bool → ℝ} {X : WideCurve Y g} {Z₀ : Set (ℝ × Y)}
  {G : Fin n → ℝ → ℝ → Y → SpinorPair}
  {Start : ℝ → ℝ → (ℝ → Y → ℍ[ℝ]) → (ℝ → Y → ℍ[ℝ]) → Prop}

/-- **Variations beside the mode of a normal field**: the variations and the further unknowns are
bounded by the formal adjoint of the linearised equations beside the mode, and by the mode. -/
theorem IsWide.exists_pathMean_le_unitMode (hX : X.IsWide he u K κ A r ℓ α β h p q q')
    (hf : IsProfile κ₀ f) (hκ₀ : 0 < κ₀)
    (hS : X.IsStartClass he u κ₀ f K₁ r q q' Z₀ G Start) : ∃ K' δ ρ₀ : ℝ, 0 < δ ∧
    ∀ (ρ : ℝ) (B φ : ℝ → Y → ℍ[ℝ]) (V : ℝ → Y → SpinorPair) (c : Fin n → ℝ) (η : ℝ → Y → ℍ[ℝ]),
      ρ₀ ≤ ρ → Start δ ρ B φ → IsTestField univ V → IsTestField univ η →
      IsTestField X.region (spread X.σ X.d X.foot η) →
      (∀ t y, imQ (X.v t y) * η t y = η t y * imQ (direction he u y)) →
      (∀ t y, X.σ t y = 0 → (t, y) ∉ Z₀ → η t y = 0) →
        pathMean e V + ‖c‖ ≤ K' * pathMean e (fun t y =>
            borderedHessian he u B φ (fun i => G i ρ) V c t y +
              unitMode he u X.v κ₀ f X.σ X.d X.foot η ρ t y) +
          (K₁ + 1) * pathMean e (unitMode he u X.v κ₀ f X.σ X.d X.foot η ρ) := by
  obtain ⟨C, D, hC, h1⟩ := hX.isCurveSetting_region.exists_isConcentratedField (Z := Z₀)
    hX.isTransverseSection hf hκ₀
  obtain ⟨C₁, hC₁, h2⟩ :=
    hX.isCurveSetting_region.exists_abs_integral_unitMode_inner_sub_le hf hκ₀
  obtain ⟨K', δ, ρ₀, hδ, h3⟩ := hS.exists_pathMean_le (1 / (2 * C + 1)) D (by positivity)
  refine ⟨K', δ, max (max 1 ρ₀) (2 * C₁), hδ, fun ρ B φ V c η hρ hB hV hη hηΩ hηv h0 => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨⟨hρ1, hρ2⟩, hρ3⟩ := hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  refine (h3 ρ B φ hρ2 hB V _ c _ hV (h1 ρ η hρ1 hη hηΩ (fun t y h4 h5 => by_contra fun h6 =>
    h5 (h0 t y h4 h6)) _ (.inl rfl))).trans ?_
  have h4 := neg_le_of_abs_le (h2 ρ η η hρ1 hη hηΩ hηv hη hηΩ hηv)
  simp only [real_inner_self_eq_norm_sq] at h4
  rw [← pathMean_sq] at h4
  have hN : 0 ≤ pathMean e (unitMode he u X.v κ₀ f X.σ X.d X.foot η ρ) := pathMean_nonneg _
  set N := pathMean e (unitMode he u X.v κ₀ f X.σ X.d X.foot η ρ)
  set J := curveIntegral e X.σ X.foot fun t y => ‖η t y‖ ^ 2
  have h5 : √J ≤ 2 * N := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rcases le_total J 0 with h5 | h5
    · exact h5.trans (by positivity)
    · rw [Real.mul_self_sqrt h5] at h4
      have h6 : C₁ / ρ * J ≤ J / 2 := by
        calc C₁ / ρ * J = 2 * C₁ / ρ * (J / 2) := by ring
          _ ≤ J / 2 := mul_le_of_le_one_left (by positivity) ((div_le_one hρ0).2 hρ3)
      linarith [sq_nonneg N]
  have h6 : 1 / (2 * C + 1) * (C * √J) ≤ N := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left h5 hC]
  linarith

/-- **Variations beside the mode of a function on the strip.** -/
theorem IsWide.exists_pathMean_le_mode (hX : X.IsWide he u K κ A r ℓ α β h p q q')
    (hf : IsProfile κ₀ f) (hκ₀ : 0 < κ₀)
    (hS : X.IsStartClass he u κ₀ f K₁ r q q' Z₀ G Start) : ∃ K' δ ρ₀ : ℝ, 0 < δ ∧
    ∀ (ρ : ℝ) (B φ : ℝ → Y → ℍ[ℝ]) (V : ℝ → Y → SpinorPair) (c : Fin n → ℝ)
      (a : ℂ → EuclideanSpace ℂ (Fin g)), ρ₀ ≤ ρ → Start δ ρ B φ → IsTestField univ V →
      (∀ j, IsPlaneTest (stripPart r X.Z q' j) fun z => a z j) →
      (∀ j z, z.re ∉ Ioo (q j false) (q j true) → a z j = 0) →
        pathMean e V + ‖c‖ ≤ K' * pathMean e (fun t y =>
            borderedHessian he u B φ (fun i => G i ρ) V c t y + X.mode he u κ₀ f ρ a t y) +
          (K₁ + 1) * pathMean e (X.mode he u κ₀ f ρ a) := by
  obtain ⟨K', δ, ρ₀, hδ, h1⟩ := hX.exists_pathMean_le_unitMode hf hκ₀ hS
  refine ⟨K', δ, ρ₀, hδ, fun ρ B φ V c a hρ hB hV ha h0 => ?_⟩
  obtain ⟨η, hη, hηΩ, hηv, hηa, h2⟩ := hX.exists_mode_eq ha
  rw [h2]
  exact h1 ρ B φ V c η hρ hB hV hη hηΩ hηv fun t y h3 h4 =>
    (hηa t y h3).trans (hS.apply_eq_zero h3 h4 fun j h5 => h5.elim (fun h6 =>
      image_eq_zero_of_notMem_tsupport (f := fun z => a z j) fun h7 =>
        ((ha j).tsupport_subset h7).1 h6) (h0 j _))

omit [T2Space Y] in
/-- **The further unknowns** and the linearised equations without the further fields are bounded by
the linearised equations with them. -/
theorem IsWide.exists_pathMean_pathHessian_le (hX : X.IsWide he u K κ A r ℓ α β h p q q')
    (hS : X.IsStartClass he u κ₀ f K₁ r q q' Z₀ G Start) : ∃ C δ ρ₀ : ℝ, 0 ≤ C ∧ 0 < δ ∧
    ∀ (ρ : ℝ) (B φ : ℝ → Y → ℍ[ℝ]) (V : ℝ → Y → SpinorPair) (v : Fin n → ℝ), ρ₀ ≤ ρ →
      Start δ ρ B φ → IsTestField univ V → let ℓ := borderedHessian he u B φ (fun i => G i ρ) V v
        IsTestField univ (pathHessian he u (-1) B φ V) ∧ IsTestField univ ℓ ∧
          pathMean e V + ‖v‖ ≤ C * pathMean e ℓ ∧
          pathMean e (pathHessian he u (-1) B φ V) ≤ C * pathMean e ℓ := by
  obtain ⟨K', δ, ρ₀, hδ, h1⟩ := hS.exists_pathMean_le 1 0 one_pos
  choose C hC using hS.exists_pathMean_column_le
  have hC0 (i : Fin n) : 0 ≤ C i := (pathMean_nonneg _).trans (hC i 1 le_rfl)
  have hs : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ => hC0 i
  refine ⟨max |K'| (1 + |K'| * ∑ i, C i), δ, max ρ₀ 1, by positivity, hδ,
    fun ρ B φ V v hρ hB hV => ?_⟩
  obtain ⟨hρ0, hρ1⟩ : ρ₀ ≤ ρ ∧ 1 ≤ ρ := by simpa using hρ
  have hn := hS.isNear hB
  have hH := hV.pathHessian (he := he) hX.isCurveSetting.contMDiff_field
    hX.isCurveSetting.field_ne_zero hn.contMDiff_form hn.contMDiff_spinor (-1)
  have hG (i : Fin n) : IsTestField univ fun t y => v i • G i ρ t y :=
    (hS.isTestField i ρ).smul (v i)
  have hG' : IsTestField univ fun t y => ∑ i, v i • G i ρ t y := .sum hG
  have hl : IsTestField univ (borderedHessian he u B φ (fun i => G i ρ) V v) :=
    ⟨hH.1.add hG'.1, hH.2.1.add hG'.2.1, subset_univ _⟩
  set N := pathMean e (borderedHessian he u B φ (fun i => G i ρ) V v)
  have hN : 0 ≤ N := pathMean_nonneg _
  have h2 : pathMean e V + ‖v‖ ≤ |K'| * N := by
    have h3 := h1 ρ B φ hρ0 hB V 0 v 0 hV .zero
    simp only [Pi.zero_apply, add_zero, mul_zero] at h3
    refine h3.trans ?_
    have h4 : pathMean e (0 : ℝ → Y → SpinorPair) = 0 := by simp [pathMean]
    rw [h4, mul_zero, add_zero]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) hN
  refine ⟨hH, hl, h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hN), ?_⟩
  have h3 : pathMean e (fun t y => ∑ i, v i • G i ρ t y) ≤ ‖v‖ * ∑ i, C i := by
    rw [Finset.mul_sum]
    refine (IsCompactPath.pathMean_sum_le he _ fun i _ => (hG i).isCompactPath).trans
      (Finset.sum_le_sum fun i _ => ?_)
    exact ((hS.isTestField i ρ).isCompactPath.pathMean_le_mul he (norm_nonneg (v i)) fun t y =>
      (norm_smul _ _).le).trans
        (mul_le_mul (norm_le_pi_norm v i) (hC i ρ hρ1) (pathMean_nonneg _) (norm_nonneg _))
  have h4 : pathMean e (pathHessian he u (-1) B φ V) ≤
      1 * N + 1 * pathMean e fun t y => ∑ i, v i • G i ρ t y :=
    hl.pathMean_le_add he hG' zero_le_one zero_le_one fun t y => by
      rw [one_mul, one_mul, borderedHessian]
      simpa using norm_sub_le (pathHessian he u (-1) B φ V t y + ∑ i, v i • G i ρ t y)
        (∑ i, v i • G i ρ t y)
  have h5 : ‖v‖ * ∑ i, C i ≤ |K'| * N * ∑ i, C i :=
    mul_le_mul_of_nonneg_right (by linarith [pathMean_nonneg (e := e) V]) hs
  calc pathMean e (pathHessian he u (-1) B φ V) ≤ (1 + |K'| * ∑ i, C i) * N := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hN

omit [T2Space Y] [CompactSpace Y] in
/-- **Modes of functions on the strip and the further fields** of approximate solutions are
orthogonal. -/
theorem IsStartClass.inner_column_mode (hS : X.IsStartClass he u κ₀ f K₁ r q q' Z₀ G Start)
    (hd : 0 < X.d) (i : Fin n) (ρ : ℝ) {a : ℂ → EuclideanSpace ℂ (Fin g)}
    (ha : ∀ j, tsupport (fun z => a z j) ⊆ stripPart r X.Z q' j) (t : ℝ) (y : Y) :
    ⟪G i ρ t y, X.mode he u κ₀ f ρ a t y⟫ = 0 := by
  by_cases h1 : ‖X.σ t y‖ < X.d ∧ a (X.π (X.foot (t, y))) ≠ 0
  · obtain ⟨j, hj⟩ : ∃ j, a (X.π (X.foot (t, y))) j ≠ 0 := by
      by_contra! h2
      exact h1.2 (PiLp.ext h2)
    rw [hS.column_eq_zero h1.1 (ha j (subset_tsupport (fun z => a z j) hj)), inner_zero_left]
  · have h2 : spread X.σ X.d X.foot (fun t y => X.L (t, y) (a (X.π (t, y)))) t y = 0 := by
      rw [spread]
      rcases not_and_or.1 h1 with h2 | h2
      · rw [tubeCutoff_eq_zero hd (by linarith), zero_smul]
      · exact (congrArg _ ((congrArg _ (not_not.1 h2)).trans (map_zero _))).trans (smul_zero _)
    have h3 : X.mode he u κ₀ f ρ a t y = 0 := by
      rw [mode, unitMode, VortexSurface.mode, normalField, h2]
      simp [alphaPart, modeValue, normalVector]
    rw [h3, inner_zero_right]

/-- **The modes of functions near the edges** are bounded by them, with a constant that does not
depend on the curve. -/
theorem IsWide.exists_pathMean_mode_edge_le (hX : X.IsWide he u K κ A r ℓ α β h p q q')
    (hf : IsProfile κ₀ f) (hκ₀ : 0 < κ₀) : ∃ C, 0 ≤ C ∧
    ∀ (ρ : ℝ) (a : ℂ → EuclideanSpace ℂ (Fin g)), 1 ≤ ρ →
      (∀ j, IsPlaneTest (stripPart r X.Z q' j) fun z => a z j) →
      (∀ z : ℂ, z.re ∈ Icc ℓ (1 - ℓ) → a z = 0) →
        pathMean e (X.mode he u κ₀ f ρ a) ^ 2 ≤ (K + C / ρ) * ∫ z, ‖a z‖ ^ 2 := by
  obtain ⟨C, hC, h1⟩ := hX.exists_abs_integral_mode_sub_le hf hκ₀
  refine ⟨C, hC, fun ρ a hρ ha h0 => ?_⟩
  have h2 := le_of_abs_le (h1 ρ a a hρ ha ha).2
  have h3 := hX.isWideLift.curveIntegral_edge_le (contDiff_of_isPlaneTest ha).continuous
    (hasCompactSupport_of_isPlaneTest ha) (fun j => (ha j).tsupport_subset) h0
  simp only [real_inner_self_eq_norm_sq] at h2
  rw [Real.mul_self_sqrt (integral_nonneg fun _ => sq_nonneg _)] at h2
  rw [pathMean_sq]
  linarith

end SeibergWitten.VortexSurface.WideCurve
