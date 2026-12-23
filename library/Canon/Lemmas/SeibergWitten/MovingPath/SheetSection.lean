/-
Solutions for a moving field are sections in charts along a surface.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.ChartSection
import Canon.Lemmas.SeibergWitten.MovingPath.NearbyField
import Canon.Lemmas.SeibergWitten.MovingPath.VortexSection
import Canon.Lemmas.SeibergWitten.VortexPosition.AxisSection
import Canon.Lemmas.SeibergWitten.VortexPosition.NearbyStructure
import Canon.Lemmas.SeibergWitten.VortexPosition.SheetLimit

/-!
# Sections in charts along a surface

In coordinates along a surface a solution for a moving field is a section of a line bundle that
nearly obeys the vortex equations. The constants do not depend on the field and the coordinates.

## Main results

* `SeibergWitten.MovingPath.exists_unit_section_of_le`: unit sections of the line bundle.
* `SeibergWitten.MovingPath.exists_isSheetSection_of_isAxisChart`: solutions in these coordinates.
-/

open Complex EmbeddedContact Manifold MeasureTheory Metric SeibergWitten.LargeField Set
open SeibergWitten.VortexPosition
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

include hdir hn

/-- **Unit sections** of the line bundle of the vacuum exist in small charts. -/
theorem exists_unit_section_of_le (D : ℝ) : ∃ c : ℝ, 0 < c ∧ ∀ (l : ℝ → Y → ℝ)
    (v : ℝ → Y → Fin 3 → ℝ) (Φ : ℂ × ℂ → ℝ × Y),
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ (ball 0 2) →
    (∀ p ∈ ball 0 2, IsFieldAt e D l v (Φ p).1 (Φ p).2 ∧ ∀ x, ‖boxQuaternion he Φ p x‖ ≤ c * ‖x‖) →
    ∃ q : ℂ × ℂ → ℍ[ℝ], ContDiffOn ℝ ∞ q (ball 0 2) ∧ ∀ p ∈ ball (0 : ℂ × ℂ) 2, ‖q p‖ = 1 ∧
      imQ (v (Φ p).1 (Φ p).2) * q p = q p * imQ (direction he u (Φ p).2) := by
  obtain ⟨c, hc, h⟩ := exists_unit_section_of_convex (he := he) hdir hn D
  refine ⟨c / 4, by positivity, fun l v Φ hΦ hv =>
    h l v (ball 0 2) Φ (c / 4) isOpen_ball (convex_ball 0 2) hΦ hv fun p hp p' hp' => ?_⟩
  have h1 := norm_sub_le p' p
  rw [mem_ball_zero_iff] at hp hp'
  nlinarith

/-- **Solutions in charts along a surface** are sections with small torsion. The surface is
holomorphic for `v`, and the solutions belong to a field `v'` that is very near `v`. -/
theorem exists_isSheetSection_of_isAxisChart [T2Space Y] (D κ K : ℝ) : ∃ K' : ℝ, 1 ≤ K' ∧
    ∀ (r : ℝ) (l : ℝ → Y → ℝ) (v v' : ℝ → Y → Fin 3 → ℝ) (Z : Set (ℝ × Y)) (Ψ : ℂ × ℂ → ℝ × Y)
    (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (q : ℂ × ℂ → ℍ[ℝ]), K' ≤ r → IsAxisChart he v K Z Ψ J →
    (∀ p ∈ ball 0 2, (∀ x, ‖J p x - I • x‖ ≤ ‖x‖ / 16) ∧
      r * ‖v' (Ψ p).1 (Ψ p).2 - v (Ψ p).1 (Ψ p).2‖ ≤ K) →
    ContDiffOn ℝ ∞ q (ball 0 2) → (∀ p ∈ ball (0 : ℂ × ℂ) 2, ‖q p‖ = 1 ∧
      imQ (v' (Ψ p).1 (Ψ p).2) * q p = q p * imQ (direction he u (Ψ p).2)) →
    (∀ p ∈ ball 0 2, IsFieldAt e D l v' (Ψ p).1 (Ψ p).2) →
    ∃ L : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ, ∀ z : ℝ → MonopoleFloer.Field Y,
      (∀ p ∈ ball 0 2, IsBoundedAt he u l v' κ r z (Ψ p).1 (Ψ p).2) →
      ∫ p in ball 0 2, r * |defect l z (Ψ p).1 (Ψ p).2| ≤ K →
        IsSheetSection (fun p => ‖alphaField he u v' z p.1 p.2‖ / √(l p.1 p.2)) Ψ J K' r
          (fieldCoordinate he u l z Ψ q) (lineConnection he u (fun t => (z t).1) Ψ q) L := by
  obtain ⟨K₀, hK₀, -, h0⟩ := exists_isFieldChart_of_near he D K
  obtain ⟨K₁, h1⟩ := exists_isVortexSection (he := he) hdir hn D κ K₀
  obtain ⟨K₂, h2⟩ := exists_integral_windingForm_le (he := he) hn D κ K K₁
  have hK₁ := abs_nonneg K₁
  have hK₂ := abs_nonneg K₂
  obtain ⟨K₃, hK₃, hK01, hK13, hK03⟩ : ∃ K₃ : ℝ, 1 ≤ K₃ ∧ K₀ ≤ K₃ ∧ 2 * |K₁| ≤ K₃ ∧
      K₀ * |K₁| ≤ K₃ := by
    have h3 : 0 ≤ K₀ * |K₁| := by positivity
    exact ⟨1 + K₀ + 2 * |K₁| + K₀ * |K₁|, by linarith, by linarith, by linarith, by linarith⟩
  have hK₃2 : 1 ≤ K₃ ^ 2 := one_le_pow₀ hK₃
  have hK₃3 : 0 ≤ K₃ ^ 3 := by positivity
  refine ⟨K₀ + |K₁| + 32 * K₃ ^ 2 + 7 * K₃ ^ 3 + |K₂|, by linarith,
    fun r l v v' Z Ψ J q hr hΨ hJ hq hq1 hv => ?_⟩
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := one_pos.trans_le hr1
  obtain ⟨J', hJ', hJJ⟩ := h0 r l v v' (ball 0 2) Ψ J (by linarith) isOpen_ball (convex_ball 0 2)
    hΨ.toIsFieldChart hJ hv
  have hv1 p (hp : p ∈ ball (0 : ℂ × ℂ) 2) := (hv p hp).eventually_dotProduct_self.self_of_nhds
  have h3 (p : ℂ × ℂ) : ∃ L : ℂ × ℂ →L[ℝ] ℂ × ℂ, p ∈ ball 0 2 → ∀ x, L (I • x) = J' p (L x) ∧
      l (Ψ p).1 (Ψ p).2 * ‖boxQuaternion he Ψ p (L x)‖ ^ 2 = ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 := by
    by_cases hp : p ∈ ball (0 : ℂ × ℂ) 2
    · obtain ⟨M, hM⟩ := exists_complexFrame (hv1 p hp)
      have hl := (hv p hp).length_bounds.2.1
      have h4 := isInvertible_boxQuaternion he (hΨ.isBox.injective_boxDeriv p hp)
      have h5 (x) : boxQuaternion he Ψ p ((boxQuaternion he Ψ p).inverse x) = x :=
        h4.self_apply_inverse x
      refine ⟨(√(l (Ψ p).1 (Ψ p).2))⁻¹ • (boxQuaternion he Ψ p).inverse ∘L M, fun _ x =>
        ⟨h4.injective ?_, ?_⟩⟩
      · simp only [smul_apply, ContinuousLinearMap.comp_apply, map_smul, h5,
          hJ'.boxQuaternion_apply p hp, (hM x).1]
      · simp only [smul_apply, ContinuousLinearMap.comp_apply, map_smul, h5, norm_smul, mul_pow,
          (hM x).2, norm_inv, inv_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hl.le]
        exact mul_inv_cancel_left₀ hl.ne' _
    · exact ⟨0, fun h => (hp h).elim⟩
  choose L hL using h3
  refine ⟨fun p => (1 / 2 : ℝ) • (L p - J p ∘L L p ∘L (I • .id ℝ (ℂ × ℂ))), fun z hz hK => ?_⟩
  have hz' p (hp : p ∈ ball (0 : ℂ × ℂ) 2) := And.intro (hv p hp) (hz p hp)
  obtain ⟨h4, h5, h6⟩ := h1 r (by linarith [le_abs_self K₁]) l v' z (ball 0 2) Ψ J' q isOpen_ball
    (convex_ball 0 2) subset_rfl hJ' hq hq1 hz'
  have h7 := h2 r hr1 l v' z (ball 0 2) Ψ J' q isOpen_ball subset_rfl hΨ.contMDiffOn hq1 hz' hK h4
  have hI (x : ℂ × ℂ) : I • I • x = -x := by rw [smul_smul, I_mul_I, neg_one_smul]
  have h8 := h4.nonneg hr0 (mem_ball_self two_pos)
  have h9 := IsVortexSection.of_le h4 hr0 hK13
  have h10 : ∀ p ∈ ball (0 : ℂ × ℂ) 2, ∀ x, ‖J p x‖ ≤ 2 * ‖x‖ ∧ ‖J' p x‖ ≤ 2 * ‖x‖ ∧
      r * ‖J p x - J' p x‖ ≤ K₃ * ‖x‖ := fun p hp x => by
    have h11 := norm_le_norm_add_norm_sub' (J p x) (I • x)
    have h12 := norm_le_norm_add_norm_sub' (J' p x) (I • x)
    rw [norm_smul, norm_I, one_mul] at h11 h12
    have h13 := norm_nonneg x
    exact ⟨by linarith [(hJ p hp).1 x], by linarith [hJ'.isNearlyStandard.norm_sub_smul_le p hp x],
      (hJJ p hp x).trans (by gcongr)⟩
  have h11 := (h6 L hL).of_le hr0.le (K' := K₃) (by linarith [le_abs_self K₁])
  have h12 : ∀ p ∈ ball (0 : ℂ × ℂ) 2, ∀ x, r * ‖((1 / 2 : ℝ) • (L p - J p ∘L L p ∘L
      (I • .id ℝ (ℂ × ℂ)))) x - L p x‖ ≤ K₃ * ‖x‖ := fun p hp x => by
    have h13 := (hL p hp (I • x)).1
    rw [hI, map_neg] at h13
    have h14 : ((1 / 2 : ℝ) • (L p - J p ∘L L p ∘L (I • .id ℝ (ℂ × ℂ)))) x - L p x =
        -((1 / 2 : ℝ) • (J p (L p (I • x)) - J' p (L p (I • x)))) := by
      rw [← h13]
      change (1 / 2 : ℝ) • (L p x - J p (L p (I • x))) - L p x = _
      module
    have h15 := ((h6 L hL p hp).1 (I • x)).2
    rw [norm_smul, norm_I, one_mul] at h15
    rw [h14, norm_neg, norm_smul, Real.norm_of_nonneg one_half_pos.le]
    have h16 : K₀ * ‖L p (I • x)‖ ≤ K₃ * ‖x‖ := by
      calc _ ≤ K₀ * (|K₁| * ‖x‖) := by
            gcongr
            exact h15.trans (by gcongr; exact le_abs_self K₁)
        _ = K₀ * |K₁| * ‖x‖ := by ring
        _ ≤ _ := by gcongr
    have h17 := hJJ p hp (L p (I • x))
    have h18 : 0 ≤ r * ‖J p (L p (I • x)) - J' p (L p (I • x))‖ := by positivity
    linarith
  exact {
    norm_eq := fun p hp => norm_fieldCoordinate hn (hv1 p hp) (hq1 p hp).1 (hq1 p hp).2
    apply_smul := fun ζ x hζ => by
      change (1 / 2 : ℝ) • (L (ζ, 0) (I • x) - J (ζ, 0) (L (ζ, 0) (I • I • x))) =
        I • (1 / 2 : ℝ) • (L (ζ, 0) x - J (ζ, 0) (L (ζ, 0) (I • x)))
      rw [hΨ.apply_eq ζ hζ, hΨ.apply_eq ζ hζ, hI, map_neg, smul_comm I, smul_sub I, hI, smul_neg]
      congr 1
      abel
    isVortexSection := (isVortexSection_of_near hK₃ hr1 h10 h9).of_le hr0 (by
      rw [abs_of_nonneg (by positivity)]
      linarith)
    hasSmallTorsion := (hasSmallTorsion_of_near hK₃ hr1 h10 isOpen_ball hΨ.contDiffOn.continuousOn
      hJ'.contDiffOn.continuousOn h9 (h5.of_le h4.contDiffOn.continuousOn hr0 h8
        (by linarith [le_abs_self K₁]))).of_le h4.contDiffOn.continuousOn hr0 (by positivity)
          (by linarith)
    hasVortexTrace := (hasVortexTrace_of_near hK₃ (by linarith) h12 h11 h9.abs_curvature_le).of_le
      hr0.le (by linarith)
    integral_le := h7.trans (by linarith [le_abs_self K₂]) }

end SeibergWitten.MovingPath
