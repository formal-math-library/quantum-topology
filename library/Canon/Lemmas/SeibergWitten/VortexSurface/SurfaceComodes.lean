/-
Variations near a holomorphic curve and modes of the second type.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ModeMultiples
import Canon.Lemmas.SeibergWitten.VortexSurface.SurfaceModes
import Canon.Lemmas.SeibergWitten.VortexSurface.UnitModes

/-!
# The formal adjoint of the linearised equations near a curve

Near a holomorphic curve the formal adjoint of the linearised Seiberg-Witten equations is small only
on the modes of the second type. So the size of a variation there can be read off from its products
with these modes, in terms of the variation and of its image under the formal adjoint. With a factor
that vanishes on the curve the variation is small.

## Main results

* `SeibergWitten.VortexSurface.IsCurveSetting.exists_pathMean_sub_unitComode_le`: variations near
  the curve are near modes of the second type.
* `SeibergWitten.VortexSurface.IsCurveSetting.exists_pathMean_smul_le_integral`: their size.
* `SeibergWitten.VortexSurface.IsCurveSetting.exists_mul_pathMean_smul_le`: factors that vanish on
  the curve.
-/

open Manifold MeasureTheory FurtherProofs.MonopoleKnot Set
open SeibergWitten.VortexLine
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The sum of the errors of the two parts of a variation. -/
private theorem mul_add_le_of_parts {ρ C C₁ l v x y N : ℝ} (hρ : 1 ≤ ρ) (hl : 0 ≤ l) (hv : 0 ≤ v)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hN : 0 ≤ N) (h1 : ρ * x ≤ C₁ * (l + v))
    (h0 : l + v + ρ * y ≤ C * N) :
    ρ * (x + y) ≤ 2 * (|C₁| + 1) * |C| * N ∧ 2 * (v + x) ≤ 2 * (|C₁| + 1) * |C| * N := by
  have h2 : C * N ≤ |C| * N := mul_le_mul_of_nonneg_right (le_abs_self C) hN
  have h3 := mul_nonneg (zero_le_one.trans hρ) hy
  have h4 := h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C₁) (add_nonneg hl hv))
  have h5 := mul_le_mul_of_nonneg_left (a := |C₁|) (by linarith : l + v ≤ |C| * N) (abs_nonneg C₁)
  have h6 := le_mul_of_one_le_left hx hρ
  have h7 : 0 ≤ |C₁| * (|C| * N) := by positivity
  exact ⟨by linarith, by linarith⟩

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d κ m₀ : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
  {g : ℂ → ℝ} {μ w : ℝ → Y → ℝ}

omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- Multiples of modes of the second type. -/
private theorem unitComode_smul {β : ℝ → Y → ℝ} {x : ℝ → Y → ℍ[ℝ]} {ρ t : ℝ} {y : Y} :
    unitComode he u κ g σ d foot (fun t y => β t y • x t y) ρ t y =
      β (foot (t, y)).1 (foot (t, y)).2 • unitComode he u κ g σ d foot x ρ t y := by
  have h1 := comode_sub_smul (he := he) (u := u) (κ := κ) (g := g) (ρ := ρ) (σ := σ)
    (w := spread σ d foot x) (spread σ d foot x) (1 - β (foot (t, y)).1 (foot (t, y)).2) t y
  have h2 (a : ℝ) {W : Type _} [AddCommGroup W] [Module ℝ W] (b : W) : b - (1 - a) • b = a • b := by
    module
  rw [unitComode, unitComode, smul_comm, ← h2 (β _ _) (comode _ _ _ _ _ _ _ _ _), ← h1]
  congr 1
  simp only [comode, spread, h2, smul_comm (tubeCutoff σ d t y)]

/-- **Variations near the curve** that nearly solve the formal adjoint are near modes of the second
type. -/
theorem IsCurveSetting.exists_pathMean_sub_unitComode_le
    (h : IsCurveSetting he u v Ω σ P B d foot R) (hσ : IsTransverseSection he u v σ)
    (hg : IsProfile κ g) (hκ : 0 < κ) (hμ : HasBoundedDerivs e μ) (hm : 0 < m₀)
    (hμm : ∀ t y, m₀ ≤ μ t y) (hμσ : ∃ M, ∀ p ∈ Ω, |μ p.1 p.2 - 1| ≤ M * ‖σ p.1 p.2‖ ^ 2)
    (hw : HasBoundedDerivs e w) (hwΩ : ∀ t y, 0 < w t y → (t, y) ∈ Ω) :
    ∃ (f : ℝ → Y → ℝ) (C ρ₀ : ℝ), HasBoundedDerivs e f ∧ (∀ t y, 3 ≤ w t y → f t y = 1) ∧ 0 ≤ C ∧
      ∀ (ρ : ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (U : ℝ → Y → SpinorPair), ρ₀ ≤ ρ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      (∀ p ∈ Ω, ‖A p.1 p.2 - (vortexForm he u v g ρ P σ p.1 p.2 + strengthForm e v μ p.1 p.2)‖ ≤ 1 ∧
        ‖φ p.1 p.2 - √(μ p.1 p.2) • vortexSpinor κ g ρ σ B p.1 p.2‖ ≤ 1) → IsTestField univ U →
      ∃ z : ℝ → Y → ℍ[ℝ], IsTestField univ z ∧
        IsTestField (curveRegion σ d foot {p | 1 ≤ w p.1 p.2}) (spread σ d foot z) ∧
        IsConormal he u v σ z ∧
        ρ * pathMean e (fun t y => f t y • U t y - unitComode he u κ g σ d foot z ρ t y) ≤
          C * (pathMean e U + pathMean e (pathHessian he u (-1) A φ U)) ∧
        √(curveIntegral e σ foot fun t y => ‖z t y‖ ^ 2) ≤
          C * (pathMean e U + pathMean e (pathHessian he u (-1) A φ U)) := by
  have hn := contMDiff_direction he u h.contMDiff_field h.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (h.field_ne_zero y)
  have h' : IsCurveSetting he u v (curveRegion σ d foot {p | 1 ≤ w p.1 p.2}) σ P B d foot R :=
    { h with isNormalSection := h.isNormalSection_curveRegion hσ hw hwΩ }
  obtain ⟨χ, q, C, ρ₀, hχ, hq, hχq, h0⟩ :=
    h.exists_parts hσ hg hκ hμ hm hμm hμσ hw hwΩ (s := -1) (.inr rfl)
  obtain ⟨C₁, ρ₁, h1⟩ := exists_norm_sub_comode_le h.contMDiff_field h.field_ne_zero h.contMDiff
    h.exists_norm_pathDerivs_le h.dotProduct_self h'.isNormalSection h.isRetraction h.exists_norm_le
    (fun p q hp hq hpq h5 _ => hpq ▸ h5 hp) hg hκ
  obtain ⟨C₄, hC₄, h4⟩ := h'.exists_abs_pathMean_unitMode_sub_le hg hκ
  have hc := integral_norm_modeValue_sq_pos hg hκ (a := 1) (b := 1) (.inl one_ne_zero)
  obtain ⟨c, hc0, hcc⟩ : ∃ c > 0, c = √(∫ z : ℂ, ‖modeValue κ g 1 ‖z‖ 1 1‖ ^ 2) :=
    ⟨_, Real.sqrt_pos.2 hc, rfl⟩
  refine ⟨fun t y => χ t y + q t y, 2 * (|C₁| + 1) * |C|, max (max 1 (2 * C₄)) (max ρ₀ ρ₁),
    (hχ.prodMk he hq).comp he (contDiff_fst.add contDiff_snd), hχq, by positivity,
    fun ρ A φ U hρ hA hφ hAφ hU => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨⟨hρ1, r4⟩, r0, r1⟩ := hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  obtain ⟨hVc, e0⟩ := h0 ρ A φ U r0 hA hφ hAφ hU
  obtain ⟨x, hx, hX, hxc, e1⟩ := h1 ρ r1 _ hVc
  have hz : IsTestField univ fun t y => c • x t y := hx.smul c
  have hZ : IsTestField (curveRegion σ d foot {p | 1 ≤ w p.1 p.2})
      (spread σ d foot fun t y => c • x t y) := by
    have h2 := hX.smul c
    simp only [spread, smul_comm c] at h2
    exact h2
  have hzc : IsConormal he u v σ fun t y => c • x t y := fun t y h0 a b ha hb => by
    rw [real_inner_smul_left, hxc t y h0 a b ha hb, mul_zero]
  have hU₁ (t : ℝ) (y : Y) : unitComode he u κ g σ d foot (fun t y => c • x t y) ρ t y =
      comode he u κ g ρ σ (spread σ d foot x) t y := by
    rw [unitComode_smul (β := fun _ _ => c), unitComode, ← hcc, smul_inv_smul₀ hc0.ne']
  have hM := isTestField_comode (κ := κ) (ρ := ρ) (he := he) hg hρ0 hn hn1 h.contMDiff
    h.dotProduct_self hσ.contMDiff hσ.imQ_mul hX
  have hqU : IsTestField univ fun t y => q t y • U t y :=
    hU.smul_of_tsupport hq.contMDiff (subset_univ _)
  have e2 := (hVc.sub hM).isCompactPath.pathMean_add_le he hqU.isCompactPath
  have e3 := (h4 ρ _ hρ1 hz hZ).2 hzc
  have e4 := hVc.pathMean_le_add he (hVc.sub hM) zero_le_one zero_le_one fun t y => by
    rw [one_mul, one_mul]
    exact norm_le_norm_add_norm_sub (χ t y • U t y) (comode he u κ g ρ σ (spread σ d foot x) t y)
  have hS := curveIntegral_norm_sq_nonneg hn hn1 h.contMDiff h.exists_norm_pathDerivs_le
    h.dotProduct_self h'.isNormalSection h.isRetraction h.exists_norm_le hz hZ
  have e5 := mul_add_le_of_parts hρ1 (pathMean_nonneg _) (pathMean_nonneg _) (pathMean_nonneg _)
    (pathMean_nonneg _) (add_nonneg (pathMean_nonneg _) (pathMean_nonneg _)) e1 e0
  refine ⟨_, hz, hZ, hzc, ?_, ?_⟩
  · have h5 (t : ℝ) (y : Y) : (χ t y + q t y) • U t y -
        unitComode he u κ g σ d foot (fun t y => c • x t y) ρ t y =
          χ t y • U t y - comode he u κ g ρ σ (spread σ d foot x) t y + q t y • U t y := by
      rw [hU₁, add_smul]
      abel
    simp only [h5]
    exact (mul_le_mul_of_nonneg_left e2 hρ0.le).trans e5.1
  · refine le_trans (Real.sqrt_le_iff.2 ⟨mul_nonneg zero_le_two (add_nonneg (pathMean_nonneg _)
      (pathMean_nonneg _)), ?_⟩) e5.2
    rw [funext₂ hU₁] at e3
    have h5 : C₄ / ρ ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hρ0 two_pos]
      linarith
    have h6 := pow_le_pow_left₀ (pathMean_nonneg _) e4 2
    rw [one_mul, one_mul] at h6
    rw [mul_pow]
    linarith [neg_le_of_abs_le e3, mul_le_mul_of_nonneg_right h5 hS,
      sq_nonneg (pathMean e (comode he u κ g ρ σ (spread σ d foot x)))]

/-- **Variations with a factor that vanishes on the curve** are small. -/
theorem IsCurveSetting.exists_mul_pathMean_smul_le
    (h : IsCurveSetting he u v Ω σ P B d foot R) (hσ : IsTransverseSection he u v σ)
    (hg : IsProfile κ g) (hκ : 0 < κ) (hμ : HasBoundedDerivs e μ) (hm : 0 < m₀)
    (hμm : ∀ t y, m₀ ≤ μ t y) (hμσ : ∃ M, ∀ p ∈ Ω, |μ p.1 p.2 - 1| ≤ M * ‖σ p.1 p.2‖ ^ 2)
    (hw : HasBoundedDerivs e w) (hwΩ : ∀ t y, 0 < w t y → (t, y) ∈ Ω) {q : ℝ → Y → ℝ}
    (hq : HasBoundedDerivs e q) (hq0 : ∀ t y, σ t y = 0 → q t y = 0)
    (hqw : ∀ t y, q t y ≠ 0 → 3 ≤ w t y) :
    ∃ C ρ₀ : ℝ, 0 ≤ C ∧ ∀ (ρ : ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (U : ℝ → Y → SpinorPair), ρ₀ ≤ ρ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      (∀ p ∈ Ω, ‖A p.1 p.2 - (vortexForm he u v g ρ P σ p.1 p.2 + strengthForm e v μ p.1 p.2)‖ ≤ 1 ∧
        ‖φ p.1 p.2 - √(μ p.1 p.2) • vortexSpinor κ g ρ σ B p.1 p.2‖ ≤ 1) → IsTestField univ U →
      ρ * pathMean e (fun t y => q t y • U t y) ≤
        C * (pathMean e U + pathMean e (pathHessian he u (-1) A φ U)) := by
  have hn := contMDiff_direction he u h.contMDiff_field h.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (h.field_ne_zero y)
  have h' : IsCurveSetting he u v (curveRegion σ d foot {p | 1 ≤ w p.1 p.2}) σ P B d foot R :=
    { h with isNormalSection := h.isNormalSection_curveRegion hσ hw hwΩ }
  obtain ⟨f, C, ρ₀, hf, hf1, hC, h0⟩ :=
    h.exists_pathMean_sub_unitComode_le hσ hg hκ hμ hm hμm hμσ hw hwΩ
  obtain ⟨C₂, hC₂, h2⟩ := h'.exists_pathMean_unitMode_le hg hκ
  obtain ⟨K, hK⟩ := h.exists_abs_sub_foot_le hσ hq
  obtain ⟨Q, hQ⟩ := hq.exists_norm_le []
  refine ⟨|Q| * C + |K| * C₂ * C, max 1 ρ₀, by positivity, fun ρ A φ U hρ hA hφ hAφ hU => ?_⟩
  obtain ⟨hρ1, r0⟩ := max_le_iff.1 hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  obtain ⟨z, hz, hZ, hzc, e1, e2⟩ := h0 ρ A φ U r0 hA hφ hAφ hU
  have hM : IsTestField univ (unitComode he u κ g σ d foot z ρ) := by
    have h3 := isTestField_comode (κ := κ) (ρ := ρ) (he := he) hg hρ0 hn hn1 h.contMDiff
      h.dotProduct_self hσ.contMDiff hσ.imQ_mul hZ
    exact IsTestField.smul ⟨h3.1, h3.2.1, subset_univ _⟩ _
  have e3 := (h2 ρ |K| z q hρ1 (abs_nonneg K) hz hZ (fun t y h3 => by
    obtain ⟨-, h4, h5, -⟩ := hZ.foot_mem h.isRetraction (p := (t, y)) h3
    have h6 := hK t y h4
    rw [hq0 _ _ h5, sub_zero] at h6
    exact h6.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (norm_nonneg _))) _ (.inr rfl)).2
  have e4 := ((hU.smul_of_tsupport hf.contMDiff (subset_univ _)).sub hM).pathMean_le_add he
    (hM.smul_of_tsupport hq.contMDiff (subset_univ _)) (F := fun t y => q t y • U t y)
    (abs_nonneg Q) zero_le_one fun t y => by
      have h3 : q t y • U t y = q t y • (f t y • U t y - unitComode he u κ g σ d foot z ρ t y) +
          q t y • unitComode he u κ g σ d foot z ρ t y := by
        by_cases h4 : q t y = 0
        · simp [h4]
        · rw [hf1 t y (hqw t y h4), one_smul, smul_sub, sub_add_cancel]
      rw [h3, one_mul]
      refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right ((hQ t y).trans (le_abs_self Q)) (norm_nonneg _)
  have k1 := mul_le_mul_of_nonneg_left e4 hρ0.le
  have k2 := mul_le_mul_of_nonneg_left e1 (abs_nonneg Q)
  have k3 := mul_le_mul_of_nonneg_left e2 (by positivity : 0 ≤ |K| * C₂)
  linarith

/-- The norm of the part `θ • z` of a spinor on the curve is the product of `z` with a multiple that
has at most the norm one. -/
private theorem exists_multiple (h : IsCurveSetting he u v Ω σ P B d foot R) {Z : Set (ℝ × Y)}
    (hZ : IsClosed Z) (hZΩ : Z ⊆ Ω) {θ : ℝ → Y → ℝ} {z : ℝ → Y → ℍ[ℝ]}
    (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => θ p.1 p.2)
    (hθ01 : ∀ t y, θ t y ∈ Icc (0 : ℝ) 1) (hz : IsTestField univ z)
    (hzΩ : IsTestField Ω (spread σ d foot z)) (hzZ : ∀ t y, σ t y = 0 → z t y ≠ 0 → (t, y) ∈ Z) :
    ∃ β : ℝ → Y → ℝ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => β p.1 p.2) ∧
      (∀ t y, θ t y = 0 → β t y = 0) ∧
      √(curveIntegral e σ foot fun t y => ‖β t y • z t y‖ ^ 2) ≤ 1 ∧
      curveIntegral e σ foot (fun t y => ⟪z t y, β t y • z t y⟫) =
        √(curveIntegral e σ foot fun t y => ‖θ t y • z t y‖ ^ 2) ∧
      √(curveIntegral e σ foot fun t y => ‖θ t y • z t y‖ ^ 2) ≤
        √(curveIntegral e σ foot fun t y => ‖z t y‖ ^ 2) := by
  have hn := contMDiff_direction he u h.contMDiff_field h.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (h.field_ne_zero y)
  have hy := isTestField_spread_smul (Ω₁ := univ) h.isNormalSection h.isRetraction hθ hz hzΩ
    fun p _ _ => mem_univ p
  obtain ⟨s, hs⟩ : ∃ s, s = √(curveIntegral e σ foot fun t y => ‖θ t y • z t y‖ ^ 2) := ⟨_, rfl⟩
  have hx := isTestField_spread_smul (Ω₁ := univ) (β := fun t y => s⁻¹ * θ t y ^ 2)
    h.isNormalSection h.isRetraction (contMDiff_const.mul (hθ.pow 2)) hz hzΩ fun p _ _ => mem_univ p
  have hmono {x y : ℝ → Y → ℍ[ℝ]} (hx : IsTestField univ x) (hy : IsTestField univ y)
      (hyZ : ∀ t z, σ t z = 0 → y t z ≠ 0 → (t, z) ∈ Z) (hxy : ∀ t z, ‖x t z‖ ≤ ‖y t z‖) :
      √(curveIntegral e σ foot fun t y => ‖x t y‖ ^ 2) ≤
        √(curveIntegral e σ foot fun t z => ‖y t z‖ ^ 2) :=
    (sqrt_curveIntegral_le_sum hn hn1 h.contMDiff h.exists_norm_pathDerivs_le h.dotProduct_self
      h.isNormalSection h.isRetraction h.exists_norm_le hZ hZΩ (f := fun _ : Unit => y)
      (fun _ => hy.isCompactPath) hx.isCompactPath (fun _ => hyZ) fun t z _ => by
        rw [Fintype.sum_unique]
        exact hxy t z).trans_eq (Fintype.sum_unique _)
  have hyZ (t : ℝ) (y : Y) (h0 : σ t y = 0) (h1 : θ t y • z t y ≠ 0) : (t, y) ∈ Z :=
    hzZ t y h0 fun h => h1 (by rw [h, smul_zero])
  have hs0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg _
  refine ⟨fun t y => s⁻¹ * θ t y ^ 2, contMDiff_const.mul (hθ.pow 2), fun t y h => by simp [h],
    ?_, ?_, hmono hy.1 hz hzZ fun t y => ?_⟩
  · refine (hmono hx.1 (hy.1.smul s⁻¹) (fun t y h0 h1 => hyZ t y h0 fun h => h1 (by
      rw [h, smul_zero])) fun t y => ?_).trans ?_
    · rw [mul_smul, norm_smul, norm_smul s⁻¹, norm_smul, norm_smul, norm_pow,
        Real.norm_of_nonneg (hθ01 t y).1]
      gcongr
      exact pow_le_of_le_one (hθ01 t y).1 (hθ01 t y).2 two_ne_zero
    · rw [curveIntegral_norm_smul_sq hn hn1 h.contMDiff h.exists_norm_pathDerivs_le
        h.dotProduct_self h.isNormalSection h.isRetraction h.exists_norm_le hZ hZΩ
        hy.1.isCompactPath hyZ, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.2 hs0), ← hs]
      exact inv_mul_le_one
  · have h2 := isCurveFunction_norm_sq h.isRetraction hy.1 hy.2.1
    rw [curveIntegral_add hn hn1 h.contMDiff h.exists_norm_pathDerivs_le h.dotProduct_self
      h.isNormalSection h.isRetraction h.exists_norm_le h2 h2 s⁻¹ 0 fun t y _ => ?_]
    · have h3 := hy.1.isCompactPath.curveIntegral_norm_sq_nonneg hn hn1 h.contMDiff
        h.exists_norm_pathDerivs_le h.dotProduct_self h.isNormalSection h.isRetraction
        h.exists_norm_le hZ hZΩ hyZ
      rw [zero_mul, add_zero, ← hs, ← Real.sq_sqrt h3, ← hs, sq, ← mul_assoc, inv_mul_mul_self]
    · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs,
        sq_abs]
      ring
  · rw [norm_smul, Real.norm_of_nonneg (hθ01 t y).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hθ01 t y).2

/-- The sum of the errors for the size of a variation. -/
private theorem le_add_of_errors {ρ C C₂ C₄ C₅ K K' N u a b c x z s S I J T E M m q : ℝ}
    (hρ : 0 < ρ) (hC₂ : 0 ≤ C₂) (hC₄ : 0 ≤ C₄) (hC₅ : 0 ≤ C₅) (hK : 0 ≤ K)
    (hK' : 0 ≤ K') (hu : 0 ≤ u) (huN : u ≤ N) (ha : 0 ≤ a) (hz : 0 ≤ z) (hS : 0 ≤ S)
    (hs : s = √S) (h1 : ρ * a ≤ C * N) (h2 : z ≤ C * N) (hx1 : x ≤ 1) (h3 : s ≤ z)
    (h4 : ρ * b ≤ K * C₂ * z) (h5 : |M ^ 2 - S| ≤ C₄ / ρ * S) (hc : c = s)
    (h6 : |J - c| ≤ C₅ / ρ * (z * x)) (h7 : J ≤ I + (a * m + u * q)) (h8 : m ≤ C₂ * x)
    (h9 : ρ * q ≤ K' * C₂ * x) (h10 : E ≤ 1 * a + 1 * b) (h11 : T ≤ 1 * E + 1 * M) :
    T ≤ I + (C + K * C₂ * C + C₄ * C + C₅ * C + K' * C₂ + C * C₂) / ρ * N := by
  have hN : 0 ≤ N := hu.trans huN
  have hs0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg S
  have hsS : S = s ^ 2 := by rw [hs, Real.sq_sqrt hS]
  have key {x y : ℝ} (h : ρ * x ≤ y) : x ≤ ρ⁻¹ * y := by
    rwa [← div_eq_inv_mul, le_div_iff₀' hρ]
  simp only [div_eq_mul_inv] at h5 h6 ⊢
  have hr : 0 < ρ⁻¹ := inv_pos.2 hρ
  generalize ρ⁻¹ = r at *
  have k1 : M ≤ s + C₄ * r * s := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have k2 := le_of_abs_le h5
    rw [hsS] at k2
    have k3 : 0 ≤ C₄ * r * s ^ 2 + (C₄ * r * s) ^ 2 := by positivity
    linarith
  have k2 : C₄ * r * s ≤ C₄ * r * (C * N) := mul_le_mul_of_nonneg_left (h3.trans h2) (by positivity)
  have k3 : C₅ * r * (z * x) ≤ C₅ * r * (C * N) :=
    mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right hz hx1).trans h2) (by positivity)
  have k4 : a * m ≤ r * (C * N) * C₂ := by
    refine (mul_le_mul_of_nonneg_left (h8.trans (mul_le_of_le_one_right hC₂ hx1)) ha).trans ?_
    exact mul_le_mul_of_nonneg_right (key h1) hC₂
  have k5 : u * q ≤ N * (r * (K' * C₂)) := by
    have k6 := (key h9).trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (mul_nonneg hK' hC₂) hx1) hr.le)
    exact (mul_le_mul_of_nonneg_left k6 hu).trans (mul_le_mul_of_nonneg_right huN (by positivity))
  have k6 := (key h4).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h2 (mul_nonneg hK hC₂)) hr.le)
  linarith [key h1, neg_le_of_abs_le h6]

omit [T2Space Y] in
include he in
/-- Products with a field `m'`, for a variation `U` and a field that is near it up to a factor. -/
private theorem integral_inner_le_of_cutoff {U m m' : ℝ → Y → SpinorPair} (hU : IsCompactPath U)
    (hm : IsCompactPath m) (hm' : IsCompactPath m') {f : ℝ → Y → ℝ}
    (hf : Continuous fun p : ℝ × Y => f p.1 p.2) :
    ∫ p : ℝ × Y, ⟪m p.1 p.2, m' p.1 p.2⟫ ∂(volume.prod (frameVolume e)) ≤
      ∫ p : ℝ × Y, ⟪U p.1 p.2, m' p.1 p.2⟫ ∂(volume.prod (frameVolume e)) +
        (pathMean e (fun t y => f t y • U t y - m t y) * pathMean e m' +
          pathMean e U * pathMean e fun t y => (1 - f t y) • m' t y) := by
  have hfU : IsCompactPath fun t y => f t y • U t y :=
    hU.of_eq_zero (hf.smul hU.1) fun t y h => by rw [h, smul_zero]
  have hfm : IsCompactPath fun t y => (1 - f t y) • m' t y :=
    hm'.of_eq_zero ((continuous_const.sub hf).smul hm'.1) fun t y h => by rw [h, smul_zero]
  have h1 : ∫ p : ℝ × Y, ⟪m p.1 p.2, m' p.1 p.2⟫ ∂(volume.prod (frameVolume e)) =
      ∫ p : ℝ × Y, ⟪U p.1 p.2, m' p.1 p.2⟫ ∂(volume.prod (frameVolume e)) -
        ∫ p : ℝ × Y, ⟪f p.1 p.2 • U p.1 p.2 - m p.1 p.2, m' p.1 p.2⟫
          ∂(volume.prod (frameVolume e)) -
        ∫ p : ℝ × Y, ⟪U p.1 p.2, (1 - f p.1 p.2) • m' p.1 p.2⟫ ∂(volume.prod (frameVolume e)) := by
    have i1 := hU.integrable_inner he hm'
    have i2 := (hfU.sub hm).integrable_inner he hm'
    have i3 : Integrable (fun p : ℝ × Y => ⟪U p.1 p.2, m' p.1 p.2⟫ -
        ⟪f p.1 p.2 • U p.1 p.2 - m p.1 p.2, m' p.1 p.2⟫) (volume.prod (frameVolume e)) := i1.sub i2
    rw [← integral_sub i1 i2, ← integral_sub i3 (hU.integrable_inner he hfm)]
    refine integral_congr_ae (.of_forall fun p => ?_)
    simp only [inner_sub_left, real_inner_smul_left, real_inner_smul_right]
    ring
  have h2 := (neg_le_of_abs_le ((hfU.sub hm).abs_integral_inner_le he hm'))
  have h3 := (neg_le_of_abs_le (hU.abs_integral_inner_le he hfm))
  rw [h1]
  linarith

/-- **The size of a variation near the curve** is its product with a mode of the second type that
has at most the norm one. -/
theorem IsCurveSetting.exists_pathMean_smul_le_integral
    (h : IsCurveSetting he u v Ω σ P B d foot R) (hσ : IsTransverseSection he u v σ)
    (hg : IsProfile κ g) (hκ : 0 < κ) (hμ : HasBoundedDerivs e μ) (hm : 0 < m₀)
    (hμm : ∀ t y, m₀ ≤ μ t y) (hμσ : ∃ M, ∀ p ∈ Ω, |μ p.1 p.2 - 1| ≤ M * ‖σ p.1 p.2‖ ^ 2)
    (hw : HasBoundedDerivs e w) (hwΩ : ∀ t y, 0 < w t y → (t, y) ∈ Ω) {θ : ℝ → Y → ℝ}
    (hθ : HasBoundedDerivs e θ) (hθ01 : ∀ t y, θ t y ∈ Icc (0 : ℝ) 1)
    (hθw : ∀ t y, θ t y ≠ 0 → 3 ≤ w t y) :
    ∃ C ρ₀ : ℝ, 0 ≤ C ∧ ∀ (ρ : ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (U : ℝ → Y → SpinorPair), ρ₀ ≤ ρ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      (∀ p ∈ Ω, ‖A p.1 p.2 - (vortexForm he u v g ρ P σ p.1 p.2 + strengthForm e v μ p.1 p.2)‖ ≤ 1 ∧
        ‖φ p.1 p.2 - √(μ p.1 p.2) • vortexSpinor κ g ρ σ B p.1 p.2‖ ≤ 1) → IsTestField univ U →
      ∃ x : ℝ → Y → ℍ[ℝ], IsTestField univ x ∧
        IsTestField (curveRegion σ d foot {p | 1 ≤ w p.1 p.2}) (spread σ d foot x) ∧
        IsConormal he u v σ x ∧ (∀ t y, θ t y = 0 → x t y = 0) ∧
        curveIntegral e σ foot (fun t y => ‖x t y‖ ^ 2) ≤ 1 ∧
        pathMean e (fun t y => θ t y • U t y) ≤
          ∫ p : ℝ × Y, ⟪U p.1 p.2, unitComode he u κ g σ d foot x ρ p.1 p.2⟫
            ∂(volume.prod (frameVolume e)) +
          C / ρ * (pathMean e U + pathMean e (pathHessian he u (-1) A φ U)) := by
  have hn := contMDiff_direction he u h.contMDiff_field h.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (h.field_ne_zero y)
  have h' : IsCurveSetting he u v (curveRegion σ d foot {p | 1 ≤ w p.1 p.2}) σ P B d foot R :=
    { h with isNormalSection := h.isNormalSection_curveRegion hσ hw hwΩ }
  obtain ⟨f, C, ρ₀, hf, hf1, hC, h0⟩ :=
    h.exists_pathMean_sub_unitComode_le hσ hg hκ hμ hm hμm hμσ hw hwΩ
  obtain ⟨C₂, hC₂, h2⟩ := h'.exists_pathMean_unitMode_le hg hκ
  obtain ⟨C₄, hC₄, h4⟩ := h'.exists_abs_pathMean_unitMode_sub_le hg hκ
  obtain ⟨C₅, hC₅, h5⟩ := h'.exists_abs_integral_unitComode_sub_le hg hκ
  obtain ⟨K, hK⟩ := h.exists_abs_sub_foot_le hσ hθ
  obtain ⟨K', hK'⟩ := h.exists_abs_sub_foot_le hσ hf
  refine ⟨C + |K| * C₂ * C + C₄ * C + C₅ * C + |K'| * C₂ + C * C₂, max 1 ρ₀, by positivity,
    fun ρ A φ U hρ hA hφ hAφ hU => ?_⟩
  obtain ⟨hρ1, r0⟩ := max_le_iff.1 hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  obtain ⟨z, hz, hZ, hzc, e1, e2⟩ := h0 ρ A φ U r0 hA hφ hAφ hU
  -- the spinors on the curve
  obtain ⟨β, hβ, hβθ, b1, b2, b3⟩ := exists_multiple h'
    (Z := {p | σ p.1 p.2 = 0 ∧ 1 ≤ w p.1 p.2})
    ((isClosed_eq hσ.contMDiff.continuous continuous_const).inter
      (isClosed_le continuous_const hw.contMDiff.continuous)) (fun p hp _ => by
        rw [h.isRetraction.eq_self p hp.1]
        exact hp.2) hθ.contMDiff hθ01 hz hZ fun t y h0 h1 => ⟨h0, by
      have h3 := hZ.2.2 (subset_tsupport (fun p : ℝ × Y => spread σ d foot z p.1 p.2)
        (a := (t, y)) (by
          rw [Function.mem_support, spread, h.isRetraction.eq_self (t, y) h0, tubeCutoff_eq_one
            h.isRetraction.pos (by rw [h0, norm_zero]; linarith [h.isRetraction.pos]), one_smul]
          exact h1)) (by rw [h0, norm_zero]; exact h.isRetraction.pos)
      rwa [h.isRetraction.eq_self (t, y) h0] at h3⟩
  have hmul {β : ℝ → Y → ℝ}
      (hβ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => β p.1 p.2) :
      IsTestField univ (fun t y => β t y • z t y) ∧
        IsTestField (curveRegion σ d foot {p | 1 ≤ w p.1 p.2})
          (spread σ d foot fun t y => β t y • z t y) ∧
        IsConormal he u v σ fun t y => β t y • z t y := by
    have h3 := isTestField_spread_smul (Ω₁ := univ) h'.isNormalSection h.isRetraction hβ hz hZ
      fun p _ _ => mem_univ p
    exact ⟨h3.1, h3.2.1, fun t y h0 a b ha hb => by
      rw [real_inner_smul_left, hzc t y h0 a b ha hb, mul_zero]⟩
  obtain ⟨hy, hY, hyc⟩ := hmul hθ.contMDiff
  obtain ⟨hx, hX, hxc⟩ := hmul hβ
  refine ⟨_, hx, hX, hxc, fun t y h3 => by rw [hβθ t y h3, zero_smul],
    by simpa using (Real.sqrt_le_left zero_le_one).1 b1, ?_⟩
  have hM {z : ℝ → Y → ℍ[ℝ]}
      (hZ : IsTestField (curveRegion σ d foot {p | 1 ≤ w p.1 p.2}) (spread σ d foot z)) :
      IsTestField univ (unitComode he u κ g σ d foot z ρ) := by
    have h3 := isTestField_comode (κ := κ) (ρ := ρ) (he := he) hg hρ0 hn hn1 h.contMDiff
      h.dotProduct_self hσ.contMDiff hσ.imQ_mul hZ
    exact IsTestField.smul ⟨h3.1, h3.2.1, subset_univ _⟩ _
  have e3 := integral_inner_le_of_cutoff (he := he) hU.isCompactPath (hM hZ).isCompactPath
    (hM hX).isCompactPath hf.contMDiff.continuous
  have e4 := h5 ρ z _ hρ1 hz hZ hzc hx hX hxc
  have e5 := (h4 ρ _ hρ1 hy hY).2 hyc
  obtain ⟨e6, e7⟩ := h2 ρ |K'| _ (fun t y => 1 - f t y) hρ1 (abs_nonneg K') hx hX (fun t y h3 => by
    have h6 := hK' t y (hX.foot_mem h.isRetraction (p := (t, y)) h3).2.1
    rw [hf1 (foot (t, y)).1 (foot (t, y)).2 (hθw _ _ fun h7 => h3 (by
      rw [spread, hβθ (foot (t, y)).1 (foot (t, y)).2 h7, zero_smul, smul_zero])),
      abs_sub_comm] at h6
    exact h6.trans (mul_le_mul_of_nonneg_right (le_abs_self K') (norm_nonneg _))) _ (.inr rfl)
  have e8 := (h2 ρ |K| z (fun t y => θ t y - θ (foot (t, y)).1 (foot (t, y)).2) hρ1 (abs_nonneg K)
    hz hZ (fun t y h3 => (hK t y (hZ.foot_mem h.isRetraction (p := (t, y)) h3).2.1).trans
      (mul_le_mul_of_nonneg_right (le_abs_self K) (norm_nonneg _))) _ (.inr rfl)).2
  have htest {b : ℝ → Y → ℝ} (hb : HasBoundedDerivs e b) {W : ℝ → Y → SpinorPair}
      (hW : IsTestField univ W) : IsTestField univ fun t y => b t y • W t y :=
    hW.smul_of_tsupport hb.contMDiff (subset_univ _)
  have e9 := ((htest hf hU).sub (hM hZ)).pathMean_le_add he ((htest hθ (hM hZ)).sub (hM hY))
    (F := fun t y => θ t y • U t y - unitComode he u κ g σ d foot (fun t y => θ t y • z t y) ρ t y)
    zero_le_one zero_le_one fun t y => by
      have h6 : θ t y • U t y = θ t y • f t y • U t y := by
        by_cases h7 : θ t y = 0
        · simp [h7]
        · rw [hf1 t y (hθw t y h7), one_smul]
      rw [one_mul, one_mul, h6,
        ← sub_add_sub_cancel _ (θ t y • unitComode he u κ g σ d foot z ρ t y), ← smul_sub]
      refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
      rw [norm_smul, Real.norm_of_nonneg (hθ01 t y).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hθ01 t y).2
  have e10 := ((htest hθ hU).sub (hM hY)).pathMean_le_add he (hM hY)
    (F := fun t y => θ t y • U t y) zero_le_one zero_le_one fun t y => by
      rw [one_mul, one_mul]
      exact norm_le_norm_sub_add _ _
  have e11 (t : ℝ) (y : Y) : θ t y • unitComode he u κ g σ d foot z ρ t y -
      unitComode he u κ g σ d foot (fun t y => θ t y • z t y) ρ t y =
        (θ t y - θ (foot (t, y)).1 (foot (t, y)).2) • unitComode he u κ g σ d foot z ρ t y := by
    rw [unitComode_smul, sub_smul]
  simp only [e11] at e9
  have e12 := curveIntegral_norm_sq_nonneg hn hn1 h.contMDiff h.exists_norm_pathDerivs_le
    h.dotProduct_self h'.isNormalSection h.isRetraction h.exists_norm_le hy hY
  exact le_add_of_errors hρ0 hC₂ hC₄ hC₅ (abs_nonneg K) (abs_nonneg K') (pathMean_nonneg U)
    (le_add_of_nonneg_right (pathMean_nonneg _)) (pathMean_nonneg _) (Real.sqrt_nonneg _) e12 rfl e1
    e2 b1 b3 e8 e5 b2 e4 e3 e6 e7 e9 e10

end SeibergWitten.VortexSurface
