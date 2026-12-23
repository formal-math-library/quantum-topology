/-
The linearised Seiberg-Witten equations at approximate solutions along surfaces that end in a still
set are nearly complex linear for a unit field that follows the still set.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.LinearForms
import Canon.Lemmas.SeibergWitten.VortexSurface.AntilinearSize
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveExchange

/-!
# Surfaces with nearly complex linear equations

We consider approximate solutions of the Seiberg-Witten equations with vortices along a surface that
ends in a still set, and a unit field `w`. On the still set it has the direction of the field there,
elsewhere it is that of the surface. The linearised equations are nearly complex linear for `w`: the
other terms are bounded on the curve, and where the linearised equation of the curve is complex
linear their products with variations are small.

## Main result

* `SeibergWitten.VortexEnd.StillSet.HasSurface.exists_isLinearClass`
-/

open Manifold FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine SeibergWitten.VortexSurface Set
open scoped ContDiff Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {J ι : Type*} {N : StillSet he u J}
  {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ} {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ}
  {V : Set Y} {Z Ω : Set (ℝ × Y)} {a : (i : ι) → Fin (m i) → ℂ → ℂ}
  {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {σ₀ σ P B : ℝ → Y → ℍ[ℝ]} {κ S L r d : ℝ} {f : ℂ → ℝ}
  {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

omit [T2Space Y] [CompactSpace Y] in
/-- The vacuum of a still set belongs to the line bundle of a unit field which follows it. -/
private theorem imQ_mul_vacuum (hu0 : ∀ x, u x ≠ 0) (h : N.HasSurface v μ T k m m' ν V Z a a' σ₀)
    {w : Fin 3 → ℝ} (hw1 : w ⬝ᵥ w = 1) {t : ℝ} {y : Y} (hy : y ∈ N.core)
    (hwv : y ∉ V → w = v t y) (hwN : y ∈ V → ∃ l > (0 : ℝ), N.field y = l • w) :
    imQ w * N.vacuum y = N.vacuum y * imQ (direction he u y) := by
  have hn1 := dotProduct_direction_self he u (hu0 y)
  by_cases hyV : y ∈ V
  · obtain ⟨l, hl, h1⟩ := hwN hyV
    obtain ⟨-, -, -, h2⟩ := N.eventually_vacuum.self_of_nhdsSet y hy
    rw [h1, imQ_smul] at h2
    have h3 := congrArg norm h2
    rw [norm_mul, norm_mul, norm_star, norm_imQ hn1, norm_smul, norm_imQ hw1, mul_one, mul_one,
      Real.norm_of_nonneg hl.le] at h3
    have h4 := congrArg (· * N.vacuum y) h2
    simp only [mul_assoc, Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, h3,
      smul_mul_assoc] at h4
    rw [← mul_assoc, ← Quaternion.coe_commutes, Quaternion.coe_mul_eq_smul] at h4
    exact (smul_right_injective _ hl.ne' h4).symm
  · obtain ⟨c, hc, h1⟩ := h.exists_vacuum_eq
    rw [(h1.self_of_nhdsSet y ⟨hy, hyV⟩ t).2, mul_smul_comm, smul_mul_assoc, hwv hyV, h.imQ_mul]

omit [T2Space Y] [CompactSpace Y] in
/-- The terms that are not complex linear depend on the unit field near the point. -/
private theorem antilinearTerm_congr {w : ℝ → Y → Fin 3 → ℝ} {A φ : ℝ → Y → ℍ[ℝ]}
    {U : ℝ → Y → SpinorPair} {s t : ℝ} {y : Y}
    (h : ∀ᶠ p : ℝ × Y in 𝓝 (t, y), w p.1 p.2 = v p.1 p.2) :
    antilinearTerm he u w s A φ U t y = antilinearTerm he u v s A φ U t y := by
  let W (v : ℝ → Y → Fin 3 → ℝ) (t : ℝ) (y : Y) := turnPair (v t y) (direction he u y) (U t y)
  have h1 : pathHessian he u s A φ (W w) t y = pathHessian he u s A φ (W v) t y :=
    pathHessian_congr (h.mono fun p hp => by simp only [W, hp])
  rw [antilinearTerm, antilinearTerm, show w t y = v t y from h.self_of_nhds, h1]

omit [T2Space Y] in
/-- The part of the spinor that anticommutes is bounded for a unit field which follows the still
set. -/
private theorem exists_norm_betaPart_unit_le
    (h : N.HasSurface v μ T k m m' ν V Z a a' σ₀) (hf : IsProfile κ f) (hκ : 0 < κ) (hL : 0 < L)
    (hr : 0 < r) (hrT : ∀ i, 4 * r < (T i).radius) (hS : IsCurveSetting he u v Ω σ P B d foot R) :
    ∃ C, 0 ≤ C ∧ ∀ (ρ δ ε ε' M : ℝ) (A φ : ℝ → Y → ℍ[ℝ]), 0 ≤ ρ → δ ≤ 1 →
      IsSurfaceStart N v μ T k m m' ν κ ρ S L r δ ε ε' M f σ P B a a' A φ →
      ∀ (w : Fin 3 → ℝ) (t : ℝ) (y : Y), w ⬝ᵥ w = 1 → (y ∉ V → w = v t y) →
        (y ∈ V → ∃ l > (0 : ℝ), N.field y = l • w) → (y ∈ N.carrier → y ∈ N.core) →
          ‖betaPart w (direction he u y) (φ t y)‖ ≤ C := by
  have hu0 := hS.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  obtain ⟨_, hk'⟩ := h.exists_isSheets fun i => (h.disjoint_domain i).mono_left subset_union_left
  have hk (i : ι) (hi : 1 < k i) : 1 < m i ∧ 1 < m' i :=
    ⟨((hk' i).2.2 hi).1, ((hk' i).2.2 hi).2.1⟩
  obtain ⟨C, hC, h1⟩ := exists_norm_betaPart_vortexSpinor_le hS.contMDiff
    hS.exists_norm_pathDerivs_le hS.isNormalSection hf hκ
      (contMDiff_direction he u hS.contMDiff_field hu0) hn1
  obtain ⟨M₁, hM₁⟩ := h.isSteady_length.toHasBoundedDerivs.exists_norm_le []
  refine ⟨1 + (1 + |M₁|) * C, by positivity,
    fun ρ δ ε ε' M A φ hρ hδ hst w t y hw1 hwv hwN hy => ?_⟩
  have hC1 : 0 ≤ (1 + |M₁|) * C := by positivity
  by_cases hc : y ∈ N.carrier
  · have h2 := imQ_mul_vacuum hu0 h hw1 (hy hc) hwv hwN
    refine (norm_betaPart_le_sub hw1 (hn1 y) (χ := (ρ * √(2 * κ)) • N.vacuum y) ?_).trans
      ((hst.norm_sub_vacuum_le t y (hy hc)).2.trans (by linarith))
    rw [mul_smul_comm, smul_mul_assoc, h2]
  have hyV : y ∉ V := fun hy => hc (interior_subset (h.subset_interior hy))
  rw [hwv hyV]
  by_cases hp : (t, y) ∈ simpleRegion T k m m' (S + L) r (1 / 2)
  · have h2 := (hst.norm_sub_le (t, y) hp fun h => hc (interior_subset h)).2
    have h3 : betaPart (v t y) (direction he u y) (φ t y) = betaPart (v t y) (direction he u y)
        (φ t y - √(μ t y) • vortexSpinor κ f ρ σ B t y) + √(μ t y) •
          betaPart (v t y) (direction he u y) (vortexSpinor κ f ρ σ B t y) := by
      simp only [betaPart, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
      module
    have h4 : √(μ t y) ≤ 1 + |M₁| := by
      have h5 : |μ t y| ≤ |M₁| := (hM₁ t y).trans (le_abs_self M₁)
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      nlinarith [le_abs_self (μ t y), abs_nonneg M₁]
    rw [h3]
    refine norm_add_le_of_le ((LargeField.norm_betaPart_le (h.dotProduct_self t y) (hn1 y)
      _).trans (h2.trans hδ)) ?_
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul h4 (h1 ρ t y hρ) (norm_nonneg _) (by positivity)
  · obtain ⟨i, -, -, h2⟩ := hst.norm_betaPart_le (fun i t => h.isAdapted i t) hk hL hrT
      fun h => hp (simpleRegion_subset (by linarith) (by linarith) (by norm_num) h)
    exact h2.trans (by linarith)

/-- **The linearised equations along a surface are nearly complex linear** for the unit field `w`,
where `s` is not zero. Near the curve, where `θ` is not zero, the terms that are not complex linear
are bounded by `c`. The constant `C` depends only on the profile. -/
theorem StillSet.HasSurface.exists_isLinearClass {κ : ℝ} {f : ℂ → ℝ} (hf : IsProfile κ f)
    (hκ : 0 < κ) : ∃ C ≥ 0, ∀ {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
      [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y} {J ι : Type*} [Finite ι] {N : StillSet he u J}
      {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ}
      {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ} {V : Set Y} {Z Ω : Set (ℝ × Y)}
      {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ}
      {σ₀ σ P B : ℝ → Y → ℍ[ℝ]} {S L r c₀ d ε ε' M : ℝ} {foot : ℝ × Y → ℝ × Y}
      {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
      {Start : ℝ → ℝ → (ℝ → Y → ℍ[ℝ]) → (ℝ → Y → ℍ[ℝ]) → Prop},
      N.HasSurface v μ T k m m' ν V Z a a' σ₀ → 0 < L → 0 < r → (∀ i, 4 * r < (T i).radius) →
      Ω = simpleRegion T k m m' (S + L) r (1 / 2) \ {p | p.2 ∈ interior N.carrier} →
      IsCurveSetting he u v Ω σ P B d foot R → IsTransverseSection he u v σ →
      IsPositiveMultiple Ω c₀ σ₀ σ →
      (∀ δ ρ A φ, Start δ ρ A φ →
        IsSurfaceStart N v μ T k m m' ν κ ρ S L r δ ε ε' M f σ P B a a' A φ) →
      -- the field `w` is the direction of the moving field, where `s` is not zero
      ∀ {w : ℝ → Y → Fin 3 → ℝ} {s θ : Y → ℝ} {c : ℝ}, HasBoundedDerivs e w →
      (∀ t y, s y ≠ 0 → w t y ⬝ᵥ w t y = 1) → (∀ t, ∀ y ∉ V, s y ≠ 0 → w t y = v t y) →
      (∀ t, ∀ y ∈ V, s y ≠ 0 → ∃ l > (0 : ℝ), N.field y = l • w t y) →
      (∀ y ∈ N.carrier, s y ≠ 0 → y ∈ interior N.core) →
      -- the function `θ`
      ContMDiff (𝓡 3) 𝓘(ℝ) ∞ θ → (∀ y ∈ N.carrier, θ y = 0) →
      (∀ i, ∀ y ∈ (T i).image (T i).radius, θ y = 0) → 0 ≤ c →
      -- on the curve
      (∀ p ∈ interior Ω, σ p.1 p.2 = 0 → θ p.2 ≠ 0 → s p.2 ≠ 0 →
        ‖geometryTerm he (-1) v p.1 p.2‖ + C * ‖B p.1 p.2‖ ≤ c) →
      (∀ p ∈ interior Ω, σ p.1 p.2 = 0 → θ p.2 ≠ 1 → s p.2 ≠ 0 → B p.1 p.2 = 0) →
      WideCurve.IsLinearClass he u c s w (fun _ => θ) Start := by
  obtain ⟨C₀, δ₀, hC₀⟩ := hf.exists_radialBounds hκ
  refine ⟨√(κ / 2) * C₀ ^ 2, by positivity, fun {Y} _ _ _ _ _ _ _ {e he u} {J ι} _ {N v μ T k m m'}
    {ν V Z Ω a a' σ₀ σ P B S L r c₀ d ε₀ ε' M foot R Start} h hL hr hrT hΩ hS hσ hσσ₀ hst
    {w s θ c} hw hw1 hwv hwN hsN hθ hθN hθT hc hBc hB => ?_⟩
  have hu := hS.contMDiff_field
  have hu0 := hS.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  have hμ := h.isSteady_length.toHasBoundedDerivs
  obtain ⟨m₀, hm₀, hμm⟩ := h.exists_pos
  -- the terms at a point
  have h1 : ∃ C ρ₀ : ℝ, ∀ (ρ δ ε ε' M : ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (U : ℝ → Y → SpinorPair), ρ₀ ≤ ρ →
      δ ≤ 1 → IsSurfaceStart N v μ T k m m' ν κ ρ S L r δ ε ε' M f σ P B a a' A φ →
      IsTestField univ U → ∀ t y, s y ≠ 0 →
        ‖antilinearTerm he u w (-1) A φ U t y‖ ≤ C * ‖U t y‖ := by
    obtain ⟨C₁, -, k1⟩ := exists_norm_antilinearTerm_le_of_dotProduct_self (he := he) hu hu0 hw
    obtain ⟨C₂, -, k2⟩ := exists_norm_betaPart_unit_le h hf hκ hL hr hrT hS
    exact ⟨C₁ + C₂, 0, fun ρ δ ε ε' M A φ U hρ hδ hst hU t y h0 =>
      (k1 (-1) A φ U t y (by simp) (hw1 t y h0) (hU.1.mdifferentiableAt (by simp))).trans
        (mul_le_mul_of_nonneg_right (add_le_add_right (k2 ρ δ ε ε' M A φ hρ hδ hst _ t y
          (hw1 t y h0) (fun hy => hwv t y hy h0) (fun hy => hwN t y hy h0)
            fun hy => interior_subset (hsN y hy h0)) _) (norm_nonneg _))⟩
  refine ⟨?_, fun {χ} hχ hχs {ε} hε => ?_, fun {χ} hχ hχs {ε} hε => ?_⟩
  · obtain ⟨C, ρ₀, h1⟩ := h1
    exact ⟨C, 1, ρ₀, one_pos, fun ρ A φ U hρ hA hU =>
      h1 ρ 1 _ _ _ A φ U hρ le_rfl (hst _ _ _ _ hA) hU⟩
  · have hμσ : ∃ M, ∀ p ∈ Ω, |μ p.1 p.2 - 1| ≤ M * ‖σ p.1 p.2‖ ^ 2 := by
      obtain ⟨M₁, hM₁⟩ := h.exists_abs_sub_le
      obtain ⟨C, hC, h2⟩ := hσσ₀.exists_norm_le
      refine ⟨|M₁| * C ^ 2, fun p hp => (hM₁ p.1 p.2 fun h3 =>
        (hΩ ▸ hp).2 (h.subset_interior h3)).trans ?_⟩
      rw [mul_assoc, ← mul_pow]
      gcongr
      · exact le_abs_self M₁
      · exact (h2 p hp).1
    have hθχ (t : ℝ) (y : Y) (h0 : θ y * χ y ≠ 0) : s y ≠ 0 ∧ (t, y) ∈ Ω ∧ w t y = v t y := by
      have hy : y ∉ N.carrier := fun hy => h0 (by rw [hθN y hy, zero_mul])
      have hsy : s y ≠ 0 := fun h1 => h0 (by rw [hχs y h1, mul_zero])
      have hT (i : ι) {x : ℝ} (hx : x ≤ (T i).radius) : y ∉ (T i).image x := fun h1 =>
        h0 (by rw [hθT i y ((T i).image_subset hx h1), zero_mul])
      have hT' (i : ι) : y ∉ (T i).image (1 / 2 * (T i).radius) :=
        hT i (by linarith [(T i).radius_pos])
      exact ⟨hsy, hΩ ▸ ⟨fun i => ⟨fun _ => hT i (by linarith [hrT i]), fun _ _ => hT' i,
        fun _ _ => hT' i⟩, fun h1 => hy (interior_subset h1)⟩,
          hwv t y (fun h1 => hy (interior_subset (h.subset_interior h1))) hsy⟩
    obtain ⟨δ₁, ρ₁, hδ₁, h2⟩ := hS.exists_pathMean_antilinearTerm_le hσ hf hκ hμ hm₀ hμm hμσ hc
      (C := √(κ / 2) * C₀ ^ 2) (θ := fun _ y => θ y * χ y) (by positivity) (fun ρ t y hρ => by
        have hr : 0 ≤ ρ * ‖σ t y‖ := by positivity
        rw [betaPart_vortexSpinor hn1 hS.isNormalSection.imQ_mul hS.isNormalSection.imQ_mul_spinor,
          norm_smul, mul_assoc √(κ / 2), Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _)
            (hC₀.one_sub_mul_exp_neg_nonneg hr))]
        gcongr
        exact hC₀.one_sub_mul_exp_neg_le_const hr)
      (isSteady_geometryTerm hu hu0 h.isSteady_field (-1)).toHasBoundedDerivs
      (hasBoundedDerivs_const he (hθ.mul hχ)) (fun t y h0 => (hθχ t y h0).2.1)
      (fun p hp hp0 h0 => hBc p hp hp0 (left_ne_zero_of_mul h0) (hθχ p.1 p.2 h0).1) hε
    refine ⟨δ₁, ρ₁, hδ₁, fun ρ A φ U hρ hA hU => ?_⟩
    have hA := hst _ _ _ _ hA
    have h3 := h2 ρ δ₁ A φ U hρ le_rfl hA.contMDiff_form hA.contMDiff_spinor
      (fun p hp => hA.norm_sub_le p (hΩ ▸ hp).1 (hΩ ▸ hp).2) hU
    refine (congrArg (pathMean e) (funext₂ fun t y => ?_)).trans_le h3
    by_cases h0 : θ y * χ y = 0
    · rw [h0, zero_smul, zero_smul]
    · refine congrArg ((θ y * χ y) • ·) (antilinearTerm_congr ?_)
      filter_upwards [((isOpen_ne_fun (hθ.continuous.mul hχ.continuous) continuous_const).preimage
        continuous_snd).mem_nhds h0] with p hp
      exact (hθχ p.1 p.2 hp).2.2
  · have hs0 (y : Y) (h0 : (1 - θ y) * χ y ≠ 0) : s y ≠ 0 := fun h2 =>
      h0 (by rw [hχs y h2, mul_zero])
    obtain ⟨C, ρ₁, h1⟩ := h1
    obtain ⟨δ₂, ρ₂, hδ₂, h2⟩ := h.exists_abs_integral_unit_le hu hu0 hf hκ hL hr hrT hΩ hS hσ hσσ₀
      hw.contMDiff (θ := fun y => (1 - θ y) * χ y) ((contMDiff_const.sub hθ).mul hχ)
      (fun t y hy h0 => hwv t y hy (hs0 y h0)) (fun y hy h0 => hsN y hy (hs0 y h0))
      (fun p hp h0 hp0 => hB p hp hp0 (fun h2 => h0 (by rw [h2, sub_self, zero_mul])) (hs0 _ h0))
      ⟨C, ρ₁, fun ρ δ ε ε' M A φ U hρ _ hδ hA hU t y h0 =>
        h1 ρ δ ε ε' M A φ U hρ hδ hA hU t y (hs0 y h0)⟩ hε
    exact ⟨δ₂, ρ₂, hδ₂, fun ρ A φ U X hρ hA hU hX =>
      h2 ρ δ₂ _ _ _ A φ U X hρ hδ₂.le le_rfl (hst _ _ _ _ hA) hU hX⟩

end SeibergWitten.VortexEnd
