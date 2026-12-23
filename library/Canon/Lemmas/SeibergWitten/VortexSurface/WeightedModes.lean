/-
Products of variations of vortices with weights on a wide strip.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.StripWeights
import Canon.Lemmas.SeibergWitten.VortexSurface.StripProducts

/-!
# Products with weights on a wide strip

A field over a cylinder is coupled with a function on a wide strip by a weight, which is constant on
the pages and vanishes where the coupling ends. The product of the operator of the field with the
variation of the weighted function is nearly the product of the weighted function of the field with
the operator of the function.

## Main result

* `SeibergWitten.VortexSurface.IsStripLift.exists_abs_integral_sub_le_of_weight`
-/

open FloerAnalysis Manifold MeasureTheory SeibergWitten.DiscSurface Set SeibergWitten.LargeField
open Complex (I)
open FurtherProofs.MonopoleKnot SeibergWitten.VortexLine
open scoped BoundedContinuousFunction ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {r κ m₀ K : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
  {f : ℂ → ℝ} {μ w : ℝ → Y → ℝ} {d : ℕ} {W : Fin d → Set ℂ} {π : ℝ × Y → ℂ}
  {L L' : ℝ × Y → EuclideanSpace ℂ (Fin d) →L[ℝ] ℍ[ℝ]}
  {A C : ℂ → EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}
  {S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}
  {m c : Fin d → ℝ × ℝ →ᵇ ℝ} {K₁ : ℝ} {θ : ℂ → ℝ} {l : Fin d → ℝ → ℝ}

/-- **The products with weights**, up to the products `p j`, `q j` that bound the derivative of the
weight, to the walls, and to a small multiple of the sizes. The function `x` gives the products of
the field with the variations of the second type. -/
theorem IsStripLift.exists_abs_integral_sub_le_of_weight
    (h : IsStripLift he u v Ω σ P B r foot K W π L L' (fun _ => (-I) • .id ℝ _) A C)
    (hS : IsCurveSetting he u v Ω σ P B r foot R)
    (hΩ : ∀ p q : ℝ × Y, ‖σ p.1 p.2‖ < r → ‖σ q.1 q.2‖ < r → foot p = foot q → p ∈ Ω → q ∈ Ω)
    (hσ : IsTransverseSection he u v σ) (hf : IsProfile κ f) (hκ : 0 < κ)
    (hμ : HasBoundedDerivs e μ) (hm : 0 < m₀) (hμm : ∀ t y, m₀ ≤ μ t y)
    (hμσ : ∃ M, ∀ p ∈ Ω, |μ p.1 p.2 - 1| ≤ M * ‖σ p.1 p.2‖ ^ 2)
    (hw : HasBoundedDerivs e w) (hwΩ : ∀ t y, 0 < w t y → (t, y) ∈ Ω)
    (hW : ∀ i t y, σ t y = 0 → π (t, y) ∈ W i → 5 ≤ w t y)
    (hn : IsNearWide S m c K₁ W A C) (hK₁ : 0 ≤ K₁) {α β : ℝ} (hk : IsStripWeight W α β θ l)
    {τ : Type*} [Fintype τ] {b : ℝ}
    {p q : τ → Fin d → ℂ → ℝ} (hp : ∀ j i, Measurable (p j i)) (hq : ∀ j i, Measurable (q j i))
    (hpb : ∀ j i z, |p j i z| ≤ b) (hqb : ∀ j i z, |q j i z| ≤ b)
    (hpq : ∀ i z, |θ z * deriv (l i) z.re| ≤ ∑ j, |p j i z * q j i z|) {C₁ : ℝ}
    (hT : ∀ a : ℂ → EuclideanSpace ℂ (Fin d), IsStripTest α β a →
      planeMean ({z : ℂ | z.re ∈ Icc α β}.indicator fun z => fderiv ℝ a z I) ≤
        C₁ * (planeMean ({z : ℂ | z.re ∈ Icc α β}.indicator a) +
          planeMean ({z : ℂ | z.re ∈ Icc α β}.indicator (wideOperator S m c a)))) {γ : ℝ}
    (hγ : 0 < γ) :
    ∃ δ ρ₀ : ℝ, 0 < δ ∧ ∀ (ρ : ℝ) (A₀ φ : ℝ → Y → ℍ[ℝ]) (V : ℝ → Y → SpinorPair), ρ₀ ≤ ρ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A₀ p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      (∀ p ∈ Ω,
        ‖A₀ p.1 p.2 - (vortexForm he u v f ρ P σ p.1 p.2 + strengthForm e v μ p.1 p.2)‖ ≤ δ ∧
          ‖φ p.1 p.2 - √(μ p.1 p.2) • vortexSpinor κ f ρ σ B p.1 p.2‖ ≤ δ) → IsTestField univ V →
      ∀ (x a : ℂ → EuclideanSpace ℂ (Fin d)), MemLp x 2 → (∀ b ∈ componentTests W,
        ∫ p : ℝ × Y, ⟪V p.1 p.2, stripComode he u κ f σ r foot π L' ρ b p.1 p.2⟫
          ∂(volume.prod (frameVolume e)) = ∫ z, ⟪x z, b z⟫) → IsStripTest α β a →
        |(∫ p : ℝ × Y, ⟪pathHessian he u (-1) A₀ φ V p.1 p.2,
              stripMode he u v κ f σ r foot π L ρ (cutComponents (stripWeight θ l) a) p.1 p.2⟫
                ∂(volume.prod (frameVolume e))) -
            (∫ z, ⟪cutComponents (stripWeight θ l) x z, wideOperator S m c a z⟫) -
            ∫ z, ⟪x z, fderiv ℝ θ z I • cutComponents (fun i z => l i z.re) a z -
              I • fderiv ℝ θ z 1 • cutComponents (fun i z => l i z.re) a z⟫| ≤
          ∑ j, planeMean (cutComponents (p j) x) * planeMean (cutComponents (q j) a) +
          planeMean (cutComponents (stripWeight θ l) x) *
            (planeMean ({z : ℂ | z.re ∈ Icc α β \ Icc 0 1}.indicator fun z => fderiv ℝ a z I) / 8 +
              K₁ * planeMean ({z : ℂ | z.re ∈ Icc α β \ Icc 0 1}.indicator a)) +
          γ * (pathMean e V + pathMean e (pathHessian he u (-1) A₀ φ V)) *
            (planeMean ({z : ℂ | z.re ∈ Icc α β}.indicator a) +
              planeMean ({z : ℂ | z.re ∈ Icc α β}.indicator (wideOperator S m c a))) := by
  obtain ⟨M, hM, h1⟩ := h.exists_abs_integral_sub_le hS hΩ hσ hf hκ hμ hm hμm hμσ hw hwΩ hW
    fun a ha => hn.mem_componentTests a ha
  obtain ⟨C₀, hC₀, h2⟩ := hn.exists_planeMean_le hK₁ hk
  have hC₁ : C₁ ≤ |C₁| := le_abs_self _
  obtain ⟨C₂, hC₂⟩ : ∃ C₂, C₂ = C₀ * (2 + |C₁|) + 1 := ⟨_, rfl⟩
  have hC₂0 : 0 < C₂ := hC₂ ▸ by positivity
  obtain ⟨δ, hδ, hδ1, hδ2⟩ : ∃ δ > 0, M * δ ≤ 1 ∧ M * δ * C₂ ≤ γ / 2 := by
    refine ⟨min (1 / M) (γ / 2 / (M * C₂)), by positivity, ?_, ?_⟩
    · exact (le_div_iff₀' hM).1 (min_le_left _ _)
    · rw [mul_right_comm]
      exact (le_div_iff₀' (by positivity)).1 (min_le_right _ _)
  obtain ⟨C', ρ₀, h1⟩ := h1 δ hδ hδ1
  refine ⟨δ, max ρ₀ (max 1 (|C'| * C₂ / (γ / 2))), hδ, fun ρ A₀ φ V hρ hA hφ hAφ hV x a hx hxV ha
    => ?_⟩
  have haW := hk.cutComponents_mem ha
  obtain ⟨hρ₀, hρ'⟩ := max_le_iff.1 hρ
  obtain ⟨hρ1, hρ'⟩ := max_le_iff.1 hρ'
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  have h3 := h1 ρ A₀ φ V _ hρ₀ hA hφ hAφ hV haW
  rw [hxV _ (hn.mem_componentTests _ haW)] at h3
  have h4 := hn.abs_integral_sub_le hK₁ hk ha hp hq hpb hqb hpq hx
  obtain ⟨h5, h6⟩ := h2 a ha
  have h7 := hT a ha
  have hka := memLp_of_mem_componentTests haW
  have hDka := memLp_of_mem_componentTests (hn.mem_componentTests _ haW)
  have h0 (f : ℂ → EuclideanSpace ℂ (Fin d)) := planeMean_nonneg f
  have h8 : √(∫ z, (‖cutComponents (stripWeight θ l) a z‖ ^ 2 +
      ‖planeOperator (fun _ => (-I) • .id ℝ _) A C (cutComponents (stripWeight θ l) a) z‖ ^ 2)) ≤
      C₂ * (planeMean ({z : ℂ | z.re ∈ Icc α β}.indicator a) +
        planeMean ({z : ℂ | z.re ∈ Icc α β}.indicator (wideOperator S m c a))) := by
    rw [integral_add (hka.integrable_norm_pow two_ne_zero) (hDka.integrable_norm_pow two_ne_zero)]
    have h9 (f : ℂ → EuclideanSpace ℂ (Fin d)) : ∫ z, ‖f z‖ ^ 2 = planeMean f ^ 2 :=
      (Real.sq_sqrt (integral_nonneg fun z => sq_nonneg _)).symm
    rw [h9, h9]
    refine (Real.sqrt_le_iff.2 ⟨add_nonneg (h0 _) (h0 _), ?_⟩).trans ((add_le_add h5 h6).trans ?_)
    · nlinarith [mul_nonneg (h0 (cutComponents (stripWeight θ l) a))
        (h0 (planeOperator (fun _ => (-I) • .id ℝ _) A C (cutComponents (stripWeight θ l) a)))]
    · have g1 := h0 ({z : ℂ | z.re ∈ Icc α β}.indicator a)
      have g2 := h0 ({z : ℂ | z.re ∈ Icc α β}.indicator (wideOperator S m c a))
      have g3 := mul_le_mul_of_nonneg_left (h7.trans (mul_le_mul_of_nonneg_right hC₁
        (add_nonneg g1 g2))) hC₀
      have g4 := mul_nonneg hC₀ g2
      rw [hC₂]
      linarith
  have h9 : (M * δ + |C'| / ρ) * C₂ ≤ γ := by
    have g1 : |C'| / ρ * C₂ ≤ γ / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hρ0]
      exact (div_le_iff₀' (by positivity)).1 hρ'
    linarith
  have h10 : 0 ≤ pathMean e V + pathMean e (pathHessian he u (-1) A₀ φ V) :=
    add_nonneg (pathMean_nonneg _) (pathMean_nonneg _)
  have h11 : (M * δ + C' / ρ) * (pathMean e V + pathMean e (pathHessian he u (-1) A₀ φ V)) *
      √(∫ z, (‖cutComponents (stripWeight θ l) a z‖ ^ 2 +
        ‖planeOperator (fun _ => (-I) • .id ℝ _) A C (cutComponents (stripWeight θ l) a) z‖ ^ 2)) ≤
      γ * (pathMean e V + pathMean e (pathHessian he u (-1) A₀ φ V)) *
        (planeMean ({z : ℂ | z.re ∈ Icc α β}.indicator a) +
          planeMean ({z : ℂ | z.re ∈ Icc α β}.indicator (wideOperator S m c a))) := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_right (add_le_add_right (div_le_div_of_nonneg_right
      (le_abs_self C') hρ0.le) _) h10) h8 (Real.sqrt_nonneg _) (by positivity)).trans ?_
    have g1 := mul_le_mul_of_nonneg_right h9 (mul_nonneg h10 (add_nonneg
      (h0 ({z : ℂ | z.re ∈ Icc α β}.indicator a))
        (h0 ({z : ℂ | z.re ∈ Icc α β}.indicator (wideOperator S m c a)))))
    linarith
  rw [abs_le] at h3 h4 ⊢
  constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]

end SeibergWitten.VortexSurface
