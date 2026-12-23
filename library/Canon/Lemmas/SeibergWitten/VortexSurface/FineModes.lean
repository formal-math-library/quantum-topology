/-
Products of variations of vortices with a coupling that ends slowly.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.FineCoupling
import Canon.Lemmas.SeibergWitten.VortexSurface.WeightedModes

/-!
# Fine couplings with vortices

A field over a cylinder is coupled with a function on a wide strip. The strength of the coupling
changes slowly, and functions on the strip are small where it ends. Then the product of the operator
of the field with the variation of the function is nearly the product of the field with the operator
of the function, in terms of the variations themselves.

## Main definitions

* `SeibergWitten.VortexSurface.TendstoVortices`: connections and spinors near the vortices.
* `SeibergWitten.VortexSurface.IsComodeFunction`: fields as functions on the plane.

## Main result

* `SeibergWitten.VortexSurface.IsStripLift.eventually_abs_integral_sub_le`
-/

open FloerAnalysis Filter Manifold MeasureTheory SeibergWitten.DiscSurface SeibergWitten.LargeField
open SeibergWitten.VortexLine Set
open Complex (I)
open FurtherProofs.MonopoleKnot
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
  {m c : Fin d → ℝ × ℝ →ᵇ ℝ} {K₁ α β : ℝ} {θ : ℂ → ℝ} {X : Type*} {𝓕 : Filter X} {ρ : X → ℝ}
  {A₀ φ : X → ℝ → Y → ℍ[ℝ]}

/-- Connections and spinors come near the vortices along a curve, while their scale tends to
infinity. -/
structure TendstoVortices (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (v : ℝ → Y → Fin 3 → ℝ) (Ω : Set (ℝ × Y))
    (σ P B : ℝ → Y → ℍ[ℝ]) (κ : ℝ) (f : ℂ → ℝ) (μ : ℝ → Y → ℝ) (𝓕 : Filter X) (ρ : X → ℝ)
    (A φ : X → ℝ → Y → ℍ[ℝ]) : Prop where
  tendsto : Tendsto ρ 𝓕 atTop
  contMDiff : ∀ᶠ x in 𝓕,
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A x p.1 p.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ x p.1 p.2
  norm_sub_le (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ x in 𝓕, ∀ p ∈ Ω,
    ‖A x p.1 p.2 - (vortexForm he u v f (ρ x) P σ p.1 p.2 + strengthForm e v μ p.1 p.2)‖ ≤ δ ∧
      ‖φ x p.1 p.2 - √(μ p.1 p.2) • vortexSpinor κ f (ρ x) σ B p.1 p.2‖ ≤ δ

/-- The function `y` on the plane gives the products of the field `V` with the variations of the
second type, for functions with supports in the sets `W i`. -/
structure IsComodeFunction (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (κ : ℝ) (f : ℂ → ℝ) (σ : ℝ → Y → ℍ[ℝ]) (r : ℝ)
    (foot : ℝ × Y → ℝ × Y) (π : ℝ × Y → ℂ) (L' : ℝ × Y → EuclideanSpace ℂ (Fin d) →L[ℝ] ℍ[ℝ])
    (W : Fin d → Set ℂ) (ρ : ℝ) (V : ℝ → Y → SpinorPair) (y : ℂ → EuclideanSpace ℂ (Fin d)) :
    Prop where
  memLp : MemLp y 2
  integral_eq (b : ℂ → EuclideanSpace ℂ (Fin d)) (hb : b ∈ componentTests W) :
    ∫ p : ℝ × Y, ⟪V p.1 p.2, stripComode he u κ f σ r foot π L' ρ b p.1 p.2⟫
      ∂(volume.prod (frameVolume e)) = ∫ z, ⟪y z, b z⟫

/-- The sum of the zones, in terms of numbers. -/
private theorem abs_sub_le_of_zones {t X Y T z x₀ x₁ x₂ U n k f y a D g o o' l v v₀ r ε γ γ' : ℝ}
    (ht : t ∈ Icc 0 1) (h1 : |X - Y - T| ≤ z + U * (o / 8 + o') + γ' * v * g)
    (h2 : z ≤ t * x₀ * (U * k) + t * x₁ * (U * f) + x₂ * (y * a))
    (h3 : |T| ≤ (ε * v₀ + γ' * v) * g) (h4 : x₂ * y * r ≤ (l + U) / 16 + γ' * v)
    (h5 : x₀ * k ≤ n / 16) (h6 : x₁ * f ≤ n / 16 + ε * g) (h7 : o' ≤ ε * g)
    (h8 : a ≤ r * (D + ε * g)) (h9 : o ≤ D + ε * g) (hD : D ≤ g) (hD0 : 0 ≤ D) (hU : 0 ≤ U)
    (hy : 0 ≤ y) (hv : 0 ≤ v) (hv₀ : 0 ≤ v₀) (hl : 0 ≤ l) (hx : 0 ≤ x₂) (hε : 0 ≤ ε)
    (hγ' : 0 ≤ γ') (hγ : γ' * (3 + ε) ≤ γ) :
    |X - Y| ≤ U * D / 4 + t / 8 * (U * n) + l * D / 8 + 3 * ε * ((v₀ + U + l) * g) +
      γ * (v * g) := by
  have hg := hD0.trans hD
  have e0 : |X - Y| ≤ |X - Y - T| + |T| := by simpa using abs_add_le (X - Y - T) T
  have e1 := mul_le_mul_of_nonneg_left h5 (mul_nonneg ht.1 hU)
  have e2 := mul_le_mul_of_nonneg_left h6 (mul_nonneg ht.1 hU)
  have e3 := mul_le_mul_of_nonneg_right ht.2 (by positivity : 0 ≤ U * (ε * g))
  have e4 := mul_le_mul_of_nonneg_left h8 (mul_nonneg hx hy)
  have e5 := mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ D + ε * g)
  have e6 := mul_le_mul_of_nonneg_left hD (mul_nonneg hγ' hv)
  have e7 := mul_le_mul_of_nonneg_left h9 hU
  have e8 := mul_le_mul_of_nonneg_left h7 hU
  have e9 := mul_le_mul_of_nonneg_right hγ (mul_nonneg hv hg)
  have e10 : 0 ≤ U * D := by positivity
  have e11 : 0 ≤ l * D := by positivity
  have e12 : 0 ≤ U * (ε * g) := by positivity
  have e13 : 0 ≤ l * (ε * g) := by positivity
  have e14 : 0 ≤ v₀ * (ε * g) := by positivity
  linarith

/-- **Products with a coupling that ends slowly.** The bounds are given for the pages, for the
places where the strength falls, for the end of the coupling and for the points where it is cut
off. -/
theorem IsStripLift.eventually_abs_integral_sub_le
    (h : IsStripLift he u v Ω σ P B r foot K W π L L' (fun _ => (-I) • .id ℝ _) A C)
    (hS : IsCurveSetting he u v Ω σ P B r foot R)
    (hΩ : ∀ p q : ℝ × Y, ‖σ p.1 p.2‖ < r → ‖σ q.1 q.2‖ < r → foot p = foot q → p ∈ Ω → q ∈ Ω)
    (hσ : IsTransverseSection he u v σ) (hf : IsProfile κ f) (hκ : 0 < κ)
    (hμ : HasBoundedDerivs e μ) (hm : 0 < m₀) (hμm : ∀ t y, m₀ ≤ μ t y)
    (hμσ : ∃ M, ∀ p ∈ Ω, |μ p.1 p.2 - 1| ≤ M * ‖σ p.1 p.2‖ ^ 2)
    (hw : HasBoundedDerivs e w) (hwΩ : ∀ t y, 0 < w t y → (t, y) ∈ Ω)
    (hW : ∀ i t y, σ t y = 0 → π (t, y) ∈ W i → 5 ≤ w t y)
    (hn : IsNearWide S m c K₁ W A C) (hK₁ : 0 ≤ K₁) {Q : StripStrength d} {t : ℝ}
    (ht : t ∈ Icc 0 1) (hk : IsStripWeight W α β θ (Q.strength t))
    (hθ : ∀ z : ℂ, z.re ∉ Icc Q.collar (1 - Q.collar) → θ z = 1) {r₁ ε : ℝ} (hε : 0 < ε)
    (hQ : IsFineCoupling S m c α β θ Q K₁ r₁ ε)
    (h𝓕 : TendstoVortices he u v Ω σ P B κ f μ 𝓕 ρ A₀ φ)
    (hpage : ∀ᶠ x in 𝓕, ∀ b ∈ componentTests W, StripStrength.zoneBound * planeMean b ≤
      Q.collar * Q.page / 16 * pathMean e (stripMode he u v κ f σ r foot π L (ρ x) b))
    (hfall : ∀ γ > 0, ∀ᶠ x in 𝓕, ∀ b ∈ componentTests W,
      StripStrength.zoneBound *
        planeMean (cutComponents (fun i z => (Q.fallZone i).indicator 1 z.re) b) ≤
      Q.fall * Q.ray / 16 * pathMean e (stripMode he u v κ f σ r foot π L (ρ x) b) +
        γ * planeMean b) {v₀ l : X → (ℝ → Y → SpinorPair) → ℝ} (hl : ∀ x V, 0 ≤ l x V)
    (hv₀ : ∀ x V, 0 ≤ v₀ x V)
    (hslow : ∀ γ > 0, ∀ᶠ x in 𝓕, ∀ V y, IsTestField univ V →
      IsComodeFunction he u κ f σ r foot π L' W (ρ x) V y →
      StripStrength.zoneBound / Q.slow * Q.endStrength t *
        planeMean (cutComponents (fun i z => (Q.slowZone i).indicator 1 z.re) y) * r₁ ≤
      (l x V + planeMean (cutComponents (stripWeight θ (Q.strength t)) y)) / 16 +
        γ * (pathMean e V + pathMean e (pathHessian he u (-1) (A₀ x) (φ x) V)))
    (hcut : ∀ γ > 0, ∀ᶠ x in 𝓕, ∀ V y a, IsTestField univ V →
      IsComodeFunction he u κ f σ r foot π L' W (ρ x) V y → IsStripTest α β a →
      |∫ z, ⟪y z, fderiv ℝ θ z I • cutComponents (fun i z => Q.strength t i z.re) a z -
          I • fderiv ℝ θ z 1 • cutComponents (fun i z => Q.strength t i z.re) a z⟫| ≤
        (ε * v₀ x V + γ * pathMean e V) * graphMean S m c α β a) {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ x in 𝓕, ∀ V y a, IsTestField univ V →
      IsComodeFunction he u κ f σ r foot π L' W (ρ x) V y → IsStripTest α β a →
      let k := stripWeight θ (Q.strength t)
      let N := stripMode he u v κ f σ r foot π L (ρ x) (cutComponents k a)
      let D := stripMean (Icc α β) (wideOperator S m c a)
      |(∫ p : ℝ × Y, ⟪pathHessian he u (-1) (A₀ x) (φ x) V p.1 p.2, N p.1 p.2⟫
            ∂(volume.prod (frameVolume e))) -
          ∫ z, ⟪cutComponents k y z, wideOperator S m c a z⟫| ≤
        planeMean (cutComponents k y) * D / 4 +
          t / 8 * (planeMean (cutComponents k y) * pathMean e N) + l x V * D / 8 +
          3 * ε * ((v₀ x V + planeMean (cutComponents k y) + l x V) * graphMean S m c α β a) +
          γ * ((pathMean e V + pathMean e (pathHessian he u (-1) (A₀ x) (φ x) V)) *
            graphMean S m c α β a) := by
  obtain ⟨hC, hzone⟩ := StripStrength.exists_zones.choose_spec
  change 0 ≤ StripStrength.zoneBound at hC
  obtain ⟨p, q, b, hpm, hpb, hpq, hzone⟩ := hzone Q ht hk hθ
  obtain ⟨C₁, hC₁⟩ := hQ.exists_fderiv_le
  obtain ⟨C₀, hC₀, hka⟩ := hn.exists_planeMean_le hK₁ hk
  have hfa := Q.fall_pos
  have hra := Q.ray_pos
  have hco := Q.collar_pos
  have hpa := Q.page_pos
  obtain ⟨γ', hγ', hγγ⟩ : ∃ γ' > 0, γ' * (3 + ε) ≤ γ :=
    ⟨γ / (3 + ε), by positivity, (div_mul_cancel₀ _ (by positivity)).le⟩
  obtain ⟨γ₁, hγ₁, hγ₁ε⟩ : ∃ γ₁ > 0, γ₁ * C₀ ≤ ε * (Q.fall * Q.ray) := by
    refine ⟨ε * (Q.fall * Q.ray) / (C₀ + 1), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have : 0 ≤ ε * (Q.fall * Q.ray) := by positivity
    linarith
  obtain ⟨δ, ρ₀, hδ, H⟩ := h.exists_abs_integral_sub_le_of_weight hS hΩ hσ hf hκ hμ hm hμm hμσ hw
    hwΩ hW hn hK₁ hk (fun j i => (hpm j i).1) (fun j i => (hpm j i).2) (fun j i z => (hpb j i z).1)
    (fun j i z => (hpb j i z).2) hpq hC₁ hγ'
  filter_upwards [h𝓕.tendsto.eventually_ge_atTop ρ₀, h𝓕.contMDiff, h𝓕.norm_sub_le δ hδ, hpage,
    hfall γ₁ hγ₁, hslow γ' hγ', hcut γ' hγ'] with x hρ hA hAφ hpage hfall hslow hcut V y a hV hy ha
  intro k N D
  obtain ⟨n, hn'⟩ : ∃ n, n = pathMean e N := ⟨_, rfl⟩
  rw [← hn']
  have hb := hk.cutComponents_mem ha
  have h1 := H (ρ x) (A₀ x) (φ x) V hρ hA.1 hA.2 hAφ hV y a hy.memLp hy.integral_eq ha
  have h2 := hzone y a
  have h3 := hcut V y a hV hy ha
  have h4 := hslow V y hV hy
  have h5 := hpage _ hb
  have h6 := hfall _ hb
  change _ ≤ _ * pathMean e N at h5
  change _ ≤ _ * pathMean e N + _ at h6
  rw [← hn'] at h5 h6
  have h7 := (hka a ha).1
  have h8 := hQ.edge_le a ha
  have h9 := hQ.slow_le a ha
  have h10 := hQ.fderiv_le a ha
  have h11 : cutComponents (fun i z => (Q.fallZone i).indicator 1 z.re) (cutComponents k a) =
      cutComponents (fun i z => (Q.fallZone i).indicator 1 z.re * k i z) a :=
    funext fun z => PiLp.ext fun i => smul_smul _ _ _
  rw [h11] at h6
  have hD : D ≤ graphMean S m c α β a := le_add_of_nonneg_left (stripMean_nonneg _ _)
  have hD0 : 0 ≤ D := stripMean_nonneg _ _
  have ha0 : stripMean (Icc α β) a ≤ graphMean S m c α β a :=
    le_add_of_nonneg_right (stripMean_nonneg _ _)
  have hU := planeMean_nonneg (cutComponents k y)
  have hsy := planeMean_nonneg (cutComponents (fun i z => (Q.slowZone i).indicator 1 z.re) y)
  have hV0 := pathMean_nonneg (e := e) V
  have hL0 := pathMean_nonneg (e := e) (pathHessian he u (-1) (A₀ x) (φ x) V)
  have hG0 := hD0.trans hD
  have hl0 := hl x V
  have hv0 := hv₀ x V
  have hsl := Q.slow_pos
  have hE := Q.page_pos.le.trans (Q.endStrength_mem ht).1
  change planeMean (cutComponents k a) ≤ C₀ * stripMean (Icc α β) a at h7
  change |_ - (∫ z, ⟪cutComponents k y z, wideOperator S m c a z⟫) - _| ≤
    ∑ j, planeMean (cutComponents (p j) y) * planeMean (cutComponents (q j) a) +
      planeMean (cutComponents k y) *
        (stripMean (Icc α β \ Icc 0 1) (fun z => fderiv ℝ a z I) / 8 +
          K₁ * stripMean (Icc α β \ Icc 0 1) a) +
      γ' * (pathMean e V + pathMean e (pathHessian he u (-1) (A₀ x) (φ x) V)) *
        graphMean S m c α β a at h1
  have hco' : StripStrength.zoneBound / (Q.collar * Q.page) * planeMean (cutComponents k a) ≤
      n / 16 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  have hfa' : StripStrength.zoneBound / (Q.fall * Q.ray) *
      planeMean (cutComponents (fun i z => (Q.fallZone i).indicator 1 z.re * k i z) a) ≤
        n / 16 + ε * graphMean S m c α β a := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have g1 := mul_le_mul_of_nonneg_left (h7.trans (mul_le_mul_of_nonneg_left ha0 hC₀)) hγ₁.le
    have g2 := mul_le_mul_of_nonneg_right hγ₁ε hG0
    linarith
  refine abs_sub_le_of_zones ht h1 h2 (h3.trans (mul_le_mul_of_nonneg_right (add_le_add_right
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hL0) hγ'.le) _) hG0)) h4 hco' hfa' h8 h9 h10
      hD hD0 hU hsy (add_nonneg hV0 hL0) hv0 hl0 (by positivity) hε.le hγ'.le hγγ

end SeibergWitten.VortexSurface
