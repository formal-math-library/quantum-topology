/-
Solutions of the Seiberg-Witten equations near an approximate solution are unique.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.SmallSolution
import Canon.Lemmas.SeibergWitten.VortexSurface.SupGauge
import Canon.Lemmas.SeibergWitten.VortexSurface.UniqueSolution

/-!
# Solutions near an approximate solution are unique

Let the linearised Seiberg-Witten equations at an approximate solution on the product of the line
with a closed three-manifold satisfy uniform estimates, and let the products of small variations be
small. If two solutions are near the approximate one, at a distance that is small in comparison with
its size, and if they have the same time, then they are gauge equivalent.

## Main results

* `SeibergWitten.VortexSurface.exists_gaugeField_eq_of_hasSmallSquares`: two solutions in a given
  gauge.
* `SeibergWitten.VortexSurface.exists_gaugeField_eq_of_near`: two solutions near an approximate one
  whose time is the integral of `b |φ|²`.
-/

open Complex Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

omit [T2Space Y] in
/-- Functions that are bounded on an interval. -/
theorem windowMean_le_mul (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    {E : Type*} [NormedAddCommGroup E] {f : ℝ → Y → E} {s c : ℝ} (hc : 0 ≤ c)
    (h : ∀ t ∈ Set.Icc s (s + 1), ∀ y, ‖f t y‖ ≤ c) :
    windowMean e f s ≤ c * √((frameVolume e).real Set.univ) := by
  have := isFiniteMeasure_frameVolume he
  have h1 : (volume.prod (frameVolume e)) (Set.Icc s (s + 1) ×ˢ Set.univ) < ⊤ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)
  have h2 := norm_setIntegral_le_of_norm_le_const (μ := volume.prod (frameVolume e)) (C := c ^ 2)
    (f := fun p : ℝ × Y => ‖f p.1 p.2‖ ^ 2) h1 fun p hp => by
      rw [norm_pow, norm_norm]
      exact pow_le_pow_left₀ (norm_nonneg _) (h p.1 hp.1 p.2) 2
  have h3 : (volume.prod (frameVolume e)).real (Set.Icc s (s + 1) ×ˢ Set.univ) =
      (frameVolume e).real Set.univ := by
    rw [measureReal_prod_prod]
    simp
  rw [h3] at h2
  refine Real.sqrt_le_iff.2 ⟨by positivity, ((le_abs_self _).trans h2).trans_eq ?_⟩
  rw [mul_pow, Real.sq_sqrt measureReal_nonneg]

omit [T2Space Y] [CompactSpace Y] in
/-- Small squares with a larger power. -/
theorem HasSmallSquares.mono {v n : ℝ → Y → Fin 3 → ℝ} {K τ τ' ρ : ℝ} {χ Λ : ℝ → Y → ℝ}
    {A φ : ℝ → Y → ℍ[ℝ]} (h : HasSmallSquares he u v n K τ ρ χ Λ A φ) (hτ : τ ≤ τ') (hρ : 1 ≤ ρ) :
    HasSmallSquares he u v n K τ' ρ χ Λ A φ := fun b V δ R hb hbc hV hδ hKδ hVδ h1 h2 h3 => by
  obtain ⟨h4, h5, h6⟩ := h b V δ R hb hbc hV hδ hKδ hVδ h1 h2 h3
  have hR : 0 ≤ R := (Real.sqrt_nonneg _).trans h1
  have h7 {a b : ℝ} (h : a ≤ b) : ρ ^ a * R ≤ ρ ^ b * R :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hρ h) hR
  exact ⟨h4.trans (h7 (by linarith)), h5.trans (h7 hτ), h6⟩

include hu hu0

omit [T2Space Y] in
/-- **The equation for a variation** that leads to a solution, in a nearly orthogonal gauge. -/
theorem IsGaugeVariation.windowMean_le {A φ A' φ' : ℝ → Y → ℍ[ℝ]} {θ : ℝ → Y → ℝ}
    {V : ℝ → Y → SpinorPair} {w : ℝ → Y → Fin 3 → ℝ} {s c : ℝ}
    (h : IsGaugeVariation he u A φ A' φ' θ V) (hs : ∀ X ∈ ({A, φ, A', φ'} : Set (ℝ → Y → ℍ[ℝ])),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => X p.1 p.2)
    (h0 : ∀ t y, pathError he u w A' φ' t y = 0) (hc : 0 ≤ c)
    (hV : ∀ t ∈ Set.Icc s (s + 1), ∀ y, |(pathHessian he u 1 A φ V t y).fst.re| ≤ c) :
    windowMean e (fun t y => pathHessian he u 1 A φ V t y +
      pathQuadratic (direction he u y) (V t y) (V t y)) s ≤
        c * √((frameVolume e).real Set.univ) + windowMean e (pathError he u w A φ) s := by
  have hL := contMDiff_pathHessian (he := he) hu hu0 (hs A (by simp)) (hs φ (by simp))
    h.contMDiff_variation 1
  have hQ := continuous_add_pathQuadratic (he := he) hu hu0 (hs A (by simp)) (hs φ (by simp))
    h.contMDiff_variation
  obtain ⟨g, hg⟩ : ∃ g : ℝ → Y → SpinorPair, g = fun t y =>
    WithLp.toLp 2 (((pathHessian he u 1 A φ V t y).fst.re : ℍ[ℝ]), 0) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ → Y → SpinorPair, G = fun t y => pathHessian he u 1 A φ V t y +
    pathQuadratic (direction he u y) (V t y) (V t y) := ⟨_, rfl⟩
  have hGc : Continuous fun p : ℝ × Y => G p.1 p.2 := hG ▸ hQ
  have h1 (t : ℝ) (y : Y) : G t y = g t y - pathError he u w A φ t y := by
    rw [hG, hg]
    exact h.pathHessian_add_pathQuadratic hu hu0 (hs _ (by simp)) (hs _ (by simp))
      (hs _ (by simp)) (hs _ (by simp)) (h0 t y)
  have hgc : Continuous fun p : ℝ × Y => g p.1 p.2 := by
    rw [hg]
    exact (WithLp.prod_continuous_toLp 2 _ _).comp (.prodMk (Quaternion.continuous_coe.comp
      (Quaternion.continuous_re.comp ((WithLp.fstL 2 ℝ ℍ[ℝ] ℍ[ℝ]).continuous.comp
        hL.continuous))) continuous_const)
  have hE : Continuous fun p : ℝ × Y => pathError he u w A φ p.1 p.2 := by
    refine (hgc.sub hGc).congr fun p => ?_
    change g p.1 p.2 - G p.1 p.2 = _
    rw [h1, sub_sub_cancel]
  have h2 := windowMean_le_mul he (f := g) hc fun t ht y => by
    refine le_of_eq_of_le ?_ (hV t ht y)
    rw [hg, WithLp.norm_toLp_fst, Quaternion.norm_coe, Real.norm_eq_abs]
  have h3 := windowMean_le_add he hgc hE hGc zero_le_one zero_le_one (fun t y => by
    rw [h1, one_mul, one_mul]
    exact norm_sub_le _ _) s
  rw [← hG]
  linarith

/-- **Two solutions near the same pair are equal.** Let the pair `(A, φ)` nearly solve the equations
with the perturbation `w`. If on each interval the difference to two solutions is small in a nearly
orthogonal gauge, and nearly the same in the directions `W i` of the time, then the two solutions
are gauge equivalent at one time. -/
theorem exists_gaugeField_eq_of_hasSmallSquares (K : ℝ) : ∃ δ : ℝ, 0 < δ ∧ ∀ τ : ℝ, 0 < τ →
    768 * τ ≤ 1 → ∃ ρ₀ : ℝ, ∀ (v n w : ℝ → Y → Fin 3 → ℝ) (χ Λ : ℝ → Y → ℝ) (ρ : ℝ)
      (A φ A₁ φ₁ A₂ φ₂ : ℝ → Y → ℍ[ℝ]) {m : ℕ} (W : Fin m → ℝ → Y → SpinorPair), ρ₀ ≤ ρ →
      Continuous (fun p : ℝ × Y => v p.1 p.2) → (∀ t y, v t y ⬝ᵥ v t y = 1) →
      (∀ X ∈ ({A, φ, A₁, φ₁, A₂, φ₂} : Set (ℝ → Y → ℍ[ℝ])),
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => X p.1 p.2) →
      HasSmallSquares he u v n K τ ρ χ Λ A φ → IsUniformlyOnto he u v n τ ρ χ A φ →
      FixesTime he u K A φ W →
      (∀ s, windowMean e (pathError he u w A φ) s ≤ ρ ^ (τ - 1)) →
      (∀ t y, pathError he u w A₁ φ₁ t y = 0 ∧ pathError he u w A₂ φ₂ t y = 0) →
      (∀ R η : ℝ, ρ ≤ R → 0 < η → ∃ (θ₁ θ₂ : ℝ → Y → ℝ) (V₁ V₂ : ℝ → Y → SpinorPair),
        IsGaugeVariation he u A φ A₁ φ₁ θ₁ V₁ ∧ IsGaugeVariation he u A φ A₂ φ₂ θ₂ V₂ ∧
        (∀ X ∈ ({V₁, V₂} : Set (ℝ → Y → SpinorPair)), (∀ t y, ‖X t y‖ ≤ ρ ∧ ‖X t y‖ ≤ δ * Λ t y ∧
          (|t| ≤ R → |(pathHessian he u 1 A φ X t y).fst.re| ≤ η)) ∧
          ∀ i, |∫ p : ℝ × Y, ⟪W i p.1 p.2, X p.1 p.2⟫ ∂(volume.prod (frameVolume e))| ≤
            pathMean e (W i) * (δ * √(∫ p in Set.Icc (-K) K ×ˢ Set.univ, ‖X p.1 p.2‖ ^ 2
              ∂(volume.prod (frameVolume e))) + ρ ^ (τ - 1))) ∧
        ∀ i, |∫ p : ℝ × Y, ⟪W i p.1 p.2, V₁ p.1 p.2 - V₂ p.1 p.2⟫ ∂(volume.prod (frameVolume e))| ≤
          pathMean e (W i) * (δ * √(∫ p in Set.Icc (-K) K ×ˢ Set.univ, ‖V₁ p.1 p.2 - V₂ p.1 p.2‖ ^ 2
            ∂(volume.prod (frameVolume e))) + η)) →
      ∃ t, ∃ g ∈ gaugeGroup Y, gaugeField he u g (fun y => imPart (A₁ t y), φ₁ t) =
        (fun y => imPart (A₂ t y), φ₂ t) := by
  obtain ⟨δ₁, hδ₁, h1⟩ := exists_windowFour_le_of_hasSmallSquares (he := he) hu hu0 K
  obtain ⟨δ₂, hδ₂, h2⟩ := exists_gaugeField_eq_of_isSlowlySmall (he := he) hu hu0 K
  refine ⟨min δ₁ δ₂, by positivity, fun τ hτ hτ1 => ?_⟩
  set δ := min δ₁ δ₂ with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ δ₁ := min_le_left _ _
  have hδ2 : δ ≤ δ₂ := min_le_right _ _
  obtain ⟨ρ₁, h1⟩ := h1 (2 * τ) (6 * τ) (by positivity) (by linarith)
  obtain ⟨ρ₂, h2⟩ := h2 (6 * τ) (by positivity) (by linarith)
  obtain ⟨ρ₃, hρ₃⟩ := Filter.eventually_atTop.1 ((tendsto_rpow_atTop hτ).eventually_ge_atTop 2)
  refine ⟨max (max ρ₁ ρ₂) (max ρ₃ 1), fun v n w χ Λ ρ A φ A₁ φ₁ A₂ φ₂ m W hρ hv hv1 hs hq ho hW
    hE h0 hV => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨⟨hρ1, hρ2⟩, hρ3, hρ4⟩ := hρ
  have hρ0 : 0 < ρ := by linarith
  have hρ5 := hρ₃ ρ hρ3
  refine h2 v n w χ ρ A φ A₁ φ₁ A₂ φ₂ W hρ2 hv hv1 hs (ho.mono (by linarith) hρ4) hW h0
    fun R η hR hη => ?_
  set v₀ := √((frameVolume e).real Set.univ) with hv₀
  have hv0 : 0 ≤ v₀ := Real.sqrt_nonneg _
  have hρτ : 0 < ρ ^ (τ - 1) := by positivity
  have hρτ2 : 2 * ρ ^ (τ - 1) ≤ ρ ^ (2 * τ - 1) := by
    rw [show 2 * τ - 1 = τ + (τ - 1) by ring, Real.rpow_add hρ0]
    exact mul_le_mul_of_nonneg_right hρ5 hρτ.le
  have hη' : 0 < min η (ρ ^ (τ - 1) / (v₀ + 1)) := by positivity
  obtain ⟨θ₁, θ₂, V₁, V₂, h₁, h₂, h3, h4⟩ := hV (4 * R + 1) _ (by linarith) hη'
  have hv' : min η (ρ ^ (τ - 1) / (v₀ + 1)) * v₀ ≤ ρ ^ (τ - 1) :=
    (mul_le_mul (min_le_right _ _) (le_add_of_nonneg_right zero_le_one) hv0
      (by positivity)).trans_eq (div_mul_cancel₀ _ (by positivity))
  have h5 (X) (hX : X ∈ ({V₁, V₂} : Set (ℝ → Y → SpinorPair))) : ∃ (A' φ' : ℝ → Y → ℍ[ℝ])
      (θ : ℝ → Y → ℝ), IsGaugeVariation he u A φ A' φ' θ X ∧
        (∀ Z ∈ ({A, φ, A', φ'} : Set (ℝ → Y → ℍ[ℝ])),
          ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => Z p.1 p.2) ∧
        ∀ t y, pathError he u w A' φ' t y = 0 := by
    rcases hX with rfl | rfl
    · exact ⟨A₁, φ₁, θ₁, h₁, fun Z hZ => hs Z (by rcases hZ with rfl | rfl | rfl | rfl <;> simp),
        fun t y => (h0 t y).1⟩
    · exact ⟨A₂, φ₂, θ₂, h₂, fun Z hZ => hs Z (by rcases hZ with rfl | rfl | rfl | rfl <;> simp),
        fun t y => (h0 t y).2⟩
  have hδ4 (i : Fin m) {x : ℝ} (hx : 0 ≤ x) {δ' : ℝ} (h : δ ≤ δ') {a b : ℝ} (hab : a ≤ b) :
      pathMean e (W i) * (δ * x + a) ≤ pathMean e (W i) * (δ' * x + b) :=
    mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right h hx) hab) (pathMean_nonneg _)
  refine ⟨θ₁, θ₂, V₁, V₂, h₁, h₂, fun X hX => ?_, fun i => (h4 i).trans
    (hδ4 i (Real.sqrt_nonneg _) hδ2 (min_le_left _ _))⟩
  obtain ⟨hX1, hX2⟩ := h3 X hX
  obtain ⟨A', φ', θ, hXV, hXs, hX0⟩ := h5 X hX
  refine ⟨fun t y => ⟨(hX1 t y).1,
    fun ht => ((hX1 t y).2.2 (by linarith)).trans (min_le_left _ _)⟩, ?_⟩
  have h6 := h1 v n ρ (4 * R) χ Λ A φ W X hρ1 (by linarith) hv ho.continuous_plane
    ho.continuous_cutoff (hs _ (by simp)) (hs _ (by simp)) hXV.contMDiff_variation
    (hq.mono (by linarith) hρ4) hW (fun t y => ⟨(hX1 t y).2.1.trans (mul_le_mul_of_nonneg_right hδ1
      (nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (hX1 t y).2.1) hδ0)),
        (hX1 t y).1.trans (by nlinarith)⟩) (fun i => (hX2 i).trans
          (hδ4 i (Real.sqrt_nonneg _) hδ1 (by linarith)))
    fun s hs' => (hXV.windowMean_le hu hu0 hXs hX0 hη'.le fun t ht y => (hX1 t y).2.2 (by
      have h7 := abs_le.1 hs'
      exact abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)).trans (by linarith [hE s])
  exact fun s hs' => h6 s (by linarith)

/-- **Two solutions near an approximate one** `(A, φ)` that have the same time are gauge equivalent
at one time. The time is the integral of `b |φ|²`. -/
theorem exists_gaugeField_eq_of_near (K : ℝ) : ∃ ε : ℝ, 0 < ε ∧ ∀ τ : ℝ, 0 < τ → 768 * τ ≤ 1 →
    ∃ ρ₀ : ℝ, ∀ (v n w : ℝ → Y → Fin 3 → ℝ) (χ : ℝ → Y → ℝ) (ρ : ℝ)
      (A φ A₁ φ₁ A₂ φ₂ : ℝ → Y → ℍ[ℝ]) (b : ℝ → Y → ℝ), ρ₀ ≤ ρ →
      Continuous (fun p : ℝ × Y => v p.1 p.2) → (∀ t y, v t y ⬝ᵥ v t y = 1) →
      (∀ X ∈ ({A, φ, A₁, φ₁, A₂, φ₂} : Set (ℝ → Y → ℍ[ℝ])),
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => X p.1 p.2) →
      HasSmallSquares he u v n K τ ρ χ (fun _ _ => ρ) A φ → IsUniformlyOnto he u v n τ ρ χ A φ →
      HasMass Set.univ K ρ φ e → IsCompactPath b → (∀ t y, K ≤ |t| → b t y = 0) →
      FixesTime he u K A φ (fun (_ : Fin 1) t y => WithLp.toLp 2 (0, b t y • φ t y)) →
      ρ * pathMean e b ≤ K * pathMean e (fun t y => b t y • φ t y) →
      (∀ t y, ‖φ t y‖ ≤ K * ρ ∧ ‖pathError he u w A φ t y‖ ≤ ε * ρ ^ 2) →
      (∀ s, windowMean e (pathError he u w A φ) s ≤ ρ ^ (τ - 1)) →
      (∀ x ∈ ({(A₁, φ₁), (A₂, φ₂)} : Set ((ℝ → Y → ℍ[ℝ]) × (ℝ → Y → ℍ[ℝ]))),
        (∀ t y, ‖x.1 t y - A t y‖ ≤ ε * ρ ∧ ‖x.2 t y - φ t y‖ ≤ ε * ρ ∧
          pathError he u w x.1 x.2 t y = 0) ∧
        ∫ p : ℝ × Y, b p.1 p.2 * ‖x.2 p.1 p.2‖ ^ 2 ∂(volume.prod (frameVolume e)) =
          ∫ p : ℝ × Y, b p.1 p.2 * ‖φ p.1 p.2‖ ^ 2 ∂(volume.prod (frameVolume e))) →
      ∃ t, ∃ g ∈ gaugeGroup Y, gaugeField he u g (fun y => imPart (A₁ t y), φ₁ t) =
        (fun y => imPart (A₂ t y), φ₂ t) := by
  obtain ⟨δ, hδ, h1⟩ := exists_gaugeField_eq_of_hasSmallSquares (he := he) hu hu0 K
  set δ' := min 1 δ / (|K| + 1) with hδ'
  have hδ0 : 0 < δ' := by positivity
  have hδK : δ' * (|K| + 1) = min 1 δ := div_mul_cancel₀ _ (by positivity)
  have hδ1 : δ' ≤ min 1 δ := div_le_self (by positivity) (by linarith [abs_nonneg K])
  obtain ⟨ε, ρ₁, hε, h2⟩ := exists_gauge_of_hasMass (he := he) hu hu0 K hδ0
  refine ⟨ε, hε, fun τ hτ hτ1 => ?_⟩
  obtain ⟨ρ₂, h1⟩ := h1 τ hτ hτ1
  refine ⟨max (max ρ₁ ρ₂) 1, fun v n w χ ρ A φ A₁ φ₁ A₂ φ₂ b hρ hv hv1 hs hq ho hm hb hbK hW hbW hφ
    hE hx => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨⟨hρ1, hρ2⟩, hρ3⟩ := hρ
  have hρ0 : 0 < ρ := by linarith
  obtain ⟨h3, i3⟩ := hx (A₁, φ₁) (by simp)
  obtain ⟨h4, i4⟩ := hx (A₂, φ₂) (by simp)
  refine h1 v n w χ (fun _ _ => ρ) ρ A φ A₁ φ₁ A₂ φ₂ _ hρ2 hv hv1 hs hq ho hW hE
    (fun t y => ⟨(h3 t y).2.2, (h4 t y).2.2⟩) fun R η hR hη => ?_
  obtain ⟨θ₁, V₁, hθ₁, hV₁, h5⟩ := h2 ρ w A φ A₁ φ₁ hρ1 (hs _ (by simp)) (hs _ (by simp))
    (hs _ (by simp)) (hs _ (by simp)) hm
    (fun t y => ⟨(hφ t y).1, (h3 t y).1, (h3 t y).2.1, (hφ t y).2, (h3 t y).2.2⟩) η R hη
  obtain ⟨θ₂, V₂, hθ₂, hV₂, h6⟩ := h2 ρ w A φ A₂ φ₂ hρ1 (hs _ (by simp)) (hs _ (by simp))
    (hs _ (by simp)) (hs _ (by simp)) hm
    (fun t y => ⟨(hφ t y).1, (h4 t y).1, (h4 t y).2.1, (hφ t y).2, (h4 t y).2.2⟩) η R hη
  have k1 : IsGaugeVariation he u A φ A₁ φ₁ θ₁ V₁ :=
    ⟨hθ₁, hV₁, fun t y => (h5 t y).1, fun t y => (h5 t y).2.1⟩
  have k2 : IsGaugeVariation he u A φ A₂ φ₂ θ₂ V₂ :=
    ⟨hθ₂, hV₂, fun t y => (h6 t y).1, fun t y => (h6 t y).2.1⟩
  have k3 {A' φ' : ℝ → Y → ℍ[ℝ]} {θ : ℝ → Y → ℝ} {V : ℝ → Y → SpinorPair}
      (h : IsGaugeVariation he u A φ A' φ' θ V) (t : ℝ) (y : Y) :
      ‖φ t y + (V t y).snd‖ = ‖φ' t y‖ := by
    rw [← h.spinor_eq, norm_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 y))
      (norm_exp_ofReal_mul_I _)]
  have hW0 : pathMean e (fun t y => (WithLp.toLp 2 (0, b t y • φ t y) : SpinorPair)) =
      pathMean e fun t y => b t y • φ t y := by
    simp only [pathMean, WithLp.norm_toLp_snd]
  have k4 {X X' : ℝ → Y → SpinorPair} (hX : Continuous fun p : ℝ × Y => X p.1 p.2)
      (hX' : Continuous fun p : ℝ × Y => X' p.1 p.2)
      (h : ∀ t y, ‖X t y‖ ≤ δ' * ρ ∧ ‖X' t y‖ ≤ δ' * ρ)
      (hi : ∫ p : ℝ × Y, b p.1 p.2 * ‖φ p.1 p.2 + (X p.1 p.2).snd‖ ^ 2
        ∂(volume.prod (frameVolume e)) = ∫ p : ℝ × Y, b p.1 p.2 *
          ‖φ p.1 p.2 + (X' p.1 p.2).snd‖ ^ 2 ∂(volume.prod (frameVolume e))) {c : ℝ} (hc : 0 ≤ c) :
      |∫ p : ℝ × Y, ⟪(WithLp.toLp 2 (0, b p.1 p.2 • φ p.1 p.2) : SpinorPair),
        X p.1 p.2 - X' p.1 p.2⟫ ∂(volume.prod (frameVolume e))| ≤
          pathMean e (fun t y => (WithLp.toLp 2 (0, b t y • φ t y) : SpinorPair)) *
            (δ * √(∫ p in Set.Icc (-K) K ×ˢ Set.univ, ‖X p.1 p.2 - X' p.1 p.2‖ ^ 2
              ∂(volume.prod (frameVolume e))) + c) := by
    refine (abs_integral_inner_le_of_clock he hb hbK (hs φ (by simp)).continuous hX hX' h
      hi).trans ?_
    have hS := Real.sqrt_nonneg (∫ p in Set.Icc (-K) K ×ˢ Set.univ, ‖X p.1 p.2 - X' p.1 p.2‖ ^ 2
      ∂(volume.prod (frameVolume e)))
    have hM : 0 ≤ pathMean e fun t y => b t y • φ t y := pathMean_nonneg _
    have h7 : δ' * ρ * pathMean e b ≤ (pathMean e fun t y => b t y • φ t y) * δ := by
      have h8 := mul_le_mul_of_nonneg_left hbW hδ0.le
      have h9 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self K) hδ0.le) hM
      have h10 := mul_le_mul_of_nonneg_right (hδK.trans_le (min_le_right _ _)) hM
      have h11 := mul_nonneg hδ0.le hM
      linarith
    rw [hW0, mul_add, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right h7 hS).trans (le_add_of_nonneg_right (mul_nonneg hM hc))
  refine ⟨θ₁, θ₂, V₁, V₂, k1, k2, ?_, fun _ => k4 hV₁.continuous hV₂.continuous
    (fun t y => ⟨(h5 t y).2.2.1, (h6 t y).2.2.1⟩) ?_ hη.le⟩
  · have k5 {A' φ' : ℝ → Y → ℍ[ℝ]} {θ : ℝ → Y → ℝ} {V : ℝ → Y → SpinorPair}
        (h : IsGaugeVariation he u A φ A' φ' θ V)
        (hi : ∫ p : ℝ × Y, b p.1 p.2 * ‖φ' p.1 p.2‖ ^ 2 ∂(volume.prod (frameVolume e)) =
          ∫ p : ℝ × Y, b p.1 p.2 * ‖φ p.1 p.2‖ ^ 2 ∂(volume.prod (frameVolume e)))
        (hV : ∀ t y, ‖V t y‖ ≤ δ' * ρ) :=
      k4 (X' := 0) h.contMDiff_variation.continuous continuous_const
        (fun t y => ⟨hV t y, by simpa using (norm_nonneg _).trans (hV t y)⟩)
        (by simpa [k3 h] using hi) (Real.rpow_nonneg hρ0.le (τ - 1))
    have k6 {x : ℝ} (hx : x ≤ δ' * ρ) : x ≤ ρ ∧ x ≤ δ * ρ := by
      have h7 := mul_le_mul_of_nonneg_right (hδ1.trans (min_le_left _ _)) hρ0.le
      have h8 := mul_le_mul_of_nonneg_right (hδ1.trans (min_le_right _ _)) hρ0.le
      exact ⟨by linarith, by linarith⟩
    rintro X (rfl | rfl)
    · exact ⟨fun t y => ⟨(k6 (h5 t y).2.2.1).1, (k6 (h5 t y).2.2.1).2, (h5 t y).2.2.2.2⟩,
        fun _ => by simpa using k5 k1 i3 fun t y => (h5 t y).2.2.1⟩
    · exact ⟨fun t y => ⟨(k6 (h6 t y).2.2.1).1, (k6 (h6 t y).2.2.1).2, (h6 t y).2.2.2.2⟩,
        fun _ => by simpa using k5 k2 i4 fun t y => (h6 t y).2.2.1⟩
  · simp only [k3 k1, k3 k2, i3, i4]

end SeibergWitten.VortexSurface
