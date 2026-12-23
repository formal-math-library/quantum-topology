/-
The part of the linearised Seiberg-Witten equations that is not complex linear, for a unit field
which follows the field of a still set.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceAntilinear
import Canon.Lemmas.SeibergWitten.VortexSurface.ExchangedPairs

/-!
# Complex linear equations on open sets

We consider an approximate solution of the Seiberg-Witten equations with vortices along a surface,
and a unit field. On the still set it has the direction of the field there, elsewhere it is that of
the surface. If the linearised equation of the surface is complex linear where a function does not
vanish, then the products of variations with the terms that are not complex linear are small with
this function as a factor.

## Main result

* `SeibergWitten.VortexEnd.StillSet.HasSurface.exists_abs_integral_unit_le`
-/

open Manifold MeasureTheory FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine SeibergWitten.VortexSurface Set
open scoped ContDiff Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexEnd

/-- Small values are cut off. -/
private theorem exists_cut {ε : ℝ} (hε : 0 < ε) : ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧
    (∀ x, |x - g x| ≤ ε) ∧ ∀ x, g x ≠ 0 → ε / 2 ≤ |x| := by
  refine ⟨fun x => x * Real.smoothTransition ((2 / ε * x) ^ 2 - 1), contDiff_id.mul
    (Real.smoothTransition.contDiff.comp (((contDiff_const.mul contDiff_id).pow 2).sub
      contDiff_const)), fun x => ?_, fun x hx => ?_⟩
  · have h1 := Real.smoothTransition.nonneg ((2 / ε * x) ^ 2 - 1)
    have h2 := Real.smoothTransition.le_one ((2 / ε * x) ^ 2 - 1)
    beta_reduce
    by_cases h : |x| ≤ ε
    · rw [show x - x * Real.smoothTransition ((2 / ε * x) ^ 2 - 1) =
        (1 - Real.smoothTransition ((2 / ε * x) ^ 2 - 1)) * x by ring, abs_mul,
        abs_of_nonneg (sub_nonneg.2 h2)]
      exact (mul_le_of_le_one_left (abs_nonneg x) (by linarith)).trans h
    · have h3 : 1 ≤ (2 / ε * x) ^ 2 - 1 := by
        have h4 : 2 ≤ |2 / ε * x| := by
          rw [abs_mul, abs_of_pos (by positivity), div_mul_eq_mul_div, le_div_iff₀ hε]
          linarith
        rw [← sq_abs]
        nlinarith
      rw [Real.smoothTransition.one_of_one_le h3, mul_one, sub_self, abs_zero]
      exact hε.le
  · by_contra! h
    refine hx ?_
    have h1 : (2 / ε * x) ^ 2 - 1 ≤ 0 := by
      have h4 : |2 / ε * x| ≤ 1 := by
        rw [abs_mul, abs_of_pos (by positivity), div_mul_eq_mul_div, div_le_one hε]
        linarith
      rw [← sq_abs]
      nlinarith [abs_nonneg (2 / ε * x)]
    simp only [Real.smoothTransition.zero_of_nonpos h1, mul_zero]

/-- The sum of the estimates. -/
private theorem le_of_parts {ρ δ ε I I' C C' K u x q q' N N' : ℝ} (hρ : 0 < ρ) (hK : 0 ≤ K)
    (hε : 0 ≤ ε) (hu : 0 ≤ u) (hx : 0 ≤ x) (hq : 0 ≤ q) (hq' : 0 ≤ q') (huN : u ≤ N) (hxN : x ≤ N')
    (h₁ : I' ≤ C * (δ + ρ⁻¹) * N * N') (h₂ : ρ * q ≤ C' * N) (h₂' : ρ * q' ≤ C' * N')
    (hε₁ : C * (δ + ρ⁻¹) ≤ ε / 3) (hε₂ : K * C' ^ 2 * ρ⁻¹ ≤ ε / 3)
    (h : I ≤ I' + (ε / 3 * (u * x) + K * ρ * (q * q'))) : I ≤ ε * N * N' := by
  have hN : 0 ≤ N := hu.trans huN
  have hN' : 0 ≤ N' := hx.trans hxN
  have e1 : C * (δ + ρ⁻¹) * N * N' ≤ ε / 3 * N * N' := by gcongr
  have e2 : ε / 3 * (u * x) ≤ ε / 3 * (N * N') := by gcongr
  have e3 : K * ρ * (q * q') ≤ ε / 3 * N * N' := by
    calc K * ρ * (q * q') = K * ρ⁻¹ * (ρ * q * (ρ * q')) := by field_simp
      _ ≤ K * ρ⁻¹ * (C' * N * (C' * N')) := by
        have h3 := mul_le_mul h₂ h₂' (by positivity) ((by positivity : 0 ≤ ρ * q).trans h₂)
        gcongr
      _ = K * C' ^ 2 * ρ⁻¹ * N * N' := by ring
      _ ≤ _ := by gcongr
  linarith

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- **The terms that are not complex linear for the unit field `w`**: their products with variations
are small with a factor `θ`, if `w` is the unit field of the surface off the still set where `θ` is
not zero, and the linearised equation of the surface is complex linear there. The hypothesis `hC` is
an estimate at each point. -/
theorem StillSet.HasSurface.exists_abs_integral_unit_le
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {J ι : Type*} [Finite ι]
    {N : StillSet he u J} {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ} {T : ι → LinearTube e}
    {k m m' : ι → ℕ} {ν : ι → ℝ} {V : Set Y} {Z Ω : Set (ℝ × Y)}
    {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ}
    {σ₀ σ P B : ℝ → Y → ℍ[ℝ]} {κ S L r c₀ d : ℝ} {f : ℂ → ℝ} {foot : ℝ × Y → ℝ × Y}
    {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} (h : N.HasSurface v μ T k m m' ν V Z a a' σ₀)
    (hf : IsProfile κ f) (hκ : 0 < κ) (hL : 0 < L) (hr : 0 < r) (hrT : ∀ i, 4 * r < (T i).radius)
    (hΩ : Ω = simpleRegion T k m m' (S + L) r (1 / 2) \ {p | p.2 ∈ interior N.carrier})
    (hS : IsCurveSetting he u v Ω σ P B d foot R) (hσ : IsTransverseSection he u v σ)
    (hσσ₀ : IsPositiveMultiple Ω c₀ σ₀ σ) {w : ℝ → Y → Fin 3 → ℝ}
    (hw : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => w p.1 p.2) {θ : Y → ℝ}
    (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ) (hwv : ∀ t, ∀ y ∉ V, θ y ≠ 0 → w t y = v t y)
    (hθN : ∀ y ∈ N.carrier, θ y ≠ 0 → y ∈ interior N.core)
    (hB : ∀ p ∈ interior Ω, θ p.2 ≠ 0 → σ p.1 p.2 = 0 → B p.1 p.2 = 0)
    (hC : ∃ C ρ₀ : ℝ, ∀ (ρ δ ε ε' M : ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (U : ℝ → Y → SpinorPair), ρ₀ ≤ ρ →
      0 ≤ δ → δ ≤ 1 → IsSurfaceStart N v μ T k m m' ν κ ρ S L r δ ε ε' M f σ P B a a' A φ →
      IsTestField univ U → ∀ t y, θ y ≠ 0 → ‖antilinearTerm he u w (-1) A φ U t y‖ ≤ C * ‖U t y‖)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ δ₀ ρ₀ : ℝ, 0 < δ₀ ∧ ∀ (ρ δ ε ε' M : ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (U X : ℝ → Y → SpinorPair),
      ρ₀ ≤ ρ → 0 ≤ δ → δ ≤ δ₀ →
      IsSurfaceStart N v μ T k m m' ν κ ρ S L r δ ε ε' M f σ P B a a' A φ →
      IsTestField univ U → IsTestField univ X →
        |∫ p : ℝ × Y, θ p.2 * ⟪antilinearTerm he u w (-1) A φ U p.1 p.2, X p.1 p.2⟫
            ∂(volume.prod (frameVolume e))| ≤
          ε₀ * (pathMean e U + pathMean e (pathHessian he u (-1) A φ U)) *
            (pathMean e X + pathMean e (pathHessian he u 1 A φ X)) := by
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  have hv := h.isSteady_field.toHasBoundedDerivs
  obtain ⟨C, ρ₁, hC⟩ := hC
  -- the values of the factor are cut off
  have hε₁ : 0 < ε₀ / 3 / (|C| + 1) := by positivity
  obtain ⟨g, hg, hg1, hg2⟩ := exists_cut hε₁
  have hΛ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => g (θ y) := hg.contMDiff.comp hθ
  have hO : IsOpen {y | θ y ≠ 0} := isOpen_ne_fun hθ.continuous continuous_const
  have hΛO : tsupport (fun y => g (θ y)) ⊆ {y | θ y ≠ 0} :=
    (closure_minimal (fun y hy => hg2 _ hy)
      (isClosed_le continuous_const hθ.continuous.abs)).trans fun y hy h0 => by
        have h1 : ε₀ / 3 / (|C| + 1) / 2 ≤ |θ y| := hy
        rw [h0, abs_zero] at h1
        linarith
  obtain ⟨C₁, ρ₂, h1⟩ := h.exists_abs_integral_antilinearTerm_le hu hu0 hf hκ hL hr hrT hΩ hS hσ
    hσσ₀ hO (fun y hy => hθN y hy.2 hy.1) hB hΛ hΛO
  -- in the core both unit fields may differ
  obtain ⟨η, hη0, hη1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3) (n := (⊤ : ℕ∞))
    isOpen_interior.isClosed_compl (h.isClosed.inter (isClosed_tsupport fun y => g (θ y)))
    (disjoint_compl_left_iff_subset.2 fun y hy =>
      hθN y (interior_subset (h.subset_interior hy.1)) (hΛO hy.2))
  have hη := hasBoundedDerivs_const he η.contMDiff
  obtain ⟨C₂, ρ₃, h2⟩ := N.exists_pathMean_smul_le hu hu0 hκ hη fun _ y h0 => by_contra fun hy =>
    h0 (eventually_nhdsSet_iff_forall.1 hη0 y fun h => hy (interior_subset h)).self_of_nhds
  obtain ⟨C₃, hC₃, h3⟩ := exists_norm_antilinearTerm_le (he := he) hu hu0 hv.contMDiff
    hv.exists_norm_le h.dotProduct_self
  obtain ⟨M₀, hM₀⟩ := N.isCompact_core.exists_bound_of_continuousOn fun y hy =>
    (N.eventually_vacuum.self_of_nhdsSet y hy).2.1.continuousAt.continuousWithinAt
  obtain ⟨D, hD⟩ := (hasBoundedDerivs_const he hΛ).exists_norm_le []
  obtain ⟨K, hK⟩ : ∃ K, K = |D| * (|C| + C₃ + 1 + √(2 * κ) * |M₀|) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := hK ▸ by positivity
  refine ⟨min 1 (ε₀ / 6 / (|C₁| + 1)), max 1 (max ρ₁ (max ρ₂ (max ρ₃ (max
    (6 * |C₁| / ε₀) (3 * (K * C₂ ^ 2) / ε₀))))), by positivity,
    fun ρ δ ε ε' M A φ U X hρ hδ0 hδ hst hU hX => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨hρ1, r1, r2, r3, r4, r5⟩ := hρ
  obtain ⟨hδ1, hδ2⟩ := le_min_iff.1 hδ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  have hA := hst.contMDiff_form
  have hφ := hst.contMDiff_spinor
  have hcore (t : ℝ) (y : Y) (hy : y ∈ N.core) := (hst.norm_sub_vacuum_le t y hy).imp
    (·.trans hδ1) (·.trans hδ1)
  have hint {w : ℝ → Y → Fin 3 → ℝ} (hw : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞
      fun p : ℝ × Y => w p.1 p.2) {g : Y → ℝ} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) :
      Integrable (fun p : ℝ × Y => g p.2 * ⟪antilinearTerm he u w (-1) A φ U p.1 p.2, X p.1 p.2⟫)
        (volume.prod (frameVolume e)) := by
    have hE := isCompactPath_antilinearTerm (he := he) hu hu0 hw hA hφ hU (-1)
    have i1 : IsCompactPath fun t y => g y • antilinearTerm he u w (-1) A φ U t y :=
      hE.of_eq_zero ((hg.continuous.comp continuous_snd).smul hE.1) fun t y h => by
        rw [h, smul_zero]
    simpa only [real_inner_smul_left] using i1.integrable_inner he hX.isCompactPath
  have hηU {X : ℝ → Y → SpinorPair} (hX : IsTestField univ X) :
      IsTestField univ fun t y => η y • X t y :=
    hX.smul_of_tsupport hη.contMDiff (subset_univ _)
  have hpt (p : ℝ × Y) : |θ p.2 * ⟪antilinearTerm he u w (-1) A φ U p.1 p.2, X p.1 p.2⟫ -
      g (θ p.2) * ⟪antilinearTerm he u v (-1) A φ U p.1 p.2, X p.1 p.2⟫| ≤
        ε₀ / 3 * (‖U p.1 p.2‖ * ‖X p.1 p.2‖) +
          K * ρ * (‖η p.2 • U p.1 p.2‖ * ‖η p.2 • X p.1 p.2‖) := by
    obtain ⟨t, y⟩ := p
    by_cases h0 : θ y = 0
    · have h4 : g 0 = 0 := by_contra fun h => by
        have := hg2 0 h
        rw [abs_zero] at this
        linarith
      rw [h0, h4, zero_mul, zero_mul, sub_self, abs_zero]
      positivity
    have h4 := (hC ρ δ ε ε' M A φ U r1 hδ0 hδ1 hst hU t y h0).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))
    rw [show θ y * ⟪antilinearTerm he u w (-1) A φ U t y, X t y⟫ -
        g (θ y) * ⟪antilinearTerm he u v (-1) A φ U t y, X t y⟫ =
          (θ y - g (θ y)) * ⟪antilinearTerm he u w (-1) A φ U t y, X t y⟫ +
            g (θ y) * ⟪antilinearTerm he u w (-1) A φ U t y -
              antilinearTerm he u v (-1) A φ U t y, X t y⟫ by rw [inner_sub_left]; ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      calc _ ≤ ε₀ / 3 / (|C| + 1) * (|C| * ‖U t y‖ * ‖X t y‖) :=
            mul_le_mul (hg1 _) ((abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_right h4 (norm_nonneg _))) (abs_nonneg _) hε₁.le
        _ = ε₀ / 3 * (‖U t y‖ * ‖X t y‖) * (|C| / (|C| + 1)) := by ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity)
          ((div_le_one (by positivity)).2 (by linarith))
    · by_cases h5 : g (θ y) = 0
      · rw [h5, zero_mul, abs_zero]
        positivity
      by_cases hy : y ∈ V
      · have h6 : η y = 1 := (eventually_nhdsSet_iff_forall.1 hη1 y
          ⟨hy, subset_tsupport (fun y => g (θ y)) h5⟩).self_of_nhds
        have h7 := interior_subset (hθN y (interior_subset (h.subset_interior hy)) h0)
        have h8 : ‖φ t y‖ ≤ 1 + ρ * √(2 * κ) * |M₀| := by
          refine (norm_le_norm_sub_add _ _).trans (add_le_add (hcore t y h7).2 ?_)
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left ((hM₀ y h7).trans (le_abs_self _)) (by positivity)
        have h9 : |C| + (C₃ + ‖betaPart (v t y) (direction he u y) (φ t y)‖) ≤
            (|C| + C₃ + 1 + √(2 * κ) * |M₀|) * ρ := by
          have h10 := LargeField.norm_betaPart_le (h.dotProduct_self t y) (hn1 y) (φ t y)
          nlinarith [abs_nonneg C]
        have h10 := (norm_sub_le _ _).trans (add_le_add h4
          (h3 (-1) A φ U t y (by simp) (hU.1.mdifferentiableAt (by simp))))
        rw [← add_mul] at h10
        rw [abs_mul, h6, one_smul, one_smul, hK]
        exact (mul_le_mul ((hD t y).trans (le_abs_self D)) ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (h10.trans (mul_le_mul_of_nonneg_right h9 (norm_nonneg _)))
            (norm_nonneg _))) (abs_nonneg _) (abs_nonneg _)).trans_eq (by ring)
      · have h6 : ∀ᶠ p : ℝ × Y in 𝓝 (t, y), w p.1 p.2 = v p.1 p.2 := by
          filter_upwards [(h.isClosed.isOpen_compl.inter hO).preimage continuous_snd |>.mem_nhds
            ⟨hy, h0⟩] with p hp
          exact hwv p.1 p.2 hp.1 hp.2
        have h7 : antilinearTerm he u w (-1) A φ U t y = antilinearTerm he u v (-1) A φ U t y := by
          let W (v : ℝ → Y → Fin 3 → ℝ) (t : ℝ) (y : Y) :=
            turnPair (v t y) (direction he u y) (U t y)
          have h7 : pathHessian he u (-1) A φ (W w) t y = pathHessian he u (-1) A φ (W v) t y :=
            pathHessian_congr (h6.mono fun p hp => by simp only [W, hp])
          rw [antilinearTerm, antilinearTerm, show w t y = v t y from h6.self_of_nhds, h7]
        rw [h7, sub_self, inner_zero_left, mul_zero, abs_zero]
        positivity
  refine le_of_parts (C := C₁) (δ := δ) hρ0 hK0 hε₀.le (pathMean_nonneg U) (pathMean_nonneg X)
    (pathMean_nonneg _) (pathMean_nonneg _) (le_add_of_nonneg_right (pathMean_nonneg _))
    (le_add_of_nonneg_right (pathMean_nonneg _)) ?_ (h2 (-1) ρ A φ U (.inr rfl) r3 hA hφ hcore hU)
    (h2 1 ρ A φ X (.inl rfl) r3 hA hφ hcore hX) ?_ ?_
    (abs_integral_le_of_abs_sub_le he hU.isCompactPath hX.isCompactPath (hηU hU).isCompactPath
      (hηU hX).isCompactPath (hint hw hθ) (hint hv.contMDiff hΛ) (by positivity) (by positivity)
      hpt)
  · simpa only [neg_neg] using h1 (-1) ρ δ ε ε' M A φ U X (.inr rfl) r2 hδ0 hδ1 hst hU hX
  · have e1 : |C₁| * δ ≤ ε₀ / 6 := by
      refine (mul_le_mul_of_nonneg_left hδ2 (abs_nonneg _)).trans ?_
      rw [mul_div_left_comm]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
    have e2 : |C₁| * ρ⁻¹ ≤ ε₀ / 6 := by
      rw [div_le_iff₀ hε₀] at r4
      rw [← div_eq_mul_inv, div_le_iff₀ hρ0]
      linarith
    have e3 := mul_le_mul_of_nonneg_right (le_abs_self C₁) (by positivity : 0 ≤ δ + ρ⁻¹)
    linarith
  · rw [div_le_iff₀ hε₀] at r5
    rw [← div_eq_mul_inv, div_le_iff₀ hρ0]
    linarith

end SeibergWitten.VortexEnd
