/-
Finitely many holomorphic curves, coupled with functions on their wide strips.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveTerms
import Canon.Lemmas.SeibergWitten.VortexSurface.WideJoint

/-!
# Coupled equations of several curves

The linearised Seiberg-Witten equations near a holomorphic curve are coupled with the linearised
equation of the curve, by the modes of functions on its wide strip. We consider finitely many curves
together, with further terms between the equations. If the factor of the coupling is large in
comparison with these terms, then all the equations together are bounded below.

## Main result

* `SeibergWitten.VortexSurface.WideCurve.exists_sum_norm_le_coupled`
-/

open Complex ContinuousLinearMap FloerAnalysis Manifold MeasureTheory MonopoleFloer
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot SeibergWitten.VortexLine Set
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

/-- The bound `C` of coupled equations may be larger. -/
private theorem IsCoupling.mono {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
    {N B ε₁ C₀ s r ε C C' : ℝ} {𝒱 : Set (H × H)} {𝒜 : Set (H' × H')} {F F' : H' →L[ℝ] H}
    {χ P : H' →L[ℝ] H'} (h : IsCoupling N B ε₁ C₀ s r ε C 𝒱 𝒜 F F' χ P) (hC : C ≤ C') :
    IsCoupling N B ε₁ C₀ s r ε C' 𝒱 𝒜 F F' χ P :=
  { h with
    norm_apply_le := fun x => ⟨(h.norm_apply_le x).1.trans (by gcongr),
      (h.norm_apply_le x).2.trans (by gcongr)⟩
    exists_abs_sub_le := fun ha => by
      obtain ⟨b, hb, hb', h1⟩ := h.exists_abs_sub_le ha
      refine ⟨b, hb, hb', fun hV => ?_⟩
      obtain ⟨v, hv, hv1, hv2, h2⟩ := h1 hV
      exact ⟨v, hv, hv1, hv2, h2.trans (by gcongr)⟩ }

/-- Finitely many coupled equations, where the size of the terms between them is seen by further
numbers `t i`, and `v i` are further unknowns. -/
private theorem exists_sum_le (ι : Type*) [Fintype ι] {N B K₁ : ℝ} (hN : 0 ≤ N) (hB : 0 ≤ B) :
    ∃ M₀ ε₁ : ℝ, 0 < M₀ ∧ 0 < ε₁ ∧ ∀ C₀ M₁ : ℝ, ∃ s > 0, ∀ r c K : ℝ, 0 < r → 0 ≤ c → 0 ≤ K →
      ∃ ε > 0, ∀ M S : ℝ, 0 ≤ M → 1 ≤ S → ∃ ε' > 0, ∀ C : ℝ, ∃ ε₂ > 0, ∃ C', ∀ {H H' : ι → Type*}
        [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)] [∀ i, CompleteSpace (H i)]
        [∀ i, NormedAddCommGroup (H' i)] [∀ i, InnerProductSpace ℝ (H' i)]
        [∀ i, CompleteSpace (H' i)] {𝒱 : ∀ i, Set (H i × H i)} {𝒜 : ∀ i, Set (H' i × H' i)}
        {F F' : ∀ i, H' i →L[ℝ] H i} {χ P : ∀ i, H' i →L[ℝ] H' i} {k : ℝ},
        M₀ * (1 + c) ≤ k → r * k ≤ M₁ →
        (∀ i, IsCoupling N B ε₁ C₀ s r ε C (𝒱 i) (𝒜 i) (F i) (F' i) (χ i) (P i)) →
        ∀ {V ℓ X e e₂ : ∀ i, H i} {a δ g e₁ : ∀ i, H' i} {v t : ι → ℝ},
        (∀ i, (V i, ℓ i) ∈ 𝒱 i) → (∀ i, (a i, δ i) ∈ 𝒜 i) → (∀ i, 0 ≤ v i) →
        let W := ∑ i, (‖V i‖ + v i + ‖ℓ i‖ + ‖a i‖ + ‖δ i‖)
        W ≤ S * ∑ i, (‖V i‖ + ‖ℓ i‖ + ‖a i‖ + ‖δ i‖) →
        (∀ i, t i ≤ √K₁ * ‖χ i (adjoint (F' i) (V i))‖ + ε' * (‖V i‖ + ‖ℓ i‖)) →
        (∀ i, ‖X i‖ ≤ c * ∑ j, t j + ε₂ * W) →
        (∀ i, |⟪X i, F i (a i)⟫ - ⟪X i, F i (χ i (a i))⟫| ≤ ε' * (M * W * ‖a i‖)) →
        (∀ i, χ i (g i) = g i ∧ ‖g i‖ ≤ c * ∑ j, ‖χ j (a j)‖) →
        (∀ i, ‖V i‖ ≤ C * ‖ℓ i + k • F i (χ i (a i)) + X i‖ +
          K * (k * ‖F i (χ i (a i))‖ + ‖X i‖) + ε' * (k * ‖a i‖ + M * W)) →
        (∀ i, ‖e i‖ ≤ ε₂ * W ∧ ‖e₁ i‖ ≤ ε₂ * W ∧ ‖e₂ i‖ ≤ ε₂ * W) →
        W ≤ C' * ∑ i, (‖ℓ i + e i + k • (F i (χ i (a i)) + e₂ i) + X i‖ +
          ‖δ i - k • (χ i (adjoint (F' i) (V i)) + e₁ i) + g i‖) := by
  obtain ⟨M₀, ε₁, hM₀, hε₁, h1⟩ := exists_coupled_sum_bound ι hN hB
  refine ⟨M₀ * (1 + √K₁), ε₁, by positivity, hε₁, fun C₀ M₁ => ?_⟩
  obtain ⟨s, hs, h1⟩ := h1 C₀ M₁
  refine ⟨s, hs, fun r c K hr hc hK => ?_⟩
  obtain ⟨ε, hε, h1⟩ := h1 (c * (1 + √K₁)) K (M₁ / r) (by positivity) hK
  refine ⟨ε, hε, fun M S hM hS => ?_⟩
  have hS0 : 0 < S := one_pos.trans_le hS
  have hd : 0 < 2 * (1 + c) + M * S + |M₁| / r := by positivity
  obtain ⟨ε', hε'⟩ : ∃ ε', ε' = ε / (2 * (1 + c) + M * S + |M₁| / r) := ⟨_, rfl⟩
  have hε'0 : 0 < ε' := hε' ▸ div_pos hε hd
  have hε'1 : ε' * (2 * (1 + c)) + ε' * (M * S) + ε' * (|M₁| / r) = ε := by
    rw [← mul_add, ← mul_add, hε', div_mul_cancel₀ _ hd.ne']
  have k1 : 0 ≤ ε' * (M * S) := by positivity
  have k2 : 0 ≤ ε' * (|M₁| / r) := by positivity
  have k3 : 0 ≤ ε' * c := by positivity
  refine ⟨ε', hε'0, fun C => ?_⟩
  obtain ⟨ε₂, hε₂, C', hC', h1⟩ := h1 C
  refine ⟨min ε₂ (ε / 2) / S, by positivity, S * C', ?_⟩
  intro H H' _ _ _ _ _ _ 𝒱 𝒜 F F' χ P k hk hkr hF V ℓ X e e₂ a δ g e₁ v t hV ha hv W hW ht hX hXF hg
    hVl he
  set W' := ∑ i, (‖V i‖ + ‖ℓ i‖ + ‖a i‖ + ‖δ i‖) with hW'
  have hW'0 : 0 ≤ W' := Finset.sum_nonneg fun i _ => by positivity
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun i _ => by have := hv i; positivity
  have hk0 : 0 ≤ k := le_trans (by positivity) hk
  have hkM : k ≤ M₁ / r := (le_div_iff₀' hr).2 hkr
  -- the errors
  have m1 : min ε₂ (ε / 2) / S * W ≤ min ε₂ (ε / 2) * W' := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hS0, mul_assoc, mul_comm W']
    gcongr
  have m2 : min ε₂ (ε / 2) / S * W ≤ ε₂ * W' := m1.trans (by gcongr; exact min_le_left _ _)
  have m3 : min ε₂ (ε / 2) / S * W ≤ ε / 2 * W' := m1.trans (by gcongr; exact min_le_right _ _)
  have m4 (i : ι) : ‖V i‖ + ‖ℓ i‖ + ‖a i‖ + ‖δ i‖ ≤ W' :=
    Finset.single_le_sum (f := fun i => ‖V i‖ + ‖ℓ i‖ + ‖a i‖ + ‖δ i‖)
      (fun i _ => by positivity) (Finset.mem_univ i)
  have m5 (i : ι) : ‖a i‖ ≤ W' := by
    linarith [m4 i, norm_nonneg (V i), norm_nonneg (ℓ i), norm_nonneg (δ i)]
  refine hW.trans ((mul_le_mul_of_nonneg_left (h1 ?_ hkM hr.le hkr hF hV ha ?_ ?_ ?_ ?_ fun i =>
    ⟨(he i).1.trans m2, (he i).2.1.trans m2, (he i).2.2.trans m2⟩) hS0.le).trans_eq
      (mul_assoc _ _ _).symm)
  · refine le_trans ?_ hk
    rw [mul_assoc]
    gcongr
    nlinarith [Real.sqrt_nonneg K₁]
  · intro i
    have n1 : ∑ j, t j ≤ (1 + √K₁) * ∑ j, ‖χ j (adjoint (F' j) (V j))‖ + ε' * W' := by
      rw [Finset.mul_sum, hW', Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => (ht j).trans (add_le_add ?_ ?_)
      · gcongr
        linarith
      · exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (a j), norm_nonneg (δ j)])
          hε'0.le
    have n2 := mul_le_mul_of_nonneg_left n1 hc
    have n3 : ε' * c * W' ≤ ε / 2 * W' := by
      gcongr
      linarith
    linarith [hX i]
  · intro i
    have n1 := abs_le.1 (hXF i)
    have n2 := abs_real_inner_le_norm (X i) (F i (χ i (a i)))
    have n3 : ε' * (M * W * ‖a i‖) ≤ ε * W' ^ 2 := by
      calc ε' * (M * W * ‖a i‖) ≤ ε' * (M * (S * W') * W') := by
            gcongr
            exact m5 i
        _ = ε' * (M * S) * W' ^ 2 := by ring
        _ ≤ ε * W' ^ 2 := by
            gcongr
            linarith
    have n4 := (hXF i).trans n3
    have n5 := abs_sub_abs_le_abs_sub ⟪X i, F i (a i)⟫ ⟪X i, F i (χ i (a i))⟫
    linarith
  · refine fun i => ⟨(hg i).1, (hg i).2.trans ?_⟩
    gcongr
    exact le_mul_of_one_le_right hc (by linarith [Real.sqrt_nonneg K₁])
  · intro i
    refine (hVl i).trans (add_le_add_right ?_ _)
    have n1 : k * ‖a i‖ ≤ |M₁| / r * W' := by
      have := m5 i
      gcongr
      exact hkM.trans (by gcongr; exact le_abs_self _)
    have n2 : M * W ≤ M * S * W' := by
      rw [mul_assoc]
      gcongr
    calc ε' * (k * ‖a i‖ + M * W) ≤ ε' * (|M₁| / r * W' + M * S * W') := by gcongr
      _ = (ε' * (|M₁| / r) + ε' * (M * S)) * W' := by ring
      _ ≤ ε * W' := by
          gcongr
          linarith

universe v w

/-- **Finitely many coupled pairs of equations are bounded below**, also with terms between them.
The factor `k` of the coupling is large in comparison with these terms, and it may be as large as
the walls of the strips. -/
theorem WideCurve.exists_sum_norm_le_coupled (ι : Type*) [Fintype ι] (g : ℕ) {K K₁ κ A : ℝ}
    (hK : 0 < K) (hK₁ : 0 ≤ K₁) (hκ : 0 < κ) : ∃ L₀ M₀ : ℝ, 0 < L₀ ∧ 0 < M₀ ∧
    ∀ C₀ M₁ : ℝ, 0 ≤ C₀ → ∃ h₀ r₀ : ℝ, 0 < r₀ ∧
    -- the points near which functions are cut off
    ∀ {ℓ : ℝ} {Z : ι → Set ℂ}, 0 < ℓ → (∀ i, (Z i).Finite ∧ ∀ z ∈ Z i, z.re ∈ Ioo ℓ (1 - ℓ)) →
    ∃ δ > 0, ∀ {τ : ι → ℂ → ℝ}, (∀ i, IsPointCutoff δ (Z i) (τ i)) →
    ∀ {r : ℝ} (K₂ c : ℝ), 0 < r → r ≤ r₀ → 0 ≤ c → ∃ t₀ > 0,
    -- the curves, with small holes at these points
    ∀ {Y : ι → Type v} [∀ i, TopologicalSpace (Y i)] [∀ i, T2Space (Y i)] [∀ i, CompactSpace (Y i)]
      [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (Y i)] [∀ i, IsManifold (𝓡 3) ∞ (Y i)]
      [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)]
      {e : ∀ i, Fin 3 → (y : Y i) → TangentSpace (𝓡 3) y}
      {he : ∀ i, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e i) univ}
      {u : ∀ i, (y : Y i) → TangentSpace (𝓡 3) y} {α β κ₀ : ℝ} {f : ℂ → ℝ}
      {p p₁ q q' : ι → Fin g → Bool → ℝ} {X : ∀ i, WideCurve (Y i) g} {θ : ∀ i, ℝ → Y i → ℝ}
      {η : ι → Fin g → ℝ → ℝ} {n : ι → ℕ} {Z₀ : ∀ i, Set (ℝ × Y i)}
      {G : ∀ i, Fin (n i) → ℝ → ℝ → Y i → SpinorPair}
      {Start : ∀ i, ℝ → ℝ → (ℝ → Y i → ℍ[ℝ]) → (ℝ → Y i → ℍ[ℝ]) → Prop} {b : ∀ i, ℝ → Y i → ℝ}
      (M : ℝ) (D : ∀ i, (ℝ → Y i → ℝ) → ℝ), α ∈ Icc (-L₀) 0 → β ∈ Icc 1 (1 + L₀) →
      IsProfile κ₀ f → 0 < κ₀ →
      (∀ i, (X i).IsWide (he i) (u i) K κ A r ℓ α β h₀ (p i) (q i) (q' i)) →
      (∀ i, (X i).Z ⊆ Metric.thickening t₀ (Z i)) →
      (∀ i j, p₁ i j false ≤ p i j false ∧ p i j true ≤ p₁ i j true) →
      (∀ i, (X i).IsInner (he i) (u i) K₁ (fun j => {z : ℂ | z.re ∈
        Icc (p₁ i j false) (p₁ i j true) \ Icc ℓ (1 - ℓ)}) (θ i)) →
      (∀ i, IsEdgeCutoff (p₁ i) (q i) (η i)) →
      (∀ i, (X i).IsStartClass (he i) (u i) κ₀ f K₂ r (q i) (q' i) (Z₀ i) (G i) (Start i)) →
      (∀ i, (X i).HasEndBound (he i) (u i) κ₀ f C₀ r (p₁ i) (q' i) (b i) (G i) (Start i)) →
      (∀ i t y, (X i).σ t y = 0 → θ i t y ≠ 0 → (t, y) ∈ Z₀ i) → ∃ ε C ρ₀ : ℝ, 0 < ε ∧
    -- the solutions and the scale
    ∀ {ρ k : ℝ} {B φ : ∀ i, ℝ → Y i → ℍ[ℝ]} {H : ι → Type w} [∀ i, NormedAddCommGroup (H i)]
      [∀ i, InnerProductSpace ℝ (H i)] [∀ i, CompleteSpace (H i)]
      {E : ∀ i, (ℝ → Y i → SpinorPair) → H i}
      {N N' : ∀ i, SquarePaths (IntervalFunctions g α β) →L[ℝ] H i},
      ρ₀ ≤ ρ → M₀ * (1 + c) ≤ k → r * k ≤ M₁ → (∀ i, Start i ε ρ (B i) (φ i)) →
      (∀ i V W, IsTestField univ V → IsTestField univ W → ⟪E i V, E i W⟫ =
        ∫ p : ℝ × Y i, ⟪V p.1 p.2, W p.1 p.2⟫ ∂(volume.prod (frameVolume (e i)))) →
      (∀ i a x, IsStripTest α β a → IsPlanePath a x →
        N i x = E i ((X i).mode (he i) (u i) κ₀ f ρ (cutStrip (η i) (τ i) a)) ∧
        N' i x = E i ((X i).comode (he i) (u i) κ₀ f ρ (cutStrip (η i) (τ i) a))) →
    ∀ {V T : ∀ i, ℝ → Y i → SpinorPair} {v : ∀ i, Fin (n i) → ℝ}
      {a s : ι → ℂ → EuclideanSpace ℂ (Fin g)}
      {x y z e₁ : ι → SquarePaths (IntervalFunctions g α β)} {e₀ e₂ : ∀ i, H i},
      (∀ i, IsTestField univ (V i) ∧ IsStripTest α β (a i) ∧ IsPlanePath (a i) (x i) ∧
        IsPlanePath (wideOperator (X i).S (X i).m (X i).c (a i)) (y i)) →
      let L i := E i (borderedHessian (he i) (u i) (B i) (φ i) (fun j => G i j ρ) (V i) (v i))
      let W := ∑ i, (‖E i (V i)‖ + ‖v i‖ + ‖L i‖ + ‖x i‖ + ‖y i‖)
      -- the terms between the first equations
      (∀ i, IsConcentratedField (e i) (X i).σ univ (D i) ρ (M * W) (T i) ∧
        pathMean (e i) (fun t y => θ i t y • T i t y) ≤
          c * ∑ j, pathMean (e j) (fun t y => θ j t y • V j t y) + ε * W) →
      -- the terms between the second equations
      (∀ i, IsPlanePath (s i) (z i) ∧ cutStrip (η i) (τ i) (s i) = s i ∧
        ‖z i‖ ≤ c * ∑ j, √(∫ ζ, ‖cutStrip (η j) (τ j) (a j) ζ‖ ^ 2)) →
      (∀ i, ‖e₀ i‖ ≤ ε * W ∧ ‖e₁ i‖ ≤ ε * W ∧ ‖e₂ i‖ ≤ ε * W) →
      W ≤ C * ∑ i, (‖L i + e₀ i + k • (N i (x i) + e₂ i) +
        E i (fun t y => θ i t y • T i t y)‖ +
          ‖y i - k • (adjoint (N' i) (E i (V i)) + e₁ i) + z i‖) := by
  have hmin (b : ι → ℝ) (hb : ∀ i, 0 < b i) : ∃ x > 0, ∀ i, x ≤ b i := by
    obtain ⟨x, h1, h2⟩ := ((Filter.eventually_all.2 fun i => Ioc_mem_nhdsGT (hb i)).and
      self_mem_nhdsWithin).exists
    exact ⟨x, h2, fun i => (h1 i).2⟩
  obtain ⟨N₀, B₀, hN₀, hB₀, h1⟩ := WideCurve.exists_isCoupling.{v, w} (A := A) g hK hκ
  obtain ⟨M₀, ε₁, hM₀, hε₁, h2⟩ := exists_sum_le (K₁ := K₁) ι hN₀ hB₀
  obtain ⟨L₀, hL₀, h1⟩ := h1 ε₁ hε₁
  refine ⟨L₀, M₀, hL₀, hM₀, fun C₀ M₁ hC₀ => ?_⟩
  obtain ⟨s₀, hs₀, h2⟩ := h2 C₀ M₁
  obtain ⟨h₀, r₀, hr₀, h1⟩ := h1 s₀ hs₀
  refine ⟨h₀, r₀, hr₀, fun {ℓ Z} hℓ hZ => ?_⟩
  choose δ hδ h1 using fun i => h1 (Z i) (hZ i).1 fun z hz =>
    ⟨hℓ.trans ((hZ i).2 z hz).1, by linarith [((hZ i).2 z hz).2]⟩
  choose δ' hδ' hZ' using fun i => (hZ i).1.isCompact.exists_thickening_subset_open
    (isOpen_Ioo.preimage continuous_re) (hZ i).2
  obtain ⟨δ₀, hδ₀, hδ₀'⟩ := hmin (fun i => min (δ i) (δ' i)) fun i => lt_min (hδ i) (hδ' i)
  refine ⟨δ₀, hδ₀, fun {τ} hτ {r} K₂ c hr hr' hc => ?_⟩
  have hτδ (i : ι) : IsPointCutoff (δ i) (Z i) (τ i) :=
    { hτ i with
      eq_one := fun hz => (hτ i).eq_one fun h =>
        hz (Metric.thickening_mono ((hδ₀' i).trans (min_le_left _ _)) _ h) }
  obtain ⟨ε, hε, h2⟩ := h2 r c |K₂| hr hc (abs_nonneg _)
  choose t ht h1 using fun i => h1 i (τ i) (hτδ i) ε hε
  choose t' ht' htZ using fun i => (hZ i).1.isCompact.exists_thickening_subset_open
    (isClosed_tsupport (τ i)).isOpen_compl fun z hz =>
      notMem_tsupport_iff_eventuallyEq.2 ((hτ i).eventually_eq_zero hz)
  obtain ⟨t₀, ht₀, ht₀'⟩ := hmin (fun i => min (t i) (t' i)) fun i => lt_min (ht i) (ht' i)
  refine ⟨t₀, ht₀, ?_⟩
  intro Y _ _ _ _ _ _ _ e he u α β κ₀ f p p₁ q q' X θ η n Z₀ G Start b M D hα hβ hf hκ₀ hX hXZ hp
    hθ hη hS hb hθZ
  have hτZ (i : ι) : Disjoint (tsupport (τ i)) (X i).Z := disjoint_right.2 fun z hz =>
    htZ i (Metric.thickening_mono ((ht₀' i).trans (min_le_right _ _)) _ (hXZ i hz))
  have hE (i : ι) (j : Fin g) (z : ℂ) (hz : z ∈ {z : ℂ | z.re ∈
      Icc (p₁ i j false) (p₁ i j true) \ Icc ℓ (1 - ℓ)}) : η i j z.re * τ i z = 1 := by
    rw [(hη i).eq_one hz.1, one_mul]
    exact (hτ i).eq_one fun h => hz.2 (Ioo_subset_Icc_self
      (hZ' i (Metric.thickening_mono ((hδ₀' i).trans (min_le_right _ _)) _ h)))
  choose C₁ δ₁ ρ₁ hC₁ hδ₁ h3 using fun i => (hX i).exists_pathMean_pathHessian_le (hS i)
  obtain ⟨ε', hε', h2⟩ := h2 |M| (1 + ∑ i, C₁ i) (abs_nonneg _)
    (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hC₁ i))
  choose C₄ δ₄ ρ₄ hC₄ hδ₄ h4 using fun i => (hX i).exists_coupled_terms hr hf hκ₀ hK₁ (hθ i) (hη i)
    (hτ i).contDiff (hτ i).mem_Icc (hτZ i) (hE i) (hS i) (hθZ i) (D i) hε'
  choose C₅ δ₅ ρ₅ hδ₅ h5 using fun i => h1 i hr hr' hα hβ hf hκ₀ (hX i)
    ((hXZ i).trans (Metric.thickening_mono ((ht₀' i).trans (min_le_left _ _)) _)) (hp i) (hη i)
      (hS i) (hb i) hC₀
  obtain ⟨C, hC⟩ := Finite.exists_le fun i => max (C₄ i) (C₅ i)
  obtain ⟨ε₂, hε₂, C', h2⟩ := h2 C
  obtain ⟨ε₃, hε₃, hε₃'⟩ := hmin (fun i => min (min (δ₁ i) (δ₄ i)) (δ₅ i)) fun i =>
    lt_min (lt_min (hδ₁ i) (hδ₄ i)) (hδ₅ i)
  obtain ⟨ρ₀, hρ₀⟩ := Finite.exists_le fun i => max (max (ρ₁ i) (ρ₄ i)) (ρ₅ i)
  refine ⟨min ε₂ ε₃, C', ρ₀, lt_min hε₂ hε₃, ?_⟩
  intro ρ k B φ H _ _ _ E N N' hρ hk hkr hB hE' hN V T v a s x y z e₁ e₀ e₂ hV L W hT hs he'
  have hi (i : ι) : ρ₁ i ≤ ρ ∧ ρ₄ i ≤ ρ ∧ ρ₅ i ≤ ρ := by
    have h6 := (hρ₀ i).trans hρ
    simp only [max_le_iff] at h6
    exact ⟨h6.1.1, h6.1.2, h6.2⟩
  have hδi (i : ι) : ε₃ ≤ δ₁ i ∧ ε₃ ≤ δ₄ i ∧ ε₃ ≤ δ₅ i := by
    have h6 := hε₃' i
    simp only [le_min_iff] at h6
    exact ⟨h6.1.1, h6.1.2, h6.2⟩
  have hBi (i : ι) {x : ℝ} (hx : ε₃ ≤ x) : Start i x ρ (B i) (φ i) :=
    (hS i).mono (hB i) ((min_le_right _ _).trans hx)
  choose F F' χ P hχ hFχ hF hcoup using fun i => h5 i (hi i).2.2 (hBi i (hδi i).2.2) (hE' i)
  have hk0 : 0 ≤ k := le_trans (by positivity) hk
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun i _ => by positivity
  have hMW : M * W ≤ |M| * W := mul_le_mul_of_nonneg_right (le_abs_self M) hW0
  have hpm (i : ι) {U : ℝ → Y i → SpinorPair} (hU : IsTestField univ U) :
      ‖E i U‖ = pathMean (e i) U := by
    rw [pathMean, ← Real.sqrt_sq (norm_nonneg (E i U)), ← real_inner_self_eq_norm_sq,
      hE' i U U hU hU]
    simp only [real_inner_self_eq_norm_sq]
  -- the modes as operators
  have hNx (i : ι) : F i (χ i (x i)) = N i (x i) :=
    (hFχ i _ _ (hV i).2.1 (hV i).2.2.1).1.trans (hN i _ _ (hV i).2.1 (hV i).2.2.1).1.symm
  have hN' (i : ι) (U : H i) : χ i (adjoint (F' i) U) = adjoint (N' i) U := by
    refine ext_inner_right ℝ fun w => ?_
    rw [(hcoup i).inner_cut, adjoint_inner_left, adjoint_inner_left]
    congr 1
    refine dense_stripPath.induction (P := fun w => F' i (χ i w) = N' i w) ?_
      (isClosed_eq (by fun_prop) (by fun_prop)) w
    rintro w ⟨b, hb, hw⟩
    exact (hFχ i b w hb hw).2.trans (hN i b w hb hw).2.symm
  have hχx (i : ι) : ‖χ i (x i)‖ = √(∫ ζ, ‖cutStrip (η i) (τ i) (a i) ζ‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg (χ i (x i))), (hχ i _ _ (hV i).2.2.1).norm_sq_eq_integral]
    · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
      exact ((((hη i).contDiff j).continuous.comp continuous_re).mul
        (hτ i).contDiff.continuous).smul ((contDiff_piLp 2).1 (hV i).2.1.contDiff j).continuous
    · refine fun ζ hζ => PiLp.ext fun j => ?_
      have h6 : η i j ζ.re = 0 := (hη i).eq_zero fun h7 => hζ
        ⟨by linarith [(hX i).hasBarriers.left j, h7.1],
          by linarith [(hX i).hasBarriers.right j, h7.2]⟩
      simp [cutStrip, h6]
  have h6 (i : ι) := h4 i (hi i).2.1 (hBi i (hδi i).2.1) (hE' i) (hN i) (v := v i) (hV i).1
    (hV i).2.1 (hV i).2.2.1 hk0 (hT i).1
  have h7 := h2 hk hkr (fun i => (hcoup i).mono ((le_max_right _ _).trans (hC i)))
    (V := fun i => E i (V i)) (ℓ := L) (X := fun i => E i fun t y => θ i t y • T i t y) (e := e₀)
    (e₂ := e₂) (a := x) (δ := y) (g := z) (e₁ := e₁) (v := fun i => ‖v i‖)
    (t := fun i => pathMean (e i) fun t y => θ i t y • V i t y)
    (fun i => ⟨V i, v i, (hV i).1, rfl⟩)
    (fun i => ⟨a i, (hV i).2.1, (hV i).2.2.1, (hV i).2.2.2⟩) (fun i => norm_nonneg _) ?_ ?_ ?_ ?_ ?_
    ?_ ?_
  · simpa only [hNx, hN'] using h7
  · -- the further unknowns
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    obtain ⟨-, j1, j2, -⟩ := h3 i ρ (B i) (φ i) (V i) (v i) (hi i).1 (hBi i (hδi i).1) (hV i).1
    rw [← hpm i j1] at j2
    have j3 : C₁ i * ‖L i‖ ≤ (∑ i, C₁ i) * (‖E i (V i)‖ + ‖L i‖ + ‖x i‖ + ‖y i‖) := by
      gcongr
      · exact Finset.sum_nonneg fun i _ => hC₁ i
      · exact Finset.single_le_sum (fun i _ => hC₁ i) (Finset.mem_univ i)
      · linarith [norm_nonneg (E i (V i)), norm_nonneg (x i), norm_nonneg (y i)]
    linarith [pathMean_nonneg (e := e i) (V i)]
  · intro i
    rw [hN']
    exact (h6 i).1
  · intro i
    rw [(h6 i).2.1]
    refine (hT i).2.trans (add_le_add_right ?_ _)
    gcongr
    exact min_le_left _ _
  · intro i
    obtain ⟨a₂, j1, j2, j3, j4⟩ := hF i _ _ (hV i).2.1 (hV i).2.2.1
    rw [hNx, j4]
    refine ((h6 i).2.2.1 a₂ j1 j2 j3).trans ?_
    gcongr
  · intro i
    refine ⟨(hs i).2.1 ▸ hχ i _ _ (hs i).1 |>.unique (hs i).1, ?_⟩
    simpa only [hχx] using (hs i).2.2
  · intro i
    rw [hNx]
    refine (h6 i).2.2.2.trans (add_le_add (add_le_add_left ?_ _) ?_)
    · gcongr
      exact (le_max_left _ _).trans (hC i)
    · gcongr
  · intro i
    have j1 : min ε₂ ε₃ * W ≤ ε₂ * W := by
      gcongr
      exact min_le_left _ _
    exact ⟨(he' i).1.trans j1, (he' i).2.1.trans j1, (he' i).2.2.trans j1⟩

end SeibergWitten.VortexSurface
