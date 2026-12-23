/-
Rigidity of a disc in the coordinates of the collars of the curves.
-/
import Canon.Lemmas.FloerAnalysis.NearbyStrips.ClockRigidity
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeGap

/-!
# Rigidity of a disc in the collars

Near the edges of the strip the points of the tuples are in collars of the curves. In the
coordinates of the collars, a holomorphic map near a disc for which the clocks show the same time
differs from the disc by at most a constant times its imaginary part on the edges.

## Main result

* `SeibergWitten.HeegaardPlug.exists_integral_collar_le`
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.NearbyStrips
open FloerAnalysis.TR HeegaardFloer MeasureTheory Metric Set SymmetricProductSpace Topology
open HeegaardFloer.CurveFamily (IsCurveFamily Crosses)
open scoped ContDiff ENNReal Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- Iterated integrals over a part of a strip. -/
private theorem integral_intervalIntegral_le {F : ℂ → ℝ} (hF : ∀ ζ, 0 ≤ F ζ) {μ a b : ℝ}
    (h : IntegrableOn F {ζ | ζ.re ∈ Icc μ (1 - μ)}) (ha : μ ≤ a) (hab : a ≤ b) (hb : b ≤ 1 - μ) :
    Integrable (fun s => ∫ r in a..b, F ⟨r, s⟩) ∧
      ∫ s, ∫ r in a..b, F ⟨r, s⟩ ≤ ∫ ζ in {ζ | ζ.re ∈ Icc μ (1 - μ)}, F ζ := by
  have h1 : Ioc a b ×ℂ univ ⊆ {ζ : ℂ | ζ.re ∈ Icc μ (1 - μ)} := fun ζ hζ =>
    ⟨ha.trans hζ.1.1.le, hζ.1.2.trans hb⟩
  have h2 := Complex.volume_preserving_equiv_real_prod.symm
  have h3 : Complex.measurableEquivRealProd.symm ⁻¹' (Ioc a b ×ℂ univ) = Ioc a b ×ˢ univ := rfl
  have h4 : volume.restrict (Ioc a b ×ˢ (univ : Set ℝ)) =
      (volume.restrict (Ioc a b)).prod volume := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have h5 := (h2.integrableOn_comp_preimage (MeasurableEquiv.measurableEmbedding _)).2
    (h.mono_set h1)
  have h6 := h2.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _) F (Ioc a b ×ℂ univ)
  rw [h3, IntegrableOn, h4] at h5
  rw [h3, h4] at h6
  simp only [intervalIntegral.integral_of_le hab]
  refine ⟨h5.integral_prod_right, (integral_prod_symm _ h5).symm.trans_le (h6.trans_le ?_)⟩
  exact setIntegral_mono_set h (.of_forall hF) h1.eventuallyLE

/-- Integrals over a collar of an edge of a strip. -/
private theorem integral_collar_le {F : ℂ → ℝ} (hF : ∀ ζ, 0 ≤ F ζ) {μ ℓ σ : ℝ}
    (hc : ContinuousOn F {ζ | ζ.re ∈ Icc μ (1 - μ)}) (h : IntegrableOn F {ζ | ζ.re ∈ Icc μ (1 - μ)})
    (hμ : μ ≤ ℓ) (hℓ : ℓ ≤ 1 / 2) (hσ : σ = 1 ∨ σ = -1) {D : ℝ → ℝ → ℝ} (hD : ∀ s r, 0 ≤ D s r)
    {c : ℝ} (hc0 : 0 ≤ c)
    (hDF : ∀ s, ∀ r ∈ Icc μ ℓ, D s r ≤ c * F ⟨1 / 2 + σ * (1 / 2 - r), s⟩) :
    ∫ s, ∫ r in μ..ℓ, D s r ≤ c * ∫ ζ in {ζ | ζ.re ∈ Icc μ (1 - μ)}, F ζ := by
  obtain ⟨h1, h2⟩ : Integrable (fun s => ∫ r in μ..ℓ, F ⟨1 / 2 + σ * (1 / 2 - r), s⟩) ∧
      ∫ s, ∫ r in μ..ℓ, F ⟨1 / 2 + σ * (1 / 2 - r), s⟩ ≤
        ∫ ζ in {ζ | ζ.re ∈ Icc μ (1 - μ)}, F ζ := by
    rcases hσ with rfl | rfl
    · have h1 (s : ℝ) : ∫ r in μ..ℓ, F ⟨1 / 2 + 1 * (1 / 2 - r), s⟩ =
          ∫ r in (1 - ℓ)..(1 - μ), F ⟨r, s⟩ := by
        rw [← intervalIntegral.integral_comp_sub_left (fun r => F ⟨r, s⟩) 1]
        ring_nf
      simp only [h1]
      exact integral_intervalIntegral_le hF h (by linarith) (by linarith) le_rfl
    · have h1 (r : ℝ) : 1 / 2 + -1 * (1 / 2 - r) = r := by ring
      simp only [h1]
      exact integral_intervalIntegral_le hF h le_rfl hμ (by linarith)
  refine (integral_mono_of_nonneg (.of_forall fun s => intervalIntegral.integral_nonneg hμ
    fun r _ => hD s r) (h1.const_mul c) (.of_forall fun s => ?_)).trans ?_
  · have h3 : ContinuousOn (fun r : ℝ => F ⟨1 / 2 + σ * (1 / 2 - r), s⟩) (Icc μ ℓ) := by
      refine hc.comp (Continuous.continuousOn ?_) fun r hr => ?_
      · exact Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop :
          Continuous fun r : ℝ => (1 / 2 + σ * (1 / 2 - r), s))
      · rcases hσ with rfl | rfl
        · exact ⟨by linarith [hr.2], by linarith [hr.1]⟩
        · exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
    simp only [intervalIntegral.integral_of_le hμ, ← integral_const_mul]
    exact integral_mono_of_nonneg (.of_forall fun r => hD s r)
      ((h3.integrableOn_Icc.mono_set Ioc_subset_Icc_self).const_mul _)
        ((ae_restrict_mem measurableSet_Ioc).mono fun r hr => hDF s r (Ioc_subset_Icc_self hr))
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left h2 hc0

/-- Imaginary parts at an edge, in the coordinates of the collars. -/
private theorem norm_coordIm_sq_le {g : ℕ} {v m : Fin g → ℂ} {K r ε : ℝ} (hK : 0 ≤ K) (hr : 0 ≤ r)
    (hε : r + ‖m‖ ≤ 2 * ε) (h1 : ‖m‖ ≤ K * ‖v‖) (h2 : ‖TorusChart.coordIm g v‖ ≤
      K * (‖TorusChart.coordIm g m‖ + (r + ‖m‖) * ‖m‖)) : ‖TorusChart.coordIm g v‖ ^ 2 ≤
        2 * K ^ 2 * ∑ i, (m i).im ^ 2 + 8 * K ^ 4 * ε ^ 2 * ‖v‖ ^ 2 := by
  have h3 : ‖TorusChart.coordIm g m‖ ^ 2 ≤ ∑ i, (m i).im ^ 2 := by
    refine (Real.le_sqrt (norm_nonneg _)
      (Finset.sum_nonneg fun i _ => sq_nonneg (m i).im)).1 ?_
    exact (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => Real.abs_le_sqrt
      (Finset.single_le_sum (f := fun i => (m i).im ^ 2) (fun i _ => sq_nonneg _)
        (Finset.mem_univ i))
  have h4 : (r + ‖m‖) * ‖m‖ ≤ 2 * ε * (K * ‖v‖) :=
    mul_le_mul hε h1 (norm_nonneg _) ((add_nonneg hr (norm_nonneg _)).trans hε)
  have h5 : ‖TorusChart.coordIm g v‖ ≤ K * (‖TorusChart.coordIm g m‖ + 2 * ε * (K * ‖v‖)) :=
    h2.trans (mul_le_mul_of_nonneg_left (add_le_add_right h4 _) hK)
  refine (pow_le_pow_left₀ (norm_nonneg _) h5 2).trans ?_
  rw [mul_pow]
  have h6 := mul_le_mul_of_nonneg_left ((add_sq_le (a := ‖TorusChart.coordIm g m‖)
    (b := 2 * ε * (K * ‖v‖))).trans (mul_le_mul_of_nonneg_left (add_le_add_left h3 _) zero_le_two))
      (sq_nonneg K)
  linarith

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [Nonempty S] {g : ℕ} {a b : Fin g → Circle → S} {x y : SymmetricProductSpace S g}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {ξ : StripSections g p} {Φ : (ℝ × ℝ) × (Fin g → ℂ) → SymmetricProductSpace S g}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace S g → Fin g → ℂ} {V : Set ((ℝ × ℝ) × (Fin g → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace S g)} {ρ R : ℝ}

/-- **Rigidity of a disc in the collars**: a holomorphic map of a slightly narrower strip near a
disc for which the clocks show the same time differs from the disc by at most a constant times its
imaginary part on the edges. -/
theorem exists_integral_collar_le (hp : 2 < p) (hp' : p ≠ ⊤) (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hΦ : IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ (R + 1)
      (chartLead Φ fun _ => complexStructurePath _) (chartZero Φ fun _ => complexStructurePath _))
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin g → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin g → ℂ) u x y) (hξ : IsSectionOf Φ ρ ξ u)
    {w δ κ ℓ : ℝ} {C : ℕ → ℝ} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}
    {f : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} (hκ : 0 < κ) (hℓ : 0 < ℓ)
    (hP : ∀ j, IsCollar (range (Sum.elim a b j)) w δ (P j))
    (hf : ∀ j, IsEdge (zeroSign j) κ ℓ C (ν j) (f j) ∧ ∀ s, ∀ r ∈ Ioo (-ℓ) ℓ, |(f j (s, r)).im| < δ)
    (hfq : ∀ (j : Fin g ⊕ Fin g) (s : ℝ), ∀ r ∈ Ico 0 ℓ, ∀ p,
      p ∈ points (stripForm u (1 / 2 + zeroSign j * (1 / 2 - r), s)) ↔
        ∃ i, zeroSign i = zeroSign j ∧ p = P i (f i (s, r)))
    (hab : Crosses a b) {m : ℕ}
    {φ : Fin m → OpenPartialHomeomorph S ℂ} {c : Fin m → ℂ} {r : Fin m → ℝ}
    (hφ : ∀ i, φ i ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S ∧ closedBall (c i) (r i) ⊆ (φ i).target)
    {K : Fin m → Set ℂ} (hK : ∀ i, IsCompact (K i) ∧
      ∀ ζ ∈ K i, ζ.re ∈ Ioo 0 1 ∧ stripForm u (ζ.re, ζ.im) ∈ onePoint (φ i) (c i) (r i) g)
    {χ : Fin m → ℂ × ℂ → ℝ} (hχ : ∀ i, ContDiff ℝ ∞ (χ i) ∧ ∀ ζ w, χ i (ζ, w) ≠ 0 → ζ ∈ K i)
    (hker : ∀ η : StripSections g p, linearisation Φ (complexStructurePath _) ξ η = 0 →
      (∀ i, ∫ ζ : ℂ, fderiv ℝ (fun w => χ i (ζ, w)) (c i + coordinate (φ i) (c i) (r i)
        (stripForm u (ζ.re, ζ.im))) (pointVelocity Φ (φ i) (c i) (r i)
          ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im)) (CR.rep η (ζ.re, ζ.im))) = 0) → η = 0) :
    ∃ C ε ℓ' : ℝ, 0 < ε ∧ ℓ' ∈ Ioo 0 ℓ ∧ ∃ O ∈ 𝓝ˢ (diagonal (SymmetricProductSpace S g)),
      ∀ μ ∈ Ioc 0 ε, ∀ γ ∈ Ioc 0 ε, ∀ U : ℂ → SymmetricProductSpace S g,
      IsNearbyStrip g (fun ζ => stripForm u (ζ.re, ζ.im)) O μ U →
      (∀ i, ∃ χ' : ℂ × ℂ → ℝ, ContDiff ℝ 1 χ' ∧ (∀ ζ w, χ' (ζ, w) ≠ 0 → ζ ∈ K i) ∧
        (∀ ζ w, ‖fderiv ℝ (fun w => χ' (ζ, w) - χ i (ζ, w)) w‖ ≤ ε) ∧
        ∫ ζ, χ' (ζ, c i + coordinate (φ i) (c i) (r i) (U ζ)) =
          ∫ ζ : ℂ, χ' (ζ, c i + coordinate (φ i) (c i) (r i) (stripForm u (ζ.re, ζ.im)))) →
      ∀ Y : Fin g ⊕ Fin g → ℝ × ℝ → ℂ, (∀ j, ContinuousOn (Y j) (univ ×ˢ Icc μ ℓ')) →
      (∀ j s, ∀ r ∈ Icc μ ℓ', ‖Y j (s, r) - f j (s, r)‖ ≤ ε) →
      (∀ s, ∀ r ∈ Icc μ ℓ',
        (U ⟨1 - r, s⟩ = SymmetricProductSpace.mk fun i => P (.inl i) (Y (.inl i) (s, r))) ∧
        U ⟨r, s⟩ = SymmetricProductSpace.mk fun i => P (.inr i) (Y (.inr i) (s, r))) →
      let D (j : Fin g ⊕ Fin g) (s r : ℝ) : ℝ := (‖Y j (s, r) - f j (s, r)‖ / Real.cosh (γ * s)) ^ 2
      let E (j : Fin g ⊕ Fin g) (s : ℝ) : ℝ :=
        ((Y j (s, μ) - f j (s, μ)).im / Real.cosh (γ * s)) ^ 2
      ∑ j, ∫ s, ∫ r in μ..ℓ', D j s r ≤ C * ∑ j, ∫ s, E j s ∧ (∑ j, ∫ s, E j s = 0 →
        ∀ ζ : ℂ, ζ.re ∈ Icc μ (1 - μ) → U ζ = stripForm u (ζ.re, ζ.im)) := by
  have : CompactSpace (SymmetricProductSpace S g) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨K₁, ε₁, ℓ₁, hε₁, hℓ₁, h1⟩ := exists_norm_gap_collar_le ha hb h hξ hκ hℓ hP hf hfq
  obtain ⟨K₂, A, r₀, ε₂, hK₂, hr₀, hε₂, O₂, hO₂, h2⟩ :=
    exists_gap_le hp hp' ha hb hu h hΦ hhol hξ hab
  obtain ⟨C₃, ε₃, hC₃, hε₃, O₃, hO₃, h3⟩ := exists_integral_gap_le_of_clocks hp hp' ha hb hu h hΦ
    hhol hξ hab hsm hends hφ hK hχ hker
  obtain ⟨O₄, hO₄, h4⟩ := exists_norm_inverse_sub_le h hu hξ one_pos
  obtain ⟨L, hL, hK₁⟩ : ∃ L, 0 ≤ L ∧ K₁ ≤ L := ⟨max K₁ 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨ℓ', hℓ', hℓ'₁, hℓ'2⟩ : ∃ ℓ' > 0, ℓ' ≤ ℓ₁ ∧ ℓ' ≤ 1 / 2 :=
    ⟨min ℓ₁ (1 / 2), lt_min hℓ₁.1 one_half_pos, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨ε, hε, hεε, hεK⟩ : ∃ ε > 0, ε ≤ min (min ε₁ ε₂) (min ε₃ (min r₀ (ℓ' / 2))) ∧
      8 * L ^ 4 * ε ^ 2 * (2 * (K₂ * (1 + C₃))) ≤ 1 / 2 := by
    have k1 : Tendsto (fun ε : ℝ => 8 * L ^ 4 * ε ^ 2 * (2 * (K₂ * (1 + C₃)))) (𝓝[>] 0) (𝓝 0) := by
      have k2 : Continuous fun ε : ℝ => 8 * L ^ 4 * ε ^ 2 * (2 * (K₂ * (1 + C₃))) := by fun_prop
      have k3 := k2.tendsto 0
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul] at k3
      exact k3.mono_left nhdsWithin_le_nhds
    obtain ⟨ε, k2, k3⟩ := (Eventually.and (Ioc_mem_nhdsGT (show 0 < min (min ε₁ ε₂)
      (min ε₃ (min r₀ (ℓ' / 2))) by positivity)) (k1.eventually_le_const one_half_pos)).exists
    exact ⟨ε, k2.1, k2.2, k3⟩
  simp only [le_min_iff] at hεε
  obtain ⟨⟨hεε₁, hεε₂⟩, hεε₃, hεr, hεℓ⟩ := hεε
  refine ⟨Fintype.card (Fin g ⊕ Fin g) * (L ^ 2 * (C₃ * (4 * L ^ 2))), ε, ℓ', hε,
    ⟨hℓ', hℓ'₁.trans_lt hℓ₁.2⟩, O₂ ∩ O₃ ∩ O₄, inter_mem (inter_mem hO₂ hO₃) hO₄,
      fun μ hμ γ hγ U hU hχU Y hY hYf hUY => ?_⟩
  intro D E
  obtain ⟨hcont, hDi, hEi, hline, -⟩ := h2 μ ⟨hμ.1, hμ.2.trans hεε₂⟩ γ ⟨hγ.1, hγ.2.trans hεε₂⟩ U
    ⟨hU.contMDiffAt, fun ζ hζ => (hU.mem ζ hζ).1.1⟩
  have hN := h3 μ ⟨hμ.1, hμ.2.trans hεε₃⟩ γ ⟨hγ.1, hγ.2.trans hεε₃⟩ U
    ⟨hU.contMDiffAt, fun ζ hζ => (hU.mem ζ hζ).1.2⟩ fun i => by
      obtain ⟨χ', k1, k2, k3, k4⟩ := hχU i
      exact ⟨χ', k1, k2, fun ζ w => (k3 ζ w).trans hεε₃, k4⟩
  set N := ∫ ζ in {ζ | ζ.re ∈ Icc μ (1 - μ)},
    (‖gap Ψ (CR.rep ξ) U ζ‖ / Real.cosh (γ * ζ.im)) ^ 2
  set e := ∫ t, edgeGap Ψ (CR.rep ξ) U μ t / Real.cosh (γ * t) ^ 2
  -- the two sides
  have hside (σ : ℝ) (k : Fin g → Fin g ⊕ Fin g) (hσ : σ = 1 ∧ k = Sum.inl ∨ σ = -1 ∧ k = Sum.inr)
      (s r : ℝ) (hr : r ∈ Icc μ ℓ') : let v := gap Ψ (CR.rep ξ) U ⟨1 / 2 + σ * (1 / 2 - r), s⟩
      (∀ i, ‖Y (k i) (s, r) - f (k i) (s, r)‖ ≤ L * ‖v‖) ∧ (r ≤ ε → ‖TorusChart.coordIm g v‖ ^ 2 ≤
        2 * L ^ 2 * ∑ i, (Y (k i) (s, r) - f (k i) (s, r)).im ^ 2 +
          8 * L ^ 4 * ε ^ 2 * ‖v‖ ^ 2) := by
    intro v
    set y : Fin g → ℂ := fun i => Y (k i) (s, r) - f (k i) (s, r)
    have k1 : ‖y‖ ≤ ε := (pi_norm_le_iff_of_nonneg hε.le).2 fun i => hYf (k i) s r hr
    have k2 := h1 σ k hσ s r ⟨hμ.1.le.trans hr.1, hr.2.trans hℓ'₁⟩ y (k1.trans hεε₁)
    have k3 : gap Ψ (CR.rep ξ) (fun _ => SymmetricProductSpace.mk fun i =>
        P (k i) (f (k i) (s, r) + y i)) ⟨1 / 2 + σ * (1 / 2 - r), s⟩ = v := by
      have k4 : U ⟨1 / 2 + σ * (1 / 2 - r), s⟩ = SymmetricProductSpace.mk fun i =>
          P (k i) (f (k i) (s, r) + y i) := by
        simp only [y, add_sub_cancel]
        rcases hσ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [← (hUY s r hr).1]
          ring_nf
        · rw [← (hUY s r hr).2]
          ring_nf
      rw [gap, ← k4]
      rfl
    rw [k3] at k2
    have k4 : ‖y‖ ≤ L * ‖v‖ := k2.2.1.trans (mul_le_mul_of_nonneg_right hK₁ (norm_nonneg _))
    refine ⟨fun i => (norm_le_pi_norm y i).trans k4, fun hrε => norm_coordIm_sq_le hL
      (hμ.1.le.trans hr.1) (by linarith) k4 (k2.2.2.trans (mul_le_mul_of_nonneg_right hK₁ ?_))⟩
    have := hμ.1.le.trans hr.1
    positivity
  have hμ2 : μ ≤ ℓ' / 2 := hμ.2.trans hεℓ
  have hμℓ : μ ≤ ℓ' := hμ2.trans (half_le_self hℓ'.le)
  have hN0 : 0 ≤ N := integral_nonneg fun _ => sq_nonneg _
  have he0 : 0 ≤ e := integral_nonneg fun t =>
    div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  -- the collars
  have hcollar (σ : ℝ) (k : Fin g → Fin g ⊕ Fin g)
      (hσ : σ = 1 ∧ k = Sum.inl ∨ σ = -1 ∧ k = Sum.inr) (i : Fin g) :
      ∫ s, ∫ r in μ..ℓ', D (k i) s r ≤ L ^ 2 * N := by
    refine integral_collar_le (F := fun ζ => (‖gap Ψ (CR.rep ξ) U ζ‖ / Real.cosh (γ * ζ.im)) ^ 2)
      (fun _ => sq_nonneg _) ?_ hDi hμℓ hℓ'2 (hσ.imp And.left And.left) (fun _ _ => sq_nonneg _)
        (sq_nonneg L) fun s r hr => ?_
    · exact (hcont.norm.div (by fun_prop) fun ζ _ => (Real.cosh_pos _).ne').pow 2
    · rw [← mul_pow, ← mul_div_assoc]
      exact pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (Real.cosh_pos _).le)
        (div_le_div_of_nonneg_right ((hside σ k hσ s r hr).1 i) (Real.cosh_pos _).le) 2
  -- the edges
  have hE (j : Fin g ⊕ Fin g) : Integrable (E j) := by
    have k1 : Continuous fun s => Y j (s, μ) - f j (s, μ) :=
      ((hY j).comp_continuous (f := fun s => (s, μ)) (by fun_prop) fun s =>
        ⟨mem_univ _, le_rfl, hμℓ⟩).sub ((hf j).1.contDiffOn.continuousOn.comp_continuous
          (f := fun s => (s, μ)) (by fun_prop) fun s =>
            ⟨mem_univ _, by linarith [hμ.1], (hμℓ.trans hℓ'₁).trans_lt hℓ₁.2⟩)
    have k2 : E j = fun s => (Y j (s, μ) - f j (s, μ)).im ^ 2 * (Real.cosh (γ * s) ^ 2)⁻¹ := by
      funext s
      rw [← div_eq_mul_inv, ← div_pow]
    rw [k2]
    refine (integrable_inv_cosh_sq hγ.1.ne').bdd_mul (c := ε ^ 2)
      ((Complex.continuous_im.comp k1).pow 2).aestronglyMeasurable (.of_forall fun s => ?_)
    rw [norm_pow, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_im_le_norm _).trans (hYf j s μ ⟨le_rfl, hμℓ⟩)) 2
  have hedge : e ≤ 2 * L ^ 2 * (∑ j, ∫ s, E j s) + 8 * L ^ 4 * ε ^ 2 * (2 * (K₂ * (e + N))) := by
    obtain ⟨k1, k2⟩ := hline 1 (.inl rfl) μ ⟨le_rfl, hμ.2.trans hεr⟩
    obtain ⟨k3, k4⟩ := hline (-1) (.inr rfl) μ ⟨le_rfl, hμ.2.trans hεr⟩
    have k5 : Integrable fun s => ∑ j, E j s := integrable_finsetSum _ fun j _ => hE j
    refine (integral_mono hEi ((k5.const_mul (2 * L ^ 2)).add
      ((k1.add k3).const_mul (8 * L ^ 4 * ε ^ 2))) fun t => ?_).trans ?_
    · have k6 := (hside 1 Sum.inl (.inl ⟨rfl, rfl⟩) t μ ⟨le_rfl, hμℓ⟩).2 hμ.2
      have k7 := (hside (-1) Sum.inr (.inr ⟨rfl, rfl⟩) t μ ⟨le_rfl, hμℓ⟩).2 hμ.2
      simp only [Pi.add_apply, E, div_pow, Fintype.sum_sum_type, ← Finset.sum_div, ← add_div,
        mul_div_assoc']
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      rw [edgeGap]
      rw [show 1 / 2 + 1 * (1 / 2 - μ) = 1 - μ by ring] at k6 ⊢
      rw [show 1 / 2 + -1 * (1 / 2 - μ) = μ by ring] at k7 ⊢
      linarith
    · rw [integral_add' (k5.const_mul _) ((k1.add k3).const_mul _), integral_const_mul,
        integral_const_mul, integral_add' k1 k3, integral_finsetSum _ fun j _ => hE j]
      refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) _
      linarith
  have he : e ≤ 4 * L ^ 2 * ∑ j, ∫ s, E j s := by
    have k1 : 8 * L ^ 4 * ε ^ 2 * (2 * (K₂ * (e + N))) ≤ 1 / 2 * e := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hεK he0)
      have k2 := mul_le_mul_of_nonneg_left hN
        (by positivity : 0 ≤ 8 * L ^ 4 * ε ^ 2 * (2 * K₂))
      linarith
    linarith
  have hNX : N ≤ C₃ * (4 * L ^ 2) * ∑ j, ∫ s, E j s := by
    rw [mul_assoc]
    exact hN.trans (mul_le_mul_of_nonneg_left he hC₃)
  refine ⟨?_, fun hX ζ hζ => ?_⟩
  · refine (Finset.sum_le_card_nsmul _ _ (L ^ 2 * N) fun j _ => ?_).trans ?_
    · rcases j with i | i
      · exact hcollar 1 Sum.inl (.inl ⟨rfl, rfl⟩) i
      · exact hcollar (-1) Sum.inr (.inr ⟨rfl, rfl⟩) i
    · rw [Finset.card_univ, nsmul_eq_mul, mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNX (sq_nonneg L))
        (Nat.cast_nonneg _)
  · rw [hX, mul_zero] at hNX
    have k1 : {ζ : ℂ | ζ.re ∈ Icc μ (1 - μ)} ⊆
        closure (interior {ζ : ℂ | ζ.re ∈ Icc μ (1 - μ)}) := by
      change re ⁻¹' Icc μ (1 - μ) ⊆ closure (interior (re ⁻¹' Icc μ (1 - μ)))
      rw [Complex.interior_preimage_re, Complex.closure_preimage_re, interior_Icc,
        closure_Ioo (by linarith : μ < 1 - μ).ne]
    have k2 := Measure.eqOn_of_ae_eq ((integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hDi).1
      (hNX.antisymm hN0)) ((hcont.norm.div (by fun_prop) fun ζ _ => (Real.cosh_pos _).ne').pow 2)
        continuousOn_const k1 hζ
    have k3 : gap Ψ (CR.rep ξ) U ζ = 0 := by
      simpa [(Real.cosh_pos _).ne'] using k2
    have hζs : (ζ.re, ζ.im) ∈ strip :=
      ⟨⟨hμ.1.le.trans hζ.1, hζ.2.trans (sub_le_self 1 hμ.1.le)⟩, mem_univ _⟩
    have k4 := (h.right_inv _ (h4 _ hζs _ (hU.mem ζ hζ).2).1).2
    rw [sub_eq_zero.1 k3, ← hξ.2 _ hζs] at k4
    exact k4.symm

end SeibergWitten.HeegaardPlug
