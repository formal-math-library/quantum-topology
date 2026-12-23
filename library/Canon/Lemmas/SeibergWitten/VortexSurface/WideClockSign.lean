/-
The sign of the clock of a holomorphic curve with a wide strip.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CoupledBounds
import Canon.Lemmas.SeibergWitten.VortexSurface.CoupledSign
import Canon.Lemmas.SeibergWitten.VortexSurface.PairClock
import Canon.Lemmas.SeibergWitten.VortexSurface.WideClock
import Canon.Lemmas.SeibergWitten.VortexSurface.WidePair

/-!
# The sign of a clock

The linearised monopole equations near a holomorphic curve and the equation for functions on its
wide strip are both invertible with a clock. The two clocks have opposite signs: where the function
has the clock one, its mode has a negative one, up to values of the formal adjoint.

## Main result

* `SeibergWitten.VortexSurface.WideCurve.exists_clock_lt_zero`
-/

open Complex ContinuousLinearMap FloerAnalysis Manifold MeasureTheory Metric
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot SeibergWitten.DiscSurface
open SeibergWitten.LargeField SeibergWitten.VortexLine Set
open scoped BoundedContinuousFunction ContDiff Quaternion RealInnerProductSpace
open private changeInterval_pageStripTerm abs_intervalMass_le from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.LayerSolutions

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- Vectors with the inner products of test fields depend linearly on them. -/
theorem map_smul_add_smul_of_inner (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ι : (ℝ → Y → SpinorPair) → H}
    (hι : ∀ V W, IsTestField univ V → IsTestField univ W →
      ⟪ι V, ι W⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, W p.1 p.2⟫ ∂(volume.prod (frameVolume e)))
    {V W : ℝ → Y → SpinorPair} (hV : IsTestField univ V) (hW : IsTestField univ W) (s s' : ℝ) :
    ι (fun t y => s • V t y + s' • W t y) = s • ι V + s' • ι W := by
  have := isFiniteMeasure_frameVolume he
  have h1 {V : ℝ → Y → SpinorPair} (hV : IsTestField univ V) :
      MemLp (fun x : ℝ × Y => V x.1 x.2) 2 (volume.prod (frameVolume e)) :=
    hV.1.continuous.memLp_of_hasCompactSupport hV.2.1
  obtain ⟨J, -, hJ⟩ := exists_fieldOperator he hι
  rw [← (hJ V _ hV).1 (h1 hV).coeFn_toLp, ← (hJ W _ hW).1 (h1 hW).coeFn_toLp, ← map_smul,
    ← map_smul, ← map_add]
  refine ((hJ _ _ (hV.smul_add_smul hW s s')).1 ?_).symm
  filter_upwards [Lp.coeFn_add (s • (h1 hV).toLp) (s' • (h1 hW).toLp),
    Lp.coeFn_smul s (h1 hV).toLp, Lp.coeFn_smul s' (h1 hW).toLp, (h1 hV).coeFn_toLp,
    (h1 hW).coeFn_toLp] with x h2 h3 h4 h5 h6
  rw [h2, Pi.add_apply, h3, h4, Pi.smul_apply, Pi.smul_apply, h5, h6]

namespace WideCurve

/-- The solutions on the wide strip are bounded by the linearised equation and by the clock. -/
private theorem exists_norm_timeGreen_le (g : ℕ) {K κ : ℝ} (hK : 0 < K) (hκ : 0 < κ) (A : ℝ) :
    ∃ C, ∃ L₀ > 0, ∀ {r α β : ℝ} {B : Fin g → Set ℝ} {m m' c c' : Fin g → ℝ × ℝ →ᵇ ℝ}
      {S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}
      {θ : SquarePaths (IntervalFunctions g 0 1) →L[ℝ] Fin 1 → ℝ}, 0 < r → α ∈ Icc (-L₀) 0 →
      β ∈ Icc 1 (1 + L₀) → (∀ j, IsSlowWall K κ r α β (B j) (m j) (m' j) (c j) (c' j)) → ‖S‖ ≤ A →
      ‖θ‖ ≤ A →
      (clockOperator (timeGreen (intervalInverse 0 1)) (pageStripTerm 0 1 S) θ).IsInvertible →
      (∀ x, ‖x‖ ≤ A * ‖clockOperator (timeGreen (intervalInverse 0 1)) (pageStripTerm 0 1 S) θ x‖) →
        ∀ x, ‖timeGreen (intervalInverse α β) x‖ ≤ C * ‖clockOperator
          (timeGreen (intervalInverse α β)) (sliceTerm α β (wallField m c) + pageStripTerm α β S)
            (θ ∘L (changeInterval α β 0 1).compLpL 2 volume) x‖ := by
  obtain ⟨C, L₀, hL₀, h⟩ := exists_isInvertible_clockOperator g hK hκ (|A| + 4) (Fin 1 → ℝ)
  refine ⟨C, L₀, hL₀, fun {r α β B m m' c c' S θ} hr hα hβ hw hS hθ hi hθA x => ?_⟩
  have hA : A ≤ |A| + 4 := (le_abs_self A).trans (le_add_of_nonneg_right (by norm_num))
  obtain ⟨hm, hm'⟩ := abs_intervalMass_le hα hβ
  have hb : ‖pageStripTerm α β S‖ ≤ |A| + 4 :=
    (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity) _).trans
      (add_le_add (hS.trans (le_abs_self A)) hm)
  refine (h (b := pageStripTerm α β S) (b' := pageStripTerm 0 1 S) (θ := θ) hr le_rfl hα hβ hw
    (hθ.trans hA) (fun t => ((pageStripTerm α β S).norm_coe_le_norm t).trans hb) (fun t x => ?_) hi
    fun x => (hθA x).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))).2 x
  rw [changeInterval_pageStripTerm (Icc_subset_Icc hα.2 hβ.1), norm_smul]
  refine mul_le_mul_of_nonneg_right (hm'.trans ?_) (norm_nonneg x)
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg A)) hL₀.le

/-- One clock as a real number. -/
private theorem clockOperator_funUnique {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (R : SquarePaths H →L[ℝ] SquarePaths H) (b : ℝ →ᵇ H →L[ℝ] H)
    (θ : SquarePaths H →L[ℝ] Fin 1 → ℝ) :
    let w := (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ : (Fin 1 → ℝ) →L[ℝ] ℝ) ∘L θ
    ‖w‖ ≤ ‖θ‖ ∧ ((clockOperator R b θ).IsInvertible → (clockOperator R b w).IsInvertible) ∧
      ∀ x, ‖clockOperator R b w x‖ = ‖clockOperator R b θ x‖ := by
  intro w
  have h1 (v : Fin 1 → ℝ) : ‖v 0‖ = ‖v‖ := le_antisymm (norm_le_pi_norm v 0)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by rw [Subsingleton.elim i 0])
  have h2 (x : SquarePaths H) : w x = θ x 0 := rfl
  refine ⟨w.opNorm_le_bound (norm_nonneg _) fun x => ?_, fun h => ?_, fun x => ?_⟩
  · rw [h2, h1]
    exact θ.le_opNorm x
  · exact (ContinuousLinearMap.isInvertible_equiv (f := (ContinuousLinearEquiv.refl ℝ _).prodCongr
      (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ))).comp h
  · change ‖(greenOperator R b x, w (R x))‖ = ‖(greenOperator R b x, θ (R x))‖
    rw [Prod.norm_mk, Prod.norm_mk, h2, h1]

/-- **Variations beside the vectors between** the mode of a function on the strip and the one of the
clock, in a Hilbert space. -/
private theorem IsClock.exists_norm_add_le [T2Space Y]
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {g n : ℕ} {K K₁ κ A r ℓ α β h κ₀ D : ℝ} {f : ℂ → ℝ}
    {p q q' : Fin g → Bool → ℝ} {X : WideCurve Y g} {Z₀ : Set (ℝ × Y)}
    {G : Fin n → ℝ → ℝ → Y → SpinorPair}
    {Start : ℝ → ℝ → (ℝ → Y → ℍ[ℝ]) → (ℝ → Y → ℍ[ℝ]) → Prop} {b : ℝ → ℝ} {η : Y → Fin 3 → ℝ}
    {T : Set ℂ} {θ : SquarePaths (IntervalFunctions g 0 1) →L[ℝ] Fin 1 → ℝ}
    (hc : X.IsClock he u D b η T θ) (hX : X.IsWide he u K κ A r ℓ α β h p q q') (hr : 0 ≤ r)
    (hf : IsProfile κ₀ f) (hκ₀ : 0 < κ₀) (hT : Disjoint T X.Z)
    (hS : X.IsStartClass he u κ₀ f K₁ r q q' Z₀ G Start) :
    ∃ K' δ ρ₀ : ℝ, 0 < δ ∧ ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {ρ : ℝ} {B φ : ℝ → Y → ℍ[ℝ]},
      ρ₀ ≤ ρ → Start δ ρ B φ → (∀ V W, IsTestField univ V → IsTestField univ W →
        ⟪ι V, ι W⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, W p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      ∀ {V : ℝ → Y → SpinorPair} {c : Fin n → ℝ} {a : ℂ → EuclideanSpace ℂ (Fin g)} (s s' : ℝ),
      IsTestField univ V → IsTestField univ (borderedHessian he u B φ (fun i => G i ρ) V c) →
      IsTestField univ (X.mode he u κ₀ f ρ a) →
      IsTestField univ
        (unitMode he u X.v κ₀ f X.σ X.d X.foot (clockNormal he u X.v X.σ b η) ρ) →
      (∀ j, IsPlaneTest (stripPart r X.Z q' j) fun z => a z j) →
      (∀ j z, z.re ∉ Ioo (q j false) (q j true) → a z j = 0) →
      let F := s • ι (X.mode he u κ₀ f ρ a) + s' •
        ι (unitMode he u X.v κ₀ f X.σ X.d X.foot (clockNormal he u X.v X.σ b η) ρ)
      ‖ι V‖ + ‖c‖ ≤ K' * ‖ι (borderedHessian he u B φ (fun i => G i ρ) V c) + F‖ +
        (K₁ + 1) * ‖F‖ := by
  obtain ⟨K', δ, ρ₀, hδ, h1⟩ := hc.exists_pathMean_le_add hX hr hf hκ₀ hT hS
  refine ⟨K', δ, ρ₀, hδ, ?_⟩
  intro H _ _ _ ι ρ B φ hρ hst hι V c a s s' hV hL hm hm' ha ha0
  have h2 := h1 ρ B φ V c a s s' hρ hst hV ha ha0
  have h3 := map_smul_add_smul_of_inner he hι hm hm' s s'
  have h4 := hm.smul_add_smul hm' s s'
  have h5 := map_smul_add_smul_of_inner he hι hL h4 1 1
  have h6 := hL.smul_add_smul h4 1 1
  simp only [one_smul] at h5 h6
  simp only [← h3, ← h5, norm_eq_pathMean_of_inner hι hV, norm_eq_pathMean_of_inner hι h4,
    norm_eq_pathMean_of_inner hι h6]
  exact h2

universe u v

/-- **The sign of the clock** of a holomorphic curve. The solution on the wide strip for which the
clock is one is carried to a field. This is a value of the formal adjoint of the linearised
equations near the curve, up to a negative multiple of the clock. -/
theorem exists_clock_lt_zero (g : ℕ) {K κ A ℓ : ℝ} (hK : 0 < K) (hκ : 0 < κ) (hA : 0 ≤ A)
    (hℓ : 0 < ℓ) (K₁ : ℝ) : ∃ L₀ h₀ r₀ : ℝ, 0 < L₀ ∧ 0 < r₀ ∧
    ∀ Z : Set ℂ, Z.Finite → (∀ z ∈ Z, z.re ∈ Ioo (0 : ℝ) 1) → ∃ δ > 0, ∀ τ : ℂ → ℝ,
      IsPointCutoff δ Z τ → ∃ t > 0,
    ∀ {Y : Type u} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
      [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y} {r α β h κ₀ : ℝ} {p q q' : Fin g → Bool → ℝ}
      {X : WideCurve Y g} {b : ℝ → ℝ} {η : Y → Fin 3 → ℝ} {T : Set ℂ}
      {θ : SquarePaths (IntervalFunctions g 0 1) →L[ℝ] Fin 1 → ℝ} {ξ : Fin g → ℝ → ℝ}
      {f : ℂ → ℝ} {Z₀ : Set (ℝ × Y)} {G : Fin 0 → ℝ → ℝ → Y → SpinorPair}
      {Start : ℝ → ℝ → (ℝ → Y → ℍ[ℝ]) → (ℝ → Y → ℍ[ℝ]) → Prop},
      0 < r → r ≤ r₀ → α ∈ Icc (-L₀) 0 → β ∈ Icc 1 (1 + L₀) → h₀ ≤ h →
      X.IsWide he u K κ A r ℓ α β h p q q' → X.Z ⊆ thickening t Z → X.IsClock he u A b η T θ →
      (∀ z ∈ T, τ z = 1) → IsEdgeCutoff p q ξ → IsProfile κ₀ f → 0 < κ₀ →
      X.IsStartClass he u κ₀ f K₁ r q q' Z₀ G Start → ∃ ε δ' ρ₀ : ℝ, 0 < ε ∧ 0 < δ' ∧
    ∀ {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {R : SquarePaths H →L[ℝ] SquarePaths H}
      {B : ℝ →ᵇ H →L[ℝ] H} {ρ m : ℝ} {A' φ : ℝ → Y → ℍ[ℝ]}
      {N : SquarePaths (IntervalFunctions g α β) →L[ℝ] SquarePaths H}
      {S : SquarePaths H × (Fin 0 → ℝ) →L[ℝ] SquarePaths H × (Fin 1 → ℝ)},
      ρ₀ ≤ ρ → Start δ' ρ A' φ → (∀ V W, IsTestField univ V → IsTestField univ W →
        ⟪ι V, ι W⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, W p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      IsPairOperator he u ι R B A' φ →
      (∀ {a : ℂ → EuclideanSpace ℂ (Fin g)} {x y : SquarePaths (IntervalFunctions g α β)},
        IsStripTest α β a → IsPlanePath a x →
        IsPlanePath (wideOperator X.S X.m X.c a) y →
          ‖N x - ι (X.mode he u κ₀ f ρ (cutStrip ξ τ a))‖ ≤ ε * (‖x‖ + ‖y‖)) →
      (∀ x, S x = (greenOperator R B x.1, fun _ => ⟪ι (clockField he b η), R x.1⟫)) →
      S.IsInvertible → 0 < m → ∀ {x y} {s : ℝ}, clockOperator (timeGreen (intervalInverse α β))
        (sliceTerm α β (wallField X.m X.c) + pageStripTerm α β X.S)
          (θ ∘L (changeInterval α β 0 1).compLpL 2 volume) x = (0, 1) →
        greenOperator (adjoint R) (adjointTerm B) y + s • ι (clockField he b η) =
          m • N (timeGreen (intervalInverse α β) x) → s < 0 := by
  obtain ⟨B₀, hB₀, hblock⟩ := exists_isCoupledPair.{0, u, v} g hK hκ hA hℓ ℝ
  obtain ⟨C₁, L₁, hL₁, hgreen⟩ := exists_norm_timeGreen_le g hK hκ A
  obtain ⟨D, hD⟩ : ∃ D, D = max (2 * A) (max C₁ 1) := ⟨_, rfl⟩
  have hD1 : 1 ≤ D := hD ▸ (le_max_right _ _).trans (le_max_right _ _)
  have hDA : 2 * A ≤ D := hD ▸ le_max_left _ _
  have hDC : C₁ ≤ D := hD ▸ (le_max_left _ _).trans (le_max_right _ _)
  have hD0 : 0 < D := one_pos.trans_le hD1
  obtain ⟨ε₁, hε₁, hsign⟩ := VortexSurface.exists_clock_lt_zero.{v, 0, 0} (A := D) hD0 hB₀
    (Real.sqrt_nonneg K)
  obtain ⟨ε, hε, hsign⟩ := hsign ((1 + (0 : ℕ)) * (|K₁| + 1)) (by positivity)
  obtain ⟨L₂, h₀, r₀, hL₂, hr₀, hblock⟩ := hblock ε₁ hε₁ ε hε ε hε
  refine ⟨min L₁ L₂, h₀, r₀, by positivity, hr₀, fun Z hZ hZ1 => ?_⟩
  obtain ⟨δ, hδ, hblock⟩ := hblock Z hZ hZ1
  refine ⟨δ, hδ, fun τ hτ => ?_⟩
  obtain ⟨t, ht, hblock⟩ := hblock τ hτ
  refine ⟨t, ht, ?_⟩
  intro Y _ _ _ _ _ _ _ e he u r α β h κ₀ p q q' X b η T θ ξ f Z₀ G Start hr hrr hα hβ hh hX hXZ hc
    hT hξ hf hκ₀ hS
  have hα' (L : ℝ) (hL : min L₁ L₂ ≤ L) : α ∈ Icc (-L) 0 ∧ β ∈ Icc 1 (1 + L) :=
    ⟨⟨by linarith [hα.1], hα.2⟩, ⟨hβ.1, by linarith [hβ.2]⟩⟩
  have hαL₁ := hα' L₁ (min_le_left _ _)
  have hαL₂ := hα' L₂ (min_le_right _ _)
  obtain ⟨D₁, m', c', hw⟩ := hX.exists_isSlowWall
  have hgreen := hgreen hr hαL₁.1 hαL₁.2 (fun j => (hw j).1) hX.norm_le hc.norm_le hc.isInvertible
    hc.norm_le_mul
  obtain ⟨k1, k2, k3⟩ := clockOperator_funUnique (timeGreen (intervalInverse 0 1))
    (pageStripTerm 0 1 X.S) θ
  obtain ⟨η₂, τ₂, C, δ', ρ₀, hδ', hcut, hττ, hrest, hblock⟩ := hblock hr hrr hαL₂.1 hαL₂.2 hf hκ₀
    hh hX hXZ (k1.trans hc.norm_le) (k2 hc.isInvertible) (fun x => (k3 x).symm ▸ hc.norm_le_mul x)
    hξ hS
  have hTZ : Disjoint T X.Z := hcut.disjoint.mono_left fun z hz => subset_tsupport _ (by
    rw [Function.mem_support, hττ z (by simp [hT z hz])]
    exact one_ne_zero)
  obtain ⟨K', δ₂, ρ₁, hδ₂, hV⟩ := IsClock.exists_norm_add_le.{_, v} hc hX hr.le hf hκ₀ hTZ hS
  obtain ⟨C₂, hC₂, habs⟩ := hc.exists_abs_sub_le hX hr.le hf hκ₀ hTZ hα.2 hβ.1
  obtain ⟨ρ₂, hmean⟩ := hc.exists_pathMean_le hX hr.le hf hκ₀ hTZ
  obtain ⟨m₀, hm₀, hμ⟩ := hX.exists_le_strength
  obtain ⟨N₀, hN₀, C₃, ρ₃, hC₃, hclock⟩ :=
    hX.isCurveSetting.exists_abs_integral_clockField_add_le hf hκ₀ hX.strength hm₀ hμ
      hX.exists_strength_sub_le hc.contDiff hc.hasCompactSupport hc.contMDiff hc.tsupport_subset
      hX.isTransverseSection
  obtain ⟨C₄, -, hmode⟩ := hX.exists_abs_integral_mode_sub_le hf hκ₀
  obtain ⟨ε', hε', hsign⟩ := hsign (max (max C K') 0) (le_max_right _ _)
  refine ⟨ε', min δ' (min δ₂ 1),
    max (max ρ₀ ρ₁) (max (max ρ₂ ρ₃) (max 1 (max (C₂ / ε') (C₃ / ε')))), hε', by positivity, ?_⟩
  intro H _ _ _ ι R B ρ m A' φ N S hρ hst hι hR hN hS₂ hSi hm x y s hx hy
  simp only [max_le_iff] at hρ
  obtain ⟨⟨hρ0, hρ1⟩, ⟨hρ2, hρ3⟩, hρ4, hρ5, hρ6⟩ := hρ
  have hρpos : 0 < ρ := one_pos.trans_le hρ4
  have hst0 := hS.mono hst (min_le_left _ _)
  have hst2 := hS.mono hst ((min_le_right _ _).trans (min_le_left _ _))
  have hst1 := hS.isNear (hS.mono hst ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨F, F', χ, P, Q, hpair, hF⟩ := hblock hρ0 hst0 hι
  obtain ⟨hf₀, hf₀A⟩ := hmean ρ hρ2
  set f₀ := unitMode he u X.v κ₀ f X.σ X.d X.foot (clockNormal he u X.v X.σ b η) ρ with hf₀_def
  have hC : C ≤ max (max C K') 0 := (le_max_left _ _).trans (le_max_left _ _)
  have hbord (V : ℝ → Y → SpinorPair) (c : Fin 0 → ℝ) :
      borderedHessian he u A' φ (fun i => G i ρ) V c = pathHessian he u (-1) A' φ V := by
    ext1 t
    ext1 y
    simp [borderedHessian]
  have hfn : ‖ι f₀‖ ≤ 2 * A := (norm_eq_pathMean_of_inner hι hf₀).trans_le hf₀A
  have hcutξ (a : ℂ → EuclideanSpace ℂ (Fin g)) (ha : IsStripTest α β a) (j : Fin g) :
      IsPlaneTest (stripPart r X.Z q' j) fun z => cutStrip ξ τ a z j := by
    refine isPlaneTest_cutStrip hr hξ.contDiff (fun j s hs => hξ.eq_zero fun h => hs ?_) hτ.contDiff
      (hcut.disjoint.mono_left (closure_minimal (fun z hz => subset_tsupport _ (by
        rw [Function.mem_support, hττ z hz]
        exact one_ne_zero)) isClosed_closure)) ha.contDiff ha.hasCompactSupport j
    exact ⟨by linarith [(hX.hasBarriers.left j).2.1, h.1],
      by linarith [(hX.hasBarriers.right j).2.2.1, h.2]⟩
  have hcut₂ (a : ℂ → EuclideanSpace ℂ (Fin g)) (ha : IsStripTest α β a) (j : Fin g) :
      IsPlaneTest (stripPart r X.Z q' j) fun z => cutStrip η₂ τ₂ a z j :=
    isPlaneTest_cutStrip hr (fun j => (hcut.edge j).1) (fun j => (hcut.edge j).2.2.2) hcut.contDiff
      hcut.disjoint ha.contDiff ha.hasCompactSupport j
  refine hsign (hpair.mono le_rfl le_rfl le_rfl hC) (c := ι (clockField he b η)) (f := D⁻¹ • ι f₀)
    (m := D * (N₀ / ρ)) ?_ ?_ ?_ ?_ ?_ ?_ hS₂ hSi (by positivity) ?_ hm hx hy
  · exact (dense_wideGraph hα.2 hβ.1 X.S X.m X.c).mono fun x hx => hrest _ _ hx
  · refine hR.dense_adjoint.mono ?_
    rintro w ⟨V, hV', hw⟩
    refine ⟨0, _, ⟨V, 0, hV', by rw [hw]⟩, ?_⟩
    rw [hR.adjoint_apply_eq hV' hw, hbord, sub_self, norm_zero]
    positivity
  · rintro x y z ⟨a, ha, hax, hay, -⟩
    obtain ⟨⟨e2, -⟩, e1, -⟩ := hF a x ha hax
    refine ⟨?_, ?_, fun s hs {V c ℓ'} hVℓ => ?_⟩
    · rw [e1]
      exact hN ha hax hay
    · have h1 := habs ρ a (cutStrip η₂ τ₂ a) x hρ4 ha hax (hcut₂ a ha)
        (norm_cutStrip_le (fun j => (hcut.edge j).2.1) hcut.mem_Icc a) fun z hz hz1 => by
          ext j
          have h2 : z.re ∈ Icc (q' j false) (q' j true) := by
            obtain ⟨-, l1, l2, l3⟩ := hX.hasBarriers.left j
            obtain ⟨r1, r2, r3, -⟩ := hX.hasBarriers.right j
            exact ⟨by linarith [hz1.1], by linarith [hz1.2]⟩
          simp [cutStrip, (hcut.edge j).2.2.1 _ h2, hττ z (by simp [hT z hz])]
      rw [real_inner_smul_left, mul_inv_cancel_left₀ hD0.ne', e2,
        hι _ _ hf₀ (hmode ρ _ _ hρ4 (hcut₂ a ha) (hcut₂ a ha)).1]
      have h2 : C₂ / ρ * ‖x‖ ≤ ε' * (‖x‖ + ‖y‖) := by
        refine mul_le_mul ((div_le_comm₀ hε' hρpos).1 hρ5)
          (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _) hε'.le
      have h3 := neg_le_of_abs_le (h1.trans h2)
      change θ ((changeInterval α β 0 1).compLpL 2 volume x) 0 ≤ _
      linarith
    · obtain ⟨V, c, hV', h1⟩ := hVℓ
      simp only [Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl, rfl⟩ := h1
      have h2 := hV (c := c) hρ1 hst2 hι s ((1 - s) * D⁻¹) hV' (by
        rw [hbord]
        exact hV'.pathHessian hX.isCurveSetting.contMDiff_field hX.isCurveSetting.field_ne_zero
          hst1.contMDiff_form hst1.contMDiff_spinor (-1))
        (hmode ρ _ _ hρ4 (hcutξ a ha) (hcutξ a ha)).1 hf₀ (hcutξ a ha)
        fun j z hz => by simp [cutStrip, hξ.eq_zero hz]
      have h3 : ‖c‖ = ‖(c : Fin 0 → ℝ)‖ := (norm_eq_zero.2 (Subsingleton.elim c 0)).trans
        (norm_eq_zero.2 (Subsingleton.elim (c : Fin 0 → ℝ) 0)).symm
      rw [e1, smul_smul, h3]
      refine h2.trans (add_le_add (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)))
      · exact (le_max_right _ _).trans (le_max_left _ _)
      · simpa using le_abs_self K₁
  · rw [norm_smul, norm_inv, Real.norm_of_nonneg hD0.le, inv_mul_le_iff₀ hD0]
    exact hfn.trans (hDA.trans (le_mul_of_one_le_left hD0.le hD1))
  · refine (opNorm_comp_le _ _).trans ?_
    have h1 : ‖(changeInterval α β 0 1 : IntervalFunctions g α β →L[ℝ] _).compLpL 2
        (volume : Measure ℝ)‖ ≤ 1 := (norm_compLpL_le _).trans norm_changeInterval_le
    exact (mul_le_of_le_one_right (norm_nonneg _) h1).trans (hc.norm_le.trans (by linarith))
  · exact fun x => (hgreen x).trans (mul_le_mul_of_nonneg_right hDC (norm_nonneg _))
  · intro w hw
    obtain ⟨D', hclock⟩ := hclock ρ hρ3
    have h1 := hR.abs_inner_add_le hX.isCurveSetting.contMDiff_field
      hX.isCurveSetting.field_ne_zero hst1.contMDiff_form hst1.contMDiff_spinor hι
      (isTestField_clockField hc.contDiff hc.hasCompactSupport hc.contMDiff) hf₀
      (m := N₀ / ρ) (E := N₀ / ρ * (C₃ / ρ)) (D := D') (fun V hV =>
        (hclock A' φ hst1.contMDiff_form hst1.contMDiff_spinor hst1.norm_sub_le V hV).trans_eq
          (by ring)) w
    rw [hw, norm_zero, mul_zero, add_zero] at h1
    have h2 : D * (N₀ / ρ) * ⟪D⁻¹ • ι f₀, R w⟫ = N₀ / ρ * ⟪ι f₀, R w⟫ := by
      rw [real_inner_smul_left]
      field_simp
    rw [h2]
    have h3 : N₀ / ρ * (C₃ / ρ) * ‖R w‖ ≤ N₀ / ρ * ε' * ‖R w‖ := by
      gcongr
      exact (div_le_comm₀ hε' hρpos).1 hρ6
    have h4 := mul_le_mul_of_nonneg_right hD1 (by positivity : 0 ≤ N₀ / ρ * ε' * ‖R w‖)
    linarith

end WideCurve

end SeibergWitten.VortexSurface
