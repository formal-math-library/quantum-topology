/-
The linearised equations near a line, coupled with its wide strip, are bounded below.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CoupledCurves
import Canon.Lemmas.SeibergWitten.VortexSurface.PairCouplings
import Canon.Lemmas.SeibergWitten.VortexSurface.StripCouplings
import Canon.Lemmas.SeibergWitten.VortexSurface.WideBelow

/-!
# Coupled equations near a line

The linearised Seiberg-Witten equations near a holomorphic curve are coupled with the linearised
equation of the curve on its wide strip, with a factor. If the numbers of the strip are chosen in
the right order, then the coupled equations are bounded below for all factors between zero and the
size of the walls.

## Main results

* `SeibergWitten.VortexSurface.exists_norm_le_coupledOperator`: the bound.
* `SeibergWitten.VortexSurface.exists_isBelow`: the coupled operators are bounded below.
-/

open ContinuousLinearMap Filter FloerAnalysis Manifold MeasureTheory FurtherProofs.InstantonKnot
open FurtherProofs.MonopoleKnot SeibergWitten.VortexLine Set Topology
open scoped BoundedContinuousFunction ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

universe v

variable {g : ℕ}

/-- The coupled equations are bounded below near all curves with wide strips, for the factors in
`I Z`. -/
private def HasBounds (m : ℕ) (f : ℂ → ℝ) (I : StripSize g → Set ℝ) (Z : StripSize g)
    (η : Fin g → ℝ → ℝ) (τ : ℂ → ℝ) (C : Set ℂ) : Prop :=
  ∀ {Y : Type v} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {n : ℕ} {θ : ℝ → Y → ℝ}
    {G : Fin m → ℝ → ℝ → Y → SpinorPair} {W : ℝ → Fin n → ℝ → Y → SpinorPair}
    {A φ : ℝ → ℝ → Y → ℍ[ℝ]} {z : ℝ → ℝ → MonopoleFloer.Field Y} {X : WideCurve Y g}, X.Z = C →
    X.HasLine he u Z f θ G W A φ z → ∃ ε > 0, ∃ C', ∀ᶠ ρ in atTop,
    ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      {ι : (ℝ → Y → SpinorPair) → H} {N N' : SquarePaths (IntervalFunctions g Z.α Z.β) →L[ℝ] H},
      (∀ V V', IsTestField univ V → IsTestField univ V' →
        ⟪ι V, ι V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      (∀ a x, IsStripTest Z.α Z.β a → IsPlanePath a x →
        N x = ι (X.mode he u (1 / 2) f ρ (cutStrip η τ a)) ∧
        N' x = ι (X.comode he u (1 / 2) f ρ (cutStrip η τ a))) → ∀ κ ∈ I Z,
        HasCoupledBound {x | ∃ V v, IsTestField univ V ∧
          x = (ι V, v, ι (borderedHessian he u (A ρ) (φ ρ) (fun i => G i ρ) V v))}
          (wideGraph Z.α Z.β X.S X.m X.c) N N' κ ε C'

/-- Smaller errors and larger constants. -/
private theorem hasCoupledBound_mono {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H'] {m : ℕ}
    {𝒱 : Set (H × (Fin m → ℝ) × H)} {𝒜 : Set (H' × H')} {N N' : H' →L[ℝ] H} {κ ε ε' C C' : ℝ}
    (h : HasCoupledBound 𝒱 𝒜 N N' κ ε C) (hε : ε' ≤ ε) (hC : C ≤ C') :
    HasCoupledBound 𝒱 𝒜 N N' κ ε' C' := fun v y ℓ x x' e e₁ e₂ hv hx he he₁ he₂ =>
  (h v y ℓ x x' e e₁ e₂ hv hx (he.trans (by gcongr)) (he₁.trans (by gcongr))
    (he₂.trans (by gcongr))).trans (by gcongr)

/-- The barriers of a wide strip may be lower. -/
private theorem WideCurve.IsWide.of_le {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {K κ A r ℓ α β h h' : ℝ}
    {p q q' : Fin g → Bool → ℝ} {X : WideCurve Y g} (hX : X.IsWide he u K κ A r ℓ α β h p q q')
    (hh : h' ≤ h) : X.IsWide he u K κ A r ℓ α β h' p q q' :=
  { hX with
    hasBarriers :=
      { hX.hasBarriers with
        exists_left := fun j => (hX.hasBarriers.exists_left j).imp fun _ h =>
          ⟨h.1, h.2.1, hh.trans h.2.2.1, h.2.2.2⟩
        exists_right := fun j => (hX.hasBarriers.exists_right j).imp fun _ h =>
          ⟨h.1, h.2.1, hh.trans h.2.2.1, h.2.2.2⟩ } }

/-- Approximate solutions whose error goes to zero are in every class of starts. -/
private theorem WideCurve.IsStartClass.eventually_start {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {m : ℕ} {κ K r C ε : ℝ} {f : ℂ → ℝ}
    {q q' : Fin g → Bool → ℝ} {X : WideCurve Y g} {Z₀ : Set (ℝ × Y)}
    {G : Fin m → ℝ → ℝ → Y → SpinorPair}
    {Start : ℝ → ℝ → (ℝ → Y → ℍ[ℝ]) → (ℝ → Y → ℍ[ℝ]) → Prop}
    (hS : X.IsStartClass he u κ f K r q q' Z₀ G Start) {A φ : ℝ → ℝ → Y → ℍ[ℝ]}
    (h : ∀ᶠ ρ in atTop, Start (C / ρ) ρ (A ρ) (φ ρ)) (hε : 0 < ε) :
    ∀ᶠ ρ in atTop, Start ε ρ (A ρ) (φ ρ) := by
  filter_upwards [h, (tendsto_const_nhds.div_atTop tendsto_id).eventually_le_const hε]
    with ρ h1 h2 using hS.mono h1 h2

/-- Nothing is asked where the function vanishes. -/
private theorem WideCurve.isInner_zero {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (E : Fin g → Set ℂ) (X : WideCurve Y g) :
    X.IsInner he u 0 E fun _ _ => 0 where
  hasBoundedDerivs := hasBoundedDerivs_const he contMDiff_const
  mem_Icc _ _ := ⟨le_rfl, zero_le_one⟩
  le_weight h := (h rfl).elim
  apply_eq_zero _ h := (h rfl).elim
  exists_function _ _ h0 := ⟨0, continuous_const, .zero, fun t y _ => by simp [h0 t y rfl],
    fun j z h => (h rfl).elim, by simp⟩

/-- Large factors. -/
private theorem exists_hasBounds_Icc (m : ℕ) (B : StripBounds) {f : ℂ → ℝ}
    (hf : IsProfile (1 / 2) f) : ∃ M₀ > 0, HoldsForStrips (g := g) B
      (HasBounds.{v} m f fun Z => Icc M₀ (Z.M / Z.r)) := by
  obtain ⟨L₀, M₀, hL₀, hM₀, h1⟩ := WideCurve.exists_sum_norm_le_coupled.{v, 0} Unit g
    (A := B.A) B.K_pos le_rfl B.κ_pos
  refine ⟨M₀, hM₀, 0, fun M K₁ _ => ?_⟩
  obtain ⟨h₀, r₀, hr₀, h1⟩ := h1 B.ends M B.ends_nonneg
  refine ⟨L₀, h₀, r₀, hL₀, hr₀, ?_⟩
  rintro Z rfl rfl rfl hα hβ hh hr Z₁ hZ₁ hZ₁' η hη
  obtain ⟨δ, hδ, h1⟩ := h1 (Z := fun _ => Z₁) Z.ℓ_pos fun _ => ⟨hZ₁, hZ₁'⟩
  refine ⟨δ, hδ, fun τ hτ => ?_⟩
  obtain ⟨t₀, ht₀, h1⟩ := h1 (τ := fun _ => τ) (fun _ => hτ) Z.K₁ 0 Z.r_pos hr le_rfl
  refine ⟨t₀, ht₀, fun C hC => ?_⟩
  intro Y _ _ _ _ _ _ _ e he u n θ G W A φ z X hXC h
  obtain ⟨Z₀, b, Start, C₀, hS, hb, -, hst⟩ := h.exists_start
  obtain ⟨ε, C', ρ₀, hε, h1⟩ := h1 (Y := fun _ => Y) (e := fun _ => e) (he := fun _ => he)
    (u := fun _ => u) (p := fun _ => Z.p) (p₁ := fun _ => Z.p₁) (q := fun _ => Z.q)
    (q' := fun _ => Z.q') (X := fun _ => X) (θ := fun _ => 0) (η := fun _ => η) 0 (fun _ _ => 0) hα
    hβ hf (by norm_num) (fun _ => h.isWide.of_le hh) (fun _ => hXC ▸ hC) (fun _ => Z.le)
    (fun _ => X.isInner_zero he u _) (fun _ => hη) (fun _ => hS) (fun _ => hb)
    (fun _ _ _ _ h => (h rfl).elim)
  refine ⟨ε, hε, (1 + Z.M / Z.r) * C', ?_⟩
  filter_upwards [hS.eventually_start hst hε, eventually_ge_atTop ρ₀] with ρ h2 h3
  rintro H _ _ _ ι N N' hι hN κ hκ _ v _ x x' e₀ e₁ e₂ ⟨V, _, hV, ⟨⟩⟩ ⟨a, ha, hax, hax'⟩ he₀ he₁ he₂
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = ι (borderedHessian he u (A ρ) (φ ρ) (fun i => G i ρ) V v) := ⟨_, rfl⟩
  have h0 : ι (fun _ _ => 0) = 0 := by
    have h0 : IsTestField univ fun (_ : ℝ) (_ : Y) => (0 : SpinorPair) :=
      ⟨contMDiff_const, .zero, subset_univ _⟩
    refine inner_self_eq_zero (𝕜 := ℝ).1 ?_
    rw [hι _ _ h0 h0]
    simp
  have h4 := h1 (k := κ) (B := fun _ => A ρ) (φ := fun _ => φ ρ) (H := fun _ => H) (E := fun _ => ι)
    (N := fun _ => N) (N' := fun _ => N') h3 (by rw [add_zero, mul_one]; exact hκ.1)
    (by rw [mul_comm]; exact (le_div_iff₀ Z.r_pos).1 hκ.2) (fun _ => h2) (fun _ => hι) (fun _ => hN)
    (V := fun _ => V) (T := fun _ _ _ => 0) (v := fun _ => v) (a := fun _ => a) (s := fun _ => 0)
    (x := fun _ => x) (y := fun _ => x') (z := fun _ => 0) (e₁ := fun _ => e₁) (e₀ := fun _ => e₀)
    (e₂ := fun _ => e₂) fun _ => ⟨hV, ha, hax, hax'⟩
  simp only [Finset.univ_unique, Finset.sum_singleton, h0, smul_zero, add_zero, forall_const,
    zero_mul, zero_add, norm_zero] at h4
  set ℓ := ι (borderedHessian he u (A ρ) (φ ρ) (fun i => G i ρ) V v)
  set W := ‖ι V‖ + ‖v‖ + ‖ℓ‖ + ‖x‖ + ‖x'‖ with hW
  have hW0 : 0 ≤ W := by positivity
  have h5 (y : ℝ) (hy : y ≤ W) : ε * y ≤ ε * W := mul_le_mul_of_nonneg_left hy hε.le
  have h6 := h4 ⟨.zero, by simpa [pathMean] using mul_nonneg hε.le hW0⟩
    ⟨by simpa using hax.smul 0, by ext; simp [cutStrip], le_rfl⟩
    ⟨he₀.trans (h5 _ ?_), he₁.trans (h5 _ ?_), he₂.trans (h5 _ ?_)⟩
  · have h7 : κ * (‖x‖ + ‖x'‖) ≤ Z.M / Z.r * W :=
      mul_le_mul hκ.2 (by linarith [norm_nonneg (ι V), norm_nonneg v, norm_nonneg ℓ])
        (by positivity) (hM₀.le.trans (hκ.1.trans hκ.2))
    rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h6 ?_)
    · linarith [norm_nonneg x, norm_nonneg x']
    · linarith [hM₀.le.trans (hκ.1.trans hκ.2)]
  all_goals
    linarith [norm_nonneg x, norm_nonneg x', norm_nonneg (ι V), norm_nonneg v, norm_nonneg ℓ]

/-- Clocks with at most one value may have it in a Euclidean space. -/
private theorem exists_clock_euclidean {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {R : SquarePaths H →L[ℝ] SquarePaths H} {b : ℝ →ᵇ H →L[ℝ] H} {k : ℕ} (hk : k ≤ 1) {A : ℝ}
    {w : SquarePaths H →L[ℝ] Fin k → ℝ} (hw : ‖w‖ ≤ A) (hi : (clockOperator R b w).IsInvertible)
    (hA : ∀ x, ‖x‖ ≤ A * ‖clockOperator R b w x‖) :
    ∃ θ : SquarePaths H →L[ℝ] EuclideanSpace ℝ (Fin k), ‖θ‖ ≤ A ∧
      (clockOperator R b θ).IsInvertible ∧ ∀ x, ‖x‖ ≤ A * ‖clockOperator R b θ x‖ := by
  let J : (Fin k → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin k) := (EuclideanSpace.equiv (Fin k) ℝ).symm
  have hJ (v : Fin k → ℝ) : ‖J v‖ = ‖v‖ := by
    refine le_antisymm (le_of_sq_le_sq ?_ (norm_nonneg v)) ?_
    · rw [EuclideanSpace.norm_sq_eq]
      refine (Finset.sum_le_card_nsmul _ _ (‖v‖ ^ 2) fun i _ => by
        gcongr
        exact norm_le_pi_norm v i).trans ?_
      rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_le_of_le_one_left (sq_nonneg _) (by exact_mod_cast hk)
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (PiLp.norm_apply_le (J v))
  refine ⟨J.toContinuousLinearMap ∘L w, opNorm_le_bound _ ((norm_nonneg w).trans hw) fun x =>
    (hJ (w x)).trans_le (w.le_of_opNorm_le hw x), ?_, fun x => ?_⟩
  · obtain ⟨T, hT⟩ := hi
    refine ⟨T.trans ((ContinuousLinearEquiv.refl ℝ _).prodCongr J), ?_⟩
    refine ContinuousLinearMap.ext fun x => ?_
    exact congrArg ((ContinuousLinearEquiv.refl ℝ (SquarePaths H)).prodCongr J)
      (DFunLike.congr_fun hT x)
  · exact (hA x).trans_eq (congrArg (fun y => A * max ‖greenOperator R b x‖ y) (hJ _).symm)

/-- Small factors. -/
private theorem exists_hasBounds_Ioc (m : ℕ) (B : StripBounds) {f : ℂ → ℝ}
    (hf : IsProfile (1 / 2) f) {M₀ : ℝ} (hM₀ : 0 < M₀) :
    HoldsForStrips (g := g) B (HasBounds.{v} m f fun _ => Ioc 0 M₀) := by
  have hmin (x : Fin 2 → ℝ) (k : Fin 2) : min (x 0) (x 1) ≤ x k ∧ x k ≤ max (x 0) (x 1) := by
    fin_cases k
    exacts [⟨min_le_left _ _, le_max_left _ _⟩, ⟨min_le_right _ _, le_max_right _ _⟩]
  refine ⟨0, fun M K₁ _ => ?_⟩
  choose L₀ h₀ r₀ hL₀ hr₀ h1 using fun k : Fin 2 => WideCurve.exists_norm_le_coupled.{v, 0} g m
    B.K_pos B.κ_pos B.A_nonneg B.ℓ_pos (EuclideanSpace ℝ (Fin k)) K₁ hM₀
  refine ⟨min (L₀ 0) (L₀ 1), max (h₀ 0) (h₀ 1), min (r₀ 0) (r₀ 1), lt_min (hL₀ 0) (hL₀ 1),
    lt_min (hr₀ 0) (hr₀ 1), ?_⟩
  rintro Z rfl rfl rfl hα hβ hh hr Z₁ hZ₁ hZ₁' η hη
  choose δ hδ h1 using fun k => h1 k Z₁ hZ₁ fun z hz =>
    ⟨Z.ℓ_pos.trans (hZ₁' z hz).1, by linarith [(hZ₁' z hz).2, Z.ℓ_pos]⟩
  refine ⟨min (δ 0) (δ 1), lt_min (hδ 0) (hδ 1), fun τ hτ => ?_⟩
  choose t ht h1 using fun k => h1 k τ
    { hτ with eq_one := fun hz => hτ.eq_one fun h => hz (Metric.thickening_mono (hmin δ k).1 _ h) }
  refine ⟨min (t 0) (t 1), lt_min (ht 0) (ht 1), fun C hC => ?_⟩
  intro Y _ _ _ _ _ _ _ e he u n θ G W A φ z X hXC h
  obtain ⟨k, hk, w, hw, hi, hbd⟩ := h.exists_clock
  obtain ⟨θ', hθ, hi, hbd⟩ := exists_clock_euclidean hk hw hi hbd
  obtain ⟨Z₀, b, Start, C₀, hS, -, -, hst⟩ := h.exists_start
  obtain ⟨ε, C', ρ₀, hε, h1⟩ := h1 ⟨k, by omega⟩ Z.r_pos (hr.trans (hmin r₀ _).1)
    (Icc_subset_Icc_left (neg_le_neg (hmin L₀ _).1) hα)
    (Icc_subset_Icc_right (add_le_add_right (hmin L₀ _).1 _) hβ) hf (by norm_num)
    ((hmin h₀ _).2.trans hh) h.isWide (hXC ▸ hC.trans (Metric.thickening_mono (hmin t _).1 _)) hθ hi
    hbd { hη with eq_one := fun {j} _ hs => hη.eq_one (Icc_subset_Icc (Z.le j).1 (Z.le j).2 hs) } hS
  refine ⟨ε, hε, C', ?_⟩
  filter_upwards [hS.eventually_start hst hε, eventually_ge_atTop ρ₀] with ρ h2 h3
  rintro H _ _ _ ι N N' hι hN κ hκ _ v _ x x' e₀ e₁ e₂ ⟨V, _, hV, ⟨⟩⟩ hx he₀ he₁ he₂
  exact h1 h3 hκ.1 hκ.2 h2 hι hN hV hx he₀ he₁ he₂

/-- Small neighbourhoods of the points near which functions are cut off. -/
private theorem holdsForStrips_disjoint (B : StripBounds) : HoldsForStrips (g := g) B
    fun Z _ τ C => Z.α ≤ 0 ∧ 1 ≤ Z.β ∧ Disjoint (tsupport τ) C := by
  refine ⟨0, fun _ _ _ => ⟨1, 0, 1, one_pos, one_pos, ?_⟩⟩
  intro Z _ _ _ hα hβ _ _ Z₁ hZ₁ _ η _
  refine ⟨1, one_pos, fun τ hτ => ?_⟩
  obtain ⟨t, ht, h⟩ := hZ₁.isCompact.exists_thickening_subset_open
    (isClosed_tsupport τ).isOpen_compl fun z hz =>
      notMem_tsupport_iff_eventuallyEq.2 (hτ.eventually_eq_zero hz)
  exact ⟨t, ht, fun C hC => ⟨hα.2, hβ.1, disjoint_right.2 fun z hz => h (hC hz)⟩⟩

/-- **The linearised equations near a line, coupled with the wide strip of its curve, are bounded
below**, for all factors `κ` of the coupling that are at most as large as the walls. The second
equation has the further columns `a i`. -/
theorem exists_norm_le_coupledOperator (m : ℕ) (B : StripBounds) {f : ℂ → ℝ}
    (hf : IsProfile (1 / 2) f) : HoldsForStrips (g := g) B fun Z η τ C =>
    ∀ {Y : Type v} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
      [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y} {n : ℕ} {θ : ℝ → Y → ℝ}
      {G : Fin m → ℝ → ℝ → Y → SpinorPair} {W : ℝ → Fin n → ℝ → Y → SpinorPair}
      {A φ : ℝ → ℝ → Y → ℍ[ℝ]} {z : ℝ → ℝ → MonopoleFloer.Field Y} {X : WideCurve Y g}, X.Z = C →
      X.HasLine he u Z f θ G W A φ z → ∃ ε > 0, ∃ C', ∀ᶠ ρ in atTop,
    ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {R : PathOperator H} {b : ℝ →ᵇ H →L[ℝ] H}
      {N N' : SquarePaths (IntervalFunctions g Z.α Z.β) →L[ℝ] SquarePaths H},
      (∀ V V', IsTestField univ V → IsTestField univ V' →
        ⟪ι V, ι V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      IsPairOperator he u ι R b (A ρ) (φ ρ) →
      X.IsNearCoupling he u Z f η τ ε ρ (A ρ) (φ ρ) ι N N' → ∀ κ ∈ Icc 0 (Z.M / Z.r),
      ∀ a : Fin m → SquarePaths H, (∀ i, ‖a i - ι (G i ρ)‖ ≤ ε) → ∀ x y (v : Fin m → ℝ),
        ‖adjoint R y‖ + ‖adjoint N' (adjoint R y)‖ + ‖v‖ + κ * ‖Z.green x‖ ≤
          C' * (‖greenOperator Z.green (X.stripTerm Z) x - κ • adjoint N' (adjoint R y)‖ +
            ‖greenOperator (adjoint R) (adjointTerm b) y + κ • N (Z.green x) +
              ∑ i, v i • a i‖) := by
  obtain ⟨M₀, hM₀, h1⟩ := exists_hasBounds_Icc.{v} (g := g) m B hf
  refine (((exists_hasBounds_Ioc m B hf hM₀).and h1).and (holdsForStrips_disjoint B)).mono ?_
  intro Z η τ C hη ⟨_, _, hτ⟩ ⟨⟨h1, h2⟩, hα, hβ, hτC⟩ Y _ _ _ _ _ _ _ e he u n θ G W A φ z X hXC h
  obtain ⟨ε₁, hε₁, C₁, h1⟩ := h1 hXC h
  obtain ⟨ε₂, hε₂, C₂, h2⟩ := h2 hXC h
  have hX := h.isWide
  have hB := hX.hasBarriers
  -- the modes as operators
  have hη0 (j : Fin g) (s : ℝ) (hs : s ∉ Icc (Z.q' j false) (Z.q' j true)) : η j s = 0 :=
    hη.eq_zero fun h => hs ⟨(hB.left j).2.1.trans h.1.le, h.2.le.trans (hB.right j).2.2.1⟩
  obtain ⟨K', hL⟩ := hX.isWideLift.exists_isStripLift
  obtain ⟨ρ₀, h3⟩ := hX.isCurveSetting.exists_stripOperators (α := Z.α) (β := Z.β)
    hX.isTransverseSection hL hf (by norm_num) hX.weight hX.mem_of_weight_pos
    (fun j t y h0 hj => hX.le_weight t y h0 j hj) hη.contDiff hη.mem_Icc
    (fun j s hs => hη0 j s fun h => hs ⟨by linarith [(hB.left j).1, h.1, Z.r_pos], by
      linarith [(hB.right j).2.2.2, h.2, Z.r_pos]⟩) hτ.contDiff hτ.mem_Icc
    (tsupport_cutoff_subset Z.r_pos (fun j s hs => hη0 j s fun h =>
      hs ⟨by linarith [h.1, Z.r_pos], by linarith [h.2, Z.r_pos]⟩) (hXC ▸ hτC))
  -- the columns
  obtain ⟨Z₀, b, Start, C₀, hS, -, -, hst⟩ := h.exists_start
  choose C₃ hC₃ using hS.exists_pathMean_column_le
  obtain ⟨S, hSC⟩ : ∃ S, S = ∑ i, |C₃ i| := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := hSC ▸ Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min ε₁ ε₂ := ⟨_, rfl⟩
  have hε0 : 0 < ε := hε ▸ lt_min hε₁ hε₂
  refine ⟨ε / (m + 1 + S), by positivity, (1 + √(2 * |K'|) + ε) * (|C₁| + |C₂|), ?_⟩
  filter_upwards [h1, h2, eventually_ge_atTop ρ₀, eventually_ge_atTop 1,
    hS.eventually_start hst one_pos] with ρ h1 h2 hρ hρ1 hst
  intro H _ _ _ ι R b N N' hι hR hN κ hκ a ha x y v
  obtain ⟨N₀, N₀', hN₀, hNa, hNb⟩ := h3 ρ hρ hι
  obtain ⟨ε', hε'⟩ : ∃ ε', ε' = ε / (m + 1 + S) := ⟨_, rfl⟩
  rw [← hε'] at hN ha
  have hn := hS.isNear hst
  have hεS : ε' * (m + 1 + ∑ i, pathMean e (G i ρ)) ≤ ε := by
    refine (mul_le_mul_of_nonneg_left ?_ (hε' ▸ by positivity)).trans_eq
      (hε' ▸ div_mul_cancel₀ ε (by positivity))
    rw [hSC]
    gcongr with i
    exact (hC₃ i ρ hρ1).trans (le_abs_self _)
  have hN₀' : ‖N₀'‖ ≤ √(2 * |K'|) := by
    refine opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact (hN₀ x).2
  have hcut {x x'} (hx : (x, x') ∈ wideGraph Z.α Z.β X.S X.m X.c) :
      ‖N (dilatedPath Z.c_pos x) - N₀ x‖ ≤ ε' * (‖x‖ + ‖x'‖) ∧ ∀ V, IsTestField univ V →
        |⟪ι V, N' (dilatedPath Z.c_pos x)⟫ - ⟪ι V, N₀' x⟫| ≤
          ε' * ‖x‖ * (‖ι V‖ + ‖ι (pathHessian he u (-1) (A ρ) (φ ρ) V)‖) := by
    obtain ⟨a, ha, hx, hx'⟩ := hx
    have h4 : Continuous (cutStrip η τ a) := (PiLp.continuous_toLp 2 _).comp <|
      continuous_pi fun j => (((hη.contDiff j).continuous.comp Complex.continuous_re).mul
        hτ.contDiff.continuous).smul ((contDiff_piLp 2).1 ha.contDiff j).continuous
    have h5 : HasCompactSupport (cutStrip η τ a) := ha.hasCompactSupport.mono fun z hz h0 =>
      hz (PiLp.ext fun j => by simp [cutStrip, h0])
    refine ⟨?_, fun V hV => ?_⟩
    · rw [(hNa a x ha hx).1]
      exact hN.norm_sub_le ha hx hx'
    · have h6 := hN.abs_inner_sub_le hx h4 h5 hV (χ := fun _ _ => 1)
        (hasBoundedDerivs_const he contMDiff_const) (fun _ _ => ⟨zero_le_one, le_rfl⟩)
        fun _ _ _ => rfl
      simp only [one_smul] at h6
      rw [(hNb a x V hx h4 h5 hV).2]
      exact h6
  rw [← closure_Ioc (div_pos Z.M_pos Z.r_pos).ne] at hκ
  refine closure_minimal (t := {k | ‖adjoint R y‖ + ‖adjoint N' (adjoint R y)‖ + ‖v‖ +
    k * ‖Z.green x‖ ≤
      _ * (‖greenOperator Z.green (X.stripTerm Z) x - k • adjoint N' (adjoint R y)‖ +
        ‖greenOperator (adjoint R) (adjointTerm b) y + k • N (Z.green x) + ∑ i, v i • a i‖)})
    (fun k hk => ?_) (isClosed_le (by fun_prop) (by fun_prop)) hκ
  refine hR.norm_le_coupledOperator hι hX.isCurveSetting.contMDiff_field
    hX.isCurveSetting.field_ne_zero hn.contMDiff_form hn.contMDiff_spinor
    (fun i => hS.isTestField i ρ) hα hβ (w := X.m) (w' := X.c) (S := X.S) ?_ hN₀' hk.1.le Z.c_pos
    (fun _ => rfl) (hε' ▸ by positivity) hεS ha (fun x x' hx => hcut hx) x y v
  rcases le_total k M₀ with h | h
  · exact hasCoupledBound_mono (h1 hι hNa k ⟨hk.1, h⟩) (hε.trans_le (min_le_left _ _))
      (by linarith [le_abs_self C₁, abs_nonneg C₂])
  · exact hasCoupledBound_mono (h2 hι hNa k ⟨h, hk.2⟩) (hε.trans_le (min_le_right _ _))
      (by linarith [le_abs_self C₂, abs_nonneg C₁])

private theorem add_le_of_scaled {κ p q r s T : ℝ} (hκ : 0 < κ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (h : p + q + r + κ * s ≤ T) : s + p + r ≤ (1 + κ⁻¹) * T := by
  have h1 : s ≤ κ⁻¹ * T := by
    rw [inv_mul_eq_div, le_div_iff₀' hκ]
    linarith
  linarith [mul_nonneg hκ.le hs]

/-- **The coupled operators near a line**, with further columns, are bounded below. -/
theorem exists_isBelow (m : ℕ) (B : StripBounds) {f : ℂ → ℝ} (hf : IsProfile (1 / 2) f) :
    HoldsForStrips (g := g) B fun Z η τ C => ∀ {Y : Type v} [TopologicalSpace Y] [T2Space Y]
      [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
      [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y} {n : ℕ} {θ : ℝ → Y → ℝ}
      {G : Fin m → ℝ → ℝ → Y → SpinorPair} {W : ℝ → Fin n → ℝ → Y → SpinorPair}
      {A φ : ℝ → ℝ → Y → ℍ[ℝ]} {z : ℝ → ℝ → MonopoleFloer.Field Y} {X : WideCurve Y g}, X.Z = C →
      X.HasLine he u Z f θ G W A φ z → ∃ ε > 0, ∀ᶠ ρ in atTop,
    ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {R : PathOperator H} {b : ℝ →ᵇ H →L[ℝ] H}
      {N N' : SquarePaths (IntervalFunctions g Z.α Z.β) →L[ℝ] SquarePaths H},
      (∀ V V', IsTestField univ V → IsTestField univ V' →
        ⟪ι V, ι V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      IsPairOperator he u ι R b (A ρ) (φ ρ) →
      X.IsNearCoupling he u Z f η τ ε ρ (A ρ) (φ ρ) ι N N' → ∀ κ ∈ Ioc 0 (Z.M / Z.r),
      ∀ a : Fin m → SquarePaths H, (∀ i, ‖a i - ι (G i ρ)‖ ≤ ε) →
        IsBelow (withColumns (coupledOperator Z.green R N N' (X.stripTerm Z) b κ)
          fun i => (lpProd _ H volume).symm (0, a i)) := by
  refine (exists_norm_le_coupledOperator.{v} m B hf).mono ?_
  intro Z η τ C _ _ h Y _ _ _ _ _ _ _ e he u n θ G W A φ z X hXC hX
  obtain ⟨ε, hε, C', h⟩ := h hXC hX
  refine ⟨ε, hε, h.mono fun ρ h => ?_⟩
  intro H _ _ _ ι R b N N' hι hR hN κ hκ a ha
  refine isBelow_withColumns_coupledOperator dense_univ dense_univ (c := (1 + κ⁻¹) * C')
    fun x _ y _ v => ?_
  rw [mul_assoc]
  exact add_le_of_scaled hκ.1 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (h hι hR hN κ (Ioc_subset_Icc_self hκ) a ha x y v)

end SeibergWitten.VortexSurface
