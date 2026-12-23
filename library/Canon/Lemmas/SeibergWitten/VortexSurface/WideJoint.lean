/-
The equations of a holomorphic curve and of its wide strip.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.StripCutoffs
import Canon.Lemmas.SeibergWitten.VortexSurface.CoupledSum
import Canon.Lemmas.SeibergWitten.VortexSurface.Coupling
import Canon.Lemmas.SeibergWitten.VortexSurface.WideFirst
import Canon.Lemmas.SeibergWitten.VortexSurface.WideModeMaps
import Canon.Lemmas.SeibergWitten.VortexSurface.WideRest

/-!
# Holomorphic curves and their wide strips

The linearised Seiberg-Witten equations near a holomorphic curve and the operator on its wide strip
are coupled by the modes of functions on the strip. The functions are cut off behind the barriers,
and near finitely many points, where the curve has small holes.

## Main result

* `SeibergWitten.VortexSurface.WideCurve.exists_isCoupling`
-/

open Complex ContinuousLinearMap FloerAnalysis Manifold MeasureTheory MonopoleFloer
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot SeibergWitten.DiscSurface
open SeibergWitten.VortexLine Set
open scoped ContDiff Quaternion RealInnerProductSpace Topology

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface.WideCurve

universe v w

/-- Wider cut-off functions. -/
private structure IsWider {g : ℕ} (r : ℝ) (Z : Set ℂ) (q' : Fin g → Bool → ℝ) (τ : ℂ → ℝ)
    (η₂ : Fin g → ℝ → ℝ) (τ₂ : ℂ → ℝ) : Prop where
  edge (j : Fin g) : ContDiff ℝ ∞ (η₂ j) ∧ (∀ s, η₂ j s ∈ Icc (0 : ℝ) 1) ∧
    (∀ s ∈ Icc (q' j false) (q' j true), η₂ j s = 1) ∧
    ∀ s ∉ Icc (q' j false - r / 2) (q' j true + r / 2), η₂ j s = 0
  contDiff : ContDiff ℝ ∞ τ₂
  mem_Icc (z : ℂ) : τ₂ z ∈ Icc (0 : ℝ) 1
  disjoint : Disjoint (tsupport τ₂) Z
  eq_one (z : ℂ) (h : τ z ≠ 0) : τ₂ z = 1

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {g : ℕ} {K κ A r ℓ α β h κ₀ : ℝ} {f : ℂ → ℝ}
  {p p₁ q q' : Fin g → Bool → ℝ} {X : WideCurve Y g} {η η₂ : Fin g → ℝ → ℝ} {τ τ₂ : ℂ → ℝ}

omit [T2Space Y] [CompactSpace Y] in
/-- The cut-off functions of a wide strip. -/
private theorem IsWide.edge_eq (hX : X.IsWide he u K κ A r ℓ α β h p q q') (hr : 0 < r)
    (hp : ∀ j, p₁ j false ≤ p j false ∧ p j true ≤ p₁ j true) (hη : IsEdgeCutoff p₁ q η)
    (j : Fin g) : (∀ s ∈ Icc (0 : ℝ) 1, η j s = 1) ∧
      (∀ s, η j s ≠ 0 → s ∈ Icc (q' j false) (q' j true)) ∧ η j α = 0 ∧ η j β = 0 := by
  have h1 := hX.hasBarriers.left j
  have h2 := hX.hasBarriers.right j
  have h3 (s : ℝ) (hs : η j s ≠ 0) : s ∈ Ioo (q j false) (q j true) :=
    by_contra fun h4 => hs (hη.eq_zero h4)
  refine ⟨fun s hs => hη.eq_one ⟨?_, ?_⟩, fun s hs => ⟨?_, ?_⟩, by_contra fun h4 => ?_,
    by_contra fun h4 => ?_⟩
  · linarith [hs.1, (hp j).1]
  · linarith [hs.2, (hp j).2]
  · linarith [(h3 s hs).1]
  · linarith [(h3 s hs).2]
  · linarith [(h3 α h4).1]
  · linarith [(h3 β h4).2]

omit [T2Space Y] [CompactSpace Y] in
/-- Functions that are cut off. -/
private theorem IsWide.isPlaneTest_cut (hX : X.IsWide he u K κ A r ℓ α β h p q q') (hr : 0 < r)
    (hp : ∀ j, p₁ j false ≤ p j false ∧ p j true ≤ p₁ j true) (hη : IsEdgeCutoff p₁ q η)
    (hτ : ContDiff ℝ ∞ τ) (h2 : IsWider r X.Z q' τ η₂ τ₂) {a : ℂ → EuclideanSpace ℂ (Fin g)}
    (ha : IsStripTest α β a) :
    (∀ j, IsPlaneTest (stripPart r X.Z q' j) fun z => cutStrip η τ a z j) ∧
      (∀ j, IsPlaneTest (stripPart r X.Z q' j) fun z => cutStrip η₂ τ₂ a z j) ∧
      IsStripTest α β (cutStrip η τ a) ∧ cutStrip η₂ τ₂ (cutStrip η τ a) = cutStrip η τ a := by
  have hb := hX.edge_eq hr hp hη
  have hτZ : Disjoint (tsupport τ) X.Z := h2.disjoint.mono_left (closure_mono fun z hz => by
    simp [h2.eq_one z hz])
  have hq (j : Fin g) (s : ℝ) (hs : s ∉ Icc (q' j false - r / 2) (q' j true + r / 2)) :
      η j s = 0 := by_contra fun h4 => hs
    ⟨by linarith [((hb j).2.1 s h4).1], by linarith [((hb j).2.1 s h4).2]⟩
  exact ⟨isPlaneTest_cutStrip hr hη.contDiff hq hτ hτZ ha.contDiff ha.hasCompactSupport,
    isPlaneTest_cutStrip hr (fun j => (h2.edge j).1) (fun j => (h2.edge j).2.2.2) h2.contDiff
      h2.disjoint ha.contDiff ha.hasCompactSupport,
    isStripTest_cutStrip hη.contDiff (fun j => (hb j).2.2) hτ ha.contDiff ha.hasCompactSupport,
    cutStrip_cutStrip (fun j s hs => (h2.edge j).2.2.1 s ((hb j).2.1 s hs)) h2.eq_one a⟩

/-- **Functions on the strip and their modes**: the first conditions of `IsCoupling`. -/
private theorem IsWide.exists_norm_cut_le (hX : X.IsWide he u K κ A r ℓ α β h p q q') (hK : 0 ≤ K)
    (hr : 0 < r) (hf : IsProfile κ₀ f) (hκ₀ : 0 < κ₀)
    (hp : ∀ j, p₁ j false ≤ p j false ∧ p j true ≤ p₁ j true) (hη : IsEdgeCutoff p₁ q η)
    (hτ : ContDiff ℝ ∞ τ) (hτ1 : ∀ z, τ z ∈ Icc (0 : ℝ) 1) (h2 : IsWider r X.Z q' τ η₂ τ₂) {ε : ℝ}
    (hε : 0 < ε) : ∃ ρ₀ : ℝ, ∀ {ρ : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      {E : (ℝ → Y → SpinorPair) → H} {a : ℂ → EuclideanSpace ℂ (Fin g)}
      {x x' : SquarePaths (IntervalFunctions g α β)}, ρ₀ ≤ ρ →
      (∀ V W, IsTestField univ V → IsTestField univ W →
        ⟪E V, E W⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, W p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      IsStripTest α β a → IsPlanePath a x → IsPlanePath (cutStrip η τ a) x' →
      let m := E (X.mode he u κ₀ f ρ (cutStrip η τ a))
      ‖m‖ ^ 2 ≤ ⟪m, E (X.mode he u κ₀ f ρ (cutStrip η₂ τ₂ a))⟫ + ε * ‖x‖ ^ 2 ∧
        ‖x'‖ ≤ √K * ‖m‖ + ε * ‖x‖ := by
  obtain ⟨C, hC, h3⟩ := hX.exists_norm_mode_cutStrip_le hK hf hκ₀
  have hb := hX.edge_eq hr hp hη
  refine ⟨max 1 (C / ε + C / ε ^ 2), fun {ρ H _ _ E a x x'} hρ hE ha hx hx' => ?_⟩
  obtain ⟨hc, hc2, hs, -⟩ := hX.isPlaneTest_cut hr hp hη hτ h2 ha
  have h20 (j : Fin g) (s : ℝ) (hs : s ∉ Icc α β) : η₂ j s = 0 := by
    refine (h2.edge j).2.2.2 s fun h4 => hs ⟨?_, ?_⟩
    · linarith [h4.1, (hX.hasBarriers.left j).1]
    · linarith [h4.2, (hX.hasBarriers.right j).2.2.2]
  obtain ⟨hρ1, hρC⟩ := max_le_iff.1 hρ
  have h4 := h3 (τ₂ := τ₂) hρ1 hE hη.mem_Icc (fun j => (hb j).1)
    (fun j s hs => (h2.edge j).2.2.1 s ((hb j).2.1 s hs)) hτ1 h2.eq_one
    (fun j => (h2.edge j).2.1) h20 h2.mem_Icc hc hc2 hx
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  have h6 : C / ρ ≤ ε ∧ C / ρ ≤ ε ^ 2 := by
    rw [div_le_iff₀ hρ0, div_le_iff₀ hρ0]
    have k1 : 0 ≤ C / ε := by positivity
    have k2 : 0 ≤ C / ε ^ 2 := by positivity
    exact ⟨(div_le_iff₀' hε).1 (by linarith), (div_le_iff₀' (by positivity)).1 (by linarith)⟩
  have h7 : ‖x'‖ ^ 2 ≤ ∫ z, ‖cutStrip η τ a z‖ ^ 2 := by
    rw [hx'.norm_sq_eq hs.contDiff.continuous.aestronglyMeasurable]
    exact setIntegral_le_integral ((hs.contDiff.continuous.norm.pow 2
      ).integrable_of_hasCompactSupport (hs.hasCompactSupport.mono fun z hz h => hz (by simp [h])))
        (.of_forall fun z => sq_nonneg _)
  intro m
  obtain ⟨h4, h5⟩ := h4
  have k1 := mul_le_mul_of_nonneg_right h6.1 (sq_nonneg ‖x‖)
  have k2 := mul_le_mul_of_nonneg_right h6.2 (sq_nonneg ‖x‖)
  have k3 := h7.trans h5
  have hx0 := norm_nonneg x
  have hm0 := norm_nonneg m
  refine ⟨by linarith, le_of_sq_le_sq (k3.trans ?_) (by positivity)⟩
  have k4 : 0 ≤ √K * ‖m‖ * (ε * ‖x‖) := by positivity
  rw [add_sq, mul_pow, mul_pow, Real.sq_sqrt hK]
  linarith

/-- The part of a path that is cut off. -/
private theorem norm_sub_le_of_integral_le {ε : ℝ} (hε : 0 ≤ ε) {S m c}
    {a : ℂ → EuclideanSpace ℂ (Fin g)} {x y x' : SquarePaths (IntervalFunctions g α β)}
    (ha : IsStripTest α β a) (hx : IsPlanePath a x) (hy : IsPlanePath (wideOperator S m c a) y)
    (hx' : IsPlanePath (cutStrip η τ a) x') (hc : Continuous (cutStrip η τ a))
    (h : ∫ z in {z : ℂ | z.re ∈ Icc α β}, ‖a z - cutStrip η τ a z‖ ^ 2 ≤
      ε ^ 2 * ∫ z in {z : ℂ | z.re ∈ Icc α β}, (‖wideOperator S m c a z‖ ^ 2 + ‖a z‖ ^ 2)) :
    ‖x - x'‖ ≤ ε * (‖x‖ + ‖y‖) := by
  have h1 := hx.add_smul hx' 1 (-1)
  have ha0 := ha.contDiff.continuous
  have h2 : Integrable fun z => ‖a z‖ ^ 2 := (ha0.norm.pow 2).integrable_of_hasCompactSupport
    (ha.hasCompactSupport.mono fun z hz h => hz (by simp [h]))
  rw [integral_add (integrable_norm_wideOperator_sq S m c ha.contDiff
    ha.hasCompactSupport).integrableOn h2.integrableOn,
    ← hy.norm_sq_eq (aestronglyMeasurable_wideOperator S m c ha.contDiff),
    ← hx.norm_sq_eq ha0.aestronglyMeasurable] at h
  have h3 : ‖x - x'‖ ^ 2 = ∫ z in {z : ℂ | z.re ∈ Icc α β}, ‖a z - cutStrip η τ a z‖ ^ 2 := by
    have h4 := h1.norm_sq_eq (by fun_prop)
    simpa [sub_eq_add_neg] using h4
  refine le_of_sq_le_sq ((h3.trans_le h).trans ?_) (by positivity)
  rw [mul_pow]
  gcongr
  nlinarith [norm_nonneg x, norm_nonneg y]

/-- **The equations of a curve and of its strip are coupled** by the modes of functions on the
strip. -/
theorem exists_isCoupling (g : ℕ) {K κ A : ℝ} (hK : 0 < K) (hκ : 0 < κ) : ∃ N B : ℝ, 0 ≤ N ∧
    0 ≤ B ∧ ∀ ε₁ > 0, ∃ L₀ > 0, ∀ s > 0, ∃ h₀ r₀ : ℝ, 0 < r₀ ∧
    -- the points near which functions are cut off
    ∀ Z : Set ℂ, Z.Finite → (∀ z ∈ Z, z.re ∈ Ioo (0 : ℝ) 1) → ∃ δ > 0, ∀ τ : ℂ → ℝ,
      IsPointCutoff δ Z τ → ∀ ε > 0, ∃ t > 0,
    -- the curve, with small holes at these points
    ∀ {Y : Type v} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
      [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y} {r ℓ α β κ₀ C₀ K₂ : ℝ} {f : ℂ → ℝ}
      {p p₁ q q' : Fin g → Bool → ℝ} {X : WideCurve Y g} {η : Fin g → ℝ → ℝ} {n : ℕ}
      {Z₀ : Set (ℝ × Y)} {G : Fin n → ℝ → ℝ → Y → SpinorPair}
      {Start : ℝ → ℝ → (ℝ → Y → ℍ[ℝ]) → (ℝ → Y → ℍ[ℝ]) → Prop} {b : ℝ → Y → ℝ}, 0 < r → r ≤ r₀ →
      α ∈ Icc (-L₀) 0 → β ∈ Icc 1 (1 + L₀) → IsProfile κ₀ f → 0 < κ₀ →
      X.IsWide he u K κ A r ℓ α β h₀ p q q' → X.Z ⊆ Metric.thickening t Z →
      (∀ j, p₁ j false ≤ p j false ∧ p j true ≤ p₁ j true) → IsEdgeCutoff p₁ q η →
      X.IsStartClass he u κ₀ f K₂ r q q' Z₀ G Start →
      X.HasEndBound he u κ₀ f C₀ r p₁ q' b G Start → 0 ≤ C₀ → ∃ C δ' ρ₀ : ℝ, 0 < δ' ∧
    ∀ {ρ : ℝ} {A' φ : ℝ → Y → ℍ[ℝ]} {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] {E : (ℝ → Y → SpinorPair) → H}, ρ₀ ≤ ρ → Start δ' ρ A' φ →
      (∀ V W, IsTestField univ V → IsTestField univ W →
        ⟪E V, E W⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, W p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      ∃ (F F' : SquarePaths (IntervalFunctions g α β) →L[ℝ] H)
        (χ P : SquarePaths (IntervalFunctions g α β) →L[ℝ] SquarePaths (IntervalFunctions g α β)),
        (∀ a x, IsPlanePath a x → IsPlanePath (cutStrip η τ a) (χ x)) ∧
        (∀ a x, IsStripTest α β a → IsPlanePath a x →
          F (χ x) = E (X.mode he u κ₀ f ρ (cutStrip η τ a)) ∧
          F' (χ x) = E (X.comode he u κ₀ f ρ (cutStrip η τ a))) ∧
        (∀ a x, IsStripTest α β a → IsPlanePath a x → ∃ a₂ : ℂ → EuclideanSpace ℂ (Fin g),
          (∀ j, IsPlaneTest (stripPart r X.Z q' j) fun z => a₂ z j) ∧ (∀ z, ‖a₂ z‖ ≤ ‖a z‖) ∧
          (∀ j z, η j z.re * τ z = 1 → a₂ z j = a z j) ∧ F x = E (X.mode he u κ₀ f ρ a₂)) ∧
        IsCoupling N B ε₁ C₀ s r ε C
          {p | ∃ V v, IsTestField univ V ∧
            p = (E V, E (borderedHessian he u A' φ (fun i => G i ρ) V v))}
          (wideGraph α β X.S X.m X.c) F F' χ P := by
  obtain ⟨B, hB, L₁, hL₁, hrest⟩ := exists_norm_rest_le.{v} g hK hκ (abs_nonneg A)
  refine ⟨√K, B, Real.sqrt_nonneg K, hB, fun ε₁ hε₁ => ?_⟩
  obtain ⟨L₂, hL₂, hpart⟩ := exists_integral_sub_cutStrip_le g hK hκ (abs_nonneg A)
    (pow_pos hε₁ 2)
  obtain ⟨L₃, hL₃, hcut⟩ := exists_cutoffs_wideOperator g (A := |A|) hK hκ
  refine ⟨min L₁ (min L₂ L₃), lt_min hL₁ (lt_min hL₂ hL₃), fun s hs => ?_⟩
  have hK1 : 0 < 5 * √K + 1 := by positivity
  have hs1 {s : ℝ} (hs : 0 < s) : 5 * √K * √((s / (5 * √K + 1)) ^ 2) ≤ s := by
    rw [Real.sqrt_sq (by positivity), mul_div_left_comm]
    exact mul_le_of_le_one_right hs.le ((div_le_one hK1).2 (by linarith))
  obtain ⟨h₀, r₀, hr₀, hcut⟩ := hcut ((s / (5 * √K + 1)) ^ 2) (by positivity)
  refine ⟨h₀, r₀, hr₀, fun Z hZ hZ1 => ?_⟩
  obtain ⟨δ₁, hδ₁, hpart⟩ := hpart Z hZ hZ1
  obtain ⟨δ₂, hδ₂, hδZ⟩ := hZ.isCompact.exists_thickening_subset_open
    (isOpen_Ioo.preimage continuous_re) hZ1
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun τ hτ ε hε => ?_⟩
  have hτ1 (z : ℂ) (hz : z.re ∉ Ioo 0 1) : τ z = 1 :=
    hτ.eq_one fun h => hz (hδZ (Metric.thickening_mono (min_le_right _ _) _ h))
  have hτ2 : IsPointCutoff δ₁ Z τ := { hτ with
    eq_one := fun hz => hτ.eq_one fun h => hz (Metric.thickening_mono (min_le_left _ _) _ h) }
  obtain ⟨τ₂, ⟨hτ₂, hτ₂1, hτ₂Z, hτ₂τ, hτ₂0⟩, h2⟩ := hcut hZ hZ1 hτ
    ((ε / 2 / (5 * √K + 1)) ^ 2) (by positivity)
  obtain ⟨t, ht, htZ⟩ := hZ.isCompact.exists_thickening_subset_open
    (isOpen_interior (s := {z | τ₂ z = 0})) fun z hz => mem_interior_iff_mem_nhds.2 (hτ₂Z z hz)
  refine ⟨t, ht, ?_⟩
  intro Y _ _ _ _ _ _ _ e he u r ℓ α β κ₀ C₀ K₂ f p p₁ q q' X η n Z₀ G Start b hr hr' hα hβ hf
    hκ₀ hX hXZ hp hη hS hb hC₀
  replace hX : X.IsWide he u K κ |A| r ℓ α β h₀ p q q' :=
    { hX with norm_le := hX.norm_le.trans (le_abs_self A) }
  have hL (L : ℝ) (hL : min L₁ (min L₂ L₃) ≤ L) : α ∈ Icc (-L) 0 ∧ β ∈ Icc 1 (1 + L) :=
    ⟨⟨by linarith [hα.1], hα.2⟩, hβ.1, by linarith [hβ.2]⟩
  obtain ⟨m1, m1'⟩ := hL L₁ (min_le_left _ _)
  obtain ⟨m2, m2'⟩ := hL L₂ ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨m3, m3'⟩ := hL L₃ ((min_le_right _ _).trans (min_le_right _ _))
  have hZ0 (z : ℂ) (hz : z ∈ X.Z) : ∀ᶠ x in 𝓝 z, τ₂ x = 0 :=
    mem_interior_iff_mem_nhds.1 (htZ (hXZ hz))
  have hXZ1 : X.Z ⊆ {z | z.re ∈ Ioo (0 : ℝ) 1} := fun z hz => by_contra fun h =>
    one_ne_zero ((hτ₂0 z h).symm.trans (hZ0 z hz).self_of_nhds)
  have hp₁ (j : Fin g) : p₁ j false ≤ 0 ∧ 1 ≤ p₁ j true :=
    ⟨(hp j).1.trans (hX.hasBarriers.left j).2.2.2, (hX.hasBarriers.right j).1.trans (hp j).2⟩
  obtain ⟨D, m', c', hw⟩ := hX.exists_isSlowWall
  obtain ⟨η₂, C₁, hη₂, h2⟩ := h2 hr hr' m3 m3' (fun j => (hw j).1) (fun j => (hw j).2) hX.norm_le
    hX.hasBarriers
  obtain ⟨C, δ', ρ₁, hδ', h1⟩ := hX.exists_abs_inner_borderedHessian_sub_le hK.le hr hf hκ₀ hS hb
    hC₀ hp hη hτ1 hη₂ hτ₂ hτ₂1 hZ0 hτ₂0 hB hε (hs1 hs) (hs1 (half_pos hε)) h2
  have hwid : IsWider r X.Z q' τ η₂ τ₂ := ⟨hη₂, hτ₂, hτ₂1, disjoint_left.2 fun z hz hzZ =>
    notMem_tsupport_iff_eventuallyEq.2 (hZ0 z hzZ) hz, hτ₂τ⟩
  obtain ⟨C₂, ρ₂, hC₂, hF⟩ := hX.exists_modeMaps hr hf hκ₀
    (fun j => ⟨(hη₂ j).1, (hη₂ j).2.1, (hη₂ j).2.2.2⟩) hτ₂ hτ₂1 hwid.disjoint
  obtain ⟨ρ₃, hT⟩ := hX.exists_comodeMap hf hκ₀
  obtain ⟨ρ₄, h4⟩ := hX.exists_norm_cut_le hK.le hr hf hκ₀ hp hη hτ.contDiff hτ.mem_Icc hwid hε
  refine ⟨|C| + C₂ + √(2 * K), δ', max (max ρ₁ ρ₂) (max ρ₃ ρ₄), hδ', ?_⟩
  intro ρ A' φ H _ _ _ E hρ hAφ hE
  simp only [max_le_iff] at hρ
  obtain ⟨⟨hρ1, hρ2⟩, hρ3, hρ4⟩ := hρ
  obtain ⟨F, _, hF1, hF2, -⟩ := hF hρ2 hE
  obtain ⟨T, hT1, hT2, hT3⟩ := hT hρ3 hE
  obtain ⟨χ, hχ1, hχ2, hχ3⟩ := exists_cutOperator (α := α) (β := β) hη hτ
  obtain ⟨χ₂, -, hχ₂2, hχ₂3⟩ := exists_cutOperator_of_continuous (α := α) (β := β)
    (fun j => (hη₂ j).1.continuous) (fun j => (hη₂ j).2.1) hτ₂.continuous hτ₂1
  obtain ⟨P, -, hP1, hP2, hP3, -⟩ := exists_projections (χ := χ) (R := ∅) (by simp)
  have hcut {a : ℂ → EuclideanSpace ℂ (Fin g)} (ha : IsStripTest α β a) :=
    hX.isPlaneTest_cut hr hp hη hτ.contDiff hwid ha
  have hFχ {a : ℂ → EuclideanSpace ℂ (Fin g)} {x : SquarePaths (IntervalFunctions g α β)}
      (ha : IsStripTest α β a) (hx : IsPlanePath a x) :
      F (χ x) = E (X.mode he u κ₀ f ρ (cutStrip η τ a)) := by
    obtain ⟨-, -, c3, c4⟩ := hcut ha
    rw [hF2 _ _ c3 (hχ3 a x hx), c4]
  refine ⟨F, T ∘L χ₂, χ, P, hχ3, fun a x ha hx => ⟨hFχ ha hx, ?_⟩, fun a x ha hx =>
    ⟨cutStrip η₂ τ₂ a, (hcut ha).2.1, norm_cutStrip_le (fun j => (hη₂ j).2.1) hτ₂1 a,
      fun j z hz => ?_, hF2 a x ha hx⟩, hχ1, hχ2, hP1, hP2, fun x => ⟨?_, ?_⟩,
      fun {x y} hxy => ?_, fun {x y} hxy => ⟨?_, ?_⟩, fun {x y} hxy => ?_⟩
  · obtain ⟨c1, -, -, c4⟩ := hcut ha
    exact hT2 _ _ c1 (c4 ▸ hχ₂3 _ _ (hχ3 a x hx))
  · have h5 : η₂ j z.re = 1 := (hη₂ j).2.2.1 _ ((hX.edge_eq hr hp hη j).2.1 _
      (left_ne_zero_of_mul (hz ▸ one_ne_zero)))
    have h6 : τ₂ z = 1 := hτ₂τ z (right_ne_zero_of_mul (hz ▸ one_ne_zero))
    simp [cutStrip, h5, h6]
  · refine (hF1 x).1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg x))
    linarith [abs_nonneg C, Real.sqrt_nonneg (2 * K)]
  · have h5 : ‖χ₂ x‖ ≤ ‖x‖ := by
      have h6 := (hχ₂2 x).trans (real_inner_le_norm _ _)
      nlinarith [norm_nonneg x, norm_nonneg (χ₂ x)]
    refine (hT1 (χ₂ x)).trans (mul_le_mul ?_ h5 (norm_nonneg _) (by positivity))
    linarith [abs_nonneg C]
  · obtain ⟨a, ha, hx, hy⟩ := hxy
    have h5 := (h4 hρ4 hE ha hx (hχ3 a x hx)).1
    rw [← hFχ ha hx, ← hF2 a x ha hx] at h5
    refine h5.trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ hε.le) _)
    exact pow_le_pow_left₀ (norm_nonneg x) (le_add_of_nonneg_right (norm_nonneg y)) 2
  · obtain ⟨a, ha, hx, hy⟩ := hxy
    have h5 := (h4 hρ4 hE ha hx (hχ3 a x hx)).2
    rw [← hFχ ha hx] at h5
    refine h5.trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ hε.le) _)
    exact le_add_of_nonneg_right (norm_nonneg y)
  · obtain ⟨a, ha, hx, hy⟩ := hxy
    exact norm_sub_le_of_integral_le hε₁.le ha hx hy (hχ3 a x hx)
      (hcut ha).2.2.1.contDiff.continuous (hpart hr m2 m2' (fun j => (hw j).1) hX.norm_le hp₁ hη hτ2
        ha)
  · obtain ⟨a, ha, hx, hy⟩ := hxy
    obtain ⟨x', hx', hB'⟩ := hrest hr m1 m1' hX hXZ1 ha hx hy
    obtain ⟨h5, h6⟩ := h1 hρ1 hAφ hE hT1 hT3 hχ1 hχ3 hχ₂3 hP2 hP3 ha hx hy hx' hB'
    refine ⟨x', h5, hB', ?_⟩
    rintro _ _ ⟨V, v, hV, h7⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h7
    obtain ⟨w, hw0, hw1, hw2, hw3⟩ := h6 V v hV
    rw [← hF2 a x ha hx] at hw3
    refine ⟨w, hw0, hw1, hw2, hw3.trans (add_le_add_right (mul_le_mul_of_nonneg_right ?_
      (by positivity)) _)⟩
    linarith [le_abs_self C, Real.sqrt_nonneg (2 * K)]

end SeibergWitten.VortexSurface.WideCurve
