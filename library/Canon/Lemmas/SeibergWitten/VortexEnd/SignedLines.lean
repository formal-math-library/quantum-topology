/-
Signed systems of linearised monopole equations at flow lines near a current.
-/
import Canon.Lemmas.Analysis.SmoothTransitionBound
import Canon.Lemmas.SeibergWitten.VortexEnd.LineSystems
import Canon.Lemmas.SeibergWitten.VortexEnd.VelocitySign
import Canon.Lemmas.SeibergWitten.VortexSurface.BorderBounds

/-!
# Signed systems at flow lines near a current

The linearised equation of a current has systems of further unknowns and equations, with a sign. The
linearised Seiberg-Witten equations at the flow lines near the current can be solved with the same
systems.

## Main result

* `SeibergWitten.VortexEnd.exists_isSignedSystem`
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField SeibergWitten.VortexLine SeibergWitten.VortexSurface Set
open scoped ContDiff Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexEnd

/-- The functions that make equations complex linear at some times. -/
private def IsSwitch (θ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ (∀ t, θ t ∈ Icc 0 1) ∧ ∀ t, |deriv θ t| ≤ 22

private theorem isSwitch_timeSwitch (a b : ℝ) : IsSwitch (timeSwitch a b) := by
  have h0 (t : ℝ) : Real.smoothTransition t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have h1 (t : ℝ) : deriv Real.smoothTransition t ∈ Icc (0 : ℝ) 22 :=
    ⟨Real.smoothTransition.monotone.deriv_nonneg, Real.smoothTransition.deriv_le t⟩
  have hS : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  refine ⟨(hS.comp (f := fun t => t - a + 1) (by fun_prop)).mul
    (hS.comp (f := fun t => b + 1 - t) (by fun_prop)),
    .of_support_subset_isCompact (isCompact_Icc (a := a - 1) (b := b + 1)) fun t ht => ?_,
    fun t => ⟨mul_nonneg (h0 _).1 (h0 _).1, mul_le_one₀ (h0 _).2 (h0 _).1 (h0 _).2⟩, fun t => ?_⟩
  · by_contra h
    rw [mem_Icc, not_and_or, not_le, not_le] at h
    refine ht ?_
    rcases h with h | h
    · rw [timeSwitch, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
    · rw [timeSwitch, Real.smoothTransition.zero_of_nonpos (x := b + 1 - t) (by linarith), mul_zero]
  · have h2 (t : ℝ) := ((hS.differentiable (by simp)) t).hasDerivAt
    have h3 : HasDerivAt (fun t => t - a + 1) 1 t := ((hasDerivAt_id t).sub_const a).add_const 1
    have h4 : HasDerivAt (fun t => b + 1 - t) (-1) t := (hasDerivAt_id t).const_sub (b + 1)
    have h5 := ((h2 (t - a + 1)).comp t h3).mul ((h2 (b + 1 - t)).comp t h4)
    change |deriv (Real.smoothTransition ∘ (fun t => t - a + 1) *
      Real.smoothTransition ∘ fun t => b + 1 - t) t| ≤ 22
    rw [h5.deriv, abs_le]
    have h6 := h0 (t - a + 1)
    have h7 := h0 (b + 1 - t)
    have h8 := h1 (t - a + 1)
    have h9 := h1 (b + 1 - t)
    simp only [Function.comp_apply]
    constructor <;> nlinarith [h6.1, h6.2, h7.1, h7.2, h8.1, h8.2, h9.1, h9.2,
      mul_nonneg h8.1 h7.1, mul_nonneg h6.1 h9.1, mul_le_mul h8.2 h7.2 h7.1 (by norm_num),
      mul_le_mul h6.2 h9.2 h9.1 (by norm_num)]

private theorem IsSwitch.add {θ θ' : ℝ → ℝ} (h : IsSwitch θ) (h' : IsSwitch θ') {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : IsSwitch fun s => (1 - t) * θ s + t * θ' s := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨k1, k2, k3, k4⟩ := h'
  have ht' := sub_nonneg.2 ht.2
  refine ⟨(contDiff_const.mul h1).add (contDiff_const.mul k1), h2.mul_left.add k2.mul_left,
    fun s => convex_Icc (0 : ℝ) 1 (h3 s) (k3 s) ht' ht.1 (by ring), fun s => ?_⟩
  have h5 := (((h1.differentiable (by simp)) s).hasDerivAt.const_mul (1 - t)).add
    (((k1.differentiable (by simp)) s).hasDerivAt.const_mul t)
  rw [show deriv (fun s => (1 - t) * θ s + t * θ' s) s = _ from h5.deriv]
  exact abs_le.2 (convex_Icc (-22 : ℝ) 22 (abs_le.1 (h4 s)) (abs_le.1 (k4 s)) ht' ht.1 (by ring))

/-- Positive multiples of a section move where it moves. -/
private theorem _root_.SeibergWitten.VortexSurface.IsPositiveMultiple.deriv_ne_zero {Y : Type*}
    {Ω : Set (ℝ × Y)} {c : ℝ} {σ σ' : ℝ → Y → ℍ[ℝ]} (h : IsPositiveMultiple Ω c σ σ') {t : ℝ}
    {y : Y} (hΩ : ∀ᶠ s in 𝓝 t, (s, y) ∈ Ω) (h' : DifferentiableAt ℝ (fun s => σ' s y) t)
    (h0 : σ t y = 0) (hd : deriv (fun s => σ s y) t ≠ 0) :
    σ' t y = 0 ∧ deriv (fun s => σ' s y) t ≠ 0 := by
  obtain ⟨C, d, hd0, h⟩ := h
  have h1 : σ' t y = 0 := by
    obtain ⟨f, -, -, h2, -⟩ := h _ hΩ.self_of_nhds
    simpa [h0] using h2
  refine ⟨h1, fun h2 => hd (HasDerivAt.deriv ?_)⟩
  have h3 := hasDerivAt_iff_isLittleO.1 h'.hasDerivAt
  rw [h2] at h3
  simp only [h1, smul_zero, sub_zero] at h3
  rw [hasDerivAt_iff_isLittleO]
  simp only [h0, smul_zero, sub_zero]
  refine Asymptotics.IsBigO.trans_isLittleO (.of_bound (2 / d) (hΩ.mono fun s hs => ?_)) h3
  obtain ⟨f, hf, -, h4, -⟩ := h _ hs
  have h5 := norm_sub_norm_le (f • σ s y) (σ' s y)
  rw [norm_smul, Real.norm_of_nonneg (hd0.le.trans hf), norm_sub_rev] at h5
  have h6 := mul_le_mul_of_nonneg_right hf (norm_nonneg (σ s y))
  rw [div_mul_eq_mul_div, le_div_iff₀ hd0]
  simp only at h4
  linarith

section Border

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {v : Y → Fin 3 → ℝ} {χ : ℝ → Y → ℝ}

/-- The weight of translations is a test function. -/
private theorem isTestField_of_smul_imQ (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)
    (hv1 : ∀ y, v y ⬝ᵥ v y = 1) {Ω : Set (ℝ × Y)}
    (h : IsTestField Ω fun t y => χ t y • imQ (v y)) : IsTestField Ω χ := by
  have h1 := h.bilin (innerSL ℝ) (g := fun _ y => imQ (v y))
    ((imQCLM.contMDiff.comp hv).comp contMDiff_snd)
  convert h1 using 3 with t y
  rw [map_smul, smul_apply, innerSL_apply_apply,
    show ⟪imQ (v y), imQ (v y)⟫ = 1 from (inner_imQ _ _).trans (hv1 y), smul_eq_mul, mul_one]

/-- The border of the translations is positive on velocities. -/
private theorem integral_inner_pos [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {r : ℝ} (hr : 0 < r)
    {z : ℝ → MonopoleFloer.Field Y} (h : ∫ p : ℝ × Y, χ p.1 p.2 * (r - ‖(z p.1).2 p.2‖ ^ 2) *
      (deriv (fun s => (z s).1 p.2) p.1 ⬝ᵥ v p.2) ∂(volume.prod (frameVolume e)) < 0) :
    0 < ∫ p : ℝ × Y, ⟪extendedSection (0, timeDeriv 1 z p.1) p.2, borderField r (fun t => (z t).2)
      (fun t y => χ t y • imQ (v y)) p.1 p.2⟫ ∂(volume.prod (frameVolume e)) := by
  have h1 (p : ℝ × Y) : ⟪extendedSection (0, timeDeriv 1 z p.1) p.2, borderField r
      (fun t => (z t).2) (fun t y => χ t y • imQ (v y)) p.1 p.2⟫ =
        -(1 / (2 * √r)) * (χ p.1 p.2 * (r - ‖(z p.1).2 p.2‖ ^ 2) *
          (deriv (fun s => (z s).1 p.2) p.1 ⬝ᵥ v p.2)) := by
    have h2 : (timeDeriv 1 z p.1).1 p.2 = deriv (fun s => (z s).1 p.2) p.1 := by
      rw [← iteratedDeriv_one]
      rfl
    have h3 (a b : Fin 3 → ℝ) : ⟪(1 / 2 : ℝ) • imQ a, imQ b⟫ = 1 / 2 * (a ⬝ᵥ b) :=
      (real_inner_smul_left _ _ _).trans (congrArg _ (inner_imQ a b))
    rw [extendedSection_apply, borderField, WithLp.prod_inner_apply]
    simp only [h2, inner_zero_right, add_zero, inner_smul_right, Pi.zero_apply, Quaternion.coe_zero,
      sub_zero, h3]
    field_simp
    ring
  simp only [h1]
  rw [integral_const_mul]
  exact mul_pos_of_neg_of_neg (neg_neg_of_pos (by positivity)) h

/-- Systems that can be solved and have a sign. -/
private theorem exists_isSignedSystem_of [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {r δ a s₀ K K' : ℝ} {N : ℕ}
    {z : ℝ → MonopoleFloer.Field Y} {c F F' F₁ : FunctionBorder Y} {ς : ℤ} {Ω : Set (ℝ × Y)}
    {𝒮 : (ℝ → ℝ) → (b : FunctionBorder Y) → Matrix (Fin b.n) (Fin b.m) ℝ → Prop}
    (h : HasSystemSign v s₀ χ c F F' F₁ ς 𝒮) (h1 : ∀ {θ b X}, 𝒮 θ b X →
      b.m ≤ N ∧ b.n = b.m + 1 ∧ b.IsBounded e Ω K ∧ ∀ i j, |X i j| ≤ K)
    (h2 : ∀ {θ b X}, IsSwitch θ → 𝒮 θ b X → IsBorderedOnto he u v r (fun t y => imQ ((z t).1 y))
      (fun t => (z t).2) (fun t => (z t).2) θ δ b ((a ^ 2)⁻¹ • X) K')
    (h3 : 0 < ∫ p : ℝ × Y, ⟪extendedSection (0, timeDeriv 1 z p.1) p.2, borderField r
      (fun t => (z t).2) (fun t y => χ t y • imQ (v y)) p.1 p.2⟫ ∂(volume.prod (frameVolume e))) :
    ∃ K 𝒮, IsSignedSystem he u v r δ a s₀ K z χ c F F' F₁ ς 𝒮 := by
  have hS : HasSystemSign v s₀ χ c F F' F₁ ς fun θ b X => IsSwitch θ ∧ 𝒮 θ b X :=
    ⟨h.nonneg, fun h4 h5 => ⟨isSwitch_timeSwitch _ _, h.before h4 h5⟩,
      fun h4 h5 => ⟨isSwitch_timeSwitch _ _, h.after h4 h5⟩,
      fun hD hD' hκ hi => h.sign_eq hD hD' hκ fun t ht b X h => hi t ht b X
        ⟨(isSwitch_timeSwitch _ _).add (isSwitch_timeSwitch _ _) ht, h⟩⟩
  refine ⟨max (max (N : ℝ) K) K', fun θ b X => IsSwitch θ ∧ 𝒮 θ b X, { hS with
    isSwitch := fun h => ⟨h.1.1, h.1.2.1, h.1.2.2.1⟩
    isBounded := fun h => ?_
    isBorderedOnto := fun h => (h2 h.1 h.2).mono (le_max_right _ _)
    integral_pos := h3 }⟩
  obtain ⟨h6, h7, h8, h9⟩ := h1 h.2
  have h10 : K ≤ max (max (N : ℝ) K) K' := (le_max_right _ _).trans (le_max_left _ _)
  exact ⟨(Nat.cast_le.2 h6).trans ((le_max_left _ _).trans (le_max_left _ _)), h7,
    h8.mono (subset_univ _) h10, fun i j => (h9 i j).trans h10⟩

end Border

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b₀ : Y → Fin 3 → ℝ} {ι : Type*} [Finite ι]
  {T : ι → LinearTube e} {κ : ℝ} {f : ℂ → ℝ}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  (hκ : 0 < κ) (hf : IsProfile κ f) (hT : ∀ i, (T i).IsAdapted he u v b₀)
  (hTd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))

include hu hu0 hv hv1 hκ hf hT hTd

/-- **The flow lines near a current** have signed systems, if the current has them. -/
theorem exists_isSignedSystem : ∃ c a₀ : ℝ, 0 < c ∧ 0 < a₀ ∧
    ∀ {k m m' : ι → ℕ} {ν : ι → ℝ} {Z : Set (ℝ × Y)} {a : (i : ι) → Fin (m i) → ℂ → ℂ}
      {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {x x' : Y → ℍ[ℝ]} {σ₀ : ℝ → Y → ℍ[ℝ]},
      IsCurrentSection he u v T k m m' ν Z a a' x x' σ₀ →
    ∃ δ₀ > 0, ∀ (N : ℕ) (K C : ℝ), 1 ≤ C → ∃ l₀ S₁ ε₀ τ₀ : ℝ, 0 < ε₀ ∧ 0 < τ₀ ∧
    ∀ {S l r d ε : ℝ} {σ P B : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
      {δ s₀ : ℝ} {χ : ℝ → Y → ℝ} {b F F' F₁ : FunctionBorder Y} {ς : ℤ}, S₁ ≤ S → l₀ ≤ l →
      IsNormalTube he u v T k m m' ν a a' S l r d σ P B foot R →
      IsPositiveMultiple (simpleRegion T k m m' (S + 2 * l) r (1 / 2)) ε σ₀ σ → 0 ≤ δ → δ ≤ δ₀ →
      (∀ t y, 0 ≤ χ t y) → (∃ t y, σ₀ t y = 0 ∧ 0 < χ t y ∧ deriv (fun s => σ₀ s y) t ≠ 0) →
      HasSystemSign v s₀ χ b F F' F₁ ς
        (IsCurveSystem he u v T k m m' S l r d σ P B foot N K δ) →
      ∀ M τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ᶠ ρ in atTop, ∀ {n w : ℝ → Y → Fin 3 → ℝ} {A φ : ℝ → Y → ℍ[ℝ]}
        {V : ℝ → Y → SpinorPair} {z : ℝ → MonopoleFloer.Field Y},
        IsStart he u v T k m m' ν κ ρ S (2 * l) r (ρ ^ (τ - 1)) ε₀ M f σ P B a a' A φ →
        IsApproximateLine he u (fun _ => v) n τ ρ w A φ →
        IsNearbyLine he u (fun _ => v) n (C * τ) ρ (fun _ _ => 1)
          (fun _ y => (2 * κ * ρ ^ 2) • v y - b₀ y) A φ V z →
        ∃ g ∈ gaugeGroup Y, ∃ K 𝒮, IsSignedSystem he u v (2 * κ * ρ ^ 2) (c * δ) a₀ s₀ K
          (fun t => gaugeField he u g (z t)) χ b F F' F₁ ς 𝒮 := by
  obtain ⟨c, a₀, hc, ha₀, h1⟩ := exists_isBorderedOnto (he := he) hu hu0 hv hv1 hκ hf hT hTd
  refine ⟨c, a₀, hc, ha₀, fun {k m m' ν Z a a' x x' σ₀} hσ₀ => ?_⟩
  obtain ⟨δ₀, hδ₀, h1⟩ := h1 hσ₀
  refine ⟨δ₀, hδ₀, fun N K C hC => ?_⟩
  obtain ⟨l₀, S₁, ε₀, τ₀, hε₀, hτ₀, h1⟩ := h1 N K 22 C hC
  refine ⟨max l₀ 1, S₁, ε₀, min τ₀ (1 / (4 * C)), hε₀, by positivity, ?_⟩
  intro S l r d ε σ P B foot R δ s₀ χ b F F' F₁ ς hS hl hσ hσσ hδ hδ' hχ hχσ hs M τ hτ hτ'
  obtain ⟨hl₀, hl₁⟩ := max_le_iff.1 hl
  obtain ⟨hτ₀', hτC⟩ := le_min_iff.1 hτ'
  have hr := hσ.pos
  have hs₀ := hs.nonneg
  have hτC' : C * τ < 1 / 2 := by
    rw [le_div_iff₀ (by positivity)] at hτC
    linarith
  have hχS : IsTestField (simpleRegion T k m m' S (2 * r) (2 / 3)) χ := by
    have h2 := (hs.before le_rfl le_rfl).isBounded.left.left
    exact isTestField_of_smul_imQ hv hv1 (h2 _ (.inr ⟨(0 : Fin 1), rfl⟩)).1
  obtain ⟨t, y, h3, h4, h5⟩ := hχσ
  have h6 : (t, y) ∈ simpleRegion T k m m' S (2 * r) (2 / 3) :=
    hχS.2.2 (subset_tsupport (fun p : ℝ × Y => χ p.1 p.2) h4.ne')
  have h7 : ∀ᶠ s in 𝓝 t, (s, y) ∈ simpleRegion T k m m' (S + 2 * l) r (1 / 2) := by
    filter_upwards [Ioo_mem_nhds (sub_one_lt t) (lt_add_one t)] with s hs
    refine simpleRegion_subset (S := S + 1) (r := 2 * r) (a := 2 / 3) (by linarith) (by linarith)
      (by norm_num) fun i => ⟨(h6 i).1, fun hi h => (h6 i).2.1 hi ?_, fun hi h => (h6 i).2.2 hi ?_⟩
    · have h8 : s < -(S + 1) := h
      change t < -S
      linarith [hs.1]
    · have h8 : S + 1 < s := h
      change S < t
      linarith [hs.2]
  have hσ' := hσσ.deriv_ne_zero h7 (IsSmoothFunctionFamily.differentiableAt (u := σ)
    hσ.isNormalSection.contMDiff y t) h3 h5
  obtain ⟨ρ₁, h8⟩ := exists_integral_deriv_lt_zero (b₀ := b₀) hu hu0 hv hv1 hκ hf (by linarith) hσ
    (χ := χ) ⟨hχS.1, hχS.2.1, hχS.2.2.trans (simpleRegion_subset (by linarith) (by linarith)
      (by norm_num))⟩ hχ ⟨t, y, hσ'.1, h4, hσ'.2⟩ M ε₀ (τ := C * τ) (by positivity) hτC'
  filter_upwards [h1 hS hl₀ hσ M τ hτ hτ₀', eventually_ge_atTop ρ₁, eventually_ge_atTop 1]
    with ρ h1 hρ₁ hρ n w A φ V z hst hap hz
  obtain ⟨g, hg, K', h9⟩ := h1 hst hap hz
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have h10 := h8 ρ n A φ V _ hρ₁ (hst.mono (Real.rpow_le_rpow_of_exponent_le hρ (by
    linarith [le_mul_of_one_le_left hτ.le hC])) le_rfl) (hz.gaugeField hu0 hg)
  exact ⟨g, hg, exists_isSignedSystem_of (K' := K') hs
    (fun h => ⟨h.m_le, h.n_eq, h.isBounded, h.abs_le⟩)
    (fun hθ h => h9 hθ.1 hθ.2.2.1 hθ.2.2.2 hδ hδ' h)
    (integral_inner_pos (χ := χ) (v := v) (z := fun t => gaugeField he u g (z t)) (by positivity)
      h10)⟩

end SeibergWitten.VortexEnd
