/-
Solutions of the Seiberg-Witten equations near surfaces with a wide strip.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.LinePairs
import Canon.Lemmas.SeibergWitten.VortexEnd.StartClass
import Canon.Lemmas.SeibergWitten.VortexSurface.StripSizes

/-!
# Solutions near surfaces with a wide strip

The solutions of the Seiberg-Witten equations with vortices along a surface are found near explicit
approximate solutions. Pages and sheets of this surface give a wide strip, and the approximate
solutions are good enough for the estimates on it.

## Main result

* `SeibergWitten.VortexEnd.StillSet.HasSurface.eventually_exists_wideCurve`
-/

open Filter FloerAnalysis FurtherProofs.InstantonKnot SeibergWitten.VortexLine
open SeibergWitten.VortexSurface Set Topology
open scoped BoundedContinuousFunction ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

/-- **The wide curve of a line.** The zeros of the section in the explicit pairs of a line have
pages and sheets far from the multiple orbits and from the set where nothing moves. They are a wide
curve, and the explicit pairs are approximate solutions near it. The columns are the modes of the
clocks `j i`, which do not meet the strip. -/
theorem StillSet.HasSurface.eventually_exists_wideCurve {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    [MeasurableSpace Y] [BorelSpace Y] : ∃ ε₀ η₀ : ℝ, 0 < ε₀ ∧ 0 < η₀ ∧
    ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y}, (∀ x, u x ≠ 0) →
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) → ∀ {J ι : Type} [Finite J] [Finite ι]
      {N : StillSet he u J} {χ : J → Y → ℝ} {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ}
      {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ} {V : Set Y} {Z : Set (ℝ × Y)}
      {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {σ₀ : ℝ → Y → ℍ[ℝ]}
      {f : ℂ → ℝ} {n : ℕ} {b : Fin n → ℝ → ℝ} {η : Fin n → Y → Fin 3 → ℝ} {K₂ : ℝ},
      N.AreCutoffs (η₀ / (Nat.card J + 1)) χ → N.HasSurface v μ T k m m' ν V Z a a' σ₀ →
      IsProfile (1 / 2) f →
      (∀ i, 1 < m i ∨ 1 < m' i → Irrational (ν i * (T i).period / (2 * Real.pi))) →
      (∃ S, ∀ i, (1 < m i → IsNonresonant (T i).period (-ν i * (T i).period) S (a i)) ∧
        (1 < m' i → IsNonresonant (T i).period (ν i * (T i).period) S (a' i))) →
      N.IsInvertibleWith χ v T k m m' σ₀ b η K₂ → (∀ i, ContDiff ℝ ∞ (b i) ∧
        HasCompactSupport (b i) ∧ ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (η i)) →
      ∃ ε₁ > 0, ∀ᶠ l in atTop, ∀ᶠ ε' in 𝓝[>] 0, ∀ᶠ S in atTop, ∀ᶠ r' in 𝓝[>] 0, ∀ {ε : ℝ}
        {w : ℝ → ℝ → Y → Fin 3 → ℝ} {x y : ℝ → MonopoleFloer.Field Y}
        {z : ℝ → ℝ → MonopoleFloer.Field Y}
        (s : N.LineStart f ε v μ T k m m' ν a a' σ₀ b η w x y z), ε ≤ ε₀ → s.l = l → s.ε' = ε' →
        s.S = S → s.r = r' →
      -- the strip
      ∀ {g : ℕ} {O W : Set Y} {Q : StripSize g} {Z₁ : Set ℂ} {X₁ : EdgeSheets Y g} {π₀ : ℝ × Y → ℂ}
        {L₀ L₀' : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]}
        {S₁ : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}
        {w₁ c₁ : Fin g → ℝ × ℝ →ᵇ ℝ}, Q.ℓ ≤ 1 / 8 → 3 * (2 * K₂ + 1) ≤ Q.K₁ → IsClosed Z₁ →
      let Ω := simpleRegion T k m m' (S + l) r' (1 / 2) \ {p | p.2 ∈ interior N.carrier}
      X₁.IsAtlas he u v Ω s.σ s.P s.B s.d s.foot Q.K Q.r (4 * Q.ℓ) Z₁ Q.p Q.q' π₀ L₀ L₀' S₁ w₁ c₁ →
      N.HasStripParts χ T k m m' O W S r' s.σ Q.r (4 * Q.ℓ) Z₁ Q.q Q.q' π₀ X₁ →
      (∃ (D : Fin g → Set ℝ) (w' c' : Fin g → ℝ × ℝ →ᵇ ℝ), ∀ j,
        IsSlowWall Q.K Q.κ Q.r Q.α Q.β (D j) (w₁ j) (w' j) (c₁ j) (c' j) ∧
          IsHighWall Q.r Q.α Q.β (D j) (w₁ j) (Q.q j) (Q.q' j)) →
      HasBarriers Q.r Q.α Q.β Q.h w₁ c₁ Q.p Q.q Q.q' → ‖S₁‖ ≤ Q.A →
      -- the columns
      ∀ {n' : ℕ} (j : Fin n' ↪ Fin n), (∀ i, tsupport (η (j i)) ⊆ O) →
        ∃ X : WideCurve Y g, X.v = v ∧ X.Ω = Ω ∧ X.σ = s.σ ∧ X.P = s.P ∧ X.B = s.B ∧ X.d = s.d ∧
          X.foot = s.foot ∧ X.μ = μ ∧ X.Z = Z₁ ∧ X.S = S₁ ∧ X.m = w₁ ∧ X.c = c₁ ∧
          X₁.IsJoined Q.r (4 * Q.ℓ) Q.q' π₀ L₀ L₀' X.π X.L X.L' ∧
          (∀ t y, (t, y) ∈ simpleRegion T k m m' S (2 * r') (2 / 3) → y ∉ W → 5 ≤ X.w t y) ∧
          X.IsWide he u Q.K Q.κ Q.A Q.r Q.ℓ Q.α Q.β Q.h Q.p Q.q Q.q' ∧
          let Start δ ρ A φ := IsSurfaceStart N v μ T k m m' ν (1 / 2) ρ S l r' δ ε ε₁ s.K f s.σ s.P
            s.B a a' A φ
          X.IsStartClass he u (1 / 2) f Q.K₁ Q.r Q.q Q.q' (N.goodPart χ T k m m' S r')
            (fun i ρ => unitMode he u v (1 / 2) f s.σ s.d s.foot
              (clockNormal he u v s.σ (b (j i)) (η (j i))) ρ) Start ∧
          ∀ᶠ ρ in atTop, Start (s.C / ρ) ρ (s.A ρ) (s.φ ρ) := by
  obtain ⟨ε₀, η₀, hε₀, hη₀, H⟩ :=
    StillSet.HasSurface.exists_isStartClass (Y := Y) (κ := 1 / 2) (by norm_num)
  refine ⟨ε₀, η₀, hε₀, hη₀, fun {e he u} hu0 hu {J ι} _ _
    {N χ v μ T k m m' ν V Z a a' σ₀ f n b η K₂} hχ h hf hν hres hI hη => ?_⟩
  obtain ⟨ε₁, l₀, hε₁, H⟩ := H hu0 hu hχ h hf hν hres hI hη
  refine ⟨ε₁, hε₁, ?_⟩
  filter_upwards [eventually_ge_atTop l₀, eventually_gt_atTop 0] with l hl₀ hl
  obtain ⟨S₀, H⟩ := H l hl₀
  filter_upwards [Ioc_mem_nhdsGT hε₁] with ε' hε'
  filter_upwards [eventually_ge_atTop S₀] with S hS
  obtain ⟨r₀, hr₀, H⟩ := H S hS
  have hrT : ∀ᶠ r' : ℝ in 𝓝[>] 0, ∀ i, 2 * r' < (T i).radius :=
    eventually_all.2 fun i => ((eventually_lt_nhds (half_pos (T i).radius_pos)).filter_mono
      nhdsWithin_le_nhds).mono fun r' h => by linarith
  filter_upwards [Ioc_mem_nhdsGT hr₀, hrT] with r' hr' hrT ε w x y z s hε h1 h2 h3 h4 g O W Q Z₁ X₁
    π₀ L₀ L₀' S₁ w₁ c₁ hℓ hK₁ hZ Ω hX hp hw hb hA n' j hj
  subst h1 h2 h3 h4
  obtain ⟨w₀, π, L, L', A', C', hw₀, hj', hwide⟩ := h.exists_isWide rfl hl hr'.1 hrT
    s.isCurveSetting s.isTransverseSection s.isPositiveMultiple Q.K_pos.le Q.r_pos ⟨Q.ℓ_pos, hℓ⟩ hZ
    hX hp hw hb hA
  let X : WideCurve Y g := {
    v, Ω, μ, π, L, L', σ := s.σ, P := s.P, B := s.B, d := s.d, foot := s.foot, R := s.R, Z := Z₁
    c := c₁, w := w₀, S := S₁, m := w₁, A := A', C := C' }
  have hX' := H s.r s.ε' s.K Q.K₁ Q.r ε Q.q Q.q' X (N.goodPart χ T k m m' s.S s.r) j hr'.1 hr'.2 hK₁
    hε rfl rfl rfl s.isCurveSetting s.isTransverseSection s.isPositiveMultiple
    s.isJoined.toIsContinued (fun p hp _ => hp)
    (fun t y b h0 hb hL => hp.mem_of_ne_zero hj' h0 hb hL)
    fun t y i h0 hi i' hy => hp.notMem hj' (by linarith [Q.ℓ_pos]) h0 hi (hj i' hy)
  exact ⟨X, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hj', hw₀, hwide, hX',
    s.eventually_isStart.mono fun ρ h => h.2.1.of_le le_rfl hε'.2 le_rfl⟩

end SeibergWitten.VortexEnd
