/-
Exact solutions near a surface, with a wide strip of pages and sheets.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.LineClasses
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceEnds
import Canon.Lemmas.SeibergWitten.VortexEnd.WideLines

/-!
# The wide strips of lines

The pages and sheets of a surface give a wide strip. The exact solutions near the surface have all
that the estimates on this strip read.

## Main result

* `SeibergWitten.VortexEnd.StillSet.HasSurface.eventually_exists_hasLine`: **the wide strips of
  lines**.
-/

open Filter FloerAnalysis Manifold FurtherProofs.InstantonKnot SeibergWitten.VortexLine
open SeibergWitten.VortexSurface Set Topology
open scoped BoundedContinuousFunction ContDiff Quaternion

namespace SeibergWitten.VortexEnd

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y]

/-- **A line near a surface with pages and sheets has a wide strip.** The functions `ψ j` are one
where the functions `χ j` fall, and `θ` is not zero where the curve may be exchanged with others. -/
theorem StillSet.HasSurface.eventually_exists_hasLine (J : Type) [Fintype J] (g : ℕ) {Λ : ℝ}
    (hΛ : 0 < Λ) : ∃ ε₀ η₀ : ℝ, 0 < ε₀ ∧ 0 < η₀ ∧ ∀ K > 0, ∃ C₀ : ℝ, 0 ≤ C₀ ∧
    ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y}, (∀ x, u x ≠ 0) →
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) → ∀ {ι : Type} [Finite ι]
      {N : StillSet he u J} {χ ψ : J → Y → ℝ} {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ}
      {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ} {V : Set Y} {Z : Set (ℝ × Y)}
      {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {σ₀ : ℝ → Y → ℍ[ℝ]}
      {f : ℂ → ℝ} {n : ℕ} {b : Fin n → ℝ → ℝ} {η : Fin n → Y → Fin 3 → ℝ} {K₂ r : ℝ} {θ : Y → ℝ},
      -- the surface
      N.AreCutoffs η₀ χ → N.HasSurface v μ T k m m' ν V Z a a' σ₀ → IsProfile (1 / 2) f →
      (∀ i, 1 < m i ∨ 1 < m' i → Irrational (ν i * (T i).period / (2 * Real.pi))) →
      (∃ S, ∀ i, (1 < m i → IsNonresonant (T i).period (-ν i * (T i).period) S (a i)) ∧
        (1 < m' i → IsNonresonant (T i).period (ν i * (T i).period) S (a' i))) →
      N.IsInvertibleWith χ v T k m m' σ₀ b η K₂ → (∀ i, ContDiff ℝ ∞ (b i) ∧
        HasCompactSupport (b i) ∧ ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (η i)) →
      (∀ j, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (ψ j) ∧ (∀ y, ψ j y ∈ Icc 0 1) ∧
        tsupport (ψ j) ⊆ (N.chart j).toFun '' (N.chart j).source ∧
        ∃ c > 0, ∀ p ∈ (N.chart j).region, (N.chart j).toFun p ∈ tsupport (χ j) →
          |(N.chart j).length p.1| ≤ r * ‖(N.chart j).rate‖ ∧
            (‖p.2‖ < c → 0 < (N.chart j).length p.1 → ∀ i, |frameDeriv e i (χ j)
              ((N.chart j).toFun p)| ≤ η₀ / r * ψ j ((N.chart j).toFun p))) →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ → (∀ y, θ y ∈ Icc 0 1) →
      (∀ i, ∀ y ∈ (T i).image (T i).radius, ∑ j, ψ j y = 0 ∧ θ y = 0) →
      (∀ y, θ y ≠ 0 → ∀ j, χ j y = 0) →
      ∃ N₀ > 0, ∀ᶠ l in atTop, ∀ᶠ ε' in 𝓝[>] 0, ∀ᶠ S in atTop, ∀ᶠ r' in 𝓝[>] 0, ∀ {ε : ℝ}
        {w : ℝ → ℝ → Y → Fin 3 → ℝ} {x y : ℝ → MonopoleFloer.Field Y}
        {z : ℝ → ℝ → MonopoleFloer.Field Y}
        (s : N.LineStart f ε v μ T k m m' ν a a' σ₀ b η w x y z), ε ≤ ε₀ → s.l = l → s.ε' = ε' →
        s.S = S → s.r = r' → N₀ * s.τ' ≤ 1 →
      -- the strip
      ∀ {O W S₂ : Set Y} {Q : StripSize g} {Z₁ : Set ℂ} {X₁ : EdgeSheets Y g} {π₀ : ℝ × Y → ℂ}
        {L₀ L₀' : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]}
        {S₁ : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}
        {w₁ c₁ : Fin g → ℝ × ℝ →ᵇ ℝ} {k₀ : ℝ} {p' : Fin g → Bool → ℝ}, Q.r = r → Q.K = K →
      Q.inner = K → Q.ends = C₀ → Q.ℓ ≤ 1 / 8 → 3 * (2 * K₂ + 1) ≤ Q.K₁ → IsClosed Z₁ →
      (∀ z ∈ Z₁, z.re ∈ Ioo (0 : ℝ) 1) →
      let Ω := simpleRegion T k m m' (S + l) r' (1 / 2) \ {p | p.2 ∈ interior N.carrier}
      X₁.IsAtlas he u v Ω s.σ s.P s.B s.d s.foot Q.K Q.r (4 * Q.ℓ) Z₁ Q.p Q.q' π₀ L₀ L₀' S₁ w₁ c₁ →
      N.HasStripParts χ T k m m' O W S r' s.σ Q.r (4 * Q.ℓ) Z₁ Q.q Q.q' π₀ X₁ →
      (∃ (D : Fin g → Set ℝ) (w' c' : Fin g → ℝ × ℝ →ᵇ ℝ), ∀ j,
        IsSlowWall Q.K Q.κ Q.r Q.α Q.β (D j) (w₁ j) (w' j) (c₁ j) (c' j) ∧
          IsHighWall Q.r Q.α Q.β (D j) (w₁ j) (Q.q j) (Q.q' j)) →
      HasBarriers Q.r Q.α Q.β Q.h w₁ c₁ Q.p Q.q Q.q' → ‖S₁‖ ≤ Q.A →
      (∃ k ≤ 1, ∃ w : SquarePaths (IntervalFunctions g 0 1) →L[ℝ] Fin k → ℝ, ‖w‖ ≤ Q.A ∧
        let T := clockOperator (timeGreen (intervalInverse 0 1)) (pageStripTerm 0 1 S₁) w
        T.IsInvertible ∧ ∀ x, ‖x‖ ≤ Q.A * ‖T x‖) →
      -- the ends of the strip
      0 < k₀ → X₁.HasRays he u v s.σ s.P s.B s.d s.foot Λ Q.r (4 * Q.ℓ) k₀ Q.p₁ p' Q.q' S₂
        (fun y => ∑ j, ψ j y) θ →
      (∀ t y, ‖s.σ t y‖ < s.d → (s.foot (t, y)).2 ∈ S₂ → ∑ j, χ j y = 1) →
      (∀ y ∈ W, ∑ j, ψ j y = 0 ∧ θ y = 0) →
      (∀ i x t, (x ∈ Icc (Q.q' i false) (p' i false) →
          w₁ i (x, t) = w₁ i (x, 0) ∧ Q.r⁻¹ ≤ w₁ i (x, t) ∧ c₁ i (x, t) = 0) ∧
        (x ∈ Icc (p' i true) (Q.q' i true) →
          w₁ i (x, t) = w₁ i (x, 0) ∧ Q.r⁻¹ ≤ -w₁ i (x, t) ∧ c₁ i (x, t) = 0)) →
      (∀ i, Q.q' i false ≤ Q.p₁ i false ∧ Q.p₁ i false + Q.r ≤ p' i false ∧
        p' i false ≤ Q.p i false ∧ Q.p i true ≤ p' i true ∧ p' i true + Q.r ≤ Q.p₁ i true ∧
        Q.p₁ i true ≤ Q.q' i true) →
      -- the columns
      ∀ {n' : ℕ} (j : Fin n' ↪ Fin n), (∀ i, tsupport (η (j i)) ⊆ O) →
      (∀ i ρ t y, ∑ j, χ j y ≠ 0 → unitMode he u v (1 / 2) f s.σ s.d s.foot
        (clockNormal he u v s.σ (b (j i)) (η (j i))) ρ t y = 0) →
        ∃ X : WideCurve Y g, X.v = v ∧ X.Ω = Ω ∧ X.σ = s.σ ∧ X.P = s.P ∧ X.B = s.B ∧ X.d = s.d ∧
          X.foot = s.foot ∧ X.μ = μ ∧ X.Z = Z₁ ∧ X.S = S₁ ∧ X.m = w₁ ∧ X.c = c₁ ∧
          X₁.IsJoined Q.r (4 * Q.ℓ) Q.q' π₀ L₀ L₀' X.π X.L X.L' ∧
          let G i ρ := unitMode he u v (1 / 2) f s.σ s.d s.foot
            (clockNormal he u v s.σ (b (j i)) (η (j i))) ρ
          s.HasClass Q θ G X ∧ X.HasLine he u Q f (fun _ => θ) G
            (fun _ i => clockField he (b i) (η i)) s.A s.φ fun ρ => z (ρ ^ 2) := by
  obtain ⟨ε₁, η₁, hε₁, hη₁, H⟩ := StillSet.HasSurface.eventually_exists_wideCurve (Y := Y)
  obtain ⟨ε₂, η₂, hε₂, hη₂, H'⟩ := StillSet.HasSurface.exists_hasEndBound (Y := Y) J g
    (κ := 1 / 2) (by norm_num) hΛ
  refine ⟨min ε₁ ε₂, min (η₁ / (Nat.card J + 1)) η₂, lt_min hε₁ hε₂, lt_min (by positivity) hη₂,
    fun K hK => ?_⟩
  obtain ⟨C₀, hC₀, H'⟩ := H' K hK
  refine ⟨C₀, hC₀, ?_⟩
  intro e he u hu0 hu ι _ N χ ψ v μ T k m m' ν V Z a a' σ₀ f n b η K₂ r θ hχ h hf hν hres hI hη hψ
    hθ hθ1 hT hθχ
  have hcut {η' : ℝ} (hη' : min (η₁ / (Nat.card J + 1)) η₂ ≤ η') : N.AreCutoffs η' χ := { hχ with
    exists_slow := fun j => by
      obtain ⟨Λ, hΛ, c, hc, h1⟩ := hχ.exists_slow j
      exact ⟨Λ, hΛ, c, hc, fun p hp hpj => ⟨(h1 p hp hpj).1, fun h2 h3 i =>
        ((h1 p hp hpj).2 h2 h3 i).trans (by gcongr)⟩⟩ }
  obtain ⟨ε₃, hε₃, H⟩ := H hu0 hu (hcut (min_le_left _ _)) h hf hν hres hI hη
  have hrT : ∀ᶠ r' : ℝ in 𝓝[>] 0, ∀ i, 2 * r' < (T i).radius :=
    eventually_all.2 fun i => ((eventually_lt_nhds (half_pos (T i).radius_pos)).filter_mono
      nhdsWithin_le_nhds).mono fun r' h => by linarith
  obtain ⟨N₀, hN₀, HN⟩ := exists_isRigidSegment (he := he) hu hu0
  refine ⟨max N₀ 64, lt_max_of_lt_left hN₀, ?_⟩
  filter_upwards [H] with l H
  filter_upwards [H] with ε' H
  filter_upwards [H] with S H
  filter_upwards [H, hrT, self_mem_nhdsWithin] with r' H hrT hr'
  intro ε w x y z s hε h1 h2 h3 h4 hτ O W S₂ Q Z₁ X₁ π₀ L₀ L₀' S₁ w₁ c₁ k₀ p' hr hQK hQi hQe hℓ hK₁
    hZ₁ hZ₁' Ω hX₁ hp hw hb hA hclock hk₀ hrays hS₂ hW hwall hnum n' j hj hcol
  replace hr' : 0 < r' := hr'
  obtain ⟨⟨v', Ω', σ', P', B', d', f', R', μ', w', Z', π', L', L'', S', m'', c', A', C'⟩, h5, h6,
    h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, hjoin, hXw, hwide, hstart, hlate⟩ :=
    H s (hε.trans (min_le_left _ _)) h1 h2 h3 h4 hℓ hK₁ hZ₁ hX₁ hp hw hb hA j hj
  dsimp only at h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 hjoin hXw
  subst v' Ω' σ' P' B' d' f' μ' Z' S' m'' c'
  subst hr hQK hQe
  have hℓ0 := Q.ℓ_pos
  have hτ0 := s.τ_pos.trans_le s.τ_le
  have hsimple (t : ℝ) (y : Y) (hy : ∑ j, ψ j y ≠ 0 ∨ θ y ≠ 0) :
      (t, y) ∈ simpleRegion T k m m' S (2 * r') (2 / 3) ∧ y ∉ W := by
    have h5 (i : ι) {r : ℝ} (hr : r ≤ (T i).radius) : y ∉ (T i).image r := fun h5 => by
      obtain ⟨h6, h7⟩ := hT i y (image_mono (fun p hp => lt_of_lt_of_le hp hr) h5)
      exact hy.elim (· h6) (· h7)
    exact ⟨fun i => ⟨fun _ => h5 i (hrT i).le, fun _ _ => h5 i (by linarith [(T i).radius_pos]),
      fun _ _ => h5 i (by linarith [(T i).radius_pos])⟩,
        fun h5 => hy.elim (· (hW y h5).1) (· (hW y h5).2)⟩
  have hweight (t : ℝ) (y : Y) (hy : ∑ j, ψ j y ≠ 0 ∨ θ y ≠ 0) : 3 ≤ w' t y := by
    linarith [hXw t y (hsimple t y hy).1 (hsimple t y hy).2]
  obtain ⟨hin, hend⟩ := H' h (hcut (min_le_right _ _)) hf (r := Q.r) (fun j => by
      obtain ⟨h5, h6, h7, c, hc, h8⟩ := hψ j
      refine ⟨h5, h6, h7, c, hc, fun p hp hpχ => ⟨(h8 p hp hpχ).1, fun h9 h10 i =>
        ((h8 p hp hpχ).2 h9 h10 i).trans ?_⟩⟩
      have := Q.r_pos
      gcongr
      exacts [(h6 _).1, min_le_right _ _]) hθ hθ1 rfl rfl s.isJoined.toIsContinued hwide Q.r_pos hℓ0
    ⟨by linarith, by linarith⟩ le_rfl hX₁ hjoin hZ₁ hZ₁' hk₀ hrays hS₂ hweight hwall hnum
    (fun _ _ _ _ h => h) (hε.trans (min_le_right _ _)) (fun i => by linarith [hrT i]) hstart hcol
  subst h1 h2 h3 h4
  have hclass : s.HasClass Q θ _ _ := ⟨ε₃, _, _, hstart, hend, fun t y h0 hy =>
    let h5 := hsimple t y (.inr hy)
    ⟨h5.1, fun h7 => h5.2 (hp.carrier_subset h7), hθχ y hy⟩, hlate⟩
  refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hjoin, hclass, {
    isWide := hwide
    isInner := by rwa [hQi]
    exists_clock := hclock
    exists_start :=
      let ⟨_, Z₀, c, h⟩ := hclass
      ⟨Z₀, c, _, _, h.1, h.2.1, fun t => h.2.2.1 t, h.2.2.2⟩
    exists_near := ⟨s.K, s.τ, s.τ', s.τ_pos, s.τ_le, by nlinarith [le_max_right N₀ 64], ?_⟩ }⟩
  · obtain ⟨ρ₀, HN⟩ := HN s.K s.τ' hτ0 (by nlinarith [le_max_left N₀ 64])
    filter_upwards [s.eventually_isStart, s.eventually_isNearbyLine, eventually_ge_atTop ρ₀] with ρ
      h5 h6 hρ
    exact ⟨_, _, _, _, h5.1, h6.2.2, HN _ _ _ _ _ _ _ _ _ _ _ hρ s.τ_le h5.1 h6.2.2⟩

end SeibergWitten.VortexEnd
