/-
Exact solutions of the Seiberg-Witten equations near surfaces that do not move.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.LinePairs
import Canon.Lemmas.SeibergWitten.VortexEnd.StaticStart
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceMovingStart
import Canon.Lemmas.SeibergWitten.VortexSurface.StaticLine

/-!
# Solutions near surfaces that do not move

Along a surface that does not move the explicit approximate solutions of the Seiberg-Witten
equations may be chosen such that they do not move either, and near them there are monopoles.

## Main definition

* `SeibergWitten.VortexEnd.StillSet.LineStart.IsStatic`: explicit pairs that do not move.

## Main result

* `SeibergWitten.VortexEnd.StillSet.HasSurface.exists_isStatic`: these pairs, and constant solutions
  near them.
-/

open Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set Topology
open SeibergWitten.LargeField SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

/-- The explicit pairs do not move. Their section is normal off the still set and small tubes about
the multiple orbits, at all times. -/
structure StillSet.LineStart.IsStatic {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {J ι : Type*} {n : ℕ} {N : StillSet he u J} {f : ℂ → ℝ}
    {ε : ℝ} {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ} {T : ι → LinearTube e} {k m m' : ι → ℕ}
    {ν : ι → ℝ} {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ}
    {σ₀ : ℝ → Y → ℍ[ℝ]} {b : Fin n → ℝ → ℝ} {η : Fin n → Y → Fin 3 → ℝ}
    {w : ℝ → ℝ → Y → Fin 3 → ℝ} {x y : ℝ → MonopoleFloer.Field Y}
    {z : ℝ → ℝ → MonopoleFloer.Field Y}
    (s : N.LineStart f ε v μ T k m m' ν a a' σ₀ b η w x y z) : Prop where
  section_eq (t : ℝ) : s.σ t = s.σ 0 ∧ s.P t = s.P 0 ∧ s.B t = s.B 0
  foot_eq (t : ℝ) (y : Y) : s.foot (t, y) = (t, (s.foot (0, y)).2)
  plane_eq (ρ t : ℝ) : s.unit ρ t = s.unit ρ 0 ∧ s.plane ρ t = s.plane ρ 0
  pair_eq (ρ t : ℝ) : s.A ρ t = s.A ρ 0 ∧ s.φ ρ t = s.φ ρ 0 ∧ s.X ρ t = s.X ρ 0
  isNormalSection : IsNormalSection he u v
    (univ ×ˢ {y | y ∉ interior N.carrier ∧ ∀ i, 1 < k i → y ∉ (T i).image s.r}) s.σ s.P s.B
  variation_eq (ρ : ℝ) : s.X₂ ρ = s.X ρ 0

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y]

/-- **Constant solutions near a surface that does not move**, with explicit pairs that do not move.
-/
theorem StillSet.HasSurface.exists_isStatic {f : ℂ → ℝ} (hf : IsProfile (1 / 2) f) {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) :
    ∃ ε ∈ Ioc 0 ε₀, ∃ η₀ > 0, ∃ δ > 0, ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y}, (∀ x, u x ≠ 0) →
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) → ∀ {J ι : Type} [Finite J] [Finite ι]
      {N : StillSet he u J} {χ : J → Y → ℝ} {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ}
      {T : ι → LinearTube e} {k : ι → ℕ} {ν : ι → ℝ} {V : Set Y} {Z : Set (ℝ × Y)}
      {a a' : (i : ι) → Fin (k i) → ℂ → ℂ} {σ₀ : ℝ → Y → ℍ[ℝ]} {b : Fin 0 → ℝ → ℝ}
      {η : Fin 0 → Y → Fin 3 → ℝ}, N.HasSurface v μ T k k k ν V Z a a' σ₀ →
      (∀ t, v t = v 0 ∧ μ t = μ 0 ∧ σ₀ t = σ₀ 0) → N.IsSlow δ →
      N.AreCutoffs (η₀ / (Nat.card J + 1)) χ →
      (∀ i, 1 < k i → Irrational (ν i * (T i).period / (2 * Real.pi))) →
      (∃ S, ∀ i, 1 < k i → IsNonresonant (T i).period (-ν i * (T i).period) S (a i) ∧
        IsNonresonant (T i).period (ν i * (T i).period) S (a' i)) →
      N.IsInvertible χ v T k k k σ₀ b η → ∀ {w : ℝ → ℝ → Y → Fin 3 → ℝ} {D : ℝ},
      (∀ r t, w r t = w r 0) → (∀ᶠ ρ in atTop, N.IsPerturbation v μ (1 / 2) ρ ρ⁻¹ 0 (w (ρ ^ 2)) ∧
        ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (w (ρ ^ 2) 0) ∧
        IsTame he u (fun _ => (w (ρ ^ 2) 0, 0)) ∧ ∀ y, ‖w (ρ ^ 2) 0 y‖ ≤ D * ρ ^ 2 ∧
          ∀ i, ‖pathDeriv e (w (ρ ^ 2)) 0 y (unit i)‖ ≤ D * ρ ^ 2) →
      ∀ {p : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop}, (∀ᶠ l in atTop, ∀ᶠ ε' in 𝓝[>] 0, ∀ᶠ S in atTop,
        ∀ᶠ r in 𝓝[>] 0, ∀ K, ∀ᶠ τ in 𝓝[>] 0, p l ε' S r K τ) →
      ∃ x, ∃ s : N.LineStart f ε v μ T k k k ν a a' σ₀ b η w x x fun r _ => x r, s.IsStatic ∧
        p s.l s.ε' s.S s.r s.K s.τ ∧ p s.l s.ε' s.S s.r s.K s.τ' := by
  obtain ⟨ε₁, η₀, hε₁, hη₀, H⟩ :=
    StillSet.HasSurface.exists_isMovingStart_of_isSurfaceStart (Y := Y) hf
  have hε : 0 < min ε₁ ε₀ := lt_min hε₁ hε₀
  obtain ⟨δ, hδ, Ht⟩ := StillSet.exists_isSurfaceStart_const (Y := Y) hf hε
  refine ⟨min ε₁ ε₀, ⟨hε, min_le_right _ _⟩, η₀, hη₀, min δ 1, by positivity, ?_⟩
  intro e he u hu0 hu J ι _ _ N χ v μ T k ν V Z a a' σ₀ b η h hst hN hχ hirr ⟨S₁, hres⟩ hinv w D hw
    hwD p hp
  have hn := contMDiff_direction he u hu hu0
  obtain ⟨v, rfl⟩ : ∃ v', v = fun _ => v' := ⟨v 0, funext fun t => (hst t).1⟩
  obtain ⟨μ, rfl⟩ : ∃ μ', μ = fun _ => μ' := ⟨μ 0, funext fun t => (hst t).2.1⟩
  obtain ⟨s, rfl⟩ : ∃ s, σ₀ = fun _ => s := ⟨σ₀ 0, funext fun t => (hst t).2.2⟩
  obtain ⟨w, rfl⟩ : ∃ w', w = fun r _ => w' r := ⟨fun r => w r 0, funext₂ hw⟩
  obtain ⟨S₀, Ht⟩ := Ht hu0 hu h (hN.mono (min_le_left _ _))
  -- the sizes
  obtain ⟨l, H, hp, hl⟩ := ((H hu0 hu h (hN.mono (min_le_right _ _)) hχ
    (fun i hi => hirr i (hi.elim id id)) ⟨S₁, fun i => ⟨fun hi => (hres i hi).1,
      fun hi => (hres i hi).2⟩⟩ hinv finZeroElim).and (hp.and (eventually_gt_atTop 0))).exists
  obtain ⟨ε', H, hp, hε'⟩ := (H.and (hp.and eventually_mem_nhdsWithin)).exists
  obtain ⟨S, H, hp, hS⟩ := (H.and (hp.and (eventually_ge_atTop S₀))).exists
  obtain ⟨r, H, hp, hr, hrT⟩ := (H.and (hp.and (eventually_mem_nhdsWithin.and ((eventually_all.2
    fun i => eventually_le_nhds (div_pos (T i).radius_pos three_pos)).filter_mono
      nhdsWithin_le_nhds)))).exists
  replace hr : 0 < r := hr
  replace hε' : 0 < ε' := hε'
  obtain ⟨σ, P, B, d, M, foot, R, hσt, hσ, h0, hj, Ht⟩ := Ht hε' hr hrT hε'
  have hΩ : simpleRegion T k k k (S + l) r (1 / 2) \ {p | p.2 ∈ interior N.carrier} ⊆
      univ ×ˢ {y | y ∉ interior N.carrier ∧ ∀ i, 1 < k i → y ∉ (T i).image r} :=
    fun p hp => ⟨trivial, hp.2, fun i => (hp.1 i).1⟩
  have hσ' : IsCurveSetting he u (fun _ => v)
      (simpleRegion T k k k (S + l) r (1 / 2) \ {p | p.2 ∈ interior N.carrier}) (fun _ => σ)
        (fun _ => P) (fun _ => B) d (fun p => (p.1, foot p.2)) R :=
    { hσ with isNormalSection := hσ.isNormalSection.mono hΩ }
  have h0' := h0.mono (τ := fun _ => s) hΩ le_rfl fun _ _ => rfl
  have hs (j : Fin 3) : IsSteady e (![fun _ => σ, fun _ => P, fun _ => B] j) := by
    have h1 {f : ℝ → Y → ℍ[ℝ]}
        (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => f p.1 p.2) :
        ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (f 0) :=
      hf.comp (f := fun y : Y => ((0 : ℝ), y)) (contMDiff_const.prodMk contMDiff_id)
    fin_cases j
    exacts [.const he (h1 (f := fun _ => σ) hσ.isNormalSection.contMDiff),
      .const he (h1 (f := fun _ => P) hσ.isNormalSection.contMDiff_form),
      .const he (h1 (f := fun _ => B) hσ.isNormalSection.contMDiff_spinor)]
  obtain ⟨K₁, H⟩ := H hσ' hσt hs h0' hj M D
  obtain ⟨K₂, Hc⟩ := exists_isMovingStart_const (he := he) hu hu0 (b := (![] : Fin 0 → ℝ → ℝ))
    (η := ![]) finZeroElim finZeroElim finZeroElim finZeroElim K₁
  obtain ⟨K, hK₂, hM⟩ : ∃ K, K₂ ≤ K ∧ M ≤ K := ⟨max K₂ M, by simp⟩
  obtain ⟨N', hN', L⟩ := exists_isNearbyLine_const (he := he) hu hu0
  have hN'τ : Tendsto (fun τ => N' * τ) (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨((continuous_const_mul N').tendsto' 0 0 (mul_zero N')).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun τ (hτ : 0 < τ) => show 0 < N' * τ by positivity⟩
  obtain ⟨τ, hp, hτ, hττ⟩ := (((hp K).and (hN'τ.eventually (hp K))).and
    (Ioc_mem_nhdsGT (by positivity : 0 < 1 / 16 / N'))).exists
  have hNτ : N' * τ ≤ 1 / 16 := (le_div_iff₀' (by positivity)).1 hττ
  obtain ⟨ρ₁, L⟩ := L τ hτ (by linarith)
  obtain ⟨C, ρ₂, Ht⟩ := Ht 1
  obtain ⟨ρ₃, H⟩ := H C τ hτ
  have hex : ∀ᶠ ρ in atTop, ∃ (v' m₁ : Y → Fin 3 → ℝ) (A φ : Y → ℍ[ℝ]) (X : Y → SpinorPair)
      (x : MonopoleFloer.Field Y),
      (IsMovingStart he u (fun _ => w (ρ ^ 2)) (fun _ => v') (fun _ => m₁) K τ ρ (fun _ _ => 1) ![]
        (fun _ => A) (fun _ => φ) ∧ IsSurfaceStart N (fun _ => v) (fun _ => μ) T k k k ν (1 / 2) ρ S
          l r (C / ρ) (min ε₁ ε₀) ε' K f (fun _ => σ) (fun _ => P) (fun _ => B) a a' (fun _ => A)
            (fun _ => φ) ∧ HasColumns he u 0 (fun _ => A) fun _ => φ) ∧
      FurtherProofs.MonopoleKnot.IsMonopole he u (fun _ => (w (ρ ^ 2), 0)) x ∧
      HasMonopoleEnds he u (fun _ => w (ρ ^ 2)) x x ∧ IsNearbyEnd e (N' * τ) ρ A φ X x ∧
      IsNearbyLine he u (fun _ => v') (fun _ => m₁) (N' * τ) ρ (fun _ _ => 1) (fun _ => w (ρ ^ 2))
        (fun _ => A) (fun _ => φ) (fun _ => X) fun _ => x := by
    filter_upwards [hwD, eventually_ge_atTop ρ₁, eventually_ge_atTop ρ₂, eventually_ge_atTop ρ₃,
      eventually_ge_atTop 1] with ρ ⟨h1, h2, h3, h4⟩ hρ₁ hρ₂ hρ₃ hρ
    obtain ⟨A, φ, h5, h6, h7⟩ := Ht ρ hρ₂ (w (ρ ^ 2)) (by rwa [one_div ρ])
    have h8 := h5 S l hS
    have hE := pathError_const_apply (he := he) (u := u) (w := w (ρ ^ 2)) (A := A) (φ := φ)
    have hEs (s : ℝ) :
        windowMean e (pathError he u (fun _ => w (ρ ^ 2)) (fun _ => A) fun _ => φ) s =
          windowMean e (pathError he u (fun _ => w (ρ ^ 2)) (fun _ => A) fun _ => φ) 0 := by
      have h9 : Continuous (pathError he u (fun _ => w (ρ ^ 2)) (fun _ => A) (fun _ => φ) 0) :=
        (continuous_pathError (w := fun _ => w (ρ ^ 2)) (A := fun _ => A) (φ := fun _ => φ) hn
          (h2.continuous.comp continuous_snd) h8.contMDiff_form h8.contMDiff_spinor).comp
            (f := fun y => ((0 : ℝ), y)) (by fun_prop)
      rw [funext hE, windowMean_const he h9, windowMean_const he h9]
    obtain ⟨v', m₁, h9, h10⟩ := H _ ρ (fun _ => w (ρ ^ 2)) (fun _ => A) (fun _ => φ)
      (min_le_left _ _) hρ₃ h1 (h2.comp contMDiff_snd) (fun _ _ => ⟨h3, fun _ _ => ⟨rfl, rfl, rfl⟩⟩)
      (fun t y => ⟨(h4 y).1, fun i => by
        simpa only [VortexSurface.pathDeriv, deriv_const] using (h4 y).2 i⟩) h8
      (fun t y => by rw [hE]; exact h6 y) fun s => (hEs s).trans_le h7
    have h11 : IsMovingStart he u (fun _ => w (ρ ^ 2)) (fun _ => v' (ρ ^ τ)) (fun _ => m₁ (ρ ^ τ)) K
        τ ρ (fun _ _ => 1) ![] (fun _ => A) fun _ => φ := by
      convert (Hc τ ρ _ _ _ _ _ _ _ hρ h9 _ (.inl rfl)).mono hK₂ (one_pos.trans_le hρ)
    obtain ⟨x, X, h12⟩ := L K ρ _ _ _ _ _ A φ hρ₁ h11
    exact ⟨_, _, A, φ, X, x, ⟨h11, h8.of_le le_rfl le_rfl hM, h10⟩, h12⟩
  obtain ⟨ρ₄, hex⟩ := eventually_atTop.1 hex
  choose! v' m₁ A φ X x hex using hex
  replace hex := eventually_atTop.2 ⟨ρ₄, hex⟩
  replace hex := (eventually_ge_atTop 0).and hex
  refine ⟨fun r => x √r, {
    l, ε', S, r, K, τ, C, d, R
    τ' := N' * τ
    σ := fun _ => σ
    P := fun _ => P
    B := fun _ => B
    foot := fun p => (p.1, foot p.2)
    unit := fun ρ _ => v' ρ
    plane := fun ρ _ => m₁ ρ
    A := fun ρ _ => A ρ
    φ := fun ρ _ => φ ρ
    X := fun ρ _ => X ρ
    X₁ := X
    X₂ := X
    l_pos := hl
    ε'_pos := hε'
    r_pos := hr
    τ_pos := hτ
    τ_le := le_mul_of_one_le_left hτ.le hN'
    τ'_le := hNτ
    isCurveSetting := hσ'
    isTransverseSection := hσt
    isSteady := hs
    isPositiveMultiple := h0'
    isJoined := hj
    eventually_isStart := hex.mono fun ρ h => ?_
    eventually_isNearbyLine := hex.mono fun ρ ⟨hρ, h⟩ => ?_
    eventually_isNearbyEnd := hex.mono fun ρ ⟨hρ, h⟩ => ?_ },
    ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl, rfl⟩,
      hσ.isNormalSection, fun _ => rfl⟩, hp⟩
  · convert h.2.1
  · simp only [Real.sqrt_sq hρ]
    exact ⟨h.2.2.1, isMovingLine_const h.2.1.toIsStationary, h.2.2.2.2⟩
  · simp only [Real.sqrt_sq hρ]
    rintro p (rfl | rfl) <;> exact ⟨h.2.1, h.1.1, h.2.2.2.1⟩

end SeibergWitten.VortexEnd
