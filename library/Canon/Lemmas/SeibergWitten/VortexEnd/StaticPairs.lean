/-
Constant solutions of the Seiberg-Witten equations near given approximate solutions.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.StaticLines

/-!
# Constant solutions near given pairs

A surface does not move, and approximate solutions of the Seiberg-Witten equations with vortices
along it do not move either. Then there are constant solutions near them, for every choice of the
normal section and of the approximate solutions.

## Main result

* `SeibergWitten.VortexEnd.StillSet.HasSurface.exists_isStatic_of_isSurfaceStart`
-/

open Filter MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.VortexLine
open SeibergWitten.VortexSurface Set Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y]

/-- **Constant solutions near given pairs** for the perturbations `w r`. For large `l` and `S` and
small `ε'`, `r` and `τ` there are constant solutions near each family of approximate solutions that
do not move and have vortices along the zeros of `σ`. -/
theorem StillSet.HasSurface.exists_isStatic_of_isSurfaceStart {f : ℂ → ℝ}
    (hf : IsProfile (1 / 2) f) :
    ∃ ε₀ η₀ : ℝ, 0 < ε₀ ∧ 0 < η₀ ∧ ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y}, (∀ x, u x ≠ 0) →
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) → ∀ {J ι : Type} [Finite J] [Finite ι]
      {N : StillSet he u J} {χ : J → Y → ℝ} {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ}
      {T : ι → LinearTube e} {k : ι → ℕ} {ν : ι → ℝ} {V : Set Y} {Z : Set (ℝ × Y)}
      {a a' : (i : ι) → Fin (k i) → ℂ → ℂ} {σ₀ : ℝ → Y → ℍ[ℝ]} {b : Fin 0 → ℝ → ℝ}
      {η : Fin 0 → Y → Fin 3 → ℝ}, N.HasSurface v μ T k k k ν V Z a a' σ₀ → N.IsSlow 1 →
      N.AreCutoffs (η₀ / (Nat.card J + 1)) χ →
      (∀ i, 1 < k i → Irrational (ν i * (T i).period / (2 * Real.pi))) →
      (∃ S, ∀ i, 1 < k i → IsNonresonant (T i).period (-ν i * (T i).period) S (a i) ∧
        IsNonresonant (T i).period (ν i * (T i).period) S (a' i)) →
      N.IsInvertible χ v T k k k σ₀ b η →
      ∀ᶠ l in atTop, ∀ᶠ ε' in 𝓝[>] 0, ∀ᶠ S in atTop, ∀ᶠ r in 𝓝[>] 0,
        let Ω := simpleRegion T k k k (S + l) r (1 / 2) \ {p | p.2 ∈ interior N.carrier}
        ∀ {σ P B : Y → ℍ[ℝ]} {d : ℝ} {foot : Y → Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]},
          IsCurveSetting he u v Ω (fun _ => σ) (fun _ => P) (fun _ => B) d
            (fun p => (p.1, foot p.2)) R →
          IsNormalSection he u v (univ ×ˢ {y | y ∉ interior N.carrier ∧
            ∀ i, 1 < k i → y ∉ (T i).image r}) (fun _ => σ) (fun _ => P) (fun _ => B) →
          IsTransverseSection he u v (fun _ => σ) → IsPositiveMultiple Ω ε' σ₀ (fun _ => σ) →
          N.IsJoined (interior N.carrier) v μ (fun _ => σ) (fun _ => P) (fun _ => B) →
          ∀ M D : ℝ, ∃ K N' : ℝ, 1 ≤ N' ∧ ∀ᶠ τ in 𝓝[>] 0, ∀ {w : ℝ → ℝ → Y → Fin 3 → ℝ} {ε C : ℝ}
            {A φ : ℝ → Y → ℍ[ℝ]}, ε ≤ ε₀ → (∀ r t, w r t = w r 0) → (∀ᶠ ρ in atTop,
              let E := pathError he u (w (ρ ^ 2)) (fun _ => A ρ) fun _ => φ ρ
              N.IsPerturbation v μ (1 / 2) ρ ρ⁻¹ 0 (w (ρ ^ 2)) ∧
              ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (w (ρ ^ 2) 0) ∧
              IsTame he u (fun _ => (w (ρ ^ 2) 0, 0)) ∧ (∀ y, ‖w (ρ ^ 2) 0 y‖ ≤ D * ρ ^ 2 ∧
                ∀ i, ‖pathDeriv e (w (ρ ^ 2)) 0 y (unit i)‖ ≤ D * ρ ^ 2) ∧
              IsSurfaceStart N v μ T k k k ν (1 / 2) ρ S l r (C / ρ) ε ε' M f (fun _ => σ)
                (fun _ => P) (fun _ => B) a a' (fun _ => A ρ) (fun _ => φ ρ) ∧
              (∀ y, ‖A ρ y‖ ≤ C * ρ ∧ ‖φ ρ y‖ ≤ C * ρ ∧ ‖E 0 y‖ ≤ C) ∧ windowMean e E 0 ≤ C / ρ) →
            ∃ x, ∃ s : N.LineStart f ε v μ T k k k ν a a' σ₀ b η w x x fun r _ => x r,
              s.IsStatic ∧
              (s.l = l ∧ s.ε' = ε' ∧ s.S = S ∧ s.r = r ∧ s.K = K ∧ s.τ = τ ∧ s.τ' = N' * τ) ∧
              ((s.σ = fun _ => σ) ∧ (s.P = fun _ => P) ∧ (s.B = fun _ => B) ∧ s.d = d ∧
                (s.foot = fun p => (p.1, foot p.2)) ∧ s.R = R) ∧
              s.C = C ∧ (s.A = fun ρ _ => A ρ) ∧ s.φ = fun ρ _ => φ ρ := by
  obtain ⟨ε₀, η₀, hε₀, hη₀, H⟩ :=
    StillSet.HasSurface.exists_isMovingStart_of_isSurfaceStart (Y := Y) hf
  refine ⟨ε₀, η₀, hε₀, hη₀, ?_⟩
  intro e he u hu0 hu J ι _ _ N χ v μ T k ν V Z a a' σ₀ b η h hN hχ hirr ⟨S₁, hres⟩ hinv
  have hn := contMDiff_direction he u hu hu0
  filter_upwards [H hu0 hu h hN hχ (fun i hi => hirr i (hi.elim id id)) ⟨S₁, fun i =>
    ⟨fun hi => (hres i hi).1, fun hi => (hres i hi).2⟩⟩ hinv finZeroElim, eventually_gt_atTop 0]
    with l H hl
  filter_upwards [H, eventually_mem_nhdsWithin] with ε' H hε'
  filter_upwards [H] with S H
  filter_upwards [H, eventually_mem_nhdsWithin] with r H hr
  intro Ω σ P B d foot R hσ hσn hσt hσp hj M D
  have hs (j : Fin 3) : IsSteady e (![fun _ => σ, fun _ => P, fun _ => B] j) := by
    have h1 {f : ℝ → Y → ℍ[ℝ]}
        (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => f p.1 p.2) :
        ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (f 0) :=
      hf.comp (f := fun y : Y => ((0 : ℝ), y)) (contMDiff_const.prodMk contMDiff_id)
    fin_cases j
    exacts [.const he (h1 (f := fun _ => σ) hσn.contMDiff),
      .const he (h1 (f := fun _ => P) hσn.contMDiff_form),
      .const he (h1 (f := fun _ => B) hσn.contMDiff_spinor)]
  obtain ⟨K₁, H⟩ := H hσ hσt hs hσp hj M D
  obtain ⟨K₂, Hc⟩ := exists_isMovingStart_const (he := he) hu hu0 (b := (![] : Fin 0 → ℝ → ℝ))
    (η := ![]) finZeroElim finZeroElim finZeroElim finZeroElim K₁
  obtain ⟨K, hK₂, hM⟩ : ∃ K, K₂ ≤ K ∧ M ≤ K := ⟨max K₂ M, by simp⟩
  obtain ⟨N', hN', L⟩ := exists_isNearbyLine_const (he := he) hu hu0
  refine ⟨K, N', hN', ?_⟩
  filter_upwards [Ioc_mem_nhdsGT (by positivity : 0 < 1 / 16 / N')] with τ ⟨hτ, hττ⟩
  intro w ε C A φ hε hw0 hw
  obtain ⟨w, rfl⟩ : ∃ w', w = fun r _ => w' r := ⟨fun r => w r 0, funext₂ hw0⟩
  have hNτ : N' * τ ≤ 1 / 16 := (le_div_iff₀' (by positivity)).1 hττ
  obtain ⟨ρ₁, L⟩ := L τ hτ (by linarith)
  obtain ⟨ρ₃, H⟩ := H C τ hτ
  have hex : ∀ᶠ ρ in atTop, ∃ (v' m₁ : Y → Fin 3 → ℝ) (X : Y → SpinorPair)
      (x : MonopoleFloer.Field Y),
      (IsMovingStart he u (fun _ => w (ρ ^ 2)) (fun _ => v') (fun _ => m₁) K τ ρ (fun _ _ => 1) ![]
        (fun _ => A ρ) (fun _ => φ ρ) ∧ IsSurfaceStart N v μ T k k k ν (1 / 2) ρ S l r (C / ρ) ε ε'
          K f (fun _ => σ) (fun _ => P) (fun _ => B) a a' (fun _ => A ρ) (fun _ => φ ρ) ∧
        HasColumns he u 0 (fun _ => A ρ) fun _ => φ ρ) ∧
      FurtherProofs.MonopoleKnot.IsMonopole he u (fun _ => (w (ρ ^ 2), 0)) x ∧
      HasMonopoleEnds he u (fun _ => w (ρ ^ 2)) x x ∧ IsNearbyEnd e (N' * τ) ρ (A ρ) (φ ρ) X x ∧
      IsNearbyLine he u (fun _ => v') (fun _ => m₁) (N' * τ) ρ (fun _ _ => 1) (fun _ => w (ρ ^ 2))
        (fun _ => A ρ) (fun _ => φ ρ) (fun _ => X) fun _ => x := by
    filter_upwards [hw, eventually_ge_atTop ρ₁, eventually_ge_atTop ρ₃, eventually_ge_atTop 1]
      with ρ ⟨h1, h2, h3, h4, h8, h6, h7⟩ hρ₁ hρ₃ hρ
    have hE := pathError_const_apply (he := he) (u := u) (w := w (ρ ^ 2)) (A := A ρ) (φ := φ ρ)
    have hEs (s : ℝ) :
        windowMean e (pathError he u (fun _ => w (ρ ^ 2)) (fun _ => A ρ) fun _ => φ ρ) s =
          windowMean e (pathError he u (fun _ => w (ρ ^ 2)) (fun _ => A ρ) fun _ => φ ρ) 0 := by
      have h9 : Continuous (pathError he u (fun _ => w (ρ ^ 2)) (fun _ => A ρ) (fun _ => φ ρ) 0) :=
        (continuous_pathError (w := fun _ => w (ρ ^ 2)) (A := fun _ => A ρ) (φ := fun _ => φ ρ) hn
          (h2.continuous.comp continuous_snd) h8.contMDiff_form h8.contMDiff_spinor).comp
            (f := fun y => ((0 : ℝ), y)) (by fun_prop)
      rw [funext hE, windowMean_const he h9, windowMean_const he h9]
    obtain ⟨v', m₁, h9, h10⟩ := H _ ρ (fun _ => w (ρ ^ 2)) (fun _ => A ρ) (fun _ => φ ρ) hε hρ₃ h1
      (h2.comp contMDiff_snd) (fun _ _ => ⟨h3, fun _ _ => ⟨rfl, rfl, rfl⟩⟩)
      (fun t y => ⟨(h4 y).1, fun i => by
        simpa only [VortexSurface.pathDeriv, deriv_const] using (h4 y).2 i⟩) h8
      (fun t y => by rw [hE]; exact h6 y) fun s => (hEs s).trans_le h7
    have h11 : IsMovingStart he u (fun _ => w (ρ ^ 2)) (fun _ => v' (ρ ^ τ)) (fun _ => m₁ (ρ ^ τ)) K
        τ ρ (fun _ _ => 1) ![] (fun _ => A ρ) fun _ => φ ρ := by
      convert (Hc τ ρ _ _ _ _ _ _ _ hρ h9 _ (.inl rfl)).mono hK₂ (one_pos.trans_le hρ)
    obtain ⟨x, X, h12⟩ := L K ρ _ _ _ _ _ (A ρ) (φ ρ) hρ₁ h11
    exact ⟨_, _, X, x, ⟨h11, h8.of_le le_rfl le_rfl hM, h10⟩, h12⟩
  obtain ⟨ρ₄, hex⟩ := eventually_atTop.1 hex
  choose! v' m₁ X x hex using hex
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
    isCurveSetting := hσ
    isTransverseSection := hσt
    isSteady := hs
    isPositiveMultiple := hσp
    isJoined := hj
    eventually_isStart := hex.mono fun ρ h => ?_
    eventually_isNearbyLine := hex.mono fun ρ ⟨hρ, h⟩ => ?_
    eventually_isNearbyEnd := hex.mono fun ρ ⟨hρ, h⟩ => ?_ },
    ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl, rfl⟩,
      hσn, fun _ => rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl,
    rfl, rfl⟩
  · convert h.2.1
  · simp only [Real.sqrt_sq hρ]
    exact ⟨h.2.2.1, isMovingLine_const h.2.1.toIsStationary, h.2.2.2.2⟩
  · simp only [Real.sqrt_sq hρ]
    rintro p (rfl | rfl) <;> exact ⟨h.2.1, h.1.1, h.2.2.2.1⟩

end SeibergWitten.VortexEnd
