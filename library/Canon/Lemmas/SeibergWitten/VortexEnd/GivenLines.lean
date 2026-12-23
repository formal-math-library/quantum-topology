/-
Exact solutions of the Seiberg-Witten equations near given approximate solutions.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.ExactLines
import Canon.Lemmas.SeibergWitten.VortexEnd.LinePairs
import Canon.Lemmas.SeibergWitten.VortexEnd.SpinorDistance
import Canon.Lemmas.SeibergWitten.VortexEnd.StartLimit
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceMovingStart
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceSections
import Canon.Lemmas.SeibergWitten.VortexPosition.EmbeddedDistance
import Canon.Lemmas.SeibergWitten.VortexSurface.LineColumns
import Canon.Lemmas.SeibergWitten.VortexSurface.MovingUnique

/-!
# Exact solutions near given pairs

A large perturbation of the Seiberg-Witten equations has an exact solution near each approximate one
with vortices along a surface, if the linearised equation of the surface can be solved. So there are
solutions for every choice of a normal section of the surface. We collect what is known of them, for
perturbations of all large strengths.

## Main results

* `SeibergWitten.VortexEnd.StillSet.HasSurface.exists_lineStart_of_isSurfaceStart`: solutions near
  given pairs.
* `SeibergWitten.VortexEnd.StillSet.HasSurface.exists_areLines_of_hasSections`: solutions near pairs
  with a normal section that has a given property.
* `SeibergWitten.VortexEnd.StillSet.HasSurface.exists_areLines`: solutions near a surface.
-/

open Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set Topology
open SeibergWitten.MovingPath SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

/-- Points that are near for an embedding are near for each smooth map. -/
private theorem exists_isNearOver {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {m n : ℕ}
    {κ : Y → EuclideanSpace ℝ (Fin m)} (hκ : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ κ)
    (hi : Function.Injective κ)
    (hd : ∀ y, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) κ y))
    {τ : Y → EuclideanSpace ℝ (Fin n)} (hτ : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ τ) :
    ∃ C > 0, ∀ (A : Set Y) (H : ℝ) (Z S : Set (ℝ × Y)), H ≤ C⁻¹ → IsNearOver κ A H Z S →
      IsNearOver τ A (C * H) Z S := by
  obtain ⟨C₁, hC₁, h1⟩ := VortexPosition.exists_isWithin_of_dist_le he hκ hi hd
  obtain ⟨C₂, hC₂, h2⟩ := VortexPosition.exists_dist_le_of_isWithin he hτ
  refine ⟨max C₁ (C₂ * C₁), lt_max_of_lt_left hC₁, fun A H Z S hH h p hp hpA => ?_⟩
  obtain ⟨q, hq, hpq⟩ := h p hp hpA
  refine ⟨q, hq, (h2 _ p q (h1 p q (hpq.trans (hH.trans ?_)))).trans ?_⟩
  · gcongr
    exact le_max_left _ _
  · rw [← mul_assoc]
    exact mul_le_mul (le_max_right _ _) hpq dist_nonneg (by positivity)

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y]

omit [ConnectedSpace Y] in
/-- The ends of solutions for a perturbation that comes to rest are monopoles for its ends. -/
private theorem isMonopole_of_hasMonopoleEnds {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {w : ℝ → Y → Fin 3 → ℝ} {x y : MonopoleFloer.Field Y}
    (h : HasMonopoleEnds he u w x y) {S : ℝ}
    (hw : ∀ s ∈ ({-1, 1} : Set ℝ), ∀ t, S ≤ t → w (s * t) = w (s * S)) :
    FurtherProofs.MonopoleKnot.IsMonopole he u (fun _ => (w (-S), 0)) x ∧
      FurtherProofs.MonopoleKnot.IsMonopole he u (fun _ => (w S, 0)) y := by
  obtain ⟨-, S', w₀, w₁, h0, h1, h2⟩ := h
  have h3 := hw (-1) (by simp) _ (le_max_left S S')
  have h4 := hw 1 (by simp) _ (le_max_left S S')
  rw [neg_one_mul, neg_one_mul, h0 _ (neg_le_neg (le_max_right _ _))] at h3
  rw [one_mul, one_mul, h1 _ (le_max_right _ _)] at h4
  exact ⟨h3 ▸ (h2 _ (.inl rfl)).2.1, h4 ▸ (h2 _ (.inr rfl)).2.1⟩

/-- **Exact solutions near given pairs** for the perturbations `r • F r`. For large `l` and `S` and
small `ε'`, `r` and `τ` there are solutions near each family of approximate solutions that have
vortices along the zeros of `σ`. The zeros of the solutions tend to the surface if their energy is
at most a multiple of `r`. -/
theorem StillSet.HasSurface.exists_lineStart_of_isSurfaceStart {f : ℂ → ℝ}
    (hf : IsProfile (1 / 2) f) :
    ∃ ε₀ η₀ : ℝ, 0 < ε₀ ∧ 0 < η₀ ∧ ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y}, (∀ x, u x ≠ 0) →
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) → ∀ {J ι : Type} [Finite J] [Finite ι]
      {N : StillSet he u J} {χ : J → Y → ℝ} {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ}
      {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ} {V : Set Y} {Z : Set (ℝ × Y)}
      {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {σ₀ : ℝ → Y → ℍ[ℝ]}
      {n : ℕ} {b : Fin n → ℝ → ℝ} {η : Fin n → Y → Fin 3 → ℝ},
      N.HasSurface v μ T k m m' ν V Z a a' σ₀ → (N.surface V Z).Nonempty → N.IsSlow 1 →
      N.AreCutoffs (η₀ / (Nat.card J + 1)) χ →
      (∀ i, 1 < m i ∨ 1 < m' i → Irrational (ν i * (T i).period / (2 * Real.pi))) →
      (∃ S, ∀ i, (1 < m i → IsNonresonant (T i).period (-ν i * (T i).period) S (a i)) ∧
        (1 < m' i → IsNonresonant (T i).period (ν i * (T i).period) S (a' i))) →
      N.IsInvertible χ v T k m m' σ₀ b η → (∀ i, ContDiff ℝ ∞ (b i) ∧ HasCompactSupport (b i) ∧
        ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (η i) ∧ Disjoint (tsupport (η i)) N.carrier ∧
        (∀ j s, T j (s, 0) ∉ tsupport (η i)) ∧ clockField he (b i) (η i) ≠ 0) →
      ∀ᶠ l in atTop, ∀ᶠ ε' in 𝓝[>] 0, ∀ᶠ S in atTop, ∀ᶠ r in 𝓝[>] 0,
        let Ω := simpleRegion T k m m' (S + l) r (1 / 2) \ {p | p.2 ∈ interior N.carrier}
        ∀ {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]},
          IsCurveSetting he u v Ω σ P B d foot R → IsTransverseSection he u v σ →
          (∀ j, IsSteady e (![σ, P, B] j)) → IsPositiveMultiple Ω ε' σ₀ σ →
          N.IsJoined (interior N.carrier) v μ σ P B → ∀ M D : ℝ, ∃ K N' : ℝ, 1 ≤ N' ∧
            ∀ᶠ τ in 𝓝[>] 0, ∀ {F : ℝ → ℝ → Y → Fin 3 → ℝ} {ε C : ℝ} {A φ : ℝ → ℝ → Y → ℍ[ℝ]},
              ε ≤ ε₀ → (∀ᶠ ρ in atTop, let w (t : ℝ) : Y → Fin 3 → ℝ := ρ ^ 2 • F (ρ ^ 2) t
                N.IsPerturbation v μ (1 / 2) ρ ρ⁻¹ 0 w ∧ IsSmoothFunctionFamily (F (ρ ^ 2)) ∧
                (∀ s ∈ ({-1, 1} : Set ℝ), IsTame he u (fun _ => (w (s * ρ ^ τ), 0)) ∧
                  ∀ t, ρ ^ τ ≤ t → w (s * t) = w (s * ρ ^ τ) ∧ A ρ (s * t) = A ρ (s * ρ ^ τ) ∧
                    φ ρ (s * t) = φ ρ (s * ρ ^ τ)) ∧
                (∀ t y, derivSize e 3 (F (ρ ^ 2)) t y ≤ D ∧ ‖w t y‖ ≤ D * ρ ^ 2 ∧
                  ∀ i, ‖pathDeriv e w t y (unit i)‖ ≤ D * ρ ^ 2) ∧
                IsSurfaceStart N v μ T k m m' ν (1 / 2) ρ S l r (C / ρ) ε ε' M f σ P B a a' (A ρ)
                  (φ ρ) ∧
                (∀ t y, ‖A ρ t y‖ ≤ C * ρ ∧ ‖φ ρ t y‖ ≤ C * ρ ∧
                  ‖pathError he u w (A ρ) (φ ρ) t y‖ ≤ C) ∧
                ∀ s, windowMean e (pathError he u w (A ρ) (φ ρ)) s ≤ C / ρ) →
              ∃ x y z, ∃ s : N.LineStart f ε v μ T k m m' ν a a' σ₀ b η (fun r t => r • F r t)
                  x y z,
                (s.l = l ∧ s.ε' = ε' ∧ s.S = S ∧ s.r = r ∧ s.K = K ∧ s.τ = τ ∧ s.τ' = N' * τ) ∧
                (s.σ = σ ∧ s.P = P ∧ s.B = B ∧ s.d = d ∧ s.foot = foot ∧ s.R = R) ∧
                (s.C = C ∧ s.A = A ∧ s.φ = φ) ∧
                ∀ (E : ℝ) (Z₀ : Set (ℝ × Y)), (∀ᶠ ρ in atTop, ∀ s, ∫ t in (-s)..s, ∫ q,
                    ‖extendedSection ((0, timeDeriv 1 (z (ρ ^ 2)) t) : Extended Y) q‖ ^ 2
                      ∂frameVolume e ≤ E * ρ ^ 2) → N.surface V Z ⊆ Z₀ →
                  (∀ t y, (y ∈ N.domain ∧ N.field y = 0 ∨ ∃ i s, k i ≠ 0 ∧ T i (s, 0) = y) →
                    (t, y) ∈ Z₀) →
                  N.AreLines v T V Z Z₀ b η (fun r t => r • F r t) x y z := by
  obtain ⟨ε₁, η₀, hε₁, hη₀, H⟩ :=
    StillSet.HasSurface.exists_isMovingStart_of_isSurfaceStart (Y := Y) hf
  refine ⟨min ε₁ (1 / 32), η₀, by positivity, hη₀, ?_⟩
  intro e he u hu0 hu J ι _ _ N χ v μ T k m m' ν V Z a a' σ₀ n b η h hne hN hχ hirr hres hinv hb
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  obtain ⟨j₀, κ, hκ, hκi, hκd⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 3) (M := Y)
  obtain ⟨S₁, Z1⟩ := h.exists_hasZeroLimit hn hn1 hf
  obtain ⟨S₂, X1⟩ := StillSet.HasSurface.exists_min_le_norm_spinor hn h hf hκ hne
  -- the sizes
  filter_upwards [H hu0 hu h hN hχ hirr hres hinv hb, eventually_gt_atTop 0] with l H hl
  filter_upwards [H, Ioc_mem_nhdsGT one_pos] with ε' H hε'
  filter_upwards [H, eventually_ge_atTop S₁, eventually_ge_atTop S₂] with S H hS1 hS2
  filter_upwards [H, eventually_mem_nhdsWithin, (eventually_all.2 fun i =>
    eventually_le_nhds (half_pos (T i).radius_pos)).filter_mono nhdsWithin_le_nhds] with r H hr hrT
  intro Ω σ P B d foot R hσ hσt hσs hσp hσj M D
  replace hr : 0 < r := hr
  replace hrT (i : ι) : 2 * r ≤ (T i).radius := by linarith [hrT i]
  obtain ⟨K₁, H⟩ := H hσ hσt hσs hσp hσj M D
  obtain ⟨K₂, Hc⟩ := exists_isMovingStart_const (he := he) hu hu0 (b := (![] : Fin 0 → ℝ → ℝ))
    (η := ![]) finZeroElim finZeroElim finZeroElim finZeroElim K₁
  obtain ⟨K, hK₁, hK₂, hM⟩ : ∃ K, K₁ ≤ K ∧ K₂ ≤ K ∧ M ≤ K := ⟨max K₁ (max K₂ M), by simp⟩
  -- the solutions
  obtain ⟨N', hN', L⟩ := exists_isMovingLine (he := he) hu hu0
  obtain ⟨N₁, hN₁, Q⟩ := exists_hasColumns_line (he := he) hu hu0
  obtain ⟨ε₂, τ₀, hε₂, hτ₀, U⟩ := exists_gaugeField_eq_of_isNearWithin (he := he) hu hu0
    (fun i => (hb i).1) (fun i => (hb i).2.1) (fun i => (hb i).2.2.1) K N'
  have hτN : 0 < min τ₀ (1 / 16 / (N₁ * N')) := by positivity
  refine ⟨K, N', hN', ?_⟩
  filter_upwards [Ioc_mem_nhdsGT hτN] with τ ⟨hτ, hττ⟩
  intro F ε C A φ hε hF
  replace hε := le_min_iff.1 hε
  have hN₁τ : N₁ * (N' * τ) ≤ 1 / 16 := by
    rw [← mul_assoc, ← le_div_iff₀' (by positivity)]
    exact hττ.trans (min_le_right _ _)
  replace hττ := hττ.trans (min_le_left _ _)
  have hNτ : N' * τ ≤ 1 / 16 := (le_mul_of_one_le_left (by positivity) hN₁).trans hN₁τ
  obtain ⟨ρ₅, Q⟩ := Q (N' * τ) (by positivity) (by linarith)
  obtain ⟨ρ₁, L⟩ := L K τ hτ (by linarith)
  obtain ⟨ρ₂, U⟩ := U τ hτ hττ
  obtain ⟨ρ₃, H⟩ := H C τ hτ
  have hex : ∀ᶠ ρ in atTop, ∃ (v' m₁ : ℝ → Y → Fin 3 → ℝ)
      (X₁ X₂ : Y → SpinorPair) (x y : MonopoleFloer.Field Y) (X : ℝ → Y → SpinorPair)
      (z : ℝ → MonopoleFloer.Field Y),
      let w (t : ℝ) : Y → Fin 3 → ℝ := ρ ^ 2 • F (ρ ^ 2) t
      (IsMovingStart he u w v' m₁ K τ ρ (fun _ _ => 1) (fun i => clockField he (b i) (η i))
        (A ρ) (φ ρ) ∧
      IsSurfaceStart N v μ T k m m' ν (1 / 2) ρ S l r (C / ρ) ε ε' K f σ P B a a' (A ρ) (φ ρ) ∧
      HasColumns he u n (A ρ) (φ ρ)) ∧
      (HasMonopoleEnds he u w x y ∧ IsMovingLine he u w x y z ∧
      IsNearbyLine he u v' m₁ (N' * τ) ρ (fun _ _ => 1) w (A ρ) (φ ρ) X z) ∧
      (∀ p ∈ ({(-ρ ^ τ, X₁, x), (ρ ^ τ, X₂, y)} :
          Set (ℝ × (Y → SpinorPair) × MonopoleFloer.Field Y)),
        FurtherProofs.MonopoleKnot.IsMonopole he u (fun _ => (w p.1, 0)) p.2.2 ∧
        IsMovingStart he u (fun _ => w p.1) (fun _ => v' p.1) (fun _ => m₁ p.1) K τ ρ
          (fun _ _ => 1) ![] (fun _ => A ρ p.1) (fun _ => φ ρ p.1) ∧
        IsNearbyEnd e (N' * τ) ρ (A ρ p.1) (φ ρ p.1) p.2.1 p.2.2) ∧
      IsRigidWith he u (fun i => clockField he (b i) (η i)) z ∧
      HasColumns he u n (fun t y => imQ ((z t).1 y)) fun t => (z t).2 := by
    filter_upwards [hF, eventually_ge_atTop ρ₁, eventually_ge_atTop ρ₃, eventually_ge_atTop ρ₅,
      eventually_ge_atTop 1] with ρ ⟨h1, h2, h3, h4, h8, hA, hE⟩ h5 h6 hρ₅ hρ
    have hρ0 : 0 < ρ := by linarith
    have h2' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y =>
        ρ ^ 2 • F (ρ ^ 2) p.1 p.2 :=
      (ρ ^ 2 • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp h2
    obtain ⟨v', m₁, h7, hc⟩ :=
      H ε ρ _ (A ρ) (φ ρ) hε.1 h6 h1 h2' h3 (fun t y => (h4 t y).2) h8 hA hE
    have h7' := h7.mono hK₁ hρ0
    obtain ⟨x, y, X, z, h9, h10, h11, h12, ⟨X₁, h13⟩, X₂, h14⟩ :=
      L ρ v' m₁ _ _ _ (A ρ) (φ ρ) h5 (fun _ _ _ => rfl) h7'
    refine ⟨v', m₁, X₁, X₂, x, y, X, z, ⟨h7', h8.of_le le_rfl le_rfl hM, hc⟩,
      ⟨h9, h11, h10⟩, ?_, h12,
      Q ρ K τ _ _ _ _ _ (A ρ) (φ ρ) X z hρ₅ (le_mul_of_one_le_left hτ.le hN') h7' h10 hc⟩
    have h15 := isMonopole_of_hasMonopoleEnds h9 fun s hs t ht => (h7.eq_end s hs t ht).1
    have h16 (s : ℝ) (hs : s = ρ ^ τ ∨ s = -ρ ^ τ) : IsMovingStart he u
        (fun _ => ρ ^ 2 • F (ρ ^ 2) s) (fun _ => v' s) (fun _ => m₁ s) K τ ρ (fun _ _ => 1) ![]
        (fun _ => A ρ s) fun _ => φ ρ s := by
      convert (Hc τ ρ _ _ _ _ _ (A ρ) (φ ρ) hρ h7 s hs).mono hK₂ hρ0
    rintro p (rfl | rfl)
    · exact ⟨h15.1, h16 _ (.inr rfl), h13⟩
    · exact ⟨h15.2, h16 _ (.inl rfl), h14⟩
  obtain ⟨ρ₄, hex⟩ := eventually_atTop.1 hex
  choose! v' m₁ X₁ X₂ x y X z hex using hex
  replace hex := eventually_atTop.2 ⟨ρ₄, hex⟩
  have hsqrt := eventually_ge_atTop (0 : ℝ) |>.mono fun ρ hρ => Real.sqrt_sq hρ
  refine ⟨fun r => x √r, fun r => y √r, fun r => z √r, {
    l, ε', S, r, K, τ, C, σ, P, B, d, foot, R, A, φ, X, X₁, X₂
    τ' := N' * τ
    unit := v'
    plane := m₁
    l_pos := hl
    ε'_pos := hε'.1
    r_pos := hr
    τ_pos := hτ
    τ_le := le_mul_of_one_le_left hτ.le hN'
    τ'_le := hNτ
    isCurveSetting := hσ
    isTransverseSection := hσt
    isSteady := hσs
    isPositiveMultiple := hσp
    isJoined := hσj
    eventually_isStart := hex.mono fun ρ h => h.1
    eventually_isNearbyLine := (hex.and hsqrt).mono fun ρ h => by
      simpa only [h.2] using h.1.2.1
    eventually_isNearbyEnd := (hex.and hsqrt).mono fun ρ h => by
      simpa only [h.2] using h.1.2.2.1 }, by simp, by simp, by simp, ?_⟩
  intro E Z₀ hE hZ hZ'
  replace hE := (hE.and hsqrt).mono fun ρ h => by simpa only [h.2] using h.1
  have hC : ∀ᶠ ρ : ℝ in atTop, C / ρ ≤ 1 :=
    (tendsto_const_nhds.div_atTop tendsto_id).eventually_le_const one_pos
  have hz (s : ℝ → Y → ℍ[ℝ]) (hs : HasBoundedDerivs e s) (h0 : ∀ p ∈ Z₀, s p.1 p.2 = 0)
      (ρ : ℕ → ℝ) (hρ : Tendsto ρ atTop atTop) :
      HasZeroLimit he u E (fun i => ρ i ^ 2) (fun i t => ρ i ^ 2 • F (ρ i ^ 2) t) s
        fun i => z (ρ i) := by
    refine Z1 hS1 hl hrT hσ.isNormalSection hσp hε.2 hε'.2 (D := D) (τ := N' * τ)
      (F := fun ρ => F (ρ ^ 2)) (v' := v') (m₁ := m₁) (χ := fun _ _ _ => 1) (A := A) (φ := φ)
      (X := X) (x := x) (y := y) (z := z) (K := K) (by linarith) ?_ s hs
      (fun p hp => h0 p (hZ hp)) (fun t y h => h0 (t, y) (hZ' t y h)) ρ hρ
    filter_upwards [hF, hex, hE, hC, eventually_ge_atTop 1]
      with ρ ⟨h0, h1, _, h2, _⟩ ⟨⟨_, h3, _⟩, ⟨_, h4, h5⟩, _⟩ hE hC hρ
    exact ⟨h1, fun t y => (h2 t y).1, ⟨h0.continuous,
      fun t y hy => (h0.norm_sub_le t y hy).trans (inv_le_one_of_one_le₀ hρ),
      fun t y hy => (h0.norm_sub_field_le t y hy).trans (inv_le_one_of_one_le₀ hρ)⟩,
      h3.mono hC, h5, h4, hE⟩
  have hsq : Tendsto (fun r : ℝ => √r) atTop atTop := Real.tendsto_sqrt_atTop
  have hex' := hsq.eventually hex
  refine {
    eventually_isMovingLine := ?_
    eventually_isRigidWith := hex'.mono fun r h => h.2.2.2.1
    eventually_hasColumns := hex'.mono fun r h => h.2.2.2.2
    exists_hasZeroLimit := ⟨E, fun s hs h0 r hr => ?_⟩
    eventually_isNearOver := ?_
    exists_eq_gaugeField := ⟨ε₂, hε₂, ?_⟩ }
  · filter_upwards [hex', eventually_ge_atTop 0] with r ⟨_, ⟨h1, h2, _⟩, _⟩ hr
    rw [Real.sq_sqrt hr] at h1 h2
    exact ⟨h1, h2⟩
  · have h1 := hz s hs h0 (fun i => √(r i)) (hsq.comp hr)
    have h2 : ∀ᶠ i in atTop, √(r i) ^ 2 = r i :=
      (hr.eventually_ge_atTop 0).mono fun i => Real.sq_sqrt
    exact ⟨(h1.eventually_flow.and h2).mono fun i h => by simpa only [h.2] using h.1,
      (h1.eventually_integral_le.and h2).mono fun i h => by simpa only [h.2] using h.1, fun δ hδ =>
        ((h1.eventually_isVacuumOff δ hδ).and h2).mono fun i h => by simpa only [h.2] using h.1⟩
  · intro j τ' hτ' r' hr' hz Q hQ hQN η' hη'
    obtain ⟨C₁, hC₁, hτκ⟩ := exists_isNearOver he hκ hκi.injective hκd hτ'
    have hr2 : ∀ᶠ i in atTop, √(r' i) ^ 2 = r' i :=
      (hr'.eventually_ge_atTop 0).mono fun i => Real.sq_sqrt
    have h1 := eventually_isNearOver_of_isNearbyLine hn1 hr' (κ := κ) (O := N.offZeros T)
      (fun B hB hBO => hz B hB (hBO.trans fun y hy => hy.1)) () (τ := N' * τ) (by linarith)
      (v := fun i => v' √(r' i)) (m := fun i => m₁ √(r' i)) (χ := fun _ _ _ => 1)
      (B := fun i => A √(r' i)) (φ := fun i => φ √(r' i)) (V := fun i => X √(r' i))
      (S := N.surface V Z) (by
        filter_upwards [(hsq.comp hr').eventually hex, hr2] with i h1 h2
        simpa only [Function.comp_apply, h2] using h1.2.1.2.2) (fun B hB hBO => by
        obtain ⟨c, ρ₅, hc, h2⟩ := X1 hS2 hl hr hrT hε.2 hε'.2 hσ hσp B hB hBO
        refine ⟨c, hc, ?_⟩
        filter_upwards [(hsq.comp hr').eventually hex, hr2, (hsq.comp hr').eventually hC,
          (hsq.comp hr').eventually_ge_atTop ρ₅] with i h3 h4 h5 h6
        simpa only [Function.comp_apply, h4] using h2 _ h6 _ _ (h3.1.2.1.mono h5)) hQ hQN
      (η := η' / C₁) (by positivity)
    have h2 : ∀ᶠ i in atTop, η' / C₁ / √(r' i) ≤ C₁⁻¹ :=
      (tendsto_const_nhds.div_atTop (hsq.comp hr')).eventually_le_const (by positivity)
    filter_upwards [h1, h2] with i h1 h2
    have h3 := hτκ _ _ _ _ h2 h1
    rwa [← mul_div_assoc, mul_div_cancel₀ _ hC₁.ne'] at h3
  · filter_upwards [hex', eventually_ge_atTop 0, hsq.eventually_ge_atTop ρ₂]
      with r ⟨⟨h1, _⟩, ⟨_, h2, h3⟩, _⟩ hr h4 x' y' z' h5 h6 h7
    exact U √r _ _ _ _ _ _ x' y' _ _ _ _ z' h4 h1 h3 h2 (by rwa [Real.sq_sqrt hr]) h6
      (by simpa only [Real.sq_sqrt hr] using h7)

/-- **Exact solutions near a surface** for the perturbations `r • F r`, with a normal section that
has the property `Q`. They are near explicit pairs whose sizes have the property `p`, if all sizes
have it that are large or small enough. The zeros of the solutions tend to the surface if their
energy is at most a multiple of `r`. -/
theorem StillSet.HasSurface.exists_areLines_of_hasSections {f : ℂ → ℝ} (hf : IsProfile (1 / 2) f)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ ε ∈ Ioc 0 ε₀, ∃ η₀ > 0, ∃ δ > 0, ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y}, (∀ x, u x ≠ 0) →
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) → ∀ {J ι : Type} [Finite J] [Finite ι]
      {N : StillSet he u J} {χ : J → Y → ℝ} {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ}
      {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ} {V : Set Y} {Z : Set (ℝ × Y)}
      {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {σ₀ : ℝ → Y → ℍ[ℝ]}
      {Q : (σ P B : ℝ → Y → ℍ[ℝ]) → (d : ℝ) → (foot : ℝ × Y → ℝ × Y) →
        (R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]) → Prop}
      {n : ℕ} {b : Fin n → ℝ → ℝ} {η : Fin n → Y → Fin 3 → ℝ},
      N.HasSurface v μ T k m m' ν V Z a a' σ₀ → N.HasSections v μ T k m m' ν V a a' σ₀ Q →
      (N.surface V Z).Nonempty → N.IsSlow δ →
      N.AreCutoffs (η₀ / (Nat.card J + 1)) χ →
      (∀ i, 1 < m i ∨ 1 < m' i → Irrational (ν i * (T i).period / (2 * Real.pi))) →
      (∃ S, ∀ i, (1 < m i → IsNonresonant (T i).period (-ν i * (T i).period) S (a i)) ∧
        (1 < m' i → IsNonresonant (T i).period (ν i * (T i).period) S (a' i))) →
      N.IsInvertible χ v T k m m' σ₀ b η → (∀ i, ContDiff ℝ ∞ (b i) ∧ HasCompactSupport (b i) ∧
        ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (η i) ∧ Disjoint (tsupport (η i)) N.carrier ∧
        (∀ j s, T j (s, 0) ∉ tsupport (η i)) ∧ clockField he (b i) (η i) ≠ 0) →
      ∀ {F : ℝ → ℝ → Y → Fin 3 → ℝ} {D : ℝ}, (∀ τ : ℝ, 0 < τ → ∀ᶠ ρ in atTop,
        let w (t : ℝ) : Y → Fin 3 → ℝ := ρ ^ 2 • F (ρ ^ 2) t
        N.IsPerturbation v μ (1 / 2) ρ ρ⁻¹ 0 w ∧ IsSmoothFunctionFamily (F (ρ ^ 2)) ∧
          (∀ s ∈ ({-1, 1} : Set ℝ), IsTame he u (fun _ => (w (s * ρ ^ τ), 0)) ∧
            ∀ t, ρ ^ τ ≤ t → w (s * t) = w (s * ρ ^ τ)) ∧
          ∀ t y, derivSize e 3 (F (ρ ^ 2)) t y ≤ D ∧ ‖w t y‖ ≤ D * ρ ^ 2 ∧
            ∀ i, ‖pathDeriv e w t y (unit i)‖ ≤ D * ρ ^ 2) →
      ∀ {p : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop}, (∀ᶠ l in atTop, ∀ᶠ ε' in 𝓝[>] 0, ∀ᶠ S in atTop,
        ∀ᶠ r in 𝓝[>] 0, ∀ K, ∀ᶠ τ in 𝓝[>] 0, p l ε' S r K τ) →
      ∃ x y z, ∃ s : N.LineStart f ε v μ T k m m' ν a a' σ₀ b η (fun r t => r • F r t) x y z,
        Q s.σ s.P s.B s.d s.foot s.R ∧ p s.l s.ε' s.S s.r s.K s.τ ∧
        p s.l s.ε' s.S s.r s.K s.τ' ∧
        ∀ (E : ℝ) (Z₀ : Set (ℝ × Y)), (∀ᶠ ρ in atTop, ∀ s, ∫ t in (-s)..s, ∫ q,
            ‖extendedSection ((0, timeDeriv 1 (z (ρ ^ 2)) t) : Extended Y) q‖ ^ 2 ∂frameVolume e ≤
              E * ρ ^ 2) → N.surface V Z ⊆ Z₀ →
          (∀ t y, (y ∈ N.domain ∧ N.field y = 0 ∨ ∃ i s, k i ≠ 0 ∧ T i (s, 0) = y) →
            (t, y) ∈ Z₀) →
          N.AreLines v T V Z Z₀ b η (fun r t => r • F r t) x y z := by
  obtain ⟨ε₁, η₀, hε₁, hη₀, H⟩ := exists_lineStart_of_isSurfaceStart (Y := Y) hf
  have hε : 0 < min ε₁ ε₀ := lt_min hε₁ hε₀
  obtain ⟨δ, hδ, Ht⟩ := StillSet.exists_isSurfaceStart_of_hasSections (Y := Y) hf hε
  refine ⟨min ε₁ ε₀, ⟨hε, min_le_right _ _⟩, η₀, hη₀, min δ 1, by positivity, ?_⟩
  intro e he u hu0 hu J ι _ _ N χ v μ T k m m' ν V Z a a' σ₀ Q n b η h hQ hne hN hχ hirr hres hinv
    hb F D hF p hp
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  have hv := h.isSteady_field.toHasBoundedDerivs
  -- the sizes
  obtain ⟨l, H, hp, hl⟩ := ((H hu0 hu h hne (hN.mono (min_le_right _ _)) hχ hirr hres hinv hb).and
    (hp.and (eventually_ge_atTop 0))).exists
  obtain ⟨ε', H, hp, hε'⟩ := (H.and (hp.and eventually_mem_nhdsWithin)).exists
  obtain ⟨S₀, Ht⟩ := Ht hu0 hu h hQ (hN.mono (min_le_left _ _)) hl hε'
  obtain ⟨S, H, hp, hS⟩ := (H.and (hp.and (eventually_ge_atTop S₀))).exists
  obtain ⟨r₀, hr₀, Ht⟩ := Ht S hS
  obtain ⟨r, H, hp, hr⟩ := (H.and (hp.and (Ioc_mem_nhdsGT hr₀))).exists
  obtain ⟨σ, P, B, d', M, foot, R, hσt, hσ, hs, hret, h0, hj, hQ, Ht⟩ := Ht r hr.1 hr.2
  obtain ⟨d, hdd, hret, hd⟩ := hret.exists_coordinate hn hn1 hv.contMDiff hv.exists_norm_le
    h.dotProduct_self hσt.contMDiff hσt.exists_norm_le hσt.imQ_mul
  have hS : IsCurveSetting he u v _ σ P B d foot R := ⟨hu, hu0, hv.contMDiff, h.dotProduct_self,
    hv.exists_norm_le, hσ, hret, hd⟩
  obtain ⟨K, N', hN', H⟩ := H hS hσt hs h0 hj M D
  have hN'τ : Tendsto (fun τ => N' * τ) (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨((continuous_const_mul N').tendsto' 0 0 (mul_zero N')).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun τ (hτ : 0 < τ) => show 0 < N' * τ by positivity⟩
  obtain ⟨τ, H, hp, hp', hτ⟩ :=
    (H.and ((hp K).and ((hN'τ.eventually (hp K)).and eventually_mem_nhdsWithin))).exists
  replace hτ : 0 < τ := hτ
  -- the pairs
  obtain ⟨C, ρ₁, Ht⟩ := Ht τ 1 hτ
  obtain ⟨ρ₂, hρ₂⟩ := eventually_atTop.1 ((hF τ hτ).and (eventually_ge_atTop ρ₁))
  have hex (ρ : ℝ) (hρ : ρ₂ ≤ ρ) :=
    Ht ρ (hρ₂ ρ hρ).2 _ (by simpa only [one_div] using (hρ₂ ρ hρ).1.1)
  choose! A φ hA using hex
  obtain ⟨x, y, z, s, h1, h2, -, h3⟩ := H (F := F) (ε := min ε₁ ε₀) (C := C) (A := A) (φ := φ)
    (min_le_left _ _) (eventually_atTop.2 ⟨ρ₂, fun ρ hρ => by
      obtain ⟨⟨h4, h5, h6, h7⟩, -⟩ := hρ₂ ρ hρ
      obtain ⟨h8, h9, h10, h11⟩ := hA ρ hρ
      exact ⟨h4, h5, fun s hs => ⟨(h6 s hs).1, fun t ht => ⟨(h6 s hs).2 t ht,
        funext fun y => (h9 s hs t ht y).1, funext fun y => (h9 s hs t ht y).2⟩⟩, h7, h8, h10,
        h11⟩⟩)
  refine ⟨x, y, z, s, ?_, ?_, ?_, h3⟩
  · obtain ⟨hσ, hP, hB, hd, hf, hR⟩ := h2
    rw [hσ, hP, hB, hd, hf, hR]
    exact hQ d ⟨hret.pos, hdd⟩
  · obtain ⟨hl, hε', hS, hr, hK, hτ, -⟩ := h1
    rwa [hl, hε', hS, hr, hK, hτ]
  · obtain ⟨hl, hε', hS, hr, hK, -, hτ⟩ := h1
    rwa [hl, hε', hS, hr, hK, hτ]

/-- **Exact solutions near a surface** for the perturbations `r • F r`. They are near explicit pairs
whose sizes have the property `p`, if all sizes have it that are large or small enough. The zeros of
the solutions tend to the surface if their energy is at most a multiple of `r`. -/
theorem StillSet.HasSurface.exists_areLines {f : ℂ → ℝ} (hf : IsProfile (1 / 2) f) {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) :
    ∃ ε ∈ Ioc 0 ε₀, ∃ η₀ > 0, ∃ δ > 0, ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y}, (∀ x, u x ≠ 0) →
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) → ∀ {J ι : Type} [Finite J] [Finite ι]
      {N : StillSet he u J} {χ : J → Y → ℝ} {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ}
      {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ} {V : Set Y} {Z : Set (ℝ × Y)}
      {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {σ₀ : ℝ → Y → ℍ[ℝ]}
      {n : ℕ} {b : Fin n → ℝ → ℝ} {η : Fin n → Y → Fin 3 → ℝ},
      N.HasSurface v μ T k m m' ν V Z a a' σ₀ → (N.surface V Z).Nonempty → N.IsSlow δ →
      N.AreCutoffs (η₀ / (Nat.card J + 1)) χ →
      (∀ i, 1 < m i ∨ 1 < m' i → Irrational (ν i * (T i).period / (2 * Real.pi))) →
      (∃ S, ∀ i, (1 < m i → IsNonresonant (T i).period (-ν i * (T i).period) S (a i)) ∧
        (1 < m' i → IsNonresonant (T i).period (ν i * (T i).period) S (a' i))) →
      N.IsInvertible χ v T k m m' σ₀ b η → (∀ i, ContDiff ℝ ∞ (b i) ∧ HasCompactSupport (b i) ∧
        ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (η i) ∧ Disjoint (tsupport (η i)) N.carrier ∧
        (∀ j s, T j (s, 0) ∉ tsupport (η i)) ∧ clockField he (b i) (η i) ≠ 0) →
      ∀ {F : ℝ → ℝ → Y → Fin 3 → ℝ} {D : ℝ}, (∀ τ : ℝ, 0 < τ → ∀ᶠ ρ in atTop,
        let w (t : ℝ) : Y → Fin 3 → ℝ := ρ ^ 2 • F (ρ ^ 2) t
        N.IsPerturbation v μ (1 / 2) ρ ρ⁻¹ 0 w ∧ IsSmoothFunctionFamily (F (ρ ^ 2)) ∧
          (∀ s ∈ ({-1, 1} : Set ℝ), IsTame he u (fun _ => (w (s * ρ ^ τ), 0)) ∧
            ∀ t, ρ ^ τ ≤ t → w (s * t) = w (s * ρ ^ τ)) ∧
          ∀ t y, derivSize e 3 (F (ρ ^ 2)) t y ≤ D ∧ ‖w t y‖ ≤ D * ρ ^ 2 ∧
            ∀ i, ‖pathDeriv e w t y (unit i)‖ ≤ D * ρ ^ 2) →
      ∀ {p : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop}, (∀ᶠ l in atTop, ∀ᶠ ε' in 𝓝[>] 0, ∀ᶠ S in atTop,
        ∀ᶠ r in 𝓝[>] 0, ∀ K, ∀ᶠ τ in 𝓝[>] 0, p l ε' S r K τ) →
      ∃ x y z, ∃ s : N.LineStart f ε v μ T k m m' ν a a' σ₀ b η (fun r t => r • F r t) x y z,
        p s.l s.ε' s.S s.r s.K s.τ ∧ p s.l s.ε' s.S s.r s.K s.τ' ∧
        ∀ (E : ℝ) (Z₀ : Set (ℝ × Y)), (∀ᶠ ρ in atTop, ∀ s, ∫ t in (-s)..s, ∫ q,
            ‖extendedSection ((0, timeDeriv 1 (z (ρ ^ 2)) t) : Extended Y) q‖ ^ 2 ∂frameVolume e ≤
              E * ρ ^ 2) → N.surface V Z ⊆ Z₀ →
          (∀ t y, (y ∈ N.domain ∧ N.field y = 0 ∨ ∃ i s, k i ≠ 0 ∧ T i (s, 0) = y) →
            (t, y) ∈ Z₀) →
          N.AreLines v T V Z Z₀ b η (fun r t => r • F r t) x y z := by
  obtain ⟨ε, hε, η₀, hη₀, δ, hδ, H⟩ :=
    StillSet.HasSurface.exists_areLines_of_hasSections (Y := Y) hf hε₀
  refine ⟨ε, hε, η₀, hη₀, min δ 1, by positivity, ?_⟩
  intro e he u hu0 hu J ι _ _ N χ v μ T k m m' ν V Z a a' σ₀ n b η h hne hN hχ hirr hres hinv hb F D
    hF p hp
  obtain ⟨x, y, z, s, -, hs⟩ := H hu0 hu h (h.hasSections hu hu0 (hN.mono (min_le_right _ _))) hne
    (hN.mono (min_le_left _ _)) hχ hirr hres hinv hb hF hp
  exact ⟨x, y, z, s, hs⟩

end SeibergWitten.VortexEnd
