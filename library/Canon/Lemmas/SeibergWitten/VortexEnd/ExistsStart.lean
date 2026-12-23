/-
Approximate solutions of the Seiberg-Witten equations near a current.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.ExistsSurfaceStart

/-!
# Approximate solutions near a current

A current in the product of the line with a three-manifold is the case of a surface along which the
perturbation does not move and has no zeros.

## Main results

* `SeibergWitten.VortexEnd.exists_isStart_of_isFitted`: the fields of a given normal section.
-/

open Filter SeibergWitten.VortexLine SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {ι : Type*} {T : ι → LinearTube e} {k m m' : ι → ℕ}
  {ν : ι → ℝ} {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ}

variable (he u) in
/-- The empty set, where nothing moves. -/
def emptyStillSet : StillSet he u Empty where
  carrier := ∅
  field := 0
  chart := Empty.rec
  core := ∅
  vacuum := 0
  isClosed_carrier := isClosed_empty
  isCompact_core := isCompact_empty
  carrier_subset := empty_subset _
  disjoint j := j.elim
  exists_pow_le j := j.elim
  eventually_vacuum := by simp
  eventually_eq_smul j := j.elim

/-- A current is a surface along which nothing moves. -/
theorem IsSurfaceSection.hasSurface [CompactSpace Y] {v b₀ : Y → Fin 3 → ℝ} {Z : Set (ℝ × Y)}
    {σ : ℝ → Y → ℍ[ℝ]} (h : IsSurfaceSection he u (fun _ => v) T k m m' ν ∅ Z a a' σ)
    (hT : ∀ i, (T i).IsAdapted he u v b₀)
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius)) :
    (emptyStillSet he u).HasSurface (fun _ => v) (fun _ _ => 1) T k m m' ν ∅ Z a a' σ where
  toIsSurfaceSection := h
  exists_vacuum_eq := ⟨1, one_pos, by simp [emptyStillSet]⟩
  eventually_eq j := j.elim
  isClosed := isClosed_empty
  subset_interior := empty_subset _
  isSteady_length := .const he contMDiff_const
  exists_pos := ⟨1, one_pos, fun _ _ => le_rfl⟩
  exists_abs_sub_le := ⟨0, by simp⟩
  isAdapted i _ := ⟨(hT i).direction_eq, (hT i).field_eq, fun _ _ => rfl⟩
  length_eq_one _ _ _ _ := rfl
  disjoint_tube := hd
  disjoint_domain i := by simp [StillSet.domain, emptyStillSet]
  exists_norm_sub_line_le := ⟨0, fun j => j.elim⟩

/-- Larger distances. -/
theorem IsTubeStart.mono {κ ρ S l r δ δ' ε K K' : ℝ} {A φ : ℝ → Y → ℍ[ℝ]}
    (h : IsTubeStart he u T k m m' ν κ ρ S l r δ ε K a a' A φ) (hδ : δ ≤ δ')
    (hK : K ≤ K' := by exact le_rfl) : IsTubeStart he u T k m m' ν κ ρ S l r δ' ε K' a a' A φ where
  contMDiff_form := h.contMDiff_form
  contMDiff_spinor := h.contMDiff_spinor
  exists_left i hi := by
    obtain ⟨g, h1, h2, h3⟩ := h.exists_left i hi
    exact ⟨g, h1, h2, h3.congr (δ₀ := 0) (by simpa) hK fun s p hp => ⟨hp, by simp⟩⟩
  exists_right i hi := by
    obtain ⟨g, h1, h2, h3⟩ := h.exists_right i hi
    exact ⟨g, h1, h2, h3.congr (δ₀ := 0) (by simpa) hK fun s p hp => ⟨hp, by simp⟩⟩
  isNearTubeField_core i hi := (h.isNearTubeField_core i hi).congr (δ₀ := 0) (by simpa) hK
    fun s p hp => ⟨hp, by simp⟩

/-- Approximate solutions near a current are such solutions along a surface. -/
theorem IsStart.isSurfaceStart {v : Y → Fin 3 → ℝ} {κ ρ S l r δ ε K : ℝ} {f : ℂ → ℝ}
    {σ P B A φ : ℝ → Y → ℍ[ℝ]} (h : IsStart he u v T k m m' ν κ ρ S l r δ ε K f σ P B a a' A φ)
    (ε₀ : ℝ) : IsSurfaceStart (emptyStillSet he u) (fun _ => v) (fun _ _ => 1) T k m m' ν κ ρ S l r
      δ ε₀ ε K f σ P B a a' A φ where
  toIsTubeStart := h.toIsTubeStart
  norm_sub_le p hp _ := by
    rw [strengthForm_eq_zero (.of_forall fun _ => rfl), add_zero, Real.sqrt_one, one_smul]
    exact h.norm_sub_le p hp
  norm_sub_vacuum_le _ _ hy := hy.elim
  exists_isNearSlices j := j.elim

/-- **Approximate solutions near a current** with a given normal section. -/
theorem exists_isStart_of_isFitted [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [Finite ι] (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {v b₀ : Y → Fin 3 → ℝ}
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
    (hb₀ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b₀) (hT : ∀ i, (T i).IsAdapted he u v b₀)
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (hν : ∀ i, 1 < m i ∨ 1 < m' i → ∀ t, (T i).rotation t = ν i ∧ (T i).shear t = 0) {S₁ : ℝ}
    (ha : ∀ i, (1 < m i → IsSheets (T i).period (-1 * ν i * (T i).period) S₁ (a i)) ∧
      (1 < m' i → IsSheets (T i).period (1 * ν i * (T i).period) S₁ (a' i)) ∧ (1 < k i →
        1 < m i ∧ 1 < m' i ∧ HasCoreSheets (k i) S₁ (a i) ∧ HasCoreSheets (k i) S₁ (a' i)))
    {l : ℝ} (hl : 0 ≤ l) {κ : ℝ} (hκ : 0 < κ) {f : ℂ → ℝ} (hf : IsProfile κ f) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ S₀ : ℝ, ∀ S, S₀ ≤ S → ∃ r₀ > 0, ∀ {r d : ℝ} {σ P B : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y}
      {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}, 0 < r → r ≤ r₀ → IsTransverseSection he u (fun _ => v) σ →
      IsNormalSection he u (fun _ => v)
        (simpleRegion T k m m' (S - 2 + (l + 4)) (3 / 4 * r) (2 / 5)) σ P B →
      (∀ j, IsSteady e (![σ, P, B] j)) → IsRetraction e σ d foot R →
      IsFitted he u T k m m' ν (S - 2) (l + 4) (3 / 4 * r) a a' σ P B →
      ∃ K : ℝ, ∀ τ : ℝ, 0 < τ → ∃ ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ → ∃ A φ : ℝ → Y → ℍ[ℝ],
        IsStart he u v T k m m' ν κ ρ S l r (ρ ^ (τ - 1)) ε K f σ P B a a' A φ ∧
        (∀ s ∈ ({-1, 1} : Set ℝ), ∀ t, ρ ^ τ ≤ t → ∀ y, A (s * t) y = A (s * ρ ^ τ) y ∧
          φ (s * t) y = φ (s * ρ ^ τ) y) ∧
        let E := pathError he u (fun _ y => (2 * κ * ρ ^ 2) • v y - b₀ y) A φ
        (∀ t y, ‖A t y‖ ≤ ρ ^ (1 + τ) ∧ ‖φ t y‖ ≤ ρ ^ (1 + τ) ∧ ‖E t y‖ ≤ ρ ^ (1 + τ)) ∧
        ∀ s, windowMean e E s ≤ ρ ^ (τ - 1) := by
  obtain ⟨S₀, h⟩ := exists_isSurfaceStart_of_isFitted hn hn1 (.const he hv) (fun _ => hv1)
    (μ := fun _ _ => 1) (.const he contMDiff_const) one_pos (fun _ _ => le_rfl) hb₀
    (fun i _ => hT i) (fun _ _ _ _ => rfl) hd (N := emptyStillSet he u)
    (fun i => by simp [StillSet.domain, emptyStillSet]) hν ha hl hκ hf hε hε
  refine ⟨S₀, fun S hS => (h S hS).imp fun r₀ h => ⟨h.1, ?_⟩⟩
  intro r d σ P B foot R hr hr' hσt hσ hσP hfoot hF
  obtain ⟨K, hK⟩ := h.2 hr hr' (V := ∅) (M := 0) (by simp) hσt
    (hσ.mono sdiff_subset) hσP hfoot (by simp) hF
    ⟨⟨⟨1, one_pos, by simp [emptyStillSet]⟩, fun j => j.elim⟩, fun j => j.elim⟩
    ⟨0, 0, fun j => j.elim⟩
  refine ⟨K, fun τ hτ => ?_⟩
  obtain ⟨C, ρ₁, hC⟩ := hK τ 0 hτ
  obtain ⟨ρ₂, hρ₂⟩ := eventually_atTop.1 ((eventually_ge_atTop (max 1 ρ₁)).and
    ((tendsto_rpow_atTop hτ).eventually_ge_atTop C))
  refine ⟨ρ₂, fun ρ hρ => ?_⟩
  obtain ⟨h1, hCρ⟩ := hρ₂ ρ hρ
  obtain ⟨hρ1, hρ₁⟩ := max_le_iff.1 h1
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  obtain ⟨A, φ, hA, ht, hs, hw⟩ := hC ρ hρ₁ (fun _ y => (2 * κ * ρ ^ 2) • v y - b₀ y)
    ⟨by have := hv.continuous; have := hb₀.continuous; fun_prop, fun t y _ => by simp,
      fun t y hy => by simp [StillSet.domain, emptyStillSet] at hy⟩
  have h2 : C / ρ ≤ ρ ^ (τ - 1) := by
    rw [Real.rpow_sub_one hρ0.ne']
    gcongr
  have h3 : C * ρ ≤ ρ ^ (1 + τ) := by
    rw [add_comm, Real.rpow_add_one hρ0.ne']
    gcongr
  have h4 : ρ ^ τ ≤ ρ ^ (1 + τ) := Real.rpow_le_rpow_of_exponent_le hρ1 (by linarith)
  refine ⟨A, φ, ⟨hA.toIsTubeStart.mono h2, fun p hp => ?_⟩, ht, fun t y =>
    ⟨(hs t y).1.trans h3, (hs t y).2.1.trans h3, (hs t y).2.2.trans (hCρ.trans h4)⟩,
    fun s => (hw s).trans h2⟩
  have h5 := hA.norm_sub_le p hp (by simp [emptyStillSet])
  rw [strengthForm_eq_zero (.of_forall fun _ => rfl), add_zero, Real.sqrt_one, one_smul] at h5
  exact h5.imp h2.trans' h2.trans'

end SeibergWitten.VortexEnd
