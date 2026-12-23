/-
Normal sections of a surface with a given property.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceStartExists

/-!
# Normal sections with a given property

A surface that ends in a set where nothing moves has normal sections with retractions to their
zeros. The approximate solutions along the surface depend on this choice. We say what a choice with
a property `Q` has to be for them.

## Main definitions

* `SeibergWitten.VortexEnd.StillSet.HasSections`: there are normal sections with the property `Q`.

## Main results

* `SeibergWitten.VortexEnd.StillSet.HasSurface.hasSections`: normal sections exist.
* `SeibergWitten.VortexEnd.StillSet.exists_isSurfaceStart_of_hasSections`: approximate solutions
  with these sections.
-/

open Filter SeibergWitten.VortexLine SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {J ι : Type*}

/-- **There are normal sections with the property `Q`**, for all large `S` and all small `r` and
`ε`. They are positive multiples of `σ₀`, near the lines of zeros they are explicit, and they are
fitted to the tubes. With a section `σ`, its one-form and its spinor `Q` speaks of a retraction to
the zeros of `σ` and of its differential, on the part where `σ` is smaller than `d`. -/
def StillSet.HasSections (N : StillSet he u J) (v : ℝ → Y → Fin 3 → ℝ) (μ : ℝ → Y → ℝ)
    (T : ι → LinearTube e) (k m m' : ι → ℕ) (ν : ι → ℝ) (V : Set Y)
    (a : (i : ι) → Fin (m i) → ℂ → ℂ) (a' : (i : ι) → Fin (m' i) → ℂ → ℂ) (σ₀ : ℝ → Y → ℍ[ℝ])
    (Q : (σ P B : ℝ → Y → ℍ[ℝ]) → (d : ℝ) → (foot : ℝ × Y → ℝ × Y) →
      (R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]) → Prop) : Prop :=
  ∀ l : ℝ, ∃ V' : Set Y, V ⊆ V' ∧ closure V' ⊆ interior N.carrier ∧ ∃ S₀ : ℝ, ∀ S, S₀ ≤ S →
    ∃ r₀ > 0, ∀ r, 0 < r → r ≤ r₀ → ∀ ε > 0,
      let Ω := simpleRegion T k m m' (S + l) r (2 / 5) \ {p | p.2 ∈ V'}
      (∀ᶠ y in 𝓝ˢ (N.domain \ interior N.carrier), ∀ t, (t, y) ∈ Ω) ∧
      ∃ (σ P B : ℝ → Y → ℍ[ℝ]) (d : ℝ) (foot : ℝ × Y → ℝ × Y) (R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]),
        IsTransverseSection he u v σ ∧ IsNormalSection he u v Ω σ P B ∧
        (∀ j, IsSteady e (![σ, P, B] j)) ∧ IsPositiveMultiple Ω ε σ₀ σ ∧
        N.IsJoined (interior N.carrier) v μ σ P B ∧ IsFitted he u T k m m' ν S l r a a' σ P B ∧
        IsRetraction e σ d foot R ∧ ∀ d' ∈ Ioc 0 d, Q σ P B d' foot R

variable [T2Space Y] [CompactSpace Y] [Finite J] [Finite ι] {N : StillSet he u J}
  {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ} {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ}
  {V : Set Y} {Z : Set (ℝ × Y)} {a : (i : ι) → Fin (m i) → ℂ → ℂ}
  {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {σ₀ : ℝ → Y → ℍ[ℝ]}

/-- **Normal sections of a surface** exist. -/
theorem StillSet.HasSurface.hasSections
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (h : N.HasSurface v μ T k m m' ν V Z a a' σ₀) (hN : N.IsSlow 1) :
    N.HasSections v μ T k m m' ν V a a' σ₀ fun _ _ _ _ _ _ => True := by
  intro l
  obtain ⟨V', hVV', hV', S₀, h1⟩ := h.exists_isJoined_isFitted hu hu0 hN l
  refine ⟨V', hVV', hV', S₀, fun S hS => ?_⟩
  obtain ⟨r₀, hr₀, h1⟩ := h1 S hS
  refine ⟨r₀, hr₀, fun r hr hr' ε hε => ?_⟩
  obtain ⟨h2, σ, P, B, h3, h4, h5, h6, h7, h8⟩ := h1 r hr hr' ε hε
  obtain ⟨d, foot, R, hR⟩ := h3.exists_isRetraction (contMDiff_direction he u hu hu0)
    (fun y => dotProduct_direction_self he u (hu0 y)) h.isSteady_field.toHasBoundedDerivs
    h.dotProduct_self
  exact ⟨h2, σ, P, B, d, foot, R, h3, h4, h5, h6, h7, h8, hR, fun _ _ => trivial⟩

/-- **Approximate solutions along a surface** for a field that moves and has zeros, with a normal
section that has the property `Q`. -/
theorem StillSet.exists_isSurfaceStart_of_hasSections [MeasurableSpace Y] [BorelSpace Y] {f : ℂ → ℝ}
    (hf : IsProfile (1 / 2) f) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y}, (∀ x, u x ≠ 0) →
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) → ∀ {J ι : Type} [Finite J] [Finite ι]
      {N : StillSet he u J} {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ} {T : ι → LinearTube e}
      {k m m' : ι → ℕ} {ν : ι → ℝ} {V : Set Y} {Z : Set (ℝ × Y)}
      {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {σ₀ : ℝ → Y → ℍ[ℝ]}
      {Q : (σ P B : ℝ → Y → ℍ[ℝ]) → (d : ℝ) → (foot : ℝ × Y → ℝ × Y) →
        (R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]) → Prop} {l ε' : ℝ}, N.HasSurface v μ T k m m' ν V Z a a' σ₀ →
      N.HasSections v μ T k m m' ν V a a' σ₀ Q → N.IsSlow δ → 0 ≤ l → 0 < ε' →
      ∃ S₀ : ℝ, ∀ S, S₀ ≤ S → ∃ r₀ > 0, ∀ r, 0 < r → r ≤ r₀ →
        let Ω := simpleRegion T k m m' (S + l) r (1 / 2) \ {p | p.2 ∈ interior N.carrier}
        ∃ (σ P B : ℝ → Y → ℍ[ℝ]) (d K : ℝ) (foot : ℝ × Y → ℝ × Y)
          (R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]), IsTransverseSection he u v σ ∧
          IsNormalSection he u v Ω σ P B ∧ (∀ j, IsSteady e (![σ, P, B] j)) ∧
          IsRetraction e σ d foot R ∧ IsPositiveMultiple Ω ε' σ₀ σ ∧
          N.IsJoined (interior N.carrier) v μ σ P B ∧ (∀ d' ∈ Ioc 0 d, Q σ P B d' foot R) ∧
          ∀ τ C : ℝ, 0 < τ → ∃ C' ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ →
            ∀ w : ℝ → Y → Fin 3 → ℝ, N.IsPerturbation v μ (1 / 2) ρ (C / ρ) 0 w →
              ∃ A φ : ℝ → Y → ℍ[ℝ],
                IsSurfaceStart N v μ T k m m' ν (1 / 2) ρ S l r (C' / ρ) ε ε' K f σ P B a a' A φ ∧
                (∀ s ∈ ({-1, 1} : Set ℝ), ∀ t, ρ ^ τ ≤ t → ∀ y, A (s * t) y = A (s * ρ ^ τ) y ∧
                  φ (s * t) y = φ (s * ρ ^ τ) y) ∧
                let E := pathError he u w A φ
                (∀ t y, ‖A t y‖ ≤ C' * ρ ∧ ‖φ t y‖ ≤ C' * ρ ∧ ‖E t y‖ ≤ C') ∧
                ∀ s, windowMean e E s ≤ C' / ρ := by
  obtain ⟨δ, hδ, h10⟩ := exists_isZeroField (Y := Y) hf (half_pos hε)
  refine ⟨min δ 1, by positivity, fun {e he u} hu0 hu {J ι} _ _
    {N v μ T k m m' ν V Z a a' σ₀ Q l ε'} h hQ hN hl hε' => ?_⟩
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  have hv := h.isSteady_field
  have hv1 := h.dotProduct_self
  obtain ⟨m₀, hm, hμm⟩ := h.exists_pos
  obtain ⟨M, hM⟩ := h.exists_abs_sub_le
  obtain ⟨S₂, ha⟩ := h.toIsSurfaceSection.exists_isSheets fun i =>
    (h.disjoint_domain i).mono_left subset_union_left
  obtain ⟨V', hVV', hV'N, S₁, h1⟩ := hQ (l + 4)
  obtain ⟨S₃, h3⟩ := exists_isSurfaceStart_of_isFitted hn hn1 hv hv1 h.isSteady_length hm hμm
    contMDiff_const h.isAdapted h.length_eq_one h.disjoint_tube
    (fun i => (h.disjoint_domain i).mono_left subset_union_right) h.rotation_eq ha hl one_half_pos
    hf hε hε'
  refine ⟨max S₃ (S₁ + 2), fun S hS => ?_⟩
  obtain ⟨hS3, hS⟩ := max_le_iff.1 hS
  obtain ⟨r₁, hr₁, h1⟩ := h1 (S - 2) (le_sub_iff_add_le.2 hS)
  obtain ⟨r₃, hr₃, h3⟩ := h3 S hS3
  refine ⟨min r₁ r₃, lt_min hr₁ hr₃, fun r hr hr' => ?_⟩
  obtain ⟨hr1, hr3⟩ := le_min_iff.1 hr'
  obtain ⟨hΩN, σ, P, B, d, foot, R, h4, h5, h6, h7, h8, hfit, hret, hQ⟩ :=
    h1 (3 / 4 * r) (by positivity) (by linarith) ε' hε'
  obtain ⟨Ω, hΩ⟩ : ∃ Ω, Ω = simpleRegion T k m m' (S - 2 + (l + 4)) (3 / 4 * r) (2 / 5) \
      {p | p.2 ∈ V'} := ⟨_, rfl⟩
  rw [← hΩ] at hΩN h5 h7
  obtain ⟨M', hM'⟩ : ∃ M', ∀ p ∈ Ω, |μ p.1 p.2 - 1| ≤ M' * ‖σ p.1 p.2‖ ^ 2 := by
    obtain ⟨C, hC, h11⟩ := h7.exists_norm_le
    refine ⟨|M| * C ^ 2, fun p hp => ?_⟩
    have h12 : p.2 ∉ V := fun h => (hΩ ▸ hp).2 (hVV' h)
    refine ((hM p.1 p.2 h12).trans (mul_le_mul_of_nonneg_right (le_abs_self M)
      (sq_nonneg _))).trans ?_
    rw [mul_assoc, ← mul_pow]
    gcongr
    exact (h11 p hp).1
  obtain ⟨K, hK⟩ := h3 hr hr3 hV'N h4 (hΩ ▸ h5) h6 hret (hΩ ▸ hM') hfit h8
    (h10 hu0 hu (hN.mono (min_le_left _ _)) hv hv1 h.isSteady_length hm hμm h5 hM' hΩN h8)
  have hΩ' : simpleRegion T k m m' (S + l) r (1 / 2) \ {p | p.2 ∈ interior N.carrier} ⊆ Ω := by
    rw [hΩ]
    exact sdiff_subset_sdiff (simpleRegion_subset (by linarith) (by linarith) (by norm_num))
      fun p hp => hV'N (subset_closure hp)
  exact ⟨σ, P, B, d, K, foot, R, h4, h5.mono hΩ', h6, hret, h7.mono hΩ' le_rfl fun _ _ => rfl, h8,
    hQ, hK⟩

end SeibergWitten.VortexEnd
