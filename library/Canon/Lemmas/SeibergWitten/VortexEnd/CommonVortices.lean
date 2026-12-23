/-
Approximate solutions near two surfaces that have the same vacuum or the same vortices.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.PieceFields
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceStart
import Canon.Lemmas.SeibergWitten.VortexSurface.CarriedFields
import Canon.Lemmas.SeibergWitten.VortexSurface.FarVacuum

/-!
# Surfaces with common vortices

Approximate solutions of the Seiberg-Witten equations near two surfaces are close to each other, at
any two times, where the surfaces have the same vortices at rest, and away from the surfaces where
the vacuum is the same. The surfaces may belong to two manifolds, of which open sets are identified.

## Main definitions

* `SeibergWitten.VortexEnd.StillSet.HasVacuumAt`: the vacuum near a surface.
* `SeibergWitten.VortexEnd.StillSet.IsMultipleOn`: the vacuum is that of a given section.

## Main results

* `SeibergWitten.VortexEnd.StillSet.exists_norm_sub_harmonicForm_le`: approximate solutions are near
  the vacuum.
* `SeibergWitten.VortexEnd.StillSet.exists_eventually_norm_sub_le`: approximate solutions near two
  surfaces are close to each other.
* `SeibergWitten.VortexEnd.StillSet.IsMultipleOn.exists_eventually_norm_sub_le`: the same over a
  compact set where both surfaces have multiples of the same section.
-/

open Filter Manifold FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine SeibergWitten.VortexSurface Set Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {J ι : Type*}

/-- Near the point `p` the vacuum is `ψ`: that of the set where nothing moves, or else the multiple
of the section `σ` with the length `√μ`, where `σ` is at least `c`. -/
def StillSet.HasVacuumAt (N : StillSet he u J) (μ : ℝ → Y → ℝ) (σ : ℝ → Y → ℍ[ℝ]) (c : ℝ)
    (ψ : ℝ → Y → ℍ[ℝ]) (p : ℝ × Y) : Prop :=
  (p.2 ∈ N.core ∧ ∀ᶠ q : ℝ × Y in 𝓝 p, N.vacuum q.2 = ψ q.1 q.2) ∨
    p.2 ∉ interior N.carrier ∧ c ≤ ‖σ p.1 p.2‖ ∧
      ∀ᶠ q : ℝ × Y in 𝓝 p, (√(μ q.1 q.2) / ‖σ q.1 q.2‖) • σ q.1 q.2 = ψ q.1 q.2

theorem StillSet.HasVacuumAt.mono {N : StillSet he u J} {μ : ℝ → Y → ℝ} {σ : ℝ → Y → ℍ[ℝ]}
    {c c' : ℝ} {ψ : ℝ → Y → ℍ[ℝ]} {p : ℝ × Y} (h : N.HasVacuumAt μ σ c ψ p) (hc : c' ≤ c) :
    N.HasVacuumAt μ σ c' ψ p :=
  h.imp_right fun h => ⟨h.1, hc.trans h.2.1, h.2.2⟩

/-- **Away from a surface and from the zeros of the field**, approximate solutions near the surface
are near the vacuum. -/
theorem StillSet.exists_norm_sub_harmonicForm_le [CompactSpace Y] (N : StillSet he u J)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {κ : ℝ} (hκ : 0 < κ) {f : ℂ → ℝ}
    (hf : IsProfile κ f) {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ} (hv : IsSteady e v)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hμ : IsSteady e μ) {m₀ : ℝ} (hm₀ : 0 < m₀)
    (hμm : ∀ t y, m₀ ≤ μ t y) {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]}
    (hσ : IsNormalSection he u v Ω σ P B) {c : ℝ} (hc : 0 < c) : ∃ C ρ₀ : ℝ,
    ∀ {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ} {ρ δ ε ε' S l r K : ℝ}
      {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {A φ : ℝ → Y → ℍ[ℝ]},
      ρ₀ ≤ ρ → IsSurfaceStart N v μ T k m m' ν κ ρ S l r δ ε ε' K f σ P B a a' A φ →
      ∀ {ψ : ℝ → Y → ℍ[ℝ]} {p : ℝ × Y}, p ∈ simpleRegion T k m m' (S + l) r (1 / 2) →
        N.HasVacuumAt μ σ c ψ p → ‖A p.1 p.2 - harmonicForm he u ψ p.1 p.2‖ ≤ δ + C / ρ ∧
          ‖φ p.1 p.2 - (ρ * √(2 * κ)) • ψ p.1 p.2‖ ≤ δ + C / ρ := by
  obtain ⟨C, ρ₀, h1⟩ := hσ.exists_norm_sub_harmonicForm_le hn hn1 hκ hv hv1 hμ hm₀ hμm hf hc
  refine ⟨max 0 C, max 0 ρ₀, ?_⟩
  intro T k m m' ν ρ δ ε ε' S l r K a a' A φ hρ hA ψ p hp h
  obtain ⟨hρ0, hρ⟩ := max_le_iff.1 hρ
  have hC0 : 0 ≤ max 0 C / ρ := div_nonneg (le_max_left _ _) hρ0
  obtain ⟨h2, h3⟩ | ⟨h3, h4, h5⟩ := h
  · rw [← h3.self_of_nhds, ← harmonicForm_congr (ψ := fun _ => N.vacuum) h3]
    exact (hA.norm_sub_vacuum_le p.1 p.2 h2).imp (·.trans (by linarith)) (·.trans (by linarith))
  · have hC : C / ρ ≤ max 0 C / ρ := div_le_div_of_nonneg_right (le_max_right _ _) hρ0
    have h6 := h1 ρ hρ p.1 p.2 h4
    have h7 := hA.norm_sub_le p hp h3
    rw [← h5.self_of_nhds,
      ← harmonicForm_congr (ψ := fun s z => (√(μ s z) / ‖σ s z‖) • σ s z) h5]
    have h8 {a b c : ℍ[ℝ]} (h : ‖a - b‖ ≤ δ) (h' : ‖b - c‖ ≤ C / ρ) :
        ‖a - c‖ ≤ δ + max 0 C / ρ := by
      have h9 := norm_add_le_of_le h h'
      rw [sub_add_sub_cancel] at h9
      linarith
    exact ⟨h8 h7.1 h6.1, h8 h7.2 h6.2⟩

/-- Over the set `X` the vacuum near a surface is that of the section `a`, with the length `m` of
the field: on the core, and elsewhere the section `σ` is a positive multiple of `a`. -/
structure StillSet.IsMultipleOn (N : StillSet he u J) (μ : ℝ → Y → ℝ) (σ : ℝ → Y → ℍ[ℝ])
    (X : Set Y) (m : Y → ℝ) (a : Y → ℍ[ℝ]) : Prop where
  vacuum_eq (y : Y) (hy : y ∈ X) (hc : y ∈ N.core) :
    ∀ᶠ z in 𝓝 y, N.vacuum z = (√(m z) / ‖a z‖) • a z
  exists_smul_eq : ∃ c : ℝ, 0 < c ∧ ∀ y ∈ X, y ∉ interior N.carrier → y ∉ N.core →
    ∀ᶠ z in 𝓝 y, ∀ t, μ t z = m z ∧ ∃ r ≥ c, σ t z = r • a z

/-- Off the zeros of the section `a` there is a common vacuum. -/
theorem StillSet.IsMultipleOn.exists_hasVacuumAt {N : StillSet he u J} {μ : ℝ → Y → ℝ}
    {σ : ℝ → Y → ℍ[ℝ]} {X : Set Y} {m : Y → ℝ} {a : Y → ℍ[ℝ]} (h : N.IsMultipleOn μ σ X m a)
    {δ : ℝ} (hδ : 0 < δ) : ∃ c > 0, ∀ t, ∀ y ∈ X, y ∉ interior N.carrier \ N.core → δ ≤ ‖a y‖ →
      N.HasVacuumAt μ σ c (fun _ z => (√(m z) / ‖a z‖) • a z) (t, y) := by
  obtain ⟨c, hc, h1⟩ := h.exists_smul_eq
  refine ⟨c * δ, mul_pos hc hδ, fun t y hy hV ha => ?_⟩
  by_cases hyc : y ∈ N.core
  · exact .inl ⟨hyc, (continuous_snd.tendsto (t, y)).eventually (h.vacuum_eq y hy hyc)⟩
  · have h2 := h1 y hy (fun h2 => hV ⟨h2, hyc⟩) hyc
    refine .inr ⟨fun h2 => hV ⟨h2, hyc⟩, ?_, ?_⟩
    · obtain ⟨-, r, hr, h3⟩ := h2.self_of_nhds t
      rw [h3, norm_smul, Real.norm_of_nonneg (hc.le.trans hr)]
      exact mul_le_mul hr ha hδ.le (hc.le.trans hr)
    · filter_upwards [(continuous_snd.tendsto (t, y)).eventually h2] with q hq
      obtain ⟨h3, r, hr, h4⟩ := hq q.1
      have h5 : 0 < r := hc.trans_le hr
      rw [h3, h4, norm_smul, Real.norm_of_nonneg h5.le, smul_smul, div_mul_eq_mul_div,
        mul_comm _ r, mul_div_mul_left _ _ h5.ne']

section Surfaces

variable {Y' : Type*} [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y']
  [IsManifold (𝓡 3) ∞ Y'] [CompactSpace Y] [CompactSpace Y']
  {e' : Fin 3 → (y : Y') → TangentSpace (𝓡 3) y}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
  {u' : (y : Y') → TangentSpace (𝓡 3) y} {J' : Type*} {N : StillSet he u J}
  {N' : StillSet he' u' J'} {j : OpenPartialHomeomorph Y' Y} (hj : IsFrameIdentification e' e j)
  (hdir : ∀ y ∈ j.source, direction he' u' y = direction he u (j y))
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hu' : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u' x⟩ : TangentBundle (𝓡 3) Y'))) (hu0' : ∀ x, u' x ≠ 0)
  {κ : ℝ} (hκ : 0 < κ) {f : ℂ → ℝ} (hf : IsProfile κ f)
  {ι ι' : Type*} {v : ℝ → Y → Fin 3 → ℝ} {v' : ℝ → Y' → Fin 3 → ℝ} {μ : ℝ → Y → ℝ}
  {μ' : ℝ → Y' → ℝ} {T : ι → LinearTube e} {T' : ι' → LinearTube e'} {k m₁ m₂ : ι → ℕ}
  {k' m₁' m₂' : ι' → ℕ} {ν : ι → ℝ} {ν' : ι' → ℝ} {V : Set Y} {V' : Set Y'} {Z : Set (ℝ × Y)}
  {Z' : Set (ℝ × Y')} {a₁ : (i : ι) → Fin (m₁ i) → ℂ → ℂ} {a₂ : (i : ι) → Fin (m₂ i) → ℂ → ℂ}
  {a₁' : (i : ι') → Fin (m₁' i) → ℂ → ℂ} {a₂' : (i : ι') → Fin (m₂' i) → ℂ → ℂ}
  {Ω : Set (ℝ × Y)} {Ω' : Set (ℝ × Y')} {σ₀ σ P B : ℝ → Y → ℍ[ℝ]} {σ₀' σ' P' B' : ℝ → Y' → ℍ[ℝ]}
  (hS : N.HasSurface v μ T k m₁ m₂ ν V Z a₁ a₂ σ₀)
  (hS' : N'.HasSurface v' μ' T' k' m₁' m₂' ν' V' Z' a₁' a₂' σ₀')
  (hσ : IsNormalSection he u v Ω σ P B) (hσ' : IsNormalSection he' u' v' Ω' σ' P' B')
  {ε ε' ε₁ ε₁' S l r K S' l' r' K' C₁ C₂ : ℝ} {A φ : ℝ → ℝ → Y → ℍ[ℝ]} {A' φ' : ℝ → ℝ → Y' → ℍ[ℝ]}
  (hA : ∀ᶠ ρ in atTop, IsSurfaceStart N v μ T k m₁ m₂ ν κ ρ S l r (C₁ / ρ) ε ε₁ K f σ P B a₁ a₂
    (A ρ) (φ ρ))
  (hA' : ∀ᶠ ρ in atTop, IsSurfaceStart N' v' μ' T' k' m₁' m₂' ν' κ ρ S' l' r' (C₂ / ρ) ε' ε₁' K' f
    σ' P' B' a₁' a₂' (A' ρ) (φ' ρ))
include hj hdir hu hu0 hu' hu0' hκ hf hS hS' hσ hσ' hA hA'

/-- **Approximate solutions near two surfaces** are close to each other, at any two times, where
the frames are identified and the vortices or the vacua are the same and at rest. -/
theorem StillSet.exists_eventually_norm_sub_le {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, ∀ᶠ ρ in atTop, ∀ t t', ∀ y ∈ j.source,
      (t, j y) ∈ simpleRegion T k m₁ m₂ (S + l) r (1 / 2) →
      (t', y) ∈ simpleRegion T' k' m₁' m₂' (S' + l') r' (1 / 2) →
      (j y ∉ interior N.carrier ∧ y ∉ interior N'.carrier ∧ ∀ᶠ z in 𝓝 y, ∀ s s',
        v' s' z = v s (j z) ∧ μ' s' z = μ s (j z) ∧ σ' s' z = σ s (j z) ∧
          P' s' z = P s (j z) ∧ B' s' z = B s (j z)) ∨
        (∃ ψ : Y → ℍ[ℝ], N.HasVacuumAt μ σ c (fun _ => ψ) (t, j y) ∧
          N'.HasVacuumAt μ' σ' c (fun _ z => ψ (j z)) (t', y)) →
      ‖A' ρ t' y - A ρ t (j y)‖ ≤ C / ρ ∧ ‖φ' ρ t' y - φ ρ t (j y)‖ ≤ C / ρ := by
  obtain ⟨m, hm, hμm⟩ := hS.exists_pos
  obtain ⟨m', hm', hμm'⟩ := hS'.exists_pos
  obtain ⟨C, ρ₀, h1⟩ := N.exists_norm_sub_harmonicForm_le (ι := ι) (contMDiff_direction he u hu hu0)
    (fun y => dotProduct_direction_self he u (hu0 y)) hκ hf hS.isSteady_field hS.dotProduct_self
    hS.isSteady_length hm hμm hσ hc
  obtain ⟨C', ρ₀', h1'⟩ := N'.exists_norm_sub_harmonicForm_le (ι := ι')
    (contMDiff_direction he' u' hu' hu0') (fun y => dotProduct_direction_self he' u' (hu0' y)) hκ hf
    hS'.isSteady_field hS'.dotProduct_self hS'.isSteady_length hm' hμm' hσ' hc
  refine ⟨C₁ + C₂ + |C| + |C'|, ?_⟩
  filter_upwards [hA, hA', eventually_ge_atTop (max 0 (max ρ₀ ρ₀'))]
    with ρ h2 h3 hρ t t' y hy hp hp' h
  obtain ⟨hρ0, hρ₁, hρ₂⟩ : 0 ≤ ρ ∧ ρ₀ ≤ ρ ∧ ρ₀' ≤ ρ := by simpa using hρ
  have hC : C / ρ ≤ |C| / ρ := div_le_div_of_nonneg_right (le_abs_self C) hρ0
  have hC' : C' / ρ ≤ |C'| / ρ := div_le_div_of_nonneg_right (le_abs_self C') hρ0
  have hC0 : 0 ≤ |C| / ρ := by positivity
  have hC0' : 0 ≤ |C'| / ρ := by positivity
  simp only [add_div]
  have hadd {a b c : ℍ[ℝ]} {x y : ℝ} (ha : ‖a - c‖ ≤ x) (hb : ‖b - c‖ ≤ y) : ‖b - a‖ ≤ x + y := by
    have h4 := norm_sub_le_of_le hb ha
    rw [sub_sub_sub_cancel_right] at h4
    linarith
  obtain ⟨h4, h5, h6⟩ | ⟨ψ, h4, h5⟩ := h
  · obtain ⟨h7, h8, h9, h10, h11⟩ := h6.self_of_nhds t t'
    obtain ⟨h12, h13⟩ := h2.norm_sub_le (t, j y) hp h4
    obtain ⟨h14, h15⟩ := h3.norm_sub_le (t', y) hp' h5
    rw [vortexForm_eq_of_isFrameIdentification hj hy hdir (h6.mono fun z hz s s' => (hz s s').2.2.1)
      h7 h10 f ρ, strengthForm_eq_of_isFrameIdentification hj hy h7
        (h6.mono fun z hz s s' => (hz s s').2.1)] at h14
    simp only [h8, vortexSpinor, h9, h11] at h15
    exact ⟨(hadd h12 h14).trans (by linarith), (hadd h13 h15).trans (by linarith)⟩
  · obtain ⟨h6, h7⟩ := h1 hρ₁ h2 hp h4
    obtain ⟨h8, h9⟩ := h1' hρ₂ h3 hp' h5
    rw [harmonicForm_eq_of_isFrameIdentification hj hy hdir (σ := fun _ => ψ) (t := t)
      (.of_forall fun _ _ _ => rfl)] at h8
    exact ⟨(hadd h6 h8).trans (by linarith), (hadd h7 h9).trans (by linarith)⟩

/-- **Approximate solutions near two surfaces** are close to each other, at any two times, over a
compact set where the sections are positive multiples of the same section `a`, if the vortices near
its zeros are the same and at rest. -/
theorem StillSet.IsMultipleOn.exists_eventually_norm_sub_le [T2Space Y] [T2Space Y'] {X : Set Y}
    (hX : IsCompact X) (hXj : X ⊆ j.target) {m : Y → ℝ} {a : Y → ℍ[ℝ]} (ha : ContinuousOn a X)
    (h : N.IsMultipleOn μ σ X m a)
    (h' : N'.IsMultipleOn μ' σ' (j.symm '' X) (fun z => m (j z)) fun z => a (j z))
    (h0 : ∀ y ∈ j.symm '' X, a (j y) = 0 → j y ∉ interior N.carrier → y ∉ interior N'.carrier →
      ∀ᶠ z in 𝓝 y, ∀ t t', v' t' z = v t (j z) ∧ μ' t' z = μ t (j z) ∧ σ' t' z = σ t (j z) ∧
        P' t' z = P t (j z) ∧ B' t' z = B t (j z))
    (hT : ∀ t, ∀ y ∈ X, (t, y) ∈ simpleRegion T k m₁ m₂ (S + l) r (1 / 2))
    (hT' : ∀ t, ∀ y ∈ j.symm '' X, (t, y) ∈ simpleRegion T' k' m₁' m₂' (S' + l') r' (1 / 2)) :
    ∃ C : ℝ, ∀ᶠ ρ in atTop, ∀ t t', ∀ y ∈ j.symm '' X, j y ∉ interior N.carrier \ N.core →
      y ∉ interior N'.carrier \ N'.core →
        ‖A' ρ t' y - A ρ t (j y)‖ ≤ C / ρ ∧ ‖φ' ρ t' y - φ ρ t (j y)‖ ≤ C / ρ := by
  -- the places of the planes, and the places where the vortices are the same
  let E := interior N.carrier \ N.core
  let E' := interior N'.carrier \ N'.core
  have hE : IsOpen E := isOpen_interior.sdiff N.isCompact_core.isClosed
  have hE' : IsOpen E' := isOpen_interior.sdiff N'.isCompact_core.isClosed
  let W := {y | y ∈ j.source ∧ ∀ᶠ z in 𝓝 y, ∀ t t', v' t' z = v t (j z) ∧ μ' t' z = μ t (j z) ∧
    σ' t' z = σ t (j z) ∧ P' t' z = P t (j z) ∧ B' t' z = B t (j z)} \ N'.core
  have hW : IsOpen W := (j.open_source.inter isOpen_setOfPred_eventually_nhds).sdiff
    N'.isCompact_core.isClosed
  have hsymm := j.continuousOn_symm.mono hXj
  let S := (X ∩ j.symm ⁻¹' E'ᶜ) \ E
  have hSc : IsCompact S := (hX.of_isClosed_subset
    (hsymm.preimage_isClosed_of_isClosed hX.isClosed hE'.isClosed_compl) inter_subset_left).diff hE
  have hWj : IsOpen (j '' W \ N.core) :=
    (j.isOpen_image_of_subset_source hW fun y hy => hy.1.1).sdiff N.isCompact_core.isClosed
  have hcore (y : Y) (hy : y ∈ X) (h1 : a y = 0) : y ∉ N.core := fun h2 => by
    have h3 := (N.eventually_vacuum.self_of_nhdsSet y h2).2.2.1
    rw [(h.vacuum_eq y hy h2).self_of_nhds, h1, smul_zero] at h3
    exact h3 rfl
  have hcore' (y : Y') (hy : y ∈ j.symm '' X) (h1 : a (j y) = 0) : y ∉ N'.core := fun h2 => by
    have h3 := (N'.eventually_vacuum.self_of_nhdsSet y h2).2.2.1
    rw [(h'.vacuum_eq y hy h2).self_of_nhds, h1, smul_zero] at h3
    exact h3 rfl
  -- elsewhere the section is not small
  obtain ⟨δ, hδ, h1⟩ := (hSc.diff hWj).exists_forall_le'
    (ha.mono fun y hy => hy.1.1.1).norm (a := 0) fun x hx => norm_pos_iff.2 fun hx0 => hx.2 <| by
      obtain ⟨⟨⟨hxX, hxE'⟩, hxE⟩, -⟩ := hx
      have h1 := j.right_inv (hXj hxX)
      have h2 := hcore x hxX hx0
      have h3 := hcore' (j.symm x) ⟨x, hxX, rfl⟩ (by rwa [h1])
      refine ⟨⟨j.symm x, ⟨⟨j.map_target (hXj hxX), h0 _ ⟨x, hxX, rfl⟩ (by rwa [h1]) ?_ ?_⟩, h3⟩,
        h1⟩, h2⟩
      · rw [h1]
        exact fun h4 => hxE ⟨h4, h2⟩
      · exact fun h4 => hxE' ⟨h4, h3⟩
  obtain ⟨c, hc, h2⟩ := h.exists_hasVacuumAt hδ
  obtain ⟨c', hc', h3⟩ := h'.exists_hasVacuumAt hδ
  obtain ⟨C, h4⟩ := StillSet.exists_eventually_norm_sub_le hj hdir hu hu0 hu' hu0' hκ hf hS hS' hσ
    hσ' hA hA' (lt_min hc hc')
  refine ⟨C, h4.mono fun ρ h4 t t' y hy hyE hyE' => ?_⟩
  obtain ⟨x, hx, rfl⟩ := hy
  have h5 := j.right_inv (hXj hx)
  refine h4 t t' _ (j.map_target (hXj hx)) (by rw [h5]; exact hT t x hx) (hT' t' _ ⟨x, hx, rfl⟩) ?_
  by_cases hxW : x ∈ j '' W \ N.core
  · obtain ⟨⟨y, ⟨⟨hy, h6⟩, hyc⟩, rfl⟩, hxc⟩ := hxW
    rw [j.left_inv hy] at hyE' ⊢
    exact .inl ⟨fun h7 => hyE ⟨by rwa [j.left_inv hy], by rwa [j.left_inv hy]⟩,
      fun h7 => hyE' ⟨h7, hyc⟩, h6⟩
  · have h6 := h1 x ⟨⟨⟨hx, hyE'⟩, by rwa [h5] at hyE⟩, hxW⟩
    refine .inr ⟨_, (h2 t (j (j.symm x)) (by rwa [h5]) hyE (by rwa [h5])).mono (min_le_left _ _),
      (h3 t' _ ⟨x, hx, rfl⟩ hyE' (by rwa [h5])).mono (min_le_right _ _)⟩

end Surfaces

end SeibergWitten.VortexEnd
