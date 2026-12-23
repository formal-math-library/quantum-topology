/-
The connected sum by maps from the summands.
-/
import Canon.Lemmas.Manifold.Orientation.InverseOn
import Canon.Manifold3.ConnectedSum

/-!
# The connected sum by maps from the summands

`Manifold3.IsConnectedSum` compares a sum `P` with its two summands by maps out of open subsets
of `P`. Turned round, these are maps of the summands into `P`, which embed each summand outside the
centre of its ball; at the centre they take any value, so they exist only if `P` has a point. This
is so in every positive dimension.

## Main results

* `Manifold3.isConnectedSum_of_mapsInto`: maps of the summands into `P` make it a connected sum.
* `Manifold3.IsConnectedSum.exists_mapsInto`: a connected sum that is not empty has such maps.
* `Manifold3.isConnectedSum_iff_mapsInto`: in positive dimension the two say the same.
-/

open scoped Manifold ContDiff
open Module Manifold Set

namespace Manifold3

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {oM : Manifold.Orientation I M} {oN : Manifold.Orientation I N}
  {oP : Manifold.Orientation I P}

/-- `P` is a connected sum of `M` and `N` if these are mapped into `P`, each embedded outside the
centre of its ball, so that they cover `P` and meet in the punctured balls, one the inversion of the
other. -/
theorem isConnectedSum_of_mapsInto {i₁ : E → M} {i₂ : E → N} {j₁ : M → P} {j₂ : N → P}
    (hi₁ : IsLocalDiffeomorph 𝓘(ℝ, E) I ∞ i₁) (hi₁' : Function.Injective i₁)
    (hi₂ : IsLocalDiffeomorph 𝓘(ℝ, E) I ∞ i₂) (hi₂' : Function.Injective i₂)
    (hE : ∃ oE : _root_.Orientation ℝ E (Fin (finrank ℝ E)),
      (Manifold.Orientation.ofModel 𝓘(ℝ, E) oE).Preserves oM i₁ ∧
        (Manifold.Orientation.ofModel 𝓘(ℝ, E) oE).Reverses oN i₂)
    (hj₁ : IsLocalDiffeomorphOn I I ∞ j₁ {i₁ 0}ᶜ) (hj₁' : InjOn j₁ {i₁ 0}ᶜ)
    (hj₂ : IsLocalDiffeomorphOn I I ∞ j₂ {i₂ 0}ᶜ) (hj₂' : InjOn j₂ {i₂ 0}ᶜ)
    (ho₁ : ∀ x, x ≠ i₁ 0 → oM.PreservesAt oP j₁ x) (ho₂ : ∀ y, y ≠ i₂ 0 → oN.PreservesAt oP j₂ y)
    (hcover : j₁ '' {i₁ 0}ᶜ ∪ j₂ '' {i₂ 0}ᶜ = univ)
    (hinter : j₁ '' {i₁ 0}ᶜ ∩ j₂ '' {i₂ 0}ᶜ = j₁ '' (i₁ '' {0}ᶜ))
    (hinv : ∀ x : E, x ≠ 0 → j₁ (i₁ x) = j₂ (i₂ (EuclideanGeometry.inversion 0 1 x))) :
    IsConnectedSum oM oN oP := by
  have : T1Space M := I.t1Space M
  have : T1Space N := I.t1Space N
  have : Nonempty M := ⟨i₁ 0⟩
  have : Nonempty N := ⟨i₂ 0⟩
  have hne : ∀ x : E, x ≠ 0 → EuclideanGeometry.inversion 0 1 x ≠ 0 := fun x hx => by
    simpa [EuclideanGeometry.inversion_eq_center'] using hx
  have hc₁ : ∀ x : E, x ≠ 0 → i₁ x ≠ i₁ 0 := fun x hx h => hx (hi₁' h)
  have hc₂ : ∀ x : E, x ≠ 0 → i₂ x ≠ i₂ 0 := fun x hx h => hx (hi₂' h)
  obtain ⟨k₁, a1, a2, a3, a4, -⟩ := Orientation.exists_inverse_of_bijOn isOpen_compl_singleton hj₁
    hj₁'.bijOn_image ho₁
  obtain ⟨k₂, b1, b2, b3, b4, -⟩ := Orientation.exists_inverse_of_bijOn isOpen_compl_singleton hj₂
    hj₂'.bijOn_image ho₂
  refine ⟨i₁, i₂, j₁ '' {i₁ 0}ᶜ, j₂ '' {i₂ 0}ᶜ, k₁, k₂, hi₁, hi₁', hi₂, hi₂', hE, ?_, a1, a2, ?_,
    b1, b2, a3, b3, hcover, ?_, ?_⟩
  · exact isOpen_iff_mem_nhds.2 fun _ ⟨x, hx, hp⟩ => hp ▸ (hj₁.isLocalHomeomorphOn.map_nhds_eq hx) ▸
      Filter.image_mem_map (isOpen_compl_singleton.mem_nhds hx)
  · exact isOpen_iff_mem_nhds.2 fun _ ⟨x, hx, hp⟩ => hp ▸ (hj₂.isLocalHomeomorphOn.map_nhds_eq hx) ▸
      Filter.image_mem_map (isOpen_compl_singleton.mem_nhds hx)
  · rw [hinter]
    ext m
    constructor
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      exact ⟨x, hx, (a4 _ (hc₁ x hx)).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, a4 _ (hc₁ x hx)⟩
  · rintro p hp x hx
    obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hinter ▸ hp
    rw [a4 _ (hc₁ y hy)] at hx
    rw [← hi₁' hx, hinv y hy, b4 _ (hc₂ _ (hne y hy))]

/-- Unless it is empty, a connected sum receives maps from its two summands, which embed them
outside the centres of the two balls. -/
theorem IsConnectedSum.exists_mapsInto [Nonempty P] (h : IsConnectedSum oM oN oP) :
    ∃ (i₁ : E → M) (i₂ : E → N) (j₁ : M → P) (j₂ : N → P),
      IsLocalDiffeomorph 𝓘(ℝ, E) I ∞ i₁ ∧ Function.Injective i₁ ∧
      IsLocalDiffeomorph 𝓘(ℝ, E) I ∞ i₂ ∧ Function.Injective i₂ ∧
      (∃ oE : _root_.Orientation ℝ E (Fin (finrank ℝ E)),
        (Manifold.Orientation.ofModel 𝓘(ℝ, E) oE).Preserves oM i₁ ∧
          (Manifold.Orientation.ofModel 𝓘(ℝ, E) oE).Reverses oN i₂) ∧
      IsLocalDiffeomorphOn I I ∞ j₁ {i₁ 0}ᶜ ∧ InjOn j₁ {i₁ 0}ᶜ ∧
      IsLocalDiffeomorphOn I I ∞ j₂ {i₂ 0}ᶜ ∧ InjOn j₂ {i₂ 0}ᶜ ∧
      (∀ x, x ≠ i₁ 0 → oM.PreservesAt oP j₁ x) ∧ (∀ y, y ≠ i₂ 0 → oN.PreservesAt oP j₂ y) ∧
      j₁ '' {i₁ 0}ᶜ ∪ j₂ '' {i₂ 0}ᶜ = univ ∧
      j₁ '' {i₁ 0}ᶜ ∩ j₂ '' {i₂ 0}ᶜ = j₁ '' (i₁ '' {0}ᶜ) ∧
      ∀ x : E, x ≠ 0 → j₁ (i₁ x) = j₂ (i₂ (EuclideanGeometry.inversion 0 1 x)) := by
  obtain ⟨i₁, i₂, U₁, U₂, k₁, k₂, h1, h2, h3, h4, h5, hU₁, a1, a2, hU₂, b1, b2, a3, b3, hcover,
    hinter, hinv⟩ := h
  obtain ⟨j₁, c1, c2, c3, c4, -⟩ := Orientation.exists_inverse_of_bijOn hU₁ a1 a2 a3
  obtain ⟨j₂, d1, d2, d3, d4, -⟩ := Orientation.exists_inverse_of_bijOn hU₂ b1 b2 b3
  refine ⟨i₁, i₂, j₁, j₂, h1, h2, h3, h4, h5, c1, c2.injOn, d1, d2.injOn, c3, d3, ?_, ?_, ?_⟩
  · rw [c2.image_eq, d2.image_eq, hcover]
  · rw [c2.image_eq, d2.image_eq, ← hinter, image_image]
    ext p
    constructor
    · exact fun hp => ⟨p, hp, c4 p hp.1⟩
    · rintro ⟨p', hp', rfl⟩
      show j₁ (k₁ p') ∈ U₁ ∩ U₂
      rwa [c4 p' hp'.1]
  · intro x hx
    obtain ⟨p, hp, hpx⟩ : i₁ x ∈ k₁ '' (U₁ ∩ U₂) := hinter ▸ ⟨x, hx, rfl⟩
    rw [← hpx, c4 p hp.1, ← hinv p hp x hpx, d4 p hp.2]

/-- A connected sum of positive dimension is not empty: it contains the punctured balls. -/
theorem IsConnectedSum.nonempty [Nontrivial E] (h : IsConnectedSum oM oN oP) : Nonempty P := by
  obtain ⟨i₁, _, U₁, U₂, k₁, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hinter, _⟩ := h
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  obtain ⟨p, -, -⟩ : i₁ x ∈ k₁ '' (U₁ ∩ U₂) := hinter ▸ ⟨x, hx, rfl⟩
  exact ⟨p⟩

/-- In positive dimension `P` is a connected sum of `M` and `N` exactly if these are mapped into
`P`, each embedded outside the centre of its ball, so that they cover `P` and meet in the punctured
balls, one the inversion of the other. -/
theorem isConnectedSum_iff_mapsInto [Nontrivial E] : IsConnectedSum oM oN oP ↔
    ∃ (i₁ : E → M) (i₂ : E → N) (j₁ : M → P) (j₂ : N → P),
      IsLocalDiffeomorph 𝓘(ℝ, E) I ∞ i₁ ∧ Function.Injective i₁ ∧
      IsLocalDiffeomorph 𝓘(ℝ, E) I ∞ i₂ ∧ Function.Injective i₂ ∧
      (∃ oE : _root_.Orientation ℝ E (Fin (finrank ℝ E)),
        (Manifold.Orientation.ofModel 𝓘(ℝ, E) oE).Preserves oM i₁ ∧
          (Manifold.Orientation.ofModel 𝓘(ℝ, E) oE).Reverses oN i₂) ∧
      IsLocalDiffeomorphOn I I ∞ j₁ {i₁ 0}ᶜ ∧ InjOn j₁ {i₁ 0}ᶜ ∧
      IsLocalDiffeomorphOn I I ∞ j₂ {i₂ 0}ᶜ ∧ InjOn j₂ {i₂ 0}ᶜ ∧
      (∀ x, x ≠ i₁ 0 → oM.PreservesAt oP j₁ x) ∧ (∀ y, y ≠ i₂ 0 → oN.PreservesAt oP j₂ y) ∧
      j₁ '' {i₁ 0}ᶜ ∪ j₂ '' {i₂ 0}ᶜ = univ ∧
      j₁ '' {i₁ 0}ᶜ ∩ j₂ '' {i₂ 0}ᶜ = j₁ '' (i₁ '' {0}ᶜ) ∧
      ∀ x : E, x ≠ 0 → j₁ (i₁ x) = j₂ (i₂ (EuclideanGeometry.inversion 0 1 x)) := by
  constructor
  · intro h
    have := h.nonempty
    exact h.exists_mapsInto
  · rintro ⟨i₁, i₂, j₁, j₂, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
    exact isConnectedSum_of_mapsInto h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14

end Manifold3
