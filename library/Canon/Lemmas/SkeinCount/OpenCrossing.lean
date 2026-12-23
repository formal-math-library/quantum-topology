/-
Crossings in an open part of a space of curves, and changes of time.
-/
import Canon.Geometry.SkeinCount.Crossing
import Canon.Lemmas.SkeinCount.Cylinder.DiscFamily

/-!
# Crossings in an open part of a space of curves

## Main results

* `SkeinsOnBranes.isTimeChange_affinePath`: straight paths change the time about zero.
* `SkeinsOnBranes.IsHyperbolicCrossing.of_isOpenEmbedding`,
  `SkeinsOnBranes.IsEllipticCrossing.of_isOpenEmbedding`,
  `SkeinsOnBranes.IsFramingChange.of_isOpenEmbedding`: a crossing in an open part of a space of
  curves is one in the space.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

open Cylinder in
/-- The straight path between parameters other than zero passes zero with a speed. -/
theorem isTimeChange_affinePath {a b t₀ : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : (affinePath a b).extend t₀ = 0) : IsTimeChange (affinePath a b).extend (Ioo 0 1) t₀ := by
  obtain ⟨ht, hab, -⟩ := eq_of_affinePath_eq_zero ha hb h
  have hg : EqOn (affinePath a b).extend (fun t => a + t * (b - a)) (Ioo 0 1) := fun t ht =>
    affinePath_extend ⟨ht.1.le, ht.2.le⟩
  refine ⟨isOpen_Ioo, ht, (affinePath a b).continuous_extend.continuousOn, ?_, h, ?_⟩
  · rcases hab.lt_or_gt with h' | h'
    · refine .inr fun t ht t' ht' htt => ?_
      rw [hg ht, hg ht']
      nlinarith
    · refine .inl fun t ht t' ht' htt => ?_
      rw [hg ht, hg ht']
      nlinarith
  · rw [(hg.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht)).deriv_eq]
    simpa using hab

/-- A change of time takes positive values near its time. -/
theorem IsTimeChange.frequently_pos {g : ℝ → ℝ} {T : Set ℝ} {t₀ : ℝ} (hg : IsTimeChange g T t₀) :
    ∃ᶠ t in 𝓝 t₀, 0 < g t := by
  obtain ⟨hT, ht, -, hm | hm, h0, -⟩ := hg
  · refine Frequently.filter_mono (Eventually.frequently (f := 𝓝[>] t₀) ?_) nhdsWithin_le_nhds
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hT.mem_nhds ht), self_mem_nhdsWithin] with t h h'
    exact h0 ▸ hm ht h h'
  · refine Frequently.filter_mono (Eventually.frequently (f := 𝓝[<] t₀) ?_) nhdsWithin_le_nhds
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hT.mem_nhds ht), self_mem_nhdsWithin] with t h h'
    exact h0 ▸ hm h ht h'

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily σ IM M}
  {P Ω Ω' R : Type*} [TopologicalSpace Ω] [TopologicalSpace Ω'] [Ring R] {time : P → ℝ}
  {curve : Ω' → NodalMap E X} {moduli : P → Set Ω} {w : P → Ω' → R} {i : Ω → Ω'}

/-- A standard degeneration in an open part of a space of curves is one in the space. -/
theorem IsStandardDegeneration.of_isOpenEmbedding (hi : IsOpenEmbedding i) {γ : ℝ → P} {t₀ : ℝ}
    {c₀ : Ω} {node : Sym2 (curve (i c₀)).carrier} {ι κ : Type} {D : Set ℂ}
    {f : ℝ → ι → ℂ → Fin 3 → ℂ} {D' : ℝ → Set ℂ} {h : ℝ → κ → ℂ → Fin 3 → ℂ}
    (hd : IsStandardDegeneration B time (curve ∘ i) moduli (fun l c => w l (i c)) γ t₀ c₀ node D f
      D' h) :
    IsStandardDegeneration B time curve (fun l => i '' moduli l) w γ t₀ (i c₀) node D f D' h := by
  obtain ⟨a, b, O, r, T, W, e, g, U, Φ, rfl, hb, hac, hbc, hO, hr, hg, hΦ, hU, hT⟩ := hd
  refine ⟨i ∘ a, i ∘ b, fun j => i '' O j, r, T, W, e, g, U, Φ, rfl, hb,
    hi.continuous.continuousAt.comp hac, hi.continuous.continuousAt.comp_continuousWithinAt hbc,
    fun j => hi.isOpenMap _ (hO j), hr, hg, hΦ, hU, fun t ht => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hT t ht
  refine ⟨?_, ?_, h3, h4, h5⟩
  · rw [← image_inter hi.injective, h1, image_singleton]
    rfl
  · rw [← image_inter hi.injective, h2]
    ext c
    constructor
    · rintro ⟨c, ⟨rfl, hc⟩, rfl⟩
      exact ⟨rfl, hc⟩
    · rintro ⟨rfl, hc⟩
      exact ⟨b t, ⟨rfl, hc⟩, rfl⟩

/-- A hyperbolic crossing in an open part of a space of curves is one in the space. -/
theorem IsHyperbolicCrossing.of_isOpenEmbedding (hi : IsOpenEmbedding i) {γ : ℝ → P} {t : ℝ} {c : Ω}
    (h : IsHyperbolicCrossing B time (curve ∘ i) moduli (fun l c => w l (i c)) γ t c)
    :
    IsHyperbolicCrossing B time curve (fun l => i '' moduli l) w γ t (i c) := by
  obtain ⟨h1, h2, h3, p, q, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨h1, h2, h3, p, q, h4, h5, h6, h7, h8, h9.of_isOpenEmbedding hi⟩

/-- An elliptic crossing in an open part of a space of curves is one in the space. -/
theorem IsEllipticCrossing.of_isOpenEmbedding (hi : IsOpenEmbedding i) {γ : ℝ → P} {t : ℝ} {c : Ω}
    (h : IsEllipticCrossing B time (curve ∘ i) moduli (fun l c => w l (i c)) γ t c) :
    IsEllipticCrossing B time curve (fun l => i '' moduli l) w γ t (i c) := by
  obtain ⟨h1, p, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h1, p, h2, h3, h4, h5, h6.of_isOpenEmbedding hi⟩

/-- A framing change in an open part of a space of curves is one in the space. -/
theorem IsFramingChange.of_isOpenEmbedding (hi : IsOpenEmbedding i) {γ : ℝ → P} {t : ℝ} {c : Ω}
    (h : IsFramingChange B time (curve ∘ i) moduli γ t c) :
    IsFramingChange B time curve (fun l => i '' moduli l) γ t (i c) := by
  obtain ⟨h1, p, h2, h3, h4, a, e, O, T, g, U, Φ, rfl, ha, hO, he, hg, hΦ, hU, hT⟩ := h
  refine ⟨h1, p, h2, h3, h4, i ∘ a, e, i '' O, T, g, U, Φ, rfl, hi.continuous.continuousAt.comp ha,
    hi.isOpenMap _ hO, he, hg, hΦ, hU, fun t ht => ⟨?_, (hT t ht).2⟩⟩
  rw [← image_inter hi.injective, (hT t ht).1, image_singleton]
  rfl

end SkeinsOnBranes
