/-
Variations near the ends of the strip along a surface.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.CutoffSum
import Canon.Lemmas.SeibergWitten.VortexEnd.InvertibleEstimate
import Canon.Lemmas.SeibergWitten.VortexSurface.EdgeRays
import Canon.Lemmas.SeibergWitten.VortexSurface.EndBound
import Canon.Lemmas.SeibergWitten.VortexSurface.SheetEnds

/-!
# Variations near the ends of the strip along a surface

The wide strip of a surface ends near zeros of the still field. There approximate solutions are
near the explicit ones, and variations are bounded by the linearised equations, up to their size
where the functions fall that cut off the zeros. At these places the curve runs along rays, and
variations are seen by functions on the strip.

## Main result

* `SeibergWitten.VortexEnd.StillSet.HasSurface.exists_hasEndBound`
-/

open FloerAnalysis Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.DiscSurface
open SeibergWitten.LargeField SeibergWitten.VortexLine SeibergWitten.VortexSurface Set
open scoped ContDiff Matrix Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexEnd

/-- Functions near different zeros have disjoint supports, and their sum has values in `[0, 1]`. -/
theorem StillSet.sum_mem_Icc {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {J : Type*} [Fintype J] (N : StillSet he u J)
    {f : J → Y → ℝ} (hf : ∀ j y, f j y ∈ Icc (0 : ℝ) 1)
    (hs : ∀ j, tsupport (f j) ⊆ (N.chart j).toFun '' (N.chart j).source) (y : Y) :
    ∑ j, f j y ∈ Icc (0 : ℝ) 1 := by
  refine ⟨Finset.sum_nonneg fun j _ => (hf j y).1, ?_⟩
  by_cases h0 : ∃ i, f i y ≠ 0
  · obtain ⟨i, hi⟩ := h0
    rw [Fintype.sum_eq_single i fun j hj => not_not.1 fun h1 => (N.disjoint hj).le_bot
      ⟨hs j (subset_tsupport _ h1), hs i (subset_tsupport _ hi)⟩]
    exact (hf i y).2
  · push Not at h0
    simp [h0]

section Main

universe w

variable {Y : Type w} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y]

/-- **Variations near the ends of the strip along a surface.** The function `ψ j` is one where the
function `χ j`, which cuts off the zero number `j`, falls. -/
theorem StillSet.HasSurface.exists_hasEndBound (J : Type) [Fintype J] (g : ℕ) {κ Λ : ℝ}
    (hκ : 0 < κ) (hΛ : 0 < Λ) : ∃ ε₁ η₁ : ℝ, 0 < ε₁ ∧ 0 < η₁ ∧ ∀ K > 0, ∃ C₀ : ℝ, 0 ≤ C₀ ∧
    ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y} {ι : Type} [Finite ι]
      {N : StillSet he u J} {χ ψ : J → Y → ℝ} {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ}
      {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ} {V : Set Y} {Z : Set (ℝ × Y)}
      {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {σ₀ : ℝ → Y → ℍ[ℝ]}
      {f : ℂ → ℝ} {κ' A r₁ r ℓ ℓ' α β h K₂ S L ε₂ ε M k₀ : ℝ} {p p' p₁ q q' : Fin g → Bool → ℝ}
      {n : ℕ} {X : WideCurve Y g} {Q : EdgeSheets Y g} {π₀ : ℝ × Y → ℂ}
      {L₀ L₀' : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]} {S₁ : Set Y} {θ : Y → ℝ}
      {Z₀ : Set (ℝ × Y)} {G : Fin n → ℝ → ℝ → Y → SpinorPair}
      {Start : ℝ → ℝ → (ℝ → Y → ℍ[ℝ]) → (ℝ → Y → ℍ[ℝ]) → Prop},
      -- the surface, and the functions that cut off the zeros
      N.HasSurface v μ T k m m' ν V Z a a' σ₀ → N.AreCutoffs η₁ χ → IsProfile κ f →
      (∀ j, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (ψ j) ∧ (∀ y, ψ j y ∈ Icc 0 1) ∧
        tsupport (ψ j) ⊆ (N.chart j).toFun '' (N.chart j).source ∧
        ∃ c > 0, ∀ p ∈ (N.chart j).region, (N.chart j).toFun p ∈ tsupport (χ j) →
          |(N.chart j).length p.1| ≤ r * ‖(N.chart j).rate‖ ∧
            (‖p.2‖ < c → 0 < (N.chart j).length p.1 → ∀ i, |frameDeriv e i (χ j)
              ((N.chart j).toFun p)| ≤ η₁ / r * ψ j ((N.chart j).toFun p))) →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ → (∀ y, θ y ∈ Icc 0 1) →
      -- the wide curve and its sheets
      X.v = v → X.μ = μ → N.IsContinued (interior N.carrier) v μ X.σ →
      X.IsWide he u K κ' A r ℓ α β h p q q' → 0 < r → 0 < ℓ → ℓ' ∈ Ioc 0 (1 / 2) → ℓ' ≤ 4 * ℓ →
      Q.IsAtlas he u v X.Ω X.σ X.P X.B X.d X.foot K r ℓ' X.Z p q' π₀ L₀ L₀' X.S X.m X.c →
      Q.IsJoined r ℓ' q' π₀ L₀ L₀' X.π X.L X.L' → IsClosed X.Z →
      (∀ z ∈ X.Z, z.re ∈ Ioo (0 : ℝ) 1) → 0 < k₀ →
      Q.HasRays he u v X.σ X.P X.B X.d X.foot Λ r ℓ' k₀ p₁ p' q' S₁ (fun y => ∑ j, ψ j y) θ →
      (∀ t y, ‖X.σ t y‖ < X.d → (X.foot (t, y)).2 ∈ S₁ → ∑ j, χ j y = 1) →
      (∀ t y, (∑ j, ψ j y ≠ 0 ∨ θ y ≠ 0) → 3 ≤ X.w t y) →
      -- the walls and the numbers
      (∀ i x t, (x ∈ Icc (q' i false) (p' i false) →
          X.m i (x, t) = X.m i (x, 0) ∧ r⁻¹ ≤ X.m i (x, t) ∧ X.c i (x, t) = 0) ∧
        (x ∈ Icc (p' i true) (q' i true) →
          X.m i (x, t) = X.m i (x, 0) ∧ r⁻¹ ≤ -X.m i (x, t) ∧ X.c i (x, t) = 0)) →
      (∀ i, q' i false ≤ p₁ i false ∧ p₁ i false + r ≤ p' i false ∧ p' i false ≤ p i false ∧
        p i true ≤ p' i true ∧ p' i true + r ≤ p₁ i true ∧ p₁ i true ≤ q' i true) →
      -- the approximate solutions, and the columns
      (∀ δ ρ A φ, Start δ ρ A φ →
        IsSurfaceStart N v μ T k m m' ν κ ρ S L r₁ δ ε₂ ε M f X.σ X.P X.B a a' A φ) →
      ε₂ ≤ ε₁ → (∀ i, r₁ ≤ (T i).radius) → X.IsStartClass he u κ f K₂ r q q' Z₀ G Start →
      (∀ i ρ t y, ∑ j, χ j y ≠ 0 → G i ρ t y = 0) →
        X.IsInner he u K (fun j => {z : ℂ | z.re ∈ Icc (p₁ j false) (p₁ j true) \ Icc ℓ (1 - ℓ)})
            (fun _ => θ) ∧
          X.HasEndBound he u κ f C₀ r p₁ q' (fun _ y => ∑ j, χ j y) G Start := by
  obtain ⟨ε₁, C, hε₁, hC, h1⟩ := StillSet.AreCutoffs.exists_pathMean_sum_smul_le (Y := Y) hκ
  obtain ⟨K₁, hK₁, hCK, hΛK⟩ : ∃ K₁ > 0, C * Fintype.card J ≤ K₁ ∧ Λ ^ 2 ≤ K₁ :=
    ⟨max (C * Fintype.card J) (Λ ^ 2), by positivity, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨η₁, hη₁, h2⟩ := WideCurve.exists_hasEndBound.{w} g hK₁
  refine ⟨ε₁, η₁, hε₁, hη₁, fun K hK => ?_⟩
  obtain ⟨C₀, hC₀, h3⟩ := h2 K Λ hΛ
  refine ⟨C₀, hC₀, fun {e he u ι} _ {N χ ψ v μ T k m m' ν V Z a a' σ₀ f κ' A r₁ r ℓ ℓ' α β h K₂ S L
    ε₂ ε M k₀ p p' p₁ q q' n X Q π₀ L₀ L₀' S₁ θ Z₀ G Start} hN hχ hf hψ hθ hθ1 hXv hXμ hσ hX hr hℓ
    hℓ' hℓℓ hQ hj hZ hZ1 hk hR hχ1 hw3 hw hp hS hε hT hG hG0 => ?_⟩
  subst hXv hXμ
  have hXS := hX.isCurveSetting
  have hq (i : Fin g) := And.intro (hX.hasBarriers.left i) (hX.hasBarriers.right i)
  constructor
  · -- the sheets between the edges and the numbers `p₁`
    have h4 := hQ.isInner hXS hj hℓ'.2 hr (fun i => ⟨by linarith [(hq i).1.2.1, (hq i).1.2.2.1,
      (hq i).1.2.2.2], by linarith [(hq i).2.1, (hq i).2.2.1, (hq i).2.2.2]⟩) hk hR.fst_eq
      (E := fun i => {z : ℂ | z.re ∈ Icc (p₁ i false) (p₁ i true) \ Ioo (ℓ' / 8) (1 - ℓ' / 8)})
      (fun i => ⟨(isClosed_Icc.inter isOpen_Ioo.isClosed_compl).preimage Complex.continuous_re,
        fun z hz => ?_⟩) (K₁ := K) (fun i s => ?_) (θ := fun _ => θ) (hasBoundedDerivs_const he hθ)
      (fun t y => ⟨hθ1 y, fun h => hw3 t y (.inr h)⟩) fun t y h0 h => ?_
    · have h5 (i : Fin g) (z : ℂ)
          (hz : z.re ∈ Icc (p₁ i false) (p₁ i true) \ Ioo (ℓ' / 8) (1 - ℓ' / 8)) :
          z.re ∈ Icc (p₁ i false) (p₁ i true) \ Icc ℓ (1 - ℓ) :=
        ⟨hz.1, fun h6 => hz.2 ⟨by linarith [h6.1], by linarith [h6.2]⟩⟩
      refine { h4 with
        apply_eq_zero := fun h0 h1 _ hb => h4.apply_eq_zero h0 h1 fun j hj hj' =>
          hb j hj (h5 j _ hj')
        exists_function := fun hx hc h0 => ?_ }
      obtain ⟨c, h6, h7, h8, h9, h10⟩ := h4.exists_function hx hc h0
      exact ⟨c, h6, h7, h8, fun j z hz => h5 j z (h9 j z hz), h10⟩
    · have h5 := hp i
      obtain h6 | h6 := le_or_gt z.re (ℓ' / 8)
      · exact ⟨false, by linarith [hz.1.1], by linarith [hℓ'.1]⟩
      · refine ⟨true, ?_, by linarith [hz.1.2]⟩
        have h7 : 1 - ℓ' / 8 ≤ z.re := not_lt.1 fun h7 => hz.2 ⟨h6, h7⟩
        linarith [hℓ'.1]
    · obtain ⟨U, hU, h5⟩ := hQ.exists_isCurveChart i s
      exact ⟨U, _, _, _, inter_subset_right.trans
        (interior_maximal hU (isOpen_sheetPart r ℓ' q' i s)), h5⟩
    · obtain ⟨i, s, z, hz, h5, h6⟩ := hR.exists_edge t y h0 h
      exact ⟨i, s, z, ⟨h6, hz⟩, h5⟩
  · have h4 : X.HasEnds he u K₁ η₁ Λ r p' q' (fun _ y => ∑ j, χ j y) (fun _ y => ∑ j, ψ j y)
        Start := by
      refine hQ.hasEnds hXS hj hℓ' hr hZ (fun i => ?_) hk hR.fst_eq hw hR.exists_isCurveChart
        (hasBoundedDerivs_const he ?_) (fun _ y => N.sum_mem_Icc hχ.mem_Icc (fun j => ?_) y)
        (fun i s z hz h5 t y h6 h7 => hχ1 t y h6 ?_) (hasBoundedDerivs_const he ?_)
        (fun t y => ⟨N.sum_mem_Icc (fun j => (hψ j).2.1) (fun j => (hψ j).2.2.1) y,
          fun h => hw3 t y (.inl h)⟩) (fun t y h0 h => ?_) hΛ hΛK fun δ hδ => ?_
      · obtain ⟨h5, h6, h7, h8, h9, h10⟩ := hp i
        exact ⟨by linarith, h7.trans (hq i).1.2.2.2, (hq i).2.1.trans h8, h9.trans h10⟩
      · exact ContMDiff.sum fun j _ => hχ.contMDiff j
      · exact (hχ.tsupport_subset j).trans
          (image_mono (subset_closure.trans (N.chart j).closure_subset))
      · rw [h7]
        exact hR.mem i s z hz h5
      · exact ContMDiff.sum fun j _ => (hψ j).1
      · obtain ⟨i, s, z, hz, h5, h6⟩ := hR.exists_end t y h0 h
        exact ⟨i, s, z, hz, h6, h5⟩
      · obtain ⟨c, hc, hc1⟩ := hX.exists_le_strength
        obtain ⟨K', ρ₀, h5⟩ := h1 hXS.field_ne_zero hXS.contMDiff_field hχ (fun j => (hψ j).1)
          (fun j => (hψ j).2.1) hr hη₁.le (fun j => (hψ j).2.2.2)
          ⟨hXS.contMDiff, hXS.exists_norm_pathDerivs_le⟩ hXS.dotProduct_self hX.strength hc hc1 hf
          hXS.isNormalSection hσ fun i => ⟨hT i, (hN.disjoint_domain i).mono_left
            subset_union_right⟩
        refine ⟨1, max ρ₀ (max 1 (K' / δ)), one_pos, fun ρ A φ W hρ hA hW => ?_⟩
        obtain ⟨h6, h7, h8⟩ : ρ₀ ≤ ρ ∧ 1 ≤ ρ ∧ K' / δ ≤ ρ := by simpa only [max_le_iff] using hρ
        refine (h5 (-1) ρ A φ W (.inr rfl) h6
          ((hS 1 ρ A φ hA).of_le hε le_rfl le_rfl) hW).trans ?_
        gcongr
        · exact add_nonneg (mul_nonneg hr.le (pathMean_nonneg ..))
            (mul_nonneg hη₁.le (pathMean_nonneg ..))
        · exact add_nonneg (pathMean_nonneg ..) (pathMean_nonneg ..)
        · rwa [div_le_iff₀ (by linarith), ← div_le_iff₀' hδ]
    exact h3 hr hf hκ hℓ.le hX hZ1 (fun i => by have h5 := hp i; tauto) h4 hG
      fun i ρ _ y h => hG0 i ρ _ y h

end Main

end SeibergWitten.VortexEnd
