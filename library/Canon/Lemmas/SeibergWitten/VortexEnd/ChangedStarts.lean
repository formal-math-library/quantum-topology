/-
Small changes of approximate solutions along a surface.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.PatchFields
import Canon.Lemmas.SeibergWitten.VortexEnd.StillPieces
import Canon.Lemmas.SeibergWitten.ZeroLine.Potential

/-!
# Small changes of approximate solutions

Approximate solutions of the Seiberg-Witten equations along a surface remain such solutions if they
are changed a little. Near the zeros of the field they may be changed more, as long as they are near
solutions on planes.

## Main results

* `SeibergWitten.ZeroLine.IsNearSlices.add_smul`: the pairs between two pairs near solutions on
  planes.
* `SeibergWitten.VortexEnd.IsSurfaceStart.of_norm_sub_le`: small changes.
-/

open Manifold FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexLine
open SeibergWitten.VortexSurface SeibergWitten.ZeroLine Set
open scoped ContDiff Quaternion

noncomputable section

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {A φ A' φ' : ℝ → Y → ℍ[ℝ]}

/-- The pairs between two pairs near the same solutions on the planes are near them, too. -/
theorem SeibergWitten.ZeroLine.IsNearSlices.add_smul {v m n : Fin 3 → ℝ} {w : ℍ[ℝ]}
    {D : Set (ℝ × ℂ)} {f : ℝ × ℂ → Y} {κ ε : ℝ} {μ : ℂ} {c : ℝ → ℝ} {g g' : ℝ → ℂ → ℝ}
    {θ : ℝ → Y → ℝ} (h : IsNearSlices he u v m n w D f κ ε μ c g A φ)
    (h' : IsNearSlices he u v m n w D f κ ε μ c g' A' φ') (hκ : 0 < κ)
    (hθ : ∀ t y, θ t y ∈ Icc 0 1) :
    IsNearSlices he u v m n w D f κ ε μ c g (fun t y => A t y + θ t y • (A' t y - A t y))
      fun t y => φ t y + θ t y • (φ' t y - φ t y) := by
  obtain rfl : g' = g := funext fun t => (h.isPotential t).eq hκ h.rate_ne_zero (h'.isPotential t)
  refine { h with exists_pair := fun t p hp => ?_ }
  obtain ⟨x, y, h7, h8, h9⟩ := h.exists_pair t p hp
  obtain ⟨x', y', h7', h8', h9'⟩ := h'.exists_pair t p hp
  obtain ⟨s, hs⟩ : ∃ s, s = θ t (f p) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := hs ▸ (hθ _ _).1
  have hs1 : 0 ≤ 1 - s := sub_nonneg.2 (hs ▸ (hθ _ _).2)
  have h10 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b c : E} {r : ℝ}
      (ha : ‖a - c‖ ≤ r) (hb : ‖b - c‖ ≤ r) : ‖(1 - s) • a + s • b - c‖ ≤ r := by
    have h11 : (1 - s) • a + s • b - c = (1 - s) • (a - c) + s • (b - c) := by module
    rw [h11]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hs0, Real.norm_of_nonneg hs1]
    nlinarith
  refine ⟨(1 - s) • x + s • x', (1 - s) • y + s • y', ?_, h10 h8 h8', h10 h9 h9'⟩
  rw [flatPair_add, flatPair_smul, flatPair_smul, ← h7, ← h7', ← hs]
  refine pair_ext ?_ ?_
  · simp only [WithLp.toLp_fst, WithLp.add_fst, WithLp.smul_fst, star_add, star_sub,
      Quaternion.star_smul]
    module
  · simp only [WithLp.toLp_snd, WithLp.add_snd, WithLp.smul_snd]
    module

namespace SeibergWitten.VortexEnd

/-- **Small changes of approximate solutions** along a surface. Near the zeros of the field the pair
only has to stay near solutions on the planes. -/
theorem IsSurfaceStart.of_norm_sub_le {J ι : Type*} {N : StillSet he u J} {v : ℝ → Y → Fin 3 → ℝ}
    {μ : ℝ → Y → ℝ} {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ}
    {κ ρ S l r δ δ' ε ε' K : ℝ} {f : ℂ → ℝ} {σ P B : ℝ → Y → ℍ[ℝ]}
    {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ}
    (h : IsSurfaceStart N v μ T k m m' ν κ ρ S l r δ ε ε' K f σ P B a a' A φ)
    (hT : ∀ i, 2 * r ≤ (T i).radius ∧ Disjoint N.domain ((T i).image (T i).radius))
    (hA' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A' p.1 p.2)
    (hφ' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ' p.1 p.2)
    (hδ : ∀ t, ∀ y ∉ interior N.carrier \ N.core,
      ‖A' t y - A t y‖ ≤ δ' ∧ ‖φ' t y - φ t y‖ ≤ δ')
    (hs : ∀ j, ∃ g, IsNearSlices he u (N.chart j).line (N.chart j).side (N.chart j).spin
      (N.chart j).turn (N.chart j).region (N.chart j).toFun κ ε (ρ ^ 2 * (N.chart j).rate)
      (fun t => ρ ^ 2 * (N.chart j).length t) g A' φ') :
    IsSurfaceStart N v μ T k m m' ν κ ρ S l r (δ + δ') ε ε' K f σ P B a a' A' φ' := by
  have hadd {a b c : ℍ[ℝ]} (h3 : ‖b - a‖ ≤ δ') (h4 : ‖a - c‖ ≤ δ) : ‖b - c‖ ≤ δ + δ' := by
    have h5 := norm_add_le_of_le h3 h4
    rw [sub_add_sub_cancel] at h5
    linarith
  have htube (i : ι) {R : Set (ℝ × ℝ × ℂ)} {P : ℂ → Polynomial ℂ} {g : ℂ → ℂ → ℝ}
      (hR : ∀ q ∈ R, ‖q.2.2‖ < (T i).radius)
      (h3 : IsNearTubeField he u (T i) κ (ν i) ρ δ K R P g A φ) :
      IsNearTubeField he u (T i) κ (ν i) ρ (δ + δ') K R P g A' φ' :=
    h3.congr le_rfl le_rfl fun s p hp => ⟨hp, hδ s _ fun h4 => disjoint_left.1 (hT i).2
      (N.carrier_subset_domain (interior_subset h4.1)) ⟨p, hR _ hp, rfl⟩⟩
  refine { contMDiff_form := hA', contMDiff_spinor := hφ', exists_left := fun i hi => ?_,
           exists_right := fun i hi => ?_, isNearTubeField_core := fun i hi => ?_,
           norm_sub_le := fun p hp hV => ?_, norm_sub_vacuum_le := fun t y hy => ?_,
           exists_isNearSlices := hs }
  · obtain ⟨g, h3, h4, h5⟩ := h.exists_left i hi
    exact ⟨g, h3, h4, htube i (fun q hq => hq.2.trans (by linarith [(T i).radius_pos])) h5⟩
  · obtain ⟨g, h3, h4, h5⟩ := h.exists_right i hi
    exact ⟨g, h3, h4, htube i (fun q hq => hq.2.trans (by linarith [(T i).radius_pos])) h5⟩
  · exact htube i (fun q hq => lt_of_lt_of_le hq.2 (hT i).1) (h.isNearTubeField_core i hi)
  · obtain ⟨h3, h4⟩ := h.norm_sub_le p hp hV
    obtain ⟨h5, h6⟩ := hδ p.1 p.2 fun h5 => hV h5.1
    exact ⟨hadd h5 h3, hadd h6 h4⟩
  · obtain ⟨h3, h4⟩ := h.norm_sub_vacuum_le t y hy
    obtain ⟨h5, h6⟩ := hδ t y fun h5 => h5.2 hy
    exact ⟨hadd h5 h3, hadd h6 h4⟩

end SeibergWitten.VortexEnd
