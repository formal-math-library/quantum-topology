/-
The tubes about multiple closed orbits begin far away from the surface.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.StartPartition
import Canon.Lemmas.SeibergWitten.VortexEnd.StillPieces
import Canon.Lemmas.SeibergWitten.VortexSurface.CurrentZeros
import Canon.Lemmas.SeibergWitten.VortexSurface.SeamUnion

/-!
# Rings about multiple closed orbits

A section with zeros along a surface is bounded below in rings about the closed orbits where the
surface is multiple.

## Main result

* `SeibergWitten.VortexEnd.StillSet.HasSurface.exists_le_norm_of_ring`
-/

open Filter Manifold SeibergWitten.VortexLine SeibergWitten.VortexSurface Set Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {ι : Type*} [Finite ι] {T : ι → LinearTube e}
  {k m m' : ι → ℕ} {ν : ι → ℝ} {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ}

/-- **Where the tubes begin** the surface is far away. -/
theorem StillSet.HasSurface.exists_le_norm_of_ring {J : Type*} {N : StillSet he u J}
    {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ} {V : Set Y} {Z : Set (ℝ × Y)} {σ₀ : ℝ → Y → ℍ[ℝ]}
    (h : N.HasSurface v μ T k m m' ν V Z a a' σ₀) (l : ℝ) :
    ∃ S₀ : ℝ, ∀ S, S₀ ≤ S → ∃ r₀ > 0, ∀ (r ε : ℝ) (σ : ℝ → Y → ℍ[ℝ]), 0 < r → r ≤ r₀ →
      IsPositiveMultiple (simpleRegion T k m m' (S + l) r (1 / 2) \ {p | p.2 ∈ interior N.carrier})
        ε σ₀ σ →
      ∃ c > 0, ∀ (i : ι) (s : ℝ) (p : ℝ × ℂ),
        (1 < k i ∧ |s| ≤ S + l ∧ r ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ 2 * r) ∨
          ((1 < m i ∧ s ≤ -S ∨ 1 < m' i ∧ S ≤ s) ∧ (T i).radius ≤ 2 * ‖p.2‖ ∧
            4 * ‖p.2‖ ≤ 3 * (T i).radius) → c ≤ ‖σ s (T i p)‖ := by
  have hT (i : ι) := (T i).radius_pos
  choose c S hc hcS using fun i => h.exists_le_norm i (3 / 4 * (T i).radius) (by linarith [hT i])
  obtain ⟨S₁, hS₁⟩ := Finite.exists_le S
  obtain ⟨b, hbc, hb⟩ := ((eventually_all.2 fun i => eventually_of_mem (Ioo_mem_nhdsGT (hc i))
    fun b (hb : b ∈ Ioo 0 (c i)) => hb.2.le).and self_mem_nhdsWithin).exists
  refine ⟨S₁ + 1, fun S hS => ?_⟩
  have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, 2 * r < (T i).radius := eventually_all.2 fun i =>
    eventually_of_mem (Ioo_mem_nhdsGT (half_pos (hT i))) fun r hr => by linarith [hr.2]
  obtain ⟨R, ⟨h1, h2⟩, hR⟩ := ((h1.and (eventually_exists_le_norm h.isSteady.contMDiff.continuous
    (fun i t θ hi => h.isMovingSectionAt _ fun hV => disjoint_left.1 (h.disjoint_domain i) (.inl hV)
      ⟨(θ, 0), by simpa using hT i, rfl⟩) (S + l))).and self_mem_nhdsWithin).exists
  refine ⟨R / 2, half_pos hR, fun r ε σ hr hr' hσ => ?_⟩
  obtain ⟨C, hC, hσ⟩ := hσ.exists_norm_le
  obtain ⟨b₀, hb₀, h3⟩ := h2 r hr
  refine ⟨min b b₀ / (C + 1), div_pos (lt_min hb hb₀) (by positivity), fun i s p hp => ?_⟩
  have hp0 : min b b₀ ≤ ‖σ₀ s (T i p)‖ := by
    rcases hp with ⟨hi, hs, h4, h5⟩ | ⟨hs, h4, h5⟩
    · exact (min_le_right _ _).trans (h3 i (by omega) s hs p h4 (by linarith))
    · have h6 : S ≤ |s| := hs.elim (fun h => (le_neg.1 h.2).trans (neg_le_abs s))
        fun h => h.2.trans (le_abs_self s)
      exact (min_le_left _ _).trans ((hbc i).trans (hcS i s p (by linarith [hS₁ i]) (by linarith)
        (by linarith [hT i])))
  have hpR : ‖p.2‖ < (T i).radius := by
    rcases hp with ⟨hi, hs, h4, h5⟩ | ⟨hs, h4, h5⟩ <;> linarith [h1 i, hT i]
  have hpΩ : (s, T i p) ∈
      simpleRegion T k m m' (S + l) r (1 / 2) \ {p | p.2 ∈ interior N.carrier} :=
    ⟨mem_simpleRegion_of_tube h.disjoint_tube (fun i => by linarith [h1 i])
      (hp.imp And.right And.right), fun h4 => disjoint_left.1 (h.disjoint_domain i)
        (.inr (N.carrier_subset_domain (interior_subset h4))) ⟨p, hpR, rfl⟩⟩
  rw [div_le_iff₀' (by positivity)]
  linarith [(hσ _ hpΩ).1, norm_nonneg (σ s (T i p))]

end SeibergWitten.VortexEnd
