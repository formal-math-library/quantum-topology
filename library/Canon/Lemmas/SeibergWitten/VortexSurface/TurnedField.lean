/-
Turning the field of a spin-c structure near closed orbits.
-/
import Canon.Lemmas.EmbeddedContact.Flat.Gluing
import Canon.Lemmas.SeibergWitten.VortexSurface.ReebPath
import Canon.Lemmas.SeibergWitten.VortexSurface.TubeTurn

/-!
# Turning the field of a spin-c structure

A map to the unit quaternions that is homotopic to a constant turns a given unit field so that it is
opposite to the first vector of a frame near closed orbits.

## Main results

* `SeibergWitten.VortexSurface.exists_isUnitHomotopic_turn`
-/

open EmbeddedContact.Flat Filter Manifold Set
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}

/-- **The field of a spin-c structure can be turned** so that it is standard near closed orbits. -/
theorem exists_isUnitHomotopic_turn (hα : IsSmoothForm (𝓡 3) α) {n : ℕ} {T ρ : Fin n → ℝ}
    {Ψ : Fin n → ℝ × ℂ → Y} {H : Fin n → ℝ × ℂ → ℝ} (hT : ∀ i, 0 < T i)
    (hΨ : ∀ i, IsContactTube α (T i) (ρ i) (Ψ i) (H i))
    (hd : Pairwise fun i j => Disjoint (Ψ i '' {p | ‖p.2‖ < ρ i}) (Ψ j '' {p | ‖p.2‖ < ρ j}))
    {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1) :
    ∃ g, IsUnitHomotopic g ∧ ∃ r > 0, ∀ i (p : ℝ × ℂ), ‖p.2‖ < r →
      star (g (Ψ i p)) * imQ (m (Ψ i p)) * g (Ψ i p) = imQ ![-1, 0, 0] := by
  choose r hr0 hr using fun i => exists_pos (hT i) (hΨ i).contDiff (hΨ i).periodic (hΨ i).apply_zero
    (hΨ i).fderiv_zero
  choose s g hs hg hgp hg1 using fun i => exists_turn_near (hT i)
    (lt_min (hΨ i).radius_pos (hr0 i))
    ((hΨ i).contMDiffOn.mono fun p (hp : ‖p.2‖ < _) => hp.trans_le (min_le_left _ _))
    (fun t z hz => (((hΨ i).eq_iff (t, z) (t + T i, z) (hz.trans_le (min_le_left _ _))
      (hz.trans_le (min_le_left _ _))).2 ⟨rfl, 1, by simp⟩).symm) hm hm1
  have hsρ (i : Fin n) (p : ℝ × ℂ) (hp : ‖p.2‖ < s i) : ‖p.2‖ < ρ i ∧ ‖p.2‖ < r i :=
    lt_min_iff.1 (hp.trans_le (hs i).2)
  obtain ⟨K, d, hd0, hK, hK1, hK0, hKg, -⟩ := exists_unit_homotopy hT (fun i => (hs i).1)
    (fun i => (hΨ i).contMDiffOn.mono fun p hp => (hsρ i p hp).1)
    (fun i p hp => (hΨ i).bijective_mfderiv (hsρ i p hp).1 (hα.differentiableWithinAt _)
      (hr i p (hsρ i p hp).2).1.ne')
    (fun i p q hp hq => (hΨ i).eq_iff p q (hsρ i p hp).1 (hsρ i q hq).1)
    (fun i j hij => (hd hij).mono (image_mono fun p hp => (hsρ i p hp).1)
      (image_mono fun p hp => (hsρ j p hp).1)) hg hgp
    fun i p hp => by
      rw [← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, one_pow, sq,
        ← Quaternion.normSq_eq_norm_mul_self, (hg1 i p hp).1]
  obtain ⟨δ, hδ, hδ0⟩ := ((eventually_all.2 fun i => Ioo_mem_nhdsGT (hs i).1).and
    (Ioo_mem_nhdsGT hd0)).exists
  refine ⟨fun y => K (1, y), ⟨K, hK, hK1, hK0, fun y => rfl⟩, δ, hδ0.1, fun i p hp => ?_⟩
  simp only [hKg i p (hp.trans hδ0.2)]
  exact (hg1 i p (hp.trans (hδ i).2)).2.symm

end SeibergWitten.VortexSurface
