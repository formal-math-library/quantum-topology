import Canon.Other.Proofs.Lemmas.Topology.HomeomorphPaste
import Canon.Other.Proofs.Lemmas.Topology.SurfaceBand

/-!
# Pasting the cores and the bands

A homeomorphism of the cores of two bands that carries the two copies of the first surface to
those of the second by one homeomorphism of the surfaces, the sides changed along some components,
extends over the bands.

## Main results

* `Canon.SurfaceBand.exists_homeomorph_extend`
-/

noncomputable section

open Set Function Topology

namespace Canon.SurfaceBand

variable {M M' : Type*} [TopologicalSpace M] [CompactSpace M] [TopologicalSpace M'] [T2Space M']
  {A₀ S : Set M} {A₀' S' : Set M'} (u : SurfaceBand A₀ S) (u' : SurfaceBand A₀' S')

/-- A homeomorphism of the cores extends over the bands. -/
theorem exists_homeomorph_extend (g : S ≃ₜ S') {ε : S → Bool} (hε : IsLocallyConstant ε)
    (H : u.core ≃ₜ u'.core)
    (hH : ∀ (z : S × Icc (-2 : ℝ) 2) (hz : u.band z ∈ u.core), |(z.2 : ℝ)| = 1 →
      (H ⟨u.band z, hz⟩ : M') = u'.band (g z.1, turn (ε z.1) z.2)) :
    ∃ Φ : M ≃ₜ M', (∀ x (hx : x ∈ u.core), Φ x = H ⟨x, hx⟩) ∧
      ∀ z : S × Icc (-2 : ℝ) 2, |(z.2 : ℝ)| ≤ 1 →
        Φ (u.band z) = u'.band (g z.1, turn (ε z.1) z.2) := by
  -- the map of the closed bands
  let B : Set (S × Icc (-2 : ℝ) 2) := {z | |(z.2 : ℝ)| ≤ 1}
  let B' : Set (S' × Icc (-2 : ℝ) 2) := {z | |(z.2 : ℝ)| ≤ 1}
  have hBc : IsClosed B := isClosed_le (by fun_prop) continuous_const
  let F := bandMap g hε
  have hFB : ∀ z, z ∈ B ↔ F z ∈ B' := fun z => by
    show |(z.2 : ℝ)| ≤ 1 ↔ |(turn (ε z.1) z.2 : ℝ)| ≤ 1
    rw [abs_turn]
  let j := u.isClosedEmbedding.isEmbedding.homeomorphImage B
  let e : ↥(u.band '' B) ≃ₜ ↥(u'.band '' B') :=
    j.symm.trans ((F.subtype hFB).trans (u'.isClosedEmbedding.isEmbedding.homeomorphImage B'))
  have he : ∀ z (hz : z ∈ B),
      (e ⟨u.band z, mem_image_of_mem u.band hz⟩ : M') = u'.band (F z) := fun z hz => by
    have h : j.symm ⟨u.band z, mem_image_of_mem u.band hz⟩ = ⟨z, hz⟩ :=
      j.symm_apply_eq.2 (Subtype.ext rfl)
    show u'.band (F (j.symm ⟨u.band z, mem_image_of_mem u.band hz⟩).1) = _
    rw [h]
  obtain ⟨Φ, hΦA, hΦB⟩ := exists_homeomorph_paste (A := u.core)
    (B := u.band '' B) (A' := u'.core) (B' := u'.band '' B')
    u.isClosed_core (u.isClosedEmbedding.isClosedMap _ hBc)
    (eq_univ_of_forall fun x => (em (x ∈ u.slab)).symm.imp id
      fun h => image_mono (fun z hz => show |(z.2 : ℝ)| ≤ 1 from le_of_lt hz) h)
    (eq_univ_of_forall fun x => (em (x ∈ u'.slab)).symm.imp id
      fun h => image_mono (fun z hz => show |(z.2 : ℝ)| ≤ 1 from le_of_lt hz) h)
    H e (fun x ha hb => by
      obtain ⟨z, hz, rfl⟩ := hb
      rw [he z hz]
      exact hH z ha (hz.antisymm ((u.band_mem_core_iff z).1 ha)))
    (fun x hx => by
      obtain ⟨w, hw, hwx⟩ := hx
      obtain ⟨z, rfl⟩ := F.surjective w
      have hz : z ∈ B := (hFB z).2 hw
      have h2 := (u'.band_mem_core_iff (F z)).1 (hwx.symm ▸ (H x).2)
      rw [show |((F z).2 : ℝ)| = |(z.2 : ℝ)| from abs_turn _ _] at h2
      have h1 : |(z.2 : ℝ)| = 1 := hz.antisymm h2
      have hzc : u.band z ∈ u.core := (u.band_mem_core_iff z).2 h1.ge
      exact ⟨z, hz, congrArg Subtype.val
        (H.injective (Subtype.ext ((hH z hzc h1).trans hwx) : H ⟨u.band z, hzc⟩ = H x))⟩)
  exact ⟨Φ, fun x hx => hΦA ⟨x, hx⟩, fun z hz => (hΦB ⟨u.band z, z, hz, rfl⟩).trans (he z hz)⟩

end Canon.SurfaceBand

end
