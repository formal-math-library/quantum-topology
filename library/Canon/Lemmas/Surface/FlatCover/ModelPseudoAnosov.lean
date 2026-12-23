/-
The flat model of a pseudo-Anosov map.
-/
import Canon.Lemmas.Surface.FlatCover.ModelLeaves
import Canon.Lemmas.Surface.FlatCover.ModelStretch

/-!
# The flat model of a pseudo-Anosov map

The square of a map which stretches a pair of measured foliations by `c > 1` stretches the flat
model of the pair by `c ^ 2`, and so neither foliation has saddle connections or closed leaves.

* `Surface.exists_flatModel_stretch`: the statement used for the universal cover.
-/

open Filter Topology Set

namespace Surface

variable {S Sbar : Type} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar}

/-- The flat model of a pair stretched by `c > 1`, stretched by the square of the map and free of
saddle connections and closed leaves in both directions. -/
theorem exists_flatModel_stretch {g n : ℕ} (hS : IsPuncturedSurface ι g n)
    {F : TransverseMeasuredFoliations ι} {φ : S ≃ₜ S} {c : ℝ} (hc : 1 < c)
    (hφ : F.IsStretchedBy φ c) :
    ∃ M : FlatModel S, M.IsStretch (φ.trans φ) (c ^ 2) ∧
      M.IsStretch (φ.trans φ).symm (c ^ 2)⁻¹ ∧
      M.NoSaddle ∧ M.rotate.NoSaddle ∧ M.NoClosedLeaf ∧ M.rotate.NoClosedLeaf ∧
      M.charts = F.charts ∧ (∀ x, (∃ q, M.point q = some x) ↔ x ∈ F.singular) ∧
      ∀ y, y ∉ range ι ↔ ∃ q, M.point q = none ∧
        Tendsto (fun z : ℝ × ℝ => ι (M.star q z.1 z.2)) (𝓝[>] 0 ×ˢ ⊤) (𝓝 y) := by
  obtain ⟨hT, hι, hfin, hn⟩ := hS
  have := hT.t2Space
  have := hT.connectedSpace
  have : T2Space S := hι.isEmbedding.t2Space
  obtain ⟨M₀⟩ := FlatStars.exists_flatStars (F := F) hfin
  obtain ⟨M, hM, hpoint, hpuncture⟩ := exists_flatModel ⟨hT, hι, hfin, hn⟩ F
  have hc0 : c ≠ 0 := (one_pos.trans hc).ne'
  have hreg := M₀.isPreconnected_compl_singular hι hfin
  obtain ⟨h, h'⟩ := isStretch_trans_self hreg hc0 hφ hM
  have hc2 : 1 < c ^ 2 := one_lt_pow₀ hc two_ne_zero
  have h1 := h.rotate
  have h1' := h'.rotate
  rw [inv_inv] at h1'
  have hmaps : ∀ x ∈ F.singular, φ x ∈ F.singular := fun x hx =>
    hφ.1.subset (mem_image_of_mem φ hx)
  have hmaps' : ∀ x ∈ F.singular, φ.symm x ∈ F.singular := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := hφ.1.symm.subset hx
    rwa [φ.symm_apply_apply]
  have hpt : ∀ q x, M.point q = some x → ∃ q', M.point q' = some ((φ.trans φ) x) := fun q x hx =>
    (hpoint _).2 (hmaps _ (hmaps _ ((hpoint x).1 ⟨q, hx⟩)))
  have hpt' : ∀ q x, M.rotate.point q = some x →
      ∃ q', M.rotate.point q' = some ((φ.trans φ).symm x) := fun q x hx =>
    (hpoint _).2 (hmaps' _ (hmaps' _ ((hpoint x).1 ⟨q, hx⟩)))
  exact ⟨M, h, h', FlatModel.noSaddle h hc2 hpt, FlatModel.noSaddle h1' hc2 hpt',
    FlatModel.noClosedLeaf h' (by positivity) (inv_lt_one_of_one_lt₀ hc2),
    FlatModel.noClosedLeaf h1 (by positivity) (inv_lt_one_of_one_lt₀ hc2), hM, hpoint, hpuncture⟩

end Surface
