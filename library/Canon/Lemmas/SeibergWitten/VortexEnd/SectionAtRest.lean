/-
A surface that does not move has a section that does not move.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.GivenEnds

/-!
# Sections at rest

A surface has a section with these zeros. If the surface and its unit field do not move, the section
may still depend on the time. We replace it by its limit.

## Main result

* `SeibergWitten.VortexEnd.StillSet.HasSurface.exists_rest`
-/

open Filter Manifold SeibergWitten.VortexLine SeibergWitten.VortexSurface Set Topology
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {J ι : Type*} [Finite ι] {N : StillSet he u J}
  {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ} {T : ι → LinearTube e} {k : ι → ℕ} {ν : ι → ℝ}
  {V : Set Y} {Z : Set (ℝ × Y)} {σ : ℝ → Y → ℍ[ℝ]}

/-- **A section at rest** of a surface, if its unit field and its slices do not move. It is the
given section where this does not move. -/
theorem StillSet.HasSurface.exists_rest (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (h : N.HasSurface v μ T k k k ν V Z (fun _ _ _ => 0) (fun _ _ _ => 0) σ)
    (hZ : IsClosed {y | (0, y) ∈ Z})
    (hZT : ∀ i, Disjoint {y | (0, y) ∈ Z} ((T i).image (T i).radius)) :
    ∃ σ', N.HasSurface v μ T k k k ν V Z (fun _ _ _ => 0) (fun _ _ _ => 0) σ' ∧
      (∀ y x, (∀ t, σ t y = x) → ∀ t, σ' t y = x) ∧
      ((∀ t, v t = v 0 ∧ μ t = μ 0 ∧ ∀ y, (t, y) ∈ Z ↔ (0, y) ∈ Z) → ∀ t, σ' t = σ' 0) := by
  by_cases h0 : ∀ t, v t = v 0 ∧ μ t = μ 0 ∧ ∀ y, (t, y) ∈ Z ↔ (0, y) ∈ Z
  swap
  · exact ⟨σ, h, fun _ _ h1 => h1, fun h1 => (h0 h1).elim⟩
  obtain ⟨σ', -, hσ⟩ := h.isSteady.exists_tendsto (he := he) 1
  have h1 := h.limit_of_slices hn hn1 1 hZ hZT (fun O hO => .of_forall fun t =>
      ⟨fun y _ _ hy => ⟨y, ((h0 _).2.2 y).1 hy, subset_of_mem_nhdsSet hO (mem_diagonal y)⟩,
        fun y hy => ⟨y, ((h0 _).2.2 y).2 hy.1, subset_of_mem_nhdsSet hO (mem_diagonal y)⟩⟩)
    (v' := v 0) (μ' := μ 0) (fun y => by simp only [(h0 _).1, tendsto_const_nhds])
    (fun y => by simp only [(h0 _).2.1, tendsto_const_nhds]) hσ
  refine ⟨fun _ => σ', ?_, fun y x h2 _ => tendsto_nhds_unique (hσ y) (by
    simp only [h2, tendsto_const_nhds]), fun _ _ => rfl⟩
  rw [ite_self, show (fun _ => v 0) = v from funext fun t => ((h0 t).1).symm,
    show (fun _ => μ 0) = μ from funext fun t => ((h0 t).2.1).symm] at h1
  convert h1 using 1
  ext p
  simpa using (h0 p.1).2.2 p.2

end SeibergWitten.VortexEnd
