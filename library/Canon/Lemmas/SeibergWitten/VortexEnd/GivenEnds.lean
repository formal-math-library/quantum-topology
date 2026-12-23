/-
The ends of a surface whose slices have a given limit.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.LimitSection
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceAtEnds

/-!
# Ends with given slices

A surface comes to rest at both ends. If its slices tend to a given set there, off the tubes, then
the end is the surface with these slices that does not move.

## Main result

* `SeibergWitten.VortexEnd.StillSet.HasSurface.limit_of_slices`
-/

open Filter Manifold SeibergWitten.LargeField SeibergWitten.VortexLine SeibergWitten.VortexSurface
open Set Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {J ι : Type*} [Finite ι] {N : StillSet he u J}
  {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ} {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ}
  {V Z₁ : Set Y} {Z : Set (ℝ × Y)} {a : (i : ι) → Fin (m i) → ℂ → ℂ}
  {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {σ : ℝ → Y → ℍ[ℝ]}

variable (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (h : N.HasSurface v μ T k m m' ν V Z a a' σ) (ς : ℤˣ) (hZ₁ : IsClosed Z₁)
  (hZ₁T : ∀ i, Disjoint Z₁ ((T i).image (T i).radius))
  (hZ : ∀ O ∈ 𝓝ˢ (diagonal Y), ∀ᶠ t : ℝ in atTop, (∀ y ∉ V,
    (∀ i, y ∉ (T i).image ((T i).radius / 2)) → ((ς : ℤ) * t, y) ∈ Z → ∃ y' ∈ Z₁, (y, y') ∈ O) ∧
      ∀ y' ∈ Z₁ \ V, ∃ y, ((ς : ℤ) * t, y) ∈ Z ∧ (y, y') ∈ O)

include hdir hn h hZ₁ hZ₁T hZ

/-- **The limits of a surface** whose slices tend to the set `Z₁` off the tubes. -/
theorem StillSet.HasSurface.limit_of_slices {v' : Y → Fin 3 → ℝ} {μ' : Y → ℝ} {σ' : Y → ℍ[ℝ]}
    (hv : ∀ y, Tendsto (fun t => v ((ς : ℤ) * t) y) atTop (𝓝 (v' y)))
    (hμ : ∀ y, Tendsto (fun t => μ ((ς : ℤ) * t) y) atTop (𝓝 (μ' y)))
    (hσ : ∀ y, Tendsto (fun t => σ ((ς : ℤ) * t) y) atTop (𝓝 (σ' y))) :
    let k' := if ς = 1 then m' else m
    N.HasSurface (fun _ => v') (fun _ => μ') T k' k' k' ν V (univ ×ˢ Z₁) (fun _ _ _ => 0)
      (fun _ _ _ => 0) fun _ => σ' := by
  have h1 := h.limit hdir hn ς hv hμ hσ
  obtain ⟨s, -, hs, -, -, h2⟩ := h.toIsSurfaceSection.exists_isSectionAt_limit hn h.disjoint_tube
    h.isClosed (ς := (ς : ℤ)) (n := if ς = 1 then m' else m)
    (by obtain rfl | rfl := Int.units_eq_one_or ς <;> simp) hv hZ₁ hZ₁T hZ
  obtain rfl : s = σ' := funext fun y => tendsto_nhds_unique (hs.tendsto_at y) (hσ y)
  exact { h1 with
    isMovingSectionAt := fun p hp => isSectionAt_const (h2 p.2 hp) p.1
    ne_core := fun p hp i t _ hpt =>
      disjoint_left.1 (hZ₁T i) hp.2 ⟨(t, 0), by simpa using (T i).radius_pos, hpt.symm⟩ }

end SeibergWitten.VortexEnd
