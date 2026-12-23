/-
The distance of a point from a surface that ends on the zeros of a field.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceAtEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.UniformZeros
import Canon.Lemmas.SeibergWitten.VortexSurface.ZeroDistance

/-!
# The distance from a surface

Off a set where nothing moves a surface is the set of zeros of a section. The norm of the section
bounds the distance from the surface.

## Main result

* `SeibergWitten.VortexEnd.StillSet.HasSurface.exists_dist_le`
-/

open Filter Manifold Set SeibergWitten.VortexLine SeibergWitten.VortexSurface Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {J ι : Type*} [Finite ι] {N : StillSet he u J}
  {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ} {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ}
  {V : Set Y} {Z : Set (ℝ × Y)} {a : (i : ι) → Fin (m i) → ℂ → ℂ}
  {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {σ : ℝ → Y → ℍ[ℝ]}

omit [CompactSpace Y] [IsManifold (𝓡 3) ∞ Y] in
/-- The points off the cores of finitely many tubes are an open set. -/
theorem isOpen_notMem_core (T : ι → LinearTube e) : IsOpen {y | ∀ i t, T i (t, 0) ≠ y} := by
  have h : {y | ∀ i t, T i (t, 0) ≠ y} = ⋂ i, (T i '' {p | ‖p.2‖ ≤ 0})ᶜ := by
    ext y
    simp
  exact h ▸ isOpen_iInter_of_finite fun i =>
    ((T i).isClosed_image_le (T i).radius_pos).isOpen_compl

/-- **The distance from the surface** is bounded by the norm of the section, away from the set where
nothing moves and the cores of the tubes. -/
theorem StillSet.HasSurface.exists_dist_le
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (h : N.HasSurface v μ T k m m' ν V Z a a' σ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {κ : Y → E} (hκ : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ κ) {A : Set Y} (hA : IsClosed A)
    (hAV : ∀ y ∈ A, y ∉ V ∧ ∀ i t, T i (t, 0) ≠ y) : ∃ C : ℝ, 1 ≤ C ∧ ∀ t, ∀ y ∈ A,
      C * ‖σ t y‖ < 1 → ∃ q ∈ N.surface V Z, dist (t, κ y) (q.1, κ q.2) ≤ C * ‖σ t y‖ := by
  obtain ⟨K, hK, hAK, hKO⟩ := exists_compact_between hA.isCompact
    (h.isClosed.isOpen_compl.inter (isOpen_notMem_core T)) hAV
  obtain ⟨v₁, μ₁, σ₁, L₁, h1, h2, h3⟩ := h.exists_end hdir hn (-1)
  obtain ⟨v₂, μ₂, σ₂, L₂, h4, h5, h6⟩ := h.exists_end hdir hn 1
  have key {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ} {k m m' : ι → ℕ} {Z : Set (ℝ × Y)}
      {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {σ : ℝ → Y → ℍ[ℝ]}
      (h : N.HasSurface v μ T k m m' ν V Z a a' σ) (t : ℝ) {y : Y} (hy : y ∈ K) (h0 : σ t y = 0) :
      (t, y) ∈ Z ∧ IsTransverseAt he u (v t) σ (t, y) := by
    have h7 := h.isMovingSectionAt (t, y) (hKO hy).1
    have h8 := (h7.eventually_eq_zero_iff.self_of_nhds.1 h0).resolve_right
      fun ⟨i, s, _, hs⟩ => (hKO hy).2 i s hs.symm
    exact ⟨h8, h7.isTransverseAt hdir h.isSteady_field.contMDiff h.dotProduct_self h8⟩
  obtain ⟨c, hc, hle⟩ := h.isSteady_field.exists_le_normalVector (he := he) hdir h.isSteady
    (v₀ := v₁) (v₁ := v₂) (x := σ₁) (x' := σ₂)
    (fun y => by
      simpa [Function.comp_def] using ((h1 y).1.prodMk_nhds (h1 y).2).comp tendsto_neg_atBot_atTop)
    (fun y => by simpa using (h4 y).1.prodMk_nhds (h4 y).2) hK.isClosed fun y hy p hp h0 => by
      rcases hp with ⟨t, rfl⟩ | rfl | rfl
      exacts [(key h t hy h0).2, (key h3 0 hy h0).2, (key h6 0 hy h0).2]
  obtain ⟨C, hC, hd⟩ := exists_dist_le_mul_norm (he := he) h.isSteady.contMDiff hκ hA hAK hc
    fun t y hy hy' => hle t y hy hy' _ (h.imQ_mul t y)
  refine ⟨C, hC, fun t y hy hyC => ?_⟩
  obtain ⟨q, hqK, hq0, hq⟩ := hd t y hy hyC
  exact ⟨q, .inl ⟨(key h q.1 hqK hq0).1, (hKO hqK).1⟩, hq⟩

end SeibergWitten.VortexEnd
