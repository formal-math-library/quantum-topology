/-
Charts of holomorphic curves that are given in two parts.
-/
import Canon.Lemmas.EmbeddedContact.Flat.FrameCoordinates
import Canon.Lemmas.SeibergWitten.VortexSurface.SurfaceChart

/-!
# Charts in two parts

A chart of a holomorphic curve may be given by different formulas on two open sets. We show that it
is one chart if the formulas agree where both hold.

## Main result

* `SeibergWitten.VortexSurface.IsSurfaceChart.union`: **two parts** of a chart.
-/

open Set Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : ℝ → Y → Fin 3 → ℝ} {K K' : ℝ}
  {U U' : Set ℂ} {F F' : ℂ → ℝ × Y} {E E' : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {A A' B B' C C' : ℂ → ℂ →L[ℝ] ℂ}

/-- The same chart on a smaller set, with weaker bounds. -/
theorem IsSurfaceChart.mono (h : IsSurfaceChart he v K U F E A B C) (hU : IsOpen U') (hUU : U' ⊆ U)
    (hK : K ≤ K') : IsSurfaceChart he v K' U' F E A B C where
  isOpen := hU
  injOn := h.injOn.mono hUU
  exists_isComplexChart z hz := by
    obtain ⟨N, G, J, hG, hzN, h1⟩ := h.exists_isComplexChart z (hUU hz)
    exact ⟨N ∩ Prod.fst ⁻¹' U', G, J, ⟨hG.isOpen.inter (hU.preimage continuous_fst),
      hG.contMDiffOn.mono inter_subset_left, hG.contDiffOn.mono inter_subset_left,
      fun x hx => hG.leftMul_apply x hx.1⟩, ⟨hzN, hz⟩, fun x hx => ⟨hx.2, (h1 x hx.1).2⟩⟩
  norm_le z hz a b q ha := by
    obtain ⟨h1, h2⟩ := h.norm_le z (hUU hz) a b q ha
    exact ⟨h1.trans (by gcongr), h2.trans (by gcongr)⟩

/-- The same chart in other words. -/
theorem IsSurfaceChart.congr (h : IsSurfaceChart he v K U F E A B C)
    (hF : ∀ z ∈ U, F' z = F z ∧ E' z = E z ∧ A' z = A z ∧ B' z = B z ∧ C' z = C z) :
    IsSurfaceChart he v K U F' E' A' B' C' where
  isOpen := h.isOpen
  injOn := h.injOn.congr fun z hz => (hF z hz).1.symm
  exists_isComplexChart z hz := by
    obtain ⟨N, G, J, hG, hzN, h1⟩ := h.exists_isComplexChart z hz
    refine ⟨N, G, J, hG, hzN, fun x hx => ?_⟩
    obtain ⟨hxU, h2⟩ := h1 x hx
    obtain ⟨hF1, hE1, hA1, hB1, hC1⟩ := hF x hxU
    rw [hF1, hE1, hA1, hB1, hC1]
    exact ⟨hxU, h2⟩
  norm_le z hz a b q ha := by
    obtain ⟨hF1, hE1, -⟩ := hF z hz
    have h2 : F' =ᶠ[𝓝 z] F :=
      Filter.eventuallyEq_of_mem (h.isOpen.mem_nhds hz) fun x hx => (hF x hx).1
    rw [hE1]
    refine h.norm_le z hz a b q ?_
    rw [← hF1]
    exact (congrArg (fun L : ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) => L a)
      h2.mfderiv_eq).symm.trans ha

/-- A chart depends only on the field and the frame near the curve. -/
theorem IsSurfaceChart.congr_field {e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ} {v' : ℝ → Y → Fin 3 → ℝ}
    (h : IsSurfaceChart he v K U F E A B C)
    (hev : ∀ z ∈ U, ∀ᶠ x in 𝓝 (F z), v' x.1 x.2 = v x.1 x.2 ∧ ∀ k, e' k x.2 = e k x.2) :
    IsSurfaceChart he' v' K U F E A B C := by
  have ht {p : ℝ × Y} (hp : ∀ k, e' k p.2 = e k p.2) (q : ℍ[ℝ]) :
      tangentVector e' p q = tangentVector e p q := by
    simp only [tangentVector, hp]
    rfl
  refine ⟨h.isOpen, h.injOn, fun z hz => ?_, fun z hz a b q ha =>
    h.norm_le z hz a b q (ha.trans (ht (hev z hz).self_of_nhds.2 q))⟩
  obtain ⟨N, G, J, hG, hzN, h1⟩ := h.exists_isComplexChart z hz
  let O := interior {x : ℝ × Y | v' x.1 x.2 = v x.1 x.2 ∧ ∀ k, e' k x.2 = e k x.2}
  refine ⟨N ∩ G ⁻¹' O, G, J, ⟨hG.contMDiffOn.continuousOn.isOpen_inter_preimage hG.isOpen
    isOpen_interior, hG.contMDiffOn.mono inter_subset_left, hG.contDiffOn.mono inter_subset_left,
    fun x hx a => ?_⟩, ⟨hzN, ?_⟩, fun x hx => ?_⟩
  · obtain ⟨h2, h3⟩ := interior_subset hx.2
    rw [EmbeddedContact.Flat.leftMul_congr (he := he) h3 h2]
    exact hG.leftMul_apply x hx.1 a
  · show G (z, 0) ∈ O
    rw [(h1 z hzN).2.1]
    exact mem_interior_iff_mem_nhds.2 (hev z hz)
  · obtain ⟨h2, h3, h4, h5⟩ := h1 x hx.1
    exact ⟨h2, h3, fun b => (h4 b).trans (ht (hev x h2).self_of_nhds.2 _).symm, h5⟩

/-- **Two parts** of a chart. -/
theorem IsSurfaceChart.union (h : IsSurfaceChart he v K U F E A B C)
    (h' : IsSurfaceChart he v K U' F E A B C) (hF : InjOn F (U ∪ U')) :
    IsSurfaceChart he v K (U ∪ U') F E A B C where
  isOpen := h.isOpen.union h'.isOpen
  injOn := hF
  exists_isComplexChart := by
    rintro z (hz | hz)
    · obtain ⟨N, G, J, hG, hzN, h1⟩ := h.exists_isComplexChart z hz
      exact ⟨N, G, J, hG, hzN, fun x hx => ⟨.inl (h1 x hx).1, (h1 x hx).2⟩⟩
    · obtain ⟨N, G, J, hG, hzN, h1⟩ := h'.exists_isComplexChart z hz
      exact ⟨N, G, J, hG, hzN, fun x hx => ⟨.inr (h1 x hx).1, (h1 x hx).2⟩⟩
  norm_le z hz := hz.elim (h.norm_le z) (h'.norm_le z)

end SeibergWitten.VortexSurface
