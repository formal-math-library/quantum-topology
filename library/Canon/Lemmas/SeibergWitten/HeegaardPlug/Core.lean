/-
The plug as a subset of the three-manifold.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Basic

/-!
# The plug as a subset

* `SeibergWitten.HeegaardPlug.Plug.isClosed_core`: the plug is closed.
* `SeibergWitten.HeegaardPlug.Plug.core_mem_nhds`: it is a neighbourhood of the points that do not
  come from the ellipsoid.
-/

open Filter Manifold Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M X S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {μ : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p [⋀^Fin 1]→L[ℝ] ℝ}
  {β : OpenPartialHomeomorph (ℂ × ℝ) X}

/-- The plug is a neighbourhood of the points that do not come from the ellipsoid. -/
theorem Plug.core_mem_nhds [T2Space M] [CompactSpace X] (hβ : cylinder 1 0 3 ⊆ β.source)
    (P : Plug o ι a b c μ β) {x : M} (hx : x ∉ P.outer.target) : core β P.outer ∈ 𝓝 x := by
  set V : Set (ℂ × ℝ) := ball 0 1 ×ˢ Ioo 0 3
  have hV : V ⊆ cylinder 1 0 3 := prod_mono ball_subset_closedBall Ioo_subset_Icc_self
  have h1 : IsClosed (β '' V)ᶜ :=
    (β.isOpen_image_of_subset_source (isOpen_ball.prod isOpen_Ioo) (hV.trans hβ)).isClosed_compl
  have h2 : (β '' V)ᶜ ⊆ P.outer.source := by
    rw [P.outer_source]
    refine compl_subset_compl.2 (image_mono (prod_mono (closedBall_subset_ball (by norm_num)) ?_))
    exact Icc_subset_Ioo (by norm_num) (by norm_num)
  have h3 : IsClosed (P.outer '' (β '' V)ᶜ) :=
    (h1.isCompact.image_of_continuousOn (P.outer.continuousOn.mono h2)).isClosed
  refine mem_of_superset (h3.isOpen_compl.mem_nhds fun h => hx ?_) (compl_subset_compl.2
    (image_mono (compl_subset_compl.2 (image_mono hV))))
  obtain ⟨y, hy, rfl⟩ := h
  exact P.outer.map_source (h2 hy)

/-- The plug is closed. -/
theorem Plug.isClosed_core [T2Space X] (hβ : cylinder 1 0 3 ⊆ β.source) (P : Plug o ι a b c μ β) :
    IsClosed (core β P.outer) := by
  have h1 : IsClosed (β '' cylinder 1 0 3) := (((isCompact_closedBall _ _).prod
    isCompact_Icc).image_of_continuousOn (β.continuousOn.mono hβ)).isClosed
  refine (P.outer.isOpen_image_of_subset_source h1.isOpen_compl ?_).isClosed_compl
  rw [P.outer_source]
  exact compl_subset_compl.2 (image_mono (prod_mono (closedBall_subset_closedBall (by norm_num))
    (Icc_subset_Icc (by norm_num) (by norm_num))))

/-- The points of the plug that come from the ellipsoid lie in the box. -/
theorem Plug.exists_of_mem_core (P : Plug o ι a b c μ β) {x : X} (hx : x ∈ P.outer.source)
    (h : P.outer x ∈ core β P.outer) :
    ∃ p ∈ cylinder 1 0 3 \ cylinder (1 / 2) (1 / 2) (5 / 2), β p = x := by
  by_contra! h'
  rw [P.outer_source] at hx
  exact h ⟨x, fun ⟨p, hp, hpx⟩ => h' p ⟨hp, fun hp' => hx ⟨p, hp', hpx⟩⟩ hpx, rfl⟩

end SeibergWitten.HeegaardPlug
