/-
A surface flat in some smooth structure is made smooth by a homeomorphism.
-/
import Canon.Lemmas.Manifold.ChartTransport
import Canon.Lemmas.Manifold.SideFlow
import Canon.Topology.ThreeManifold.Moise.Proofs.Smooth.Family
import Canon.Topology.ThreeManifold.SmoothUniqueness.Proofs
import Mathlib.Topology.Metrizable.Urysohn

/-!
# From a smooth structure to a homeomorphism

Let a family of compatible charts near the boundary of a set `P` in a smooth three-manifold show `P`
as a half-space, and let it contain the smooth charts of an open set.  Then a homeomorphism fixed in
that open set makes the boundary smooth.

Route: the family extends to a smooth structure of the manifold (Moise), and the identity is a local
diffeomorphism between the two structures on the open set, so it is changed off it to a
diffeomorphism (Munkres, Whitehead).

## Main results

* `SurfaceSmoothing.exists_homeomorph_of_smoothCharts`
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace SurfaceSmoothing

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

universe u

variable {M : Type u} [TopologicalSpace M]

/-- A smooth family covering a space makes a copy of the space a smooth manifold. -/
theorem exists_smoothCopy {A : Set (OpenPartialHomeomorph M E3)}
    (hA : Manifold3.SmoothlyRelated A A univ) (hcov : ∀ x, ∃ e ∈ A, x ∈ e.source) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (_ : ChartedSpace E3 N) (_ : IsManifold (𝓡 3) ∞ N)
      (G : N ≃ₜ M), ∀ e ∈ A, Manifold.chartMap G.symm e ∈ atlas E3 N := by
  obtain ⟨cs, hcs, hcA⟩ := Manifold3.exists_chartedSpace_of_smoothCharts hA hcov
  refine ⟨M, _, cs, hcs, .refl M, fun e he => ?_⟩
  show _ ∈ cs.atlas
  rw [hcA, show Manifold.chartMap (Homeomorph.refl M).symm e = e from e.refl_trans]
  exact he

variable [ChartedSpace E3 M]

private theorem restrOpen_mem_maximalAtlas {e : OpenPartialHomeomorph M E3}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) {s : Set M} (hs : IsOpen s) :
    e.restrOpen s hs ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M := by
  have := restr_mem_maximalAtlas (contDiffGroupoid ∞ (𝓡 3)) he hs
  simp only [OpenPartialHomeomorph.restr, hs.interior_eq] at this
  exact this

/-- A homeomorphism that carries a smooth chart to a smooth chart is a local diffeomorphism. -/
private theorem isLocalDiffeomorphAt_of_chartMap {N : Type*} [TopologicalSpace N]
    [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N] (G : N ≃ₜ M) {e : OpenPartialHomeomorph M E3}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M)
    (hc : Manifold.chartMap G.symm e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N) {x : N}
    (hx : G x ∈ e.source) : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ G x := by
  set c := Manifold.chartMap G.symm e with hce
  have hcs : ∀ z, z ∈ c.source ↔ G z ∈ e.source := fun z => by
    rw [hce, Manifold.chartMap_source]
    exact ⟨fun ⟨y, hy, h⟩ => by rwa [← h, G.apply_symm_apply],
      fun h => ⟨_, h, G.symm_apply_apply z⟩⟩
  refine ⟨{ toPartialEquiv := (c.trans e.symm).toPartialEquiv
            open_source := (c.trans e.symm).open_source
            open_target := (c.trans e.symm).open_target
            contMDiffOn_toFun := (contMDiffOn_symm_of_mem_maximalAtlas he).comp
              ((contMDiffOn_of_mem_maximalAtlas hc).mono fun z hz => hz.1) fun z hz => hz.2
            contMDiffOn_invFun := (contMDiffOn_symm_of_mem_maximalAtlas hc).comp
              ((contMDiffOn_of_mem_maximalAtlas he).mono fun z hz => hz.1) fun z hz => hz.2 },
    ⟨(hcs x).2 hx, e.map_source hx⟩, fun z hz => ?_⟩
  exact (e.left_inv ((hcs z).1 hz.1)).symm

variable [IsManifold (𝓡 3) ∞ M] [T2Space M] [SecondCountableTopology M] {P : Set M}

/-- Let a family of compatible charts near the boundary of a set show it as a half-space, and let it
contain the smooth charts of an open set.  A homeomorphism fixed in that set makes the boundary
smooth. -/
theorem exists_homeomorph_of_smoothCharts {u : M → ℝ} (hu : Continuous u) {a b : ℝ} (hab : a < b)
    {A : Set (OpenPartialHomeomorph M E3)} (hA : Manifold3.SmoothlyRelated A A univ)
    (h₁ : Manifold3.restrictCharts (IsManifold.maximalAtlas (𝓡 3) ∞ M)
      (isOpen_lt hu continuous_const : IsOpen {x | u x < b}) ⊆ A)
    (h₂ : ∀ x ∈ frontier P, ∃ e ∈ A, x ∈ e.source ∧ e x 0 = 0 ∧ e.IsImage P {v | 0 ≤ v 0}) :
    ∃ h : M ≃ₜ M, (∀ x, u x ≤ a → h x = x) ∧
      ∀ x ∈ frontier P, Manifold.IsSmoothSideAt 3 (h '' P) (h x) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E3 M
  have hcA : ∀ x, u x ≤ a → ∃ e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M,
      e.restrOpen {x | u x < b} (isOpen_lt hu continuous_const) ∈ A ∧
        x ∈ (e.restrOpen {x | u x < b} (isOpen_lt hu continuous_const)).source := fun x hx =>
    ⟨chartAt E3 x, IsManifold.chart_mem_maximalAtlas x,
      h₁ ⟨_, IsManifold.chart_mem_maximalAtlas x, rfl⟩, mem_chart_source E3 x, hx.trans_lt hab⟩
  set O : Set M := ⋃ e ∈ A, e.source with hO
  have hOo : IsOpen O := isOpen_biUnion fun e _ => e.open_source
  obtain ⟨w, hw0, hw1, -⟩ := exists_continuous_zero_one_of_isClosed hOo.isClosed_compl
    (isClosed_frontier.union (isClosed_le hu continuous_const) : IsClosed
      (frontier P ∪ {x | u x ≤ a})) (disjoint_compl_left_iff_subset.2 (by
        rintro x (hx | hx)
        · obtain ⟨e, he, hxe, -⟩ := h₂ x hx
          exact mem_biUnion he hxe
        · obtain ⟨e, -, he, hxe⟩ := hcA x hx
          exact mem_biUnion he hxe))
  obtain ⟨F, hF, hcov, hAF⟩ := Manifold3.exists_smoothCharts_extend
    (fun x => ⟨chartAt E3 x, mem_chart_source E3 x⟩) hA w.continuous (a := 0) (b := 1 / 2)
    (by norm_num) fun x hx => by
      have : x ∈ O := not_not.1 fun hx' => hx.ne' (hw0 hx')
      simpa [hO] using this
  obtain ⟨N, _, _, _, G, hG⟩ := exists_smoothCopy hF hcov
  have : T2Space N := G.isEmbedding.t2Space
  have : SecondCountableTopology N := G.isEmbedding.secondCountableTopology
  let V : Set M := {x | 1 / 2 < w x}
  have hV : IsOpen V := isOpen_lt continuous_const w.continuous
  have hmem : ∀ e ∈ A, Manifold.chartMap G.symm (e.restrOpen V hV) ∈
      IsManifold.maximalAtlas (𝓡 3) ∞ N := fun e he =>
    IsManifold.subset_maximalAtlas (hG _ (hAF ⟨e, he, rfl⟩))
  have hsrc : ∀ e ∈ A, ∀ x ∈ e.source, x ∈ frontier P ∨ u x ≤ a →
      G.symm x ∈ (Manifold.chartMap G.symm (e.restrOpen V hV)).source := fun e he x hx hx' => by
    rw [Manifold.chartMap_source]
    refine mem_image_of_mem _ ⟨hx, ?_⟩
    show 1 / 2 < w x
    rw [hw1 hx', Pi.one_apply]
    norm_num
  obtain ⟨Φ, hΦ⟩ := Manifold3.SmoothUniqueness.exists_diffeomorph_eqOn G
    (isClosed_le (hu.comp G.continuous) continuous_const : IsClosed {x | u (G x) ≤ a})
    fun x hx => by
      obtain ⟨e, he, heA, hxe⟩ := hcA (G x) hx
      refine isLocalDiffeomorphAt_of_chartMap G (restrOpen_mem_maximalAtlas
        (restrOpen_mem_maximalAtlas he _) _) (hmem _ heA) ?_
      have h3 := hsrc _ heA _ hxe (.inr hx)
      rw [Manifold.chartMap_source] at h3
      obtain ⟨y, hy, hyx⟩ := h3
      exact G.symm.injective hyx ▸ hy
  refine ⟨G.symm.trans Φ.toHomeomorph, fun x hx => ?_, fun x hx => ?_⟩
  · have h3 : u (G (G.symm x)) ≤ a := by rwa [G.apply_symm_apply]
    exact (hΦ h3).trans (G.apply_symm_apply x)
  · obtain ⟨e, he, hxe, he0, heP⟩ := h₂ x hx
    have h3 := hsrc e he x hxe (.inl hx)
    refine ⟨_, Manifold.chartMap_mem_maximalAtlas Φ le_rfl (hmem e he), ?_, ?_, fun y hy => ?_⟩
    · rw [Manifold.chartMap_source]
      exact mem_image_of_mem _ h3
    · show e (G (Φ.symm (Φ (G.symm x)))) 0 = 0
      rw [Φ.symm_apply_apply, G.apply_symm_apply, he0]
    · rw [Manifold.chartMap_source, Manifold.chartMap_source] at hy
      obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hy
      show e (G (Φ.symm (Φ (G.symm z)))) ∈ _ ↔ _
      rw [Φ.symm_apply_apply, G.apply_symm_apply, heP hz.1]
      exact ((G.symm.trans Φ.toHomeomorph).injective.mem_set_image (s := P) (a := z)).symm

end SurfaceSmoothing
