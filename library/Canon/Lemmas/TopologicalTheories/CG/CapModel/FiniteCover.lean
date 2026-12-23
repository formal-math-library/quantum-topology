/-
Finite coverings of compact topological manifolds with boundary.
-/
import Canon.Lemmas.Covering.FiniteCoveringManifold
import Canon.Lemmas.Duality.OrientationPullback
import Canon.Lemmas.TopologicalTheories.CG.CapModel.Orientation
import Canon.Lemmas.Manifold3.MoebiusInessential
import Canon.Lemmas.TopManifold.OrientationChains

/-!
# Finite coverings of compact manifolds

The space of a covering with finite fibres of a compact topological manifold is one, with the
boundary over the boundary, and it is oriented if the base is.

## Main results

* `FarTopology.CG.compactSpace_of_finite_fibres`: compactness.
* `FarTopology.CG.isTopologicalManifold_of_isCoveringMap`: the manifold.
* `FarTopology.CG.boundary_eq_preimage_of_isCoveringMap`: its boundary.
* `FarTopology.CG.nonempty_orientation_of_isCoveringMap`: its orientation.
-/

open Set Filter Topology AlgebraicTopology TopManifold

noncomputable section

namespace FarTopology.CG

variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X] {p : C(E, X)} {n : ℕ} [NeZero n]

/-- A covering with finite fibres of a compact Hausdorff space has a compact space. -/
theorem compactSpace_of_finite_fibres [CompactSpace X] [T2Space X] (hp : IsCoveringMap p)
    (hfin : ∀ x, Finite (p ⁻¹' {x})) : CompactSpace E := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds.2 fun u _ => ?_⟩
  obtain ⟨x, -, hx⟩ := isCompact_univ.ultrafilter_le_nhds (u.map p) (by simp)
  rw [Ultrafilter.coe_map] at hx
  obtain ⟨U, hxU, hUo, -, H, hH⟩ := (hp x).2
  obtain ⟨K, hKx, hKU, hK⟩ := local_compact_nhds (hUo.mem_nhds hxU)
  have : Finite ↥(p ⁻¹' {x}) := hfin x
  let K' : Set U := Subtype.val ⁻¹' K
  have hK' : IsCompact K' := IsInducing.subtypeVal.isCompact_preimage' hK
    (by rwa [Subtype.range_coe])
  have hcpt : IsCompact (p ⁻¹' K) := by
    have h := ((hK'.prod isCompact_univ).image H.symm.continuous).image continuous_subtype_val
    convert h using 1
    ext b
    constructor
    · intro hb
      refine ⟨⟨b, hKU hb⟩, ⟨H ⟨b, hKU hb⟩, ⟨?_, mem_univ _⟩, H.symm_apply_apply _⟩, rfl⟩
      show (H ⟨b, hKU hb⟩).1.1 ∈ K
      rw [hH]
      exact hb
    · rintro ⟨_, ⟨⟨z, j⟩, ⟨hz, -⟩, rfl⟩, rfl⟩
      show p (H.symm (z, j)).1 ∈ K
      rw [← hH (H.symm (z, j)), H.apply_symm_apply]
      exact hz
  obtain ⟨v, -, hv⟩ := hcpt.ultrafilter_le_nhds u (le_principal_iff.2 (hx hKx))
  exact ⟨v, mem_univ _, hv⟩

/-- **The manifold.** -/
theorem isTopologicalManifold_of_isCoveringMap [CompactSpace X] (hX : IsTopologicalManifold n X)
    (hp : IsCoveringMap p) (hfin : ∀ x, Finite (p ⁻¹' {x})) : IsTopologicalManifold n E := by
  have := hX.t2Space
  have := compactSpace_of_finite_fibres hp hfin
  have : T2Space E := IsCoveringMap.t2Space (p := p) hp
  refine isTopologicalManifold_of_compactSpace fun y => ?_
  obtain ⟨e, hy, he⟩ := hp.isLocalHomeomorph y
  obtain ⟨Φ, hΦ⟩ := hX.exists_halfSpace_chart (p y)
  exact ⟨e.trans Φ, hy, show e y ∈ Φ.source by rwa [← he]⟩

/-- The boundary lies over the boundary. -/
theorem boundary_eq_preimage_of_isCoveringMap (hp : IsCoveringMap p) :
    boundary n E = p ⁻¹' boundary n X :=
  Set.ext fun y => (mem_boundary_iff_of_isLocalHomeomorph hp.isLocalHomeomorph y).symm

/-- **The orientation.** -/
theorem nonempty_orientation_of_isCoveringMap [CompactSpace X] {d : ℕ}
    (hX : IsTopologicalManifold (d + 1) X) (hp : IsCoveringMap p)
    (hfin : ∀ x, Finite (p ⁻¹' {x})) (μ : Orientation (d + 1) X) :
    Nonempty (Orientation (d + 1) E) := by
  have hE := isTopologicalManifold_of_isCoveringMap hX hp hfin
  have := hX.t2Space
  obtain ⟨O, hO, -⟩ := μ.exists_isOrientation hX
  let π : C(↥(manifoldInterior (d + 1) E), ↥(manifoldInterior (d + 1) X)) :=
    ⟨fun z => ⟨p z.1, fun h => z.2 ((mem_boundary_iff_of_isLocalHomeomorph
        hp.isLocalHomeomorph z.1).1 h)⟩,
      (p.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hπ : IsLocalHomeomorph π :=
    IsLocalHomeomorph.of_comp (g := Subtype.val) (f := π)
      (hp.isLocalHomeomorph.comp
        hE.isOpen_manifoldInterior.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
      hX.isOpen_manifoldInterior.isOpenEmbedding_subtypeVal.isLocalHomeomorph π.continuous
  exact nonempty_orientation_of_isOrientation hE (hO.pullback hπ)

end FarTopology.CG

end
