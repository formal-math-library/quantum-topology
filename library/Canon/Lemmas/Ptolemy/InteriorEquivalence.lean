/-
The complement of the vertices of a triangulation inside the manifold.
-/
import Canon.Lemmas.Ptolemy.ComplementMap
import Canon.Lemmas.TopManifold.CollarInterior

/-!
# The complement of the vertices and the manifold

For a triangulation of a compact manifold with collapsed boundary the map of the complement of the
vertices into the manifold is an embedding into the interior. The manifold can be pushed into
its interior along a collar, and small loops in a manifold are null-homotopic.

## Main results

* `TetrahedralGluing.isEmbedding_complementMap`: the map is an embedding.
* `TetrahedralGluing.mk_complementMap`: the map, followed by the collapse, is the triangulation.
* `TetrahedralGluing.exists_push_and_collar`: the push and the collar.
* `Topology.exists_nhds_loop_null`: small loops are null-homotopic.
-/

noncomputable section

open Set Topology
open scoped Manifold unitInterval

universe u v

namespace Topology

/-- Every point of a manifold has a neighbourhood in which loops are null-homotopic in the
manifold. -/
theorem exists_nhds_loop_null {n : ℕ} [NeZero n] {Y : Type u} [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace n) Y] (y : Y) :
    ∃ B ∈ 𝓝 y, ∀ (a : Y) (γ : Path a a), range γ ⊆ B → γ.Homotopic (Path.refl a) := by
  set Φ := chartAt (EuclideanHalfSpace n) y
  have hy : y ∈ Φ.source := mem_chart_source _ y
  obtain ⟨U, hU, hUT⟩ := isOpen_induced_iff.1 Φ.open_target
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU (Φ y).1
    (show Φ y ∈ Subtype.val ⁻¹' U by rw [hUT]; exact Φ.map_source hy)
  refine ⟨Φ.source ∩ Φ ⁻¹' {z | dist z.1 (Φ y).1 < r}, Filter.inter_mem
    (Φ.open_source.mem_nhds hy) ((Φ.continuousAt hy).preimage_mem_nhds
      ((isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const).mem_nhds
        (by simpa using hr))), fun a γ hγ => ?_⟩
  have ha : a ∈ Φ.source ∧ dist (Φ a).1 (Φ y).1 < r := hγ ⟨0, γ.source⟩
  have hγ' : ∀ s, γ s ∈ Φ.source ∧ dist (Φ (γ s)).1 (Φ y).1 < r := fun s => hγ (mem_range_self s)
  have hmem : ∀ p : I × I, 0 ≤ ((1 - (p.1 : ℝ)) • (Φ (γ p.2)).1 + (p.1 : ℝ) • (Φ a).1) 0 := by
    intro p
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have := p.1.2.1; have := p.1.2.2; have := (Φ (γ p.2)).2; have := (Φ a).2
    positivity
  let L : I × I → EuclideanHalfSpace n := fun p => ⟨_, hmem p⟩
  have hLc : Continuous L := by
    have h1 : Continuous fun u => (Φ (γ u)).1 := continuous_subtype_val.comp
      (Φ.continuousOn.comp_continuous γ.continuous fun s => (hγ' s).1)
    refine Continuous.subtype_mk ?_ _
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (h1.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
  have hLT : ∀ p, L p ∈ Φ.target := fun p => by
    rw [← hUT]
    exact hball (convex_ball (Φ y).1 r (hγ' p.2).2 ha.2 (sub_nonneg.2 p.1.2.2) p.1.2.1
      (sub_add_cancel _ _))
  refine ⟨{ toFun := fun p => Φ.symm (L p),
            continuous_toFun := Φ.symm.continuousOn.comp_continuous hLc hLT,
            map_zero_left := fun s => ?_, map_one_left := fun s => ?_, prop' := ?_ }⟩
  · have : L (0, s) = Φ (γ s) := Subtype.ext (by simp [L])
    simp only [this, Φ.left_inv (hγ' s).1]; rfl
  · have : L (1, s) = Φ a := Subtype.ext (by simp [L])
    simp only [this, Φ.left_inv ha.1]; rfl
  · intro s p hp
    have hp' : γ p = a := by rcases hp with rfl | rfl <;> simp
    have : L (s, p) = Φ a := Subtype.ext (by simp [L, hp', ← add_smul])
    show Φ.symm (L (s, p)) = γ p
    rw [this, Φ.left_inv ha.1, hp']

end Topology

namespace TetrahedralGluing

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] {τ : Type v}
  (g : TetrahedralGluing τ) (h : g.space ≃ₜ BoundaryCollapse M)
  (hcone : BoundaryCollapse.conePoints M ⊆ h '' g.idealVertices)

lemma mk_complementMap (z : ↥(g.idealVerticesᶜ)) :
    (Quot.mk _ (g.complementMap h hcone z) : BoundaryCollapse M) = h z.1 :=
  congrArg Subtype.val ((BoundaryCollapse.interiorHomeo (M := M) _).apply_symm_apply _)

lemma notMem_boundary_complementMap (z : ↥(g.idealVerticesᶜ)) :
    g.complementMap h hcone z ∉ (𝓡∂ 3).boundary M := fun hb => by
  obtain ⟨v, hv, he⟩ := hcone
    ⟨g.complementMap h hcone z, hb, g.mk_complementMap h hcone z⟩
  exact z.2 (h.injective he ▸ hv)

lemma isEmbedding_complementMap : IsEmbedding (g.complementMap h hcone) :=
  IsEmbedding.subtypeVal.comp (g.vertexComplementHomeo h hcone).isEmbedding

/-- The manifold can be pushed off its boundary, and the boundary has a collar. -/
theorem exists_push_and_collar [CompactSpace M] [T2Space M] :
    (∃ G : C(M × I, M), (∀ x, G (x, 0) = x) ∧ (∀ x, G (x, 1) ∉ (𝓡∂ 3).boundary M) ∧
      ∀ x ∉ (𝓡∂ 3).boundary M, ∀ s, G (x, s) ∉ (𝓡∂ 3).boundary M) ∧
    ∃ k : C((𝓡∂ 3).boundary M × I, M), (∀ a, k (a, 0) = a) ∧
      ∀ a t, k (a, t) ∈ (𝓡∂ 3).boundary M → t = 0 := by
  have hM : TopManifold.IsTopologicalManifold 3 M :=
    TopManifold.isTopologicalManifold_of_compactSpace fun x =>
      ⟨chartAt (EuclideanHalfSpace 3) x, mem_chart_source _ x⟩
  rw [← TopManifold.boundary_eq_modelBoundary]
  obtain ⟨k, -, hk0, hkY, -⟩ := TopManifold.exists_boundaryCollar hM
  exact ⟨TopManifold.exists_push_off_boundary hM, k, hk0, hkY⟩

end TetrahedralGluing

end
