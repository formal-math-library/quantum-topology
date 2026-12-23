/-
No simplex of an ideal triangulation can be folded onto itself.
-/
import Canon.Lemmas.Links2.OrientedEdge
import Canon.Lemmas.NormalSurface.Gluing.NoReversedEdge
import Canon.Lemmas.TopManifold.Basic.Basic
import Canon.Ptolemy.ToManifold

/-!
# Ideal triangulations without a condition on folded simplices

An ideal triangulation of a compact 3-manifold `M` is given by tetrahedra with their faces glued in
pairs and a homeomorphism of the glued space onto `M` with each boundary component collapsed that
takes the vertices onto the cone points.  `CollapsedIdealTriangulation` asks moreover that no
simplex is folded onto itself.  This is automatic: the midpoint of an edge that is glued to itself
reversed has no chart, and off the cone points the collapsed manifold has charts.

## Main results

* `BoundaryCollapse.exists_chart`: a point that is no cone point has a chart in `ℝ³`.
* `TetrahedralGluing.injectiveOnInteriors_of_homeomorph`: no simplex is folded.
* `CollapsedIdealTriangulation.exists_gluing_eq_iff`: the gluings of ideal triangulations.
-/

open Set TopManifold Topology
open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- A point of the collapsed manifold that is no cone point has a chart in `ℝ³`. -/
theorem BoundaryCollapse.exists_chart {z : BoundaryCollapse M} (hz : z ∉ conePoints M) :
    ∃ Φ : OpenPartialHomeomorph (BoundaryCollapse M) (EuclideanSpace ℝ (Fin 3)), z ∈ Φ.source := by
  obtain ⟨x, rfl⟩ := Quot.exists_rep z
  have hx : x ∉ (𝓡∂ 3).boundary M := fun h => hz ⟨x, h, rfl⟩
  obtain ⟨Ψ, hΨ⟩ := (exists_chart_of_mem_source _
    (mem_chart_source (EuclideanHalfSpace 3) x)).resolve_right fun ⟨Ψ, h, h0⟩ =>
      hx ((Brouwer.isBoundaryPoint_halfSpace_iff Ψ h).2 h0)
  have hU := isOpen_compl_conePoints (M := M)
  have hV : IsOpen (Quot.mk _ ⁻¹' (conePoints M)ᶜ : Set M) := hU.preimage continuous_quot_mk
  let y : (Quot.mk _ ⁻¹' (conePoints M)ᶜ : Set M) := ⟨x, hz⟩
  have : Nonempty (Quot.mk _ ⁻¹' (conePoints M)ᶜ : Set M) := ⟨y⟩
  have hf : IsOpenEmbedding (Subtype.val ∘ interiorHomeo hU) :=
    hU.isOpenEmbedding_subtypeVal.comp (interiorHomeo hU).isOpenEmbedding
  refine ⟨(hf.toOpenPartialHomeomorph _).symm.trans
    ((hV.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans Ψ), ?_⟩
  have hy : (hf.toOpenPartialHomeomorph _).symm (Quot.mk _ x : BoundaryCollapse M) = y :=
    (hf.toOpenPartialHomeomorph _).left_inv (x := y) (by simp)
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source]
  exact ⟨⟨y, mem_univ _, rfl⟩, mem_univ _, by rw [hy]; exact hΨ⟩

namespace TetrahedralGluing

/-- A gluing without reversed edges folds no simplex. -/
theorem HasNoReversedEdge.injectiveOnInteriors {τ : Type} {g : TetrahedralGluing τ}
    (h : g.HasNoReversedEdge) : g.InjectiveOnInteriors := by
  refine Published2.OrientedEdge.noneReversed_iff.1
    (Published2.OrientedEdge.noneReversed_iff_eqvGen.2 fun t b c hbc h' => h t b c hbc ?_)
  refine Quot.eqvGen_sound (h'.mono fun x y ⟨a, hb, hc, ht, hb', hc'⟩ => ⟨a, hb, hc, ?_⟩)
  rw [ht, hb', hc']

/-- **No simplex is folded** if the glued space is a 3-manifold with its boundary components
collapsed and the vertices are the cone points. -/
theorem injectiveOnInteriors_of_homeomorph {τ : Type} (g : TetrahedralGluing τ)
    (e : g.space ≃ₜ BoundaryCollapse M)
    (he : e '' range (fun x : τ × Fin 4 => g.vertex x.1 x.2) = BoundaryCollapse.conePoints M) :
    g.InjectiveOnInteriors := by
  refine (g.hasNoReversedEdge_of_forall_exists_chart fun z hz => ?_).injectiveOnInteriors
  obtain ⟨Φ, hΦ⟩ := BoundaryCollapse.exists_chart (z := e z) fun h => by
    rw [← he] at h
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := h
    exact hz x.1 x.2 (e.injective hx).symm
  exact ⟨e.transOpenPartialHomeomorph Φ, hΦ⟩

end TetrahedralGluing

/-- **The gluings of ideal triangulations** of a compact 3-manifold are those whose space is the
manifold with its boundary components collapsed, by a homeomorphism that takes the vertices onto
the cone points. -/
theorem CollapsedIdealTriangulation.exists_gluing_eq_iff {n : ℕ} (g : TetrahedralGluing (Fin n)) :
    (∃ T : CollapsedIdealTriangulation M,
        (⟨T.n, T.gluing⟩ : Σ n, TetrahedralGluing (Fin n)) = ⟨n, g⟩) ↔
      ∃ e : g.space ≃ₜ BoundaryCollapse M,
        e '' range (fun x : Fin n × Fin 4 => g.vertex x.1 x.2) = BoundaryCollapse.conePoints M := by
  constructor
  · rintro ⟨T, hT⟩
    obtain ⟨rfl, hT⟩ := Sigma.mk.inj_iff.1 hT
    obtain rfl := eq_of_heq hT
    exact ⟨T.homeo, T.image_vertices⟩
  · rintro ⟨e, he⟩
    exact ⟨⟨n, g, g.injectiveOnInteriors_of_homeomorph e he, e, he⟩, rfl⟩
