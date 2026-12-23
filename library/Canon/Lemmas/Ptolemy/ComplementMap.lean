/-
A triangulated collapsed manifold off its vertices, mapped into the manifold.
-/
import Canon.Lemmas.FurtherTheory.Ptolemy.Sliding
import Canon.Ptolemy.ToManifold

/-!
# The map from the complement of the vertices into the manifold

Let a glued space of tetrahedra be a 3-manifold `M` with each boundary component collapsed, such
that all cone points are vertices; other vertices may lie over interior points. The complement of
the vertices is then the interior of `M` less these points. If there are none it is the interior,
identified as by `TetrahedralGluing.toManifold`.

## Main definitions and results

* `TetrahedralGluing.complementMap`: the map from the complement of the vertices to `M`.
* `TetrahedralGluing.toManifold_eq`: it is `TetrahedralGluing.toManifold` when the vertices are
  exactly the cone points.
* `TetrahedralGluing.truncatedSpace`, `TetrahedralGluing.collapseTriangles`: the space glued from
  the tetrahedra truncated at all corners, and its map onto the glued space.
-/

noncomputable section

open Set Topology
open scoped Manifold

universe u v

namespace TetrahedralGluing

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] {τ : Type v}
  (g : TetrahedralGluing τ) (h : g.space ≃ₜ BoundaryCollapse M)

/-- If all cone points are vertices, only the vertices are excluded. -/
lemma excludedPoints_eq_idealVertices
    (hcone : BoundaryCollapse.conePoints M ⊆ h '' g.idealVertices) :
    g.excludedPoints h = g.idealVertices :=
  union_eq_left.2 fun z hz => by
    obtain ⟨v, hv, he⟩ := hcone hz
    exact h.injective he ▸ hv

variable (hcone : BoundaryCollapse.conePoints M ⊆ h '' g.idealVertices)

include hcone in
/-- If all cone points are vertices, no point off the vertices goes to a cone point. -/
lemma notMem_conePoints (z : ↥(g.idealVerticesᶜ)) : h z.1 ∉ BoundaryCollapse.conePoints M :=
  fun hz => z.2 ((g.excludedPoints_eq_idealVertices h hcone).subset (Or.inr hz))

/-- If all cone points are vertices, the glued space less its vertices is homeomorphic to the
interior of the manifold less the points over vertices. -/
def vertexComplementHomeo :
    ↥(g.idealVerticesᶜ) ≃ₜ ↥((𝓡∂ 3).interior M \
      {x | h.symm (Quot.mk _ x : BoundaryCollapse M) ∈ g.idealVertices}) :=
  (Homeomorph.setCongr (congrArg compl (g.excludedPoints_eq_idealVertices h hcone).symm)).trans
    ((g.excludedComplementHomeo h).trans
      (Homeomorph.setCongr (by rw [← (𝓡∂ 3).compl_boundary]; rfl)))

/-- The map from the complement of the vertices to the manifold: a point goes to the one interior
point over its image under `h`. -/
def complementMap : C(↥(g.idealVerticesᶜ), M) :=
  ⟨fun z => (g.vertexComplementHomeo h hcone z).1,
    continuous_subtype_val.comp (g.vertexComplementHomeo h hcone).continuous⟩

/-- When the vertices are exactly the cone points the map is the identification of the complement of
the vertices with the interior. -/
theorem toManifold_eq [T2Space M] [CompactSpace M]
    (hv : h '' g.idealVertices = BoundaryCollapse.conePoints M) :
    g.toManifold h hv = g.complementMap h hv.ge :=
  rfl

/-- The space glued from the tetrahedra truncated at all corners, with the same face pairing. -/
abbrev truncatedSpace : Type v :=
  Quot fun x y : Σ _ : τ, truncatedTetrahedron fun _ => True =>
    g.Glued ⟨x.1, x.2.1, x.2.2.1⟩ ⟨y.1, y.2.1, y.2.2.1⟩

/-- The truncated tetrahedra stretched over the whole ones: each truncation triangle is collapsed
to its corner. -/
def collapseTriangles : g.truncatedSpace → g.space :=
  Quot.map (fun x => ⟨x.1, FurtherTheory.slide 1 x.2.1, FurtherTheory.slide_mem x.2.2.1
      (fun k => ((x.2.2.2 k trivial).trans_lt (by norm_num)).ne) (by norm_num)
      fun k => by linarith [x.2.2.2 k trivial]⟩)
    fun x _ ⟨a, ha, ht, hc⟩ => ⟨a, FurtherTheory.slide_eq_zero ha 1, ht, fun c =>
      (FurtherTheory.slide_comp _ 1 _ c).symm.trans
        (congrFun (congrArg (FurtherTheory.slide 1) (funext hc)) c)⟩

/-- For every homeomorphism of the glued truncated tetrahedra with the manifold that induces `h` on
the collapsed spaces, the map is that homeomorphism off the truncation triangles. -/
theorem complementMap_collapseTriangles (φ : g.truncatedSpace ≃ₜ M)
    (hφ : ∀ p, (Quot.mk _ (φ p) : BoundaryCollapse M) = h (g.collapseTriangles p))
    (p : g.truncatedSpace) (hp : g.collapseTriangles p ∈ g.idealVerticesᶜ) :
    g.complementMap h hcone ⟨g.collapseTriangles p, hp⟩ = φ p := by
  have hb : ∀ x : M, (Quot.mk _ x : BoundaryCollapse M) = h (g.collapseTriangles p) →
      x ∉ (𝓡∂ 3).boundary M := fun x e hx => g.notMem_conePoints h hcone ⟨_, hp⟩ ⟨x, hx, e⟩
  have e := g.mk_symm_apply h (Homeomorph.setCongr (congrArg compl
    (g.excludedPoints_eq_idealVertices h hcone).symm) ⟨_, hp⟩)
  have := congrArg BoundaryCollapse.interiorLift (e.trans (hφ p).symm)
  rw [BoundaryCollapse.interiorLift_mk (hb _ e), BoundaryCollapse.interiorLift_mk
    (hb _ (hφ p))] at this
  exact Option.some_inj.1 this

end TetrahedralGluing

end
