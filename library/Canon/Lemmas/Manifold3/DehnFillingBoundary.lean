/-
Dehn filling: the tori along which solid tori are attached are components of the boundary.
-/
import Canon.Lemmas.Manifold3.BoundaryComponent
import Canon.Lemmas.Manifold3.DehnFilling
import Canon.Lemmas.Manifold3.DehnFillingUnique

/-!
# Tori in the boundary of a 3-manifold are components of the boundary

The relation `Manifold3.IsDehnFilling N T c M` asks that each `T i` be a connected component of
the boundary of the 3-manifold `N`. Since the gluing maps force `T i` to be an embedded torus,
it is enough to know that `T i` lies in the boundary: by invariance of domain an embedded closed
surface in a surface is open, so that it is a union of components
(`Manifold3.exists_eq_component_of_torus`).

* `Manifold3.IsDehnFillingGluing.exists_torus`: the sets along which solid tori are attached are
  parametrised by the torus.
* `Manifold3.IsDehnFillingVia.isDehnFilling_of_subset_boundary`,
  `Manifold3.IsDehnFillingGluing.isDehnFilling_of_subset_boundary`: a map along which solid tori
  are attached to a 3-manifold, along subsets of its boundary, exhibits a Dehn filling.
* `Manifold3.IsDehnFillingGluing.isDehnFilling_solidTorus`: the case of the solid torus
  `D² × S¹` and its boundary torus.
-/

open Set Topology Metric

namespace Manifold3

variable {ι : Type*} [Finite ι] {N M : Type*} [TopologicalSpace N] [TopologicalSpace M]
  {T : ι → Set N} {c : ι → Circle → N}

/-- Each set along which gluing maps attach a solid torus is the image of a continuous injective
map of the torus `S¹ × S¹`. -/
theorem IsDehnFillingGluing.exists_torus {j : N → M}
    {g : ι → closedBall (0 : ℂ) 1 × Circle → M} (h : IsDehnFillingGluing j g T c) (i : ι) :
    ∃ φ : Circle × Circle → N, Continuous φ ∧ Function.Injective φ ∧ range φ = T i := by
  obtain ⟨hj, hg, -, -, -, hbd, -⟩ := h
  obtain ⟨a, -⟩ := exists_homeomorph_of_range_eq_image (b := g i ∘ torusToSolidTorus)
    ((hg i).isEmbedding.comp isEmbedding_torusToSolidTorus) hj.isEmbedding (T := T i) (by
      rw [range_comp, range_torusToSolidTorus]
      exact hbd i)
  refine ⟨fun p => (a p : N), continuous_subtype_val.comp a.continuous,
    Subtype.val_injective.comp a.injective, ?_⟩
  rw [show (fun p => (a p : N)) = Subtype.val ∘ a from rfl, range_comp, a.surjective.range_eq,
    image_univ, Subtype.range_coe]

/-- Gluing maps that attach solid tori to a 3-manifold along subsets of its boundary exhibit a
Dehn filling: the subsets are tori, hence components of the boundary. -/
theorem IsDehnFillingGluing.isDehnFilling_of_subset_boundary {j : N → M}
    {g : ι → closedBall (0 : ℂ) 1 × Circle → M} (h : IsDehnFillingGluing j g T c)
    (hN : TopManifold.IsTopologicalManifold 3 N) (hT : ∀ i, T i ⊆ TopManifold.boundary 3 N) :
    IsDehnFilling N T c M := by
  have := hN.t2Space
  refine h.isDehnFilling hN fun i => ?_
  obtain ⟨φ, hφ, hinj, hrange⟩ := h.exists_torus i
  rw [← hrange]
  exact exists_eq_component_of_torus hφ hinj (hrange ▸ hT i)

/-- A map along which solid tori are attached to a 3-manifold, along subsets of its boundary,
exhibits a Dehn filling. -/
theorem IsDehnFillingVia.isDehnFilling_of_subset_boundary {j : N → M}
    (h : IsDehnFillingVia j T c) (hN : TopManifold.IsTopologicalManifold 3 N)
    (hT : ∀ i, T i ⊆ TopManifold.boundary 3 N) : IsDehnFilling N T c M := by
  obtain ⟨g, hg⟩ := h
  exact hg.isDehnFilling_of_subset_boundary hN hT

/-- Gluing maps that attach solid tori to the solid torus `D² × S¹` along its boundary torus
`∂D² × S¹` exhibit a Dehn filling of the solid torus: it is a 3-manifold whose boundary is this
torus. -/
theorem IsDehnFillingGluing.isDehnFilling_solidTorus
    {j : closedBall (0 : ℂ) 1 × Circle → M} {g : ι → closedBall (0 : ℂ) 1 × Circle → M}
    {c : ι → Circle → closedBall (0 : ℂ) 1 × Circle}
    (h : IsDehnFillingGluing j g (fun _ => {x | ‖(x.1 : ℂ)‖ = 1}) c) :
    IsDehnFilling (closedBall (0 : ℂ) 1 × Circle) (fun _ : ι => {x | ‖(x.1 : ℂ)‖ = 1}) c M :=
  h.isDehnFilling_of_subset_boundary TopManifold.isTopologicalManifold_solidTorus
    fun _ => TopManifold.boundary_solidTorus.ge

end Manifold3
