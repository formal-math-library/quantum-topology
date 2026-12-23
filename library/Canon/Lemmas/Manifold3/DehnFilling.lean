/-
Dehn filling: the three parts of the relation, and homeomorphisms of the space that is filled.
-/
import Canon.Manifold3.DehnFilling
import Canon.Lemmas.Manifold3.BoundaryComponent
import Canon.Lemmas.TopManifold.Basic
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Dehn filling: first lemmas

The relation `Manifold3.IsDehnFilling N T c M` has three parts: `N` is a 3-manifold, each `T i`
is a component of its boundary, and some map `j : N → M` satisfies `Manifold3.IsDehnFillingVia`.

* `Manifold3.IsDehnFilling.isTopologicalManifold`, `Manifold3.IsDehnFilling.exists_eq_component`,
  `Manifold3.IsDehnFilling.subset_boundary`, `Manifold3.IsDehnFilling.exists_via`,
  `Manifold3.IsDehnFilling.exists_gluing`: the parts of a Dehn filling.
* `Manifold3.IsDehnFillingVia.isDehnFilling`, `Manifold3.IsDehnFillingGluing.isDehnFilling`: a
  Dehn filling from its parts.
* `Manifold3.IsDehnFillingGluing.of_homeomorph`, `Manifold3.IsDehnFillingGluing.of_homeomorph_right`:
  gluing maps and homeomorphisms of the space that is filled, or of the filled space.
* `Manifold3.IsDehnFilling.of_homeomorph`: a Dehn filling of `N` along the tori `T i` with slopes
  `c i` is a Dehn filling of any homeomorphic copy `N'` of `N`, along the images of the tori, with
  the images of the slopes.
* `Manifold3.IsDehnFilling.of_homeomorph_right`: a space homeomorphic to a Dehn filling is a Dehn
  filling, with the same tori and slopes.
-/

namespace Manifold3

section Parts

variable {ι : Type*} [Finite ι] {N M : Type*} [TopologicalSpace N] [TopologicalSpace M]
  {T : ι → Set N} {c : ι → Circle → N}

/-- The space that is filled by a Dehn filling is a topological 3-manifold. -/
theorem IsDehnFilling.isTopologicalManifold (h : IsDehnFilling N T c M) :
    TopManifold.IsTopologicalManifold 3 N :=
  h.1

/-- Each set along which a Dehn filling attaches a solid torus is a connected component of the
boundary of the manifold that is filled. -/
theorem IsDehnFilling.exists_eq_component (h : IsDehnFilling N T c M) (i : ι) :
    ∃ x ∈ TopManifold.boundary 3 N, T i = connectedComponentIn (TopManifold.boundary 3 N) x :=
  h.2.1 i

/-- Each set along which a Dehn filling attaches a solid torus lies in the boundary of the
manifold that is filled. -/
theorem IsDehnFilling.subset_boundary (h : IsDehnFilling N T c M) (i : ι) :
    T i ⊆ TopManifold.boundary 3 N := by
  obtain ⟨x, -, hx⟩ := h.exists_eq_component i
  rw [hx]
  exact connectedComponentIn_subset _ _

/-- A Dehn filling comes with an inclusion of the manifold that is filled into the filled space,
along which the solid tori are attached. -/
theorem IsDehnFilling.exists_via (h : IsDehnFilling N T c M) :
    ∃ j : N → M, IsDehnFillingVia j T c :=
  h.2.2

/-- A Dehn filling comes with gluing maps: an inclusion of the manifold that is filled and
inclusions of the solid tori into the filled space. -/
theorem IsDehnFilling.exists_gluing (h : IsDehnFilling N T c M) :
    ∃ (j : N → M) (g : ι → Metric.closedBall (0 : ℂ) 1 × Circle → M),
      IsDehnFillingGluing j g T c :=
  h.2.2

/-- A map along which solid tori are attached to a 3-manifold along components of its boundary
exhibits a Dehn filling. -/
theorem IsDehnFillingVia.isDehnFilling {j : N → M} (h : IsDehnFillingVia j T c)
    (hN : TopManifold.IsTopologicalManifold 3 N)
    (hT : ∀ i, ∃ x ∈ TopManifold.boundary 3 N,
      T i = connectedComponentIn (TopManifold.boundary 3 N) x) :
    IsDehnFilling N T c M :=
  ⟨hN, hT, j, h⟩

/-- Gluing maps that attach solid tori to a 3-manifold along components of its boundary exhibit a
Dehn filling. -/
theorem IsDehnFillingGluing.isDehnFilling {j : N → M}
    {g : ι → Metric.closedBall (0 : ℂ) 1 × Circle → M} (h : IsDehnFillingGluing j g T c)
    (hN : TopManifold.IsTopologicalManifold 3 N)
    (hT : ∀ i, ∃ x ∈ TopManifold.boundary 3 N,
      T i = connectedComponentIn (TopManifold.boundary 3 N) x) :
    IsDehnFilling N T c M :=
  ⟨hN, hT, j, g, h⟩

end Parts

/-- Gluing maps of a Dehn filling may be read on a homeomorphic copy of the space that is filled:
if `j` and `g` are gluing maps for the filling of `N` along the tori `T i` with slopes `c i` and
`e : N ≃ₜ N'`, then `j ∘ e.symm` and `g` are gluing maps for the filling of `N'` along the tori
`e '' T i` with slopes `e ∘ c i`. -/
theorem IsDehnFillingGluing.of_homeomorph {ι : Type*} [Finite ι] {N N' M : Type*}
    [TopologicalSpace N] [TopologicalSpace N'] [TopologicalSpace M] (e : N ≃ₜ N') {j : N → M}
    {g : ι → Metric.closedBall (0 : ℂ) 1 × Circle → M} {T : ι → Set N} {c : ι → Circle → N}
    (h : IsDehnFillingGluing j g T c) :
    IsDehnFillingGluing (j ∘ e.symm) g (fun i => e '' T i) (fun i u => e (c i u)) := by
  obtain ⟨hj, hg, hd, hcov, hint, hbd, hmer⟩ := h
  have hr : Set.range (j ∘ e.symm) = Set.range j := e.symm.surjective.range_comp j
  have himg : ∀ i, (j ∘ e.symm) '' (e '' T i) = j '' T i := fun i => by
    rw [Set.image_comp, ← Set.image_comp e.symm e]
    simp
  refine ⟨hj.comp e.symm.isClosedEmbedding, hg, hd, ?_, ?_, ?_, ?_⟩
  · rw [hr]; exact hcov
  · intro i; rw [hr, himg]; exact hint i
  · intro i; rw [himg]; exact hbd i
  · intro i u
    rw [hmer i u]
    simp

/-- Gluing maps of a Dehn filling may be followed by a homeomorphism of the filled space: if `j`
and `g` are gluing maps for a filling `M` of `N` and `e : M ≃ₜ M'`, then `e ∘ j` and the maps
`e ∘ g i` are gluing maps for the filling `M'`, with the same tori and slopes. -/
theorem IsDehnFillingGluing.of_homeomorph_right {ι : Type*} [Finite ι] {N M M' : Type*}
    [TopologicalSpace N] [TopologicalSpace M] [TopologicalSpace M'] (e : M ≃ₜ M') {j : N → M}
    {g : ι → Metric.closedBall (0 : ℂ) 1 × Circle → M} {T : ι → Set N} {c : ι → Circle → N}
    (h : IsDehnFillingGluing j g T c) :
    IsDehnFillingGluing (e ∘ j) (fun i => e ∘ g i) T c := by
  obtain ⟨hj, hg, hd, hcov, hint, hbd, hmer⟩ := h
  refine ⟨e.isClosedEmbedding.comp hj, fun i => e.isClosedEmbedding.comp (hg i), ?_, ?_, ?_, ?_,
    ?_⟩
  · intro i k hik
    rw [Set.range_comp, Set.range_comp]
    exact (Set.disjoint_image_iff e.injective).2 (hd i k hik)
  · simp only [Set.range_comp]
    rw [← Set.image_iUnion, ← Set.image_union, hcov, Set.image_univ]
    exact e.surjective.range_eq
  · intro i
    rw [Set.range_comp, Set.range_comp, ← Set.image_inter e.injective, hint i, Set.image_comp]
  · intro i
    rw [Set.image_comp, hbd i, Set.image_comp]
  · intro i u
    show e (g i (solidTorusMeridian u)) = e (j (c i u))
    rw [hmer i u]

/-- Dehn filling does not see a homeomorphism of the space that is filled: if `M` is a filling of
`N` along the tori `T i` with slopes `c i` and `e : N ≃ₜ N'`, then `M` is a filling of `N'` along
the tori `e '' T i` with slopes `e ∘ c i`. -/
theorem IsDehnFilling.of_homeomorph {ι : Type*} [Finite ι] {N N' M : Type*} [TopologicalSpace N]
    [TopologicalSpace N'] [TopologicalSpace M] (e : N ≃ₜ N') {T : ι → Set N}
    {c : ι → Circle → N} (h : IsDehnFilling N T c M) :
    IsDehnFilling N' (fun i => e '' T i) (fun i u => e (c i u)) M := by
  obtain ⟨hN, hT, j, g, h⟩ := h
  exact ⟨hN.of_homeomorph e, fun i => exists_eq_component_image e (hT i), j ∘ e.symm, g,
    h.of_homeomorph e⟩

/-- A space homeomorphic to a Dehn filling of `N` is a Dehn filling of `N`, along the same tori
and with the same slopes. -/
theorem IsDehnFilling.of_homeomorph_right {ι : Type*} [Finite ι] {N M M' : Type*}
    [TopologicalSpace N] [TopologicalSpace M] [TopologicalSpace M'] (e : M ≃ₜ M') {T : ι → Set N}
    {c : ι → Circle → N} (h : IsDehnFilling N T c M) : IsDehnFilling N T c M' := by
  obtain ⟨hN, hT, j, g, h⟩ := h
  exact ⟨hN, hT, e ∘ j, fun i => e ∘ g i, h.of_homeomorph_right e⟩

end Manifold3
