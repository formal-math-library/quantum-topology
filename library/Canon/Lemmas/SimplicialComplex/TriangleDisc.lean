/-
A triangle with all its faces is a combinatorial surface with boundary and not a closed one.
-/
import Canon.Lemmas.SimplicialComplex.ImageBoundary
import Canon.Lemmas.SimplicialComplex.StellarTetrahedron
import Canon.Lemmas.SimplicialComplex.TriangleBoundaryCircle
import Canon.Lemmas.Topology.CircleMaps

/-!
# The triangle as a disc

A complex whose polyhedron embeds in the real line by a linear functional is not a combinatorial
circle: a piecewise linear homeomorphism from the boundary of the standard triangle would give a
continuous injective real function on the circle. The link of a vertex of a triangle is the
opposite edge, so a triangle with all its faces is not a closed combinatorial surface, although
it is a combinatorial surface with boundary.

* `Geometry.SimplicialComplex.not_isCombinatorialSphere_one_of_injOn`: a complex with a linear
  functional injective on its polyhedron is not a combinatorial circle.
* `Geometry.SimplicialComplex.link_single_stdSimplex_two`: the vertex links of the standard
  triangle are the opposite edges.
* `Geometry.SimplicialComplex.StellarTetra.disc`: the triangle with vertices `e₀, e₁, e₂` in
  `ℕ → ℝ`; `isCombinatorialManifoldWithBoundary_disc`, `not_isCombinatorialManifold_disc`.
-/

open Set

namespace Geometry.SimplicialComplex

/-! ### Complexes on a line are not circles -/

section Line

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

open scoped Classical in
/-- A complex whose polyhedron is mapped injectively to the real line by a linear functional is
not a combinatorial circle. -/
theorem not_isCombinatorialSphere_one_of_injOn (K : SimplicialComplex ℝ E) (ℓ : E →ₗ[ℝ] ℝ)
    (hℓ : InjOn ℓ K.space) : ¬ K.IsCombinatorialSphere 1 := by
  rintro ⟨e⟩
  obtain ⟨-, T, hT, hTs, hT'⟩ := e.isPLMap_invFun
  let Φ : (Fin (2 + 1) →₀ ℝ) ≃ₗ[ℝ] (Fin (2 + 1) → ℝ) := Finsupp.linearEquivFunOnFinite ℝ ℝ _
  have hΦ : InjOn Φ.toLinearMap T.space := Φ.injective.injOn
  have hspace : (T.imageOfInjOn Φ.toLinearMap hΦ).space = triangleBoundaryCoords := by
    rw [space_imageOfInjOn, hTs, ← range_coe_space_stdSimplexBoundary_two]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x, x.2, rfl⟩
  have hmem : ∀ y : triangleBoundaryCoords,
      Φ.symm (y : Fin (2 + 1) → ℝ) ∈ (stdSimplexBoundary 2).space := by
    intro y
    have hy : (y : Fin (2 + 1) → ℝ) ∈ (T.imageOfInjOn Φ.toLinearMap hΦ).space := by
      rw [hspace]
      exact y.2
    rw [space_imageOfInjOn] at hy
    obtain ⟨x, hx, hxy⟩ := hy
    rw [← hxy, ← hTs]
    simpa using hx
  let h' : triangleBoundaryCoords → ℝ := fun y => ℓ (e.invFun ⟨Φ.symm y, hmem y⟩)
  have hinj : Function.Injective h' := by
    intro y y' hyy'
    have h1 : e.invFun ⟨Φ.symm y, hmem y⟩ = e.invFun ⟨Φ.symm y', hmem y'⟩ :=
      Subtype.ext (hℓ (e.invFun _).2 (e.invFun _).2 hyy')
    have h2 := e.toEquiv.symm.injective h1
    exact Subtype.ext (Φ.symm.injective (congrArg Subtype.val h2))
  have hcont : Continuous h' := by
    refine continuous_of_forall_faces_exists_affineMap (T.imageOfInjOn Φ.toLinearMap hΦ)
      (finite_faces_imageOfInjOn _ _ _ hT) hspace h' ?_
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨g, hg⟩ := hT' s hs
    refine ⟨ℓ.toAffineMap.comp (g.comp Φ.symm.toLinearMap.toAffineMap), fun y hy => ?_⟩
    have hy' : Φ.symm (y : Fin (2 + 1) → ℝ) ∈ convexHull ℝ (s : Set (Fin (2 + 1) →₀ ℝ)) := by
      rw [Finset.coe_image, ← Φ.toLinearMap.image_convexHull] at hy
      obtain ⟨x, hx, hxy⟩ := hy
      rw [← hxy]
      simpa using hx
    show ℓ (e.invFun ⟨Φ.symm y, hmem y⟩) = ℓ (g (Φ.symm y))
    rw [← hg ⟨Φ.symm y, hmem y⟩ hy']
  exact Circle.not_injective_of_continuous
    (hcont.comp TriangleBoundary.homeomorphCircle.symm.continuous)
    (hinj.comp TriangleBoundary.homeomorphCircle.symm.injective)

end Line

/-! ### The standard triangle -/

/-- Decided by enumeration: a set `u` of vertices of the triangle is the image under `k.succAbove`
of a nonempty subset of `Fin 2` if and only if `u` is nonempty, `{k}` is disjoint from `u` and `{k}
∪ u` is nonempty. -/
theorem link_stdSimplex_two_aux : ∀ (k : Fin 3) (u : Finset (Fin 3)),
    (∃ w : Finset (Fin 2), w.Nonempty ∧ w.image k.succAbove = u) ↔
      u.Nonempty ∧ Disjoint {k} u ∧ ({k} ∪ u).Nonempty := by
  decide

/-- In the standard triangle the link of the vertex `eₖ` is the opposite edge: the standard
realisation of the image of the full complex on two vertices under `k.succAbove`. -/
theorem link_single_stdSimplex_two (k : Fin 3) :
    (stdSimplex 2).link {Finsupp.single k 1} =
      onFinsupp ((⊤ : PreAbstractSimplicialComplex (Fin 2)).map k.succAbove) :=
  link_single_onFinsupp ⊤ _ k (link_stdSimplex_two_aux k)

/-- The standard triangle is a combinatorial surface with boundary: the link of each vertex is a
copy of the standard segment. -/
theorem isCombinatorialManifoldWithBoundary_stdSimplex_two :
    (stdSimplex 2).IsCombinatorialManifoldWithBoundary 2 := by
  refine ⟨finite_faces_onFinsupp _, fun v hv => ?_⟩
  obtain ⟨k, -, rfl⟩ := exists_single_eq_of_mem_vertices_onFinsupp hv
  rw [link_single_stdSimplex_two]
  exact Or.inr (nonempty_plEquiv_onFinsupp_map ⊤ (Fin.succAbove_right_injective (p := k)))

/-- On the edge opposite to the vertex `e₀` of the standard triangle, a point is determined by
its coordinate at `1`. -/
theorem eq_of_apply_one_eq_of_mem_space {y y' : Fin 3 →₀ ℝ}
    (hy : y ∈ (onFinsupp (𝕜 := ℝ)
      ((⊤ : PreAbstractSimplicialComplex (Fin 2)).map (0 : Fin 3).succAbove)).space)
    (hy' : y' ∈ (onFinsupp (𝕜 := ℝ)
      ((⊤ : PreAbstractSimplicialComplex (Fin 2)).map (0 : Fin 3).succAbove)).space)
    (h : y 1 = y' 1) : y = y' := by
  have key : ∀ z : Fin 3 →₀ ℝ, z ∈ (onFinsupp (𝕜 := ℝ)
      ((⊤ : PreAbstractSimplicialComplex (Fin 2)).map (0 : Fin 3).succAbove)).space →
      z 0 = 0 ∧ z 2 = 1 - z 1 := by
    intro z hz
    have hsum := (sum_eq_one_of_mem_space_onFinsupp hz).2
    obtain ⟨s, ⟨w, -, rfl⟩, -, -, hs⟩ := (mem_space_onFinsupp _ z).1 hz
    have h0 : z 0 = 0 := by
      refine hs 0 fun h0 => ?_
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h0
      exact Fin.succAbove_ne 0 j hj
    rw [Fin.sum_univ_three, h0] at hsum
    exact ⟨h0, by linarith⟩
  obtain ⟨h0, h2⟩ := key y hy
  obtain ⟨h0', h2'⟩ := key y' hy'
  ext i
  fin_cases i
  · exact h0.trans h0'.symm
  · exact h
  · show y 2 = y' 2
    rw [h2, h2', h]

/-! ### The triangle in sequence space -/

namespace StellarTetra

open scoped Classical

/-- The triangle with vertices `e₀, e₁, e₂` in `ℕ → ℝ`, with all its faces. -/
noncomputable def disc : SimplicialComplex ℝ (ℕ → ℝ) :=
  (stdSimplex 2).imageOfInjOn (toSeq 3) (toSeq_injective 3).injOn

/-- The triangle is a combinatorial surface with boundary. -/
theorem isCombinatorialManifoldWithBoundary_disc : disc.IsCombinatorialManifoldWithBoundary 2 :=
  isCombinatorialManifoldWithBoundary_stdSimplex_two.imageOfInjOn (toSeq 3) (toSeq_injective 3)

/-- The triangle is not a closed combinatorial surface: the link of the vertex `e₀` is the edge
from `e₁` to `e₂`, which is not a combinatorial circle. -/
theorem not_isCombinatorialManifold_disc : ¬ disc.IsCombinatorialManifold 2 := by
  intro h
  have hv : toSeq 3 (Finsupp.single 0 1) ∈ disc.vertices := by
    rw [mem_vertices]
    refine ⟨{Finsupp.single 0 1}, ?_, Finset.image_singleton _ _⟩
    exact mem_vertices.1 ((single_mem_vertices_onFinsupp _ (0 : Fin 3)).2
      (Finset.singleton_nonempty _))
  have hlink : (disc.link {toSeq 3 (Finsupp.single 0 1)}).IsCombinatorialSphere 1 := h.2 _ hv
  unfold disc at hlink
  rw [link_imageOfInjOn _ _ (toSeq_injective 3), link_single_stdSimplex_two] at hlink
  refine not_isCombinatorialSphere_one_of_injOn _ (LinearMap.proj 1) ?_ hlink
  rw [space_imageOfInjOn]
  rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ hyy'
  have h1 : y 1 = y' 1 := by
    have := toSeq_apply 3 y 1
    have := toSeq_apply 3 y' 1
    simp only [LinearMap.proj_apply] at hyy'
    simp_all
  rw [eq_of_apply_one_eq_of_mem_space hy hy' h1]

end StellarTetra

end Geometry.SimplicialComplex
