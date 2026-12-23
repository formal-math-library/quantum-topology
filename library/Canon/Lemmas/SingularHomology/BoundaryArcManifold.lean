import Canon.Lemmas.SingularHomology.BoundaryArc
import Canon.Lemmas.SingularHomology.DetectionBoundary
import Canon.Lemmas.SingularHomology.KnotComplement
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.SphereChart

/-!
# Arcs from the boundary of a manifold have acyclic complement

Let `X` be a Hausdorff space in which every point has a chart with values in the closed half-space
of `ℝⁿ`, and suppose that `X` is acyclic.  This file proves that the complement of a boundary point
is acyclic, and that so is the complement of an arc which starts on the boundary and does not
meet it again.

## Main results

* `SingularHomology.isAcyclic_compl_singleton_of_mem_boundary`: boundary points.
* `SingularHomology.exists_chart_sphere_mem_nhds`: near every point, the points off the boundary
  lie in one chart with values in the `n`-sphere.
* `SingularHomology.isAcyclic_compl_range_arc_of_mem_boundary`: arcs from the boundary.
-/

universe v t

open CategoryTheory AlgebraicTopology Set Topology
open scoped unitInterval

namespace SingularHomology

variable {n : ℕ} [NeZero n] {X : Type} [TopologicalSpace X] [T2Space X] {R : Type v}
  [CommRing R] (M : ModuleCat.{t} R) [Nontrivial M]

/-- **The complement of a boundary point of an acyclic space is acyclic.** -/
theorem isAcyclic_compl_singleton_of_mem_boundary (hX : IsAcyclic M (univ : Set X)) {p : X}
    (hp : p ∈ TopManifold.boundary n X) : IsAcyclic M ({p}ᶜ : Set X) := by
  obtain ⟨Φ, hpΦ, hp0⟩ := hp
  have : T2Space (EuclideanHalfSpace n) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin n) // 0 ≤ x 0})
  have a₀ : IsAcyclic M (Φ '' (∅ : Set X))ᶜ := by
    rw [image_empty, compl_empty]
    have : ContractibleSpace (EuclideanHalfSpace n) :=
      (EuclideanHalfSpace.convex (n := n)).contractibleSpace ⟨0, by simp⟩
    have : ContractibleSpace ↥(univ : Set (EuclideanHalfSpace n)) :=
      (Homeomorph.Set.univ _).contractibleSpace
    exact isAcyclic_of_contractibleSpace M _
  have a₁ : IsAcyclic M (Φ '' {p})ᶜ := by
    rw [image_singleton]
    have := contractibleSpace_compl_of_convex_of_boundary (K := {Φ p}) isCompact_singleton
      (by rw [image_singleton]; exact convex_singleton _) rfl hp0
    exact isAcyclic_of_contractibleSpace M _
  have hb := bijective_incl_compl_of_chart M Φ (empty_subset {p}) (singleton_subset_iff.2 hpΦ)
    isCompact_empty isCompact_singleton a₀ a₁
  refine isAcyclic_of_bijective_incl M _ ?_ hb
  rw [compl_empty]
  exact hX

omit [T2Space X] in
/-- In a space in which every point has a chart with values in the closed half-space of `ℝⁿ`,
every point has a neighbourhood whose points off the boundary lie in the source of one chart with
values in the `n`-sphere. -/
theorem exists_chart_sphere_mem_nhds
    (hM : ∀ x : X, ∃ Φ : OpenPartialHomeomorph X (EuclideanHalfSpace n), x ∈ Φ.source) (p : X) :
    ∃ e : OpenPartialHomeomorph X (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
      e.source ∪ TopManifold.boundary n X ∈ 𝓝 p := by
  obtain ⟨Φ, hp⟩ := hM p
  refine ⟨(Φ.trans (TopManifold.halfSpaceInteriorChart n)).trans (TopManifold.sphereChart n).symm,
    Filter.mem_of_superset (Φ.open_source.mem_nhds hp) fun x hx => ?_⟩
  by_cases hx0 : (Φ x).1 0 = 0
  · exact Or.inr ⟨Φ, hx, hx0⟩
  · refine Or.inl ⟨⟨hx, ?_⟩, ?_⟩
    · exact lt_of_le_of_ne (Φ x).2 (Ne.symm hx0)
    · exact mem_univ _

/-- **Arcs from the boundary of a manifold have acyclic complement.**  Let `X` be an acyclic
Hausdorff space in which every point has a chart with values in the closed half-space of `ℝⁿ`,
and let `g` be an injective path which starts on the boundary of `X` and does not meet it again.
Then the complement of the image of `g` is acyclic, for coefficients in a non-zero module. -/
theorem isAcyclic_compl_range_arc_of_mem_boundary (hX : IsAcyclic M (univ : Set X))
    (hM : ∀ x : X, ∃ Φ : OpenPartialHomeomorph X (EuclideanHalfSpace n), x ∈ Φ.source)
    (g : C(I, X)) (hg : Function.Injective g) (h0 : g 0 ∈ TopManifold.boundary n X)
    (h1 : ∀ t : I, t ≠ 0 → g t ∉ TopManifold.boundary n X) : IsAcyclic M (range g)ᶜ :=
  isAcyclic_compl_range_of_mem_boundary M
    (isAcyclic_compl_singleton_of_homeomorph_sphere M (Homeomorph.refl _))
    (fun _ hp => isAcyclic_compl_singleton_of_mem_boundary M hX hp)
    (exists_chart_sphere_mem_nhds hM) g hg h0 h1

end SingularHomology
