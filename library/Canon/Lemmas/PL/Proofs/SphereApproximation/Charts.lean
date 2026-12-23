/-
Charts of spheres.
-/
import Canon.Lemmas.Surface.PlaneCoveredCurves
import Canon.Lemmas.Topology.SphereMarkedInvolution
import Canon.Surface.ConjugacyProblem.Proofs.Encoded.Discs

/-!
# Charts of spheres

The complement of a point of a sphere is a plane, and a triangle of a triangulated sphere lies in
such a plane.

## Main results

* `PL.exists_plane_chart`, `PL.exists_triangle_chart`
-/

open Set Metric Topology Geometry Canon OnePoint
open NormalSurfaces.Conjugacy

namespace PL

section Sphere

variable {X : Type*} [TopologicalSpace X]

/-- The complement of a point of a sphere is a plane. -/
theorem exists_isOpenEmbedding_compl (c : X ≃ₜ OnePoint ℂ) (q : X) :
    ∃ ψ : ℂ → X, IsOpenEmbedding ψ ∧ range ψ = {q}ᶜ := by
  obtain ⟨m, hm⟩ := Homeomorph.exists_homeomorph_image_onePoint (finite_singleton (c q)) (by simp)
  have hq : m (c q) = ∞ := by
    rw [image_singleton] at hm
    rcases hm with h | h | h
    · simp at h
    · simpa using h
    · exact (h.superset (mem_insert _ _)).symm
  refine ⟨fun z => (c.trans m).symm z, (c.trans m).symm.isOpenEmbedding.comp
    OnePoint.isOpenEmbedding_coe, ?_⟩
  ext x
  rw [mem_compl_singleton_iff, ← (c.trans m).injective.ne_iff, Homeomorph.trans_apply,
    Homeomorph.trans_apply, hq, OnePoint.ne_infty_iff_exists]
  simp only [mem_range, Homeomorph.symm_apply_eq, Homeomorph.trans_apply]

/-- A closed disc is not the whole sphere. -/
theorem exists_notMem_range (c : X ≃ₜ OnePoint ℂ) {δ : C((closedBall (0 : ℂ) 1), X)}
    (hδ : Function.Injective δ) : ∃ q, q ∉ range δ := by
  by_contra! h
  have : T2Space X := c.symm.t2Space
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  let e := δ.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective δ ⟨hδ, h⟩)
  let p : closedBall (0 : ℂ) 1 := ⟨1, by simp⟩
  obtain ⟨ψ, hψ, hr⟩ := exists_isOpenEmbedding_compl c (e ⟨0, by simp⟩)
  obtain ⟨z, hz⟩ : e p ∈ range ψ := by
    rw [hr, mem_compl_singleton_iff, e.injective.ne_iff]
    simp [p]
  let F : ℂ → ℂ := fun w => e.symm (ψ w)
  have hF : F '' univ ⊆ interior (closedBall 0 1) := interior_maximal
    (image_subset_iff.2 fun w _ => (e.symm (ψ w)).2)
    (Complex.isOpen_image_of_continuousOn_of_injOn isOpen_univ
      (continuous_subtype_val.comp (e.symm.continuous.comp hψ.continuous)).continuousOn
      fun a _ b _ h => hψ.injective (e.symm.injective (Subtype.ext h)))
  have := hF (mem_image_of_mem F (mem_univ z))
  rw [interior_closedBall _ one_ne_zero] at this
  simp [F, hz, p] at this

/-- A space homeomorphic to the sphere is a surface. -/
theorem isTopologicalManifold_of_onePoint (c : X ≃ₜ OnePoint ℂ) :
    TopManifold.IsTopologicalManifold 2 X :=
  TopManifold.isTopologicalManifold_sphere.of_homeomorph
    (c.trans (onePointEquivSphereOfFinrankEq (by simp))).symm

/-- A sphere has a plane chart at every point. -/
theorem exists_plane_chart (c : X ≃ₜ OnePoint ℂ) (x : X) :
    ∃ φ : OpenPartialHomeomorph X ℂ, x ∈ φ.source := by
  have : Nontrivial X := c.toEquiv.nontrivial
  obtain ⟨y, hy⟩ := exists_ne x
  obtain ⟨ψ, hψ, hr⟩ := exists_isOpenEmbedding_compl c y
  exact ⟨(hψ.toOpenPartialHomeomorph ψ).symm, by simpa [hr] using hy.symm⟩

end Sphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : SimplicialComplex ℝ E}

/-- A triangle of a triangulated sphere lies in a plane. -/
theorem exists_triangle_chart (c : K.space ≃ₜ OnePoint ℂ) {t : Finset E} (ht : t ∈ K.faces)
    (h3 : t.card = 3) : ∃ ψ : ℂ → K.space, IsOpenEmbedding ψ ∧
      ∀ x : K.space, (x : E) ∈ convexHull ℝ (t : Set E) → x ∈ range ψ := by
  obtain ⟨δ, hδ, hδr, -⟩ := exists_triangle_disc (K.indep ht) h3 (K.convexHull_subset_space ht)
  obtain ⟨q, hq⟩ := exists_notMem_range c hδ
  obtain ⟨ψ, hψ, hr⟩ := exists_isOpenEmbedding_compl c q
  refine ⟨ψ, hψ, fun x hx => hr.superset fun h => ?_⟩
  obtain ⟨z, hz⟩ := hδr.superset hx
  exact hq ⟨z, (Subtype.ext hz).trans h⟩

end PL
