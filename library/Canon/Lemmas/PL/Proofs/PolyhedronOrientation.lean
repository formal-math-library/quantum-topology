/-
Orientations of polyhedral manifolds from signs of their simplices.
-/
import Canon.Lemmas.Links2.Proofs.PiecewiseLinear.Chart
import Canon.Lemmas.PL.LocalHomology
import Canon.Lemmas.PL.PolyhedralAtlas
import Canon.Lemmas.PL.TriangulationOrientation
import Canon.Lemmas.TopManifold.DoubleOrientation

/-!
# Orientations of polyhedral manifolds

The interior of a finite polyhedral manifold is orientable when the largest simplices have coherent
signs.

## Main results

* `PL.exists_isPLMap_refl`: a polyhedral manifold is triangulated by the identity.
* `PL.IsCoherentSign.nonempty_rOrientation`
-/

open Set Canon Topology
open scoped Manifold

namespace PL

open Published2.PiecewiseLinear (IsManifold)

variable {n : ℕ} [NeZero n]

section Chart

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {P : Set V}

/-- A piecewise-linear manifold in a vector space has an atlas in which the identity is piecewise
linear. -/
theorem exists_isPLMap_refl_of_isManifold (hP : IsManifold n P) :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace n) P) (_ : HasGroupoid P (PL.plGroupoid (𝓡∂ n))),
      IsPLMap (𝓡∂ n) (Homeomorph.refl P) :=
  have ⟨C, hG, h⟩ := exists_isPLMap_iff_isPL hP
  ⟨C, hG, (h id).2 PLBlob.isPL_id⟩

end Chart

/-- A finite polyhedral manifold is a piecewise-linear manifold that the identity triangulates. -/
theorem exists_isPLMap_refl {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Geometry.SimplicialComplex ℝ E} (hK : K.faces.Finite)
    (hX : IsPLManifoldSet n K.space) :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace n) K.space)
      (_ : HasGroupoid K.space (PL.plGroupoid (𝓡∂ n))),
      IsPLMap (𝓡∂ n) (Homeomorph.refl K.space) :=
  exists_isPLMap_refl_of_isManifold
    ((Published2.Links.PLChart.isManifold_space_iff hK).2 hX)

/-- Coherent signs of the largest simplices orient the interior. -/
theorem IsCoherentSign.nonempty_rOrientation {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] {K : Geometry.SimplicialComplex ℝ E}
    (hK : K.faces.Finite) (hX : IsPLManifoldSet n K.space) {o : (Fin (n + 1) → E) → ℤˣ}
    (ho : IsCoherentSign K o) :
    Nonempty (TopManifold.ROrientation ℤ n ↥(TopManifold.boundary n K.space)ᶜ) := by
  obtain ⟨c, hc, hid⟩ := exists_isPLMap_refl hK hX
  have h1 : IsOrientableB (𝓡∂ n) K.space := by
    obtain ⟨b⟩ := AffineBasis.exists_affineBasis_of_finiteDimensional (k := ℝ)
      (P := EuclideanSpace ℝ (Fin n)) (ι := Fin (n + 1)) (by simp)
    exact ho.isOrientable b hK hid
  rw [isOrientableB_iff_nonempty_topManifoldOrientation, finrank_euclideanSpace_fin] at h1
  obtain ⟨o'⟩ := h1
  suffices h2 : ∀ s : Set K.space, s = TopManifold.manifoldInterior n K.space →
      Nonempty (TopManifold.ROrientation ℤ n ↥s) from
    h2 _ (Set.ext fun x => ⟨fun hx _ => hx, fun hx => hx⟩)
  rintro _ rfl
  obtain ⟨μ, -⟩ := TopManifold.ROrientation.exists_of_isLocallyConsistent
    (fun x => (o'.toFun x).val) (fun x => (o'.toFun x).span_eq_top) fun x => by
      obtain ⟨e, hx, he, r, hr, z, -, hz⟩ := o'.locally_consistent x
      exact ⟨e.symm '' Metric.ball (e x) r,
        e.isOpen_image_symm_of_subset_target Metric.isOpen_ball (he ▸ subset_univ _),
        ⟨e x, Metric.mem_ball_self hr, e.left_inv hx⟩, z, hz⟩
  exact ⟨μ⟩

end PL
