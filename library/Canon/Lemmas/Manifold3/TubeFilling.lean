/-
Dehn fillings of the exterior of a link with respect to a tube: the meridian filling, and the
existence of the fillings along coprime slopes.
-/
import Canon.Manifold3.DehnFilling
import Canon.Lemmas.Manifold3.DehnFilling
import Canon.Lemmas.Manifold3.DehnFillingBoundary
import Canon.Lemmas.Manifold3.DehnFillingExists
import Canon.Lemmas.Knot.TubeExteriorManifold
import Canon.Lemmas.Knot.TubeSlope

/-!
# Dehn fillings of link exteriors

* `Knot.Tube.isDehnFillingGluing_solidTorusMap`, `Knot.Tube.isDehnFilling_meridian`: in a
  second countable Hausdorff manifold, the exterior of a link filled along the meridians of a tube
  is the manifold itself, the solid tori of the tube being glued back.
* `Knot.Tube.exists_isDehnFilling_slope`: in a second countable Hausdorff manifold, the exterior
  of a link has a Dehn filling along the slope curves `u ↦ T i (q i * arg u, u ^ p i)` of a tube
  whenever each `p i` is coprime to `q i`.
-/

open scoped Manifold
open Set Metric

universe u

namespace Knot.Tube

open Manifold3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- In a Hausdorff manifold, the inclusion of the exterior of a link and the solid tori of a tube
are gluing maps of a Dehn filling of the exterior along the boundary tori, with the meridians
`u ↦ T i (0, u)` of the tube as slopes. -/
theorem isDehnFillingGluing_solidTorusMap [T2Space M] (T : Tube L)
    (c : Fin n → Circle → T.exterior) (hc : ∀ i (u : Circle), (c i u : M) = T i (0, (u : ℂ))) :
    IsDehnFillingGluing (Subtype.val : T.exterior → M) (fun i => T.solidTorusMap i)
      (fun i => Subtype.val ⁻¹' T.boundaryTorus i) c := by
  refine ⟨T.isClosed_exterior.isClosedEmbedding_subtypeVal,
    fun i => T.isClosedEmbedding_solidTorusMap i, fun i k hik => T.disjoint_range_solidTorusMap hik,
    ?_, fun i => ?_, fun i => ?_, fun i u => ?_⟩
  · rw [Subtype.range_coe, T.iUnion_range_solidTorusMap, T.exterior_union_closedTube]
  · rw [Subtype.range_coe, T.exterior_inter_range_solidTorusMap, Subtype.image_preimage_coe,
      inter_eq_right.2 (T.boundaryTorus_subset_exterior i)]
  · rw [T.solidTorusMap_image_sphere, Subtype.image_preimage_coe,
      inter_eq_right.2 (T.boundaryTorus_subset_exterior i)]
  · rw [hc]
    simp [solidTorusMap, solidTorusMeridian]

/-- In a second countable Hausdorff manifold, filling the exterior of a link along the meridians
of a tube gives back the manifold. -/
theorem isDehnFilling_meridian [T2Space M] [SecondCountableTopology M] (T : Tube L)
    (c : Fin n → Circle → T.exterior)
    (hc : ∀ i (u : Circle), (c i u : M) = T i (0, (u : ℂ))) :
    IsDehnFilling T.exterior (fun i => Subtype.val ⁻¹' T.boundaryTorus i) c M :=
  (T.isDehnFillingGluing_solidTorusMap c hc).isDehnFilling_of_subset_boundary
    T.isTopologicalManifold_exterior fun _ _ hy => T.mem_boundary_exterior hy

/-- In a second countable Hausdorff manifold, for coprime `p i` and `q i`, some space is a Dehn
filling of the exterior of the link along the boundary tori of the tube with the slope curves
`u ↦ T i (q i * arg u, u ^ p i)`. -/
theorem exists_isDehnFilling_slope {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M] [SecondCountableTopology M] {n : ℕ}
    {L : Link (𝓡 3) M n}
    (T : Tube L) {p q : Fin n → ℤ} (h : ∀ i, IsCoprime (p i) (q i)) :
    ∃ (W : Type u) (_ : TopologicalSpace W), ∀ c : Fin n → Circle → T.exterior,
      (∀ i (u : Circle),
        (c i u : M) = T i (q i * Complex.arg (u : ℂ), ((u ^ p i : Circle) : ℂ))) →
      IsDehnFilling T.exterior (fun i => Subtype.val ⁻¹' T.boundaryTorus i) c W := by
  choose φ hφ hrange hone using fun i => T.exists_isClosedEmbedding_torus i (h i)
  have hdisj : ∀ i k, i ≠ k → Disjoint (range (φ i)) (range (φ k)) := by
    intro i k hik
    rw [hrange, hrange]
    exact (T.disjoint_boundaryTorus hik).preimage _
  obtain ⟨W, tW, hW⟩ := exists_isDehnFilling φ hφ hdisj T.isTopologicalManifold_exterior
    fun i y hy => T.mem_boundary_exterior (i := i) (by rw [hrange] at hy; exact hy)
  refine ⟨W, tW, fun c hc => ?_⟩
  have e1 : (fun i => range (φ i)) = fun i => Subtype.val ⁻¹' T.boundaryTorus i := funext hrange
  have e2 : (fun i u => φ i (u, 1)) = c := by
    funext i u
    exact Subtype.ext ((hone i u).trans (hc i u).symm)
  rw [e1, e2] at hW
  exact hW

end Knot.Tube
