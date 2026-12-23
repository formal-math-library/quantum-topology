/-
Derivatives within a set of maps to the flat torus.
-/
import Canon.Lemmas.Manifold.FlatTorus
import Canon.Lemmas.Triangulation.Realization

/-!
# Derivatives within a set of maps to the flat torus

A map to the flat torus `ℝᵈ / ℤᵈ` which on a set `S` is the projection of a map `f` to `ℝᵈ` has,
within `S`, the derivatives of `f`: the preferred charts of the torus are local sections of the
projection.  A derivative within a set is only determined on the tangent cone of the set, so the
statements are about the directions of segments of `S`, and, for a closed face of the standard
simplex, about the vectors tangent to the face.
-/

open Set Topology
open scoped Manifold

namespace Manifold.FlatTorus

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Let `g` be a map to the flat torus with a derivative `L` within the set `S` at `y`, whose
values on `S` are the projections of those of a map `f` to `ℝᵈ` with derivative `f'` within `S`
at `y`.  Then `L` and `f'` agree on the direction of every segment of `S` issued from `y`. -/
theorem hasMFDerivWithinAt_apply_sub {S : Set F} {g : F → FlatTorus d}
    {f : F → EuclideanSpace ℝ (Fin d)} {f' : F →L[ℝ] EuclideanSpace ℝ (Fin d)} {y z : F}
    {L : TangentSpace 𝓘(ℝ, F) y →L[ℝ] TangentSpace (𝓡 d) (g y)}
    (hL : HasMFDerivWithinAt 𝓘(ℝ, F) (𝓡 d) g S y L) (hgf : ∀ w ∈ S, g w = proj (f w))
    (hf : HasFDerivWithinAt f f' S y) (hy : y ∈ S) (hz : segment ℝ y z ⊆ S) :
    L (z - y) = f' (z - y) := by
  let L' : F →L[ℝ] EuclideanSpace ℝ (Fin d) := L
  have h1 : HasFDerivWithinAt (fun w => extChartAt (𝓡 d) (g y) (g w)) L' S y := by
    have h := hL.2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, modelWithCornersSelf_coe,
      range_id, inter_univ, PartialEquiv.refl_symm, PartialEquiv.refl_coe, preimage_id,
      Function.comp_id, id] at h
    exact h
  have hsrc : proj (f y) ∈ (extChartAt (𝓡 d) (g y)).source := by
    rw [← hgf y hy]
    exact mem_extChartAt_source (g y)
  have hev : ∀ᶠ w in 𝓝[S] y, extChartAt (𝓡 d) (g y) (g w) =
      f w + (extChartAt (𝓡 d) (g y) (proj (f y)) - f y) := by
    have h2 := hf.continuousWithinAt.eventually (eventually_extChartAt_proj (g y) hsrc)
    filter_upwards [h2, eventually_mem_nhdsWithin] with w hw hwS
    rw [hgf w hwS]
    exact hw
  have h3 : HasFDerivWithinAt (fun w => extChartAt (𝓡 d) (g y) (g w)) f' S y :=
    (hf.add_const (extChartAt (𝓡 d) (g y) (proj (f y)) - f y)).congr_of_eventuallyEq hev
      (by rw [hgf y hy]; abel)
  have h4 : z - y ∈ tangentConeAt ℝ S y := mem_tangentConeAt_of_segment_subset hz
  exact h1.unique_on h3 h4

open AbstractSimplicialComplex in
/-- Let `g` be a map to the flat torus with a derivative `L` within a closed face of the standard
simplex at `y`, whose values on the face are the projections of those of a map `f` to `ℝᵈ` with
derivative `f'` within the face at `y`.  Then `L` and `f'` agree on the vectors tangent to the
face: those vanishing outside the vertices of the face, with coordinates of sum zero. -/
theorem hasMFDerivWithinAt_closedFace_apply {n : ℕ} {s : Finset (Fin n)}
    {g : (Fin n → ℝ) → FlatTorus d} {f : (Fin n → ℝ) → EuclideanSpace ℝ (Fin d)}
    {f' : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ}
    {L : TangentSpace 𝓘(ℝ, Fin n → ℝ) y →L[ℝ] TangentSpace (𝓡 d) (g y)}
    (hL : HasMFDerivWithinAt 𝓘(ℝ, Fin n → ℝ) (𝓡 d) g (closedFace s) y L)
    (hgf : ∀ w ∈ closedFace s, g w = proj (f w))
    (hf : HasFDerivWithinAt f f' (closedFace s) y) (hy : y ∈ closedFace s)
    {v : Fin n → ℝ} (hv : ∀ i, i ∉ s → v i = 0) (hsum : ∑ i, v i = 0) :
    L v = f' v := by
  classical
  have hs : ∑ i ∈ s, v i = 0 := by
    rw [← hsum]
    exact Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hv i hi
  have hdec : v = ∑ i ∈ s, v i • ((Pi.single i 1 : Fin n → ℝ) - y) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hs, zero_smul, sub_zero]
    funext k
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    split_ifs with hk
    · rfl
    · exact hv k hk
  have key : ∀ i ∈ s, L ((Pi.single i 1 : Fin n → ℝ) - y) = f' ((Pi.single i 1 : Fin n → ℝ) - y) :=
    fun i hi => hasMFDerivWithinAt_apply_sub hL hgf hf hy
      ((convex_closedFace s).segment_subset hy (single_mem_closedFace hi))
  let L' : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) := L
  have key' : ∀ i ∈ s, L' ((Pi.single i 1 : Fin n → ℝ) - y) =
      f' ((Pi.single i 1 : Fin n → ℝ) - y) := key
  show L' v = f' v
  rw [hdec, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_smul, map_smul, key' i hi]

end Manifold.FlatTorus
