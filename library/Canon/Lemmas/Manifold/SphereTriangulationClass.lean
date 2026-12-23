/-
The differential of the triangulation of the sphere by the boundary of a simplex.
-/
import Canon.Lemmas.Manifold.SphereCone
import Canon.Lemmas.Manifold.SphereTriangulation
import Canon.Lemmas.Triangulation.Realization
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# The triangulation of the sphere by the boundary of a simplex is smooth

The triangulation `Manifold.sphereTriangulation n` of the sphere `Sⁿ` sends the point of the
boundary of the standard simplex with barycentric coordinates `y` to the radial projection of
the point `∑ i, y i • simplexVertex n i` of `ℝⁿ⁺¹`.  The same formula defines a map on the set of
all `y` whose point is not the origin, smooth there, so the triangulation is smooth on every
closed simplex.  Its differential along a closed simplex is computed in `ℝⁿ⁺¹`: a derivative
`L` within a closed face satisfies

`∑ i, v i • simplexVertex n i = ν • ∑ i, y i • simplexVertex n i + ‖∑ i, y i • simplexVertex n i‖ • L v`

for every direction `v` of the face and some real `ν`, where `L v` is read in `ℝⁿ⁺¹`.  Hence the
differential is injective on the directions of the face.

## Main definitions

* `Manifold.simplexPoint n`: the linear map `y ↦ ∑ i, y i • simplexVertex n i`.
* `Manifold.sphereTriangulationMap n`: the radial projection of `simplexPoint n y`.

## Main results

* `Manifold.mvfderiv_coe_sphere_apply_of_sum_eq_zero`: a derivative within a closed face of a
  map to the sphere is computed in the ambient space on the directions of the face.
* `Manifold.contMDiffOn_sphereTriangulationMap`: the map `sphereTriangulationMap n` is smooth
  where `simplexPoint n` does not vanish.
* `Manifold.exists_simplexPoint_eq_smul_add`: the differential of the triangulation of the sphere
  along a closed simplex.
* `Manifold.eq_zero_of_hasMFDerivWithinAt_sphereTriangulation`: it is injective on the directions
  of the simplex.
-/

open scoped Manifold ContDiff
open Metric Module Set AbstractSimplicialComplex

namespace Manifold

section Ambient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Let `g` be a map to the unit sphere with a derivative `L` within the set `S` at `y`, whose
values on `S`, read in the ambient space, are those of a function `f` with derivative `f'` within
`S` at `y`.  Then, on the direction of a segment of `S` issued from `y`, the differential of the
inclusion of the sphere composed with `L` is `f'`. -/
theorem mvfderiv_coe_sphere_apply_sub {S : Set F} {g : F → sphere (0 : E) 1} {f : F → E}
    {f' : F →L[ℝ] E} {y z : F}
    {L : TangentSpace 𝓘(ℝ, F) y →L[ℝ] TangentSpace (𝓡 n) (g y)}
    (hL : HasMFDerivWithinAt 𝓘(ℝ, F) (𝓡 n) g S y L) (hgf : ∀ w ∈ S, (g w : E) = f w)
    (hf : HasFDerivWithinAt f f' S y) (hy : y ∈ S) (hz : segment ℝ y z ⊆ S) :
    mvfderiv (𝓡 n) (Subtype.val : sphere (0 : E) 1 → E) (g y) (L (z - y)) = f' (z - y) := by
  have hval : HasMFDerivAt (𝓡 n) 𝓘(ℝ, E) (Subtype.val : sphere (0 : E) 1 → E) (g y)
      (mfderiv (𝓡 n) 𝓘(ℝ, E) (Subtype.val : sphere (0 : E) 1 → E) (g y)) :=
    ((contMDiff_coe_sphere (m := 1) (n := n) (E := E)) (g y)).mdifferentiableAt
      one_ne_zero |>.hasMFDerivAt
  let L' : F →L[ℝ] E :=
    (mfderiv (𝓡 n) 𝓘(ℝ, E) (Subtype.val : sphere (0 : E) 1 → E) (g y)).comp L
  have h1 : HasFDerivWithinAt (fun w => ((g w : sphere (0 : E) 1) : E)) L' S y :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 (HasMFDerivAt.comp_hasMFDerivWithinAt y hval hL)
  have h2 : HasFDerivWithinAt (fun w => ((g w : sphere (0 : E) 1) : E)) f' S y :=
    hf.congr (fun w hw => hgf w hw) (hgf y hy)
  have h3 : z - y ∈ tangentConeAt ℝ S y := mem_tangentConeAt_of_segment_subset hz
  exact h1.unique_on h2 h3

/-- Let `g` be a map to the unit sphere with a derivative `L` within a closed face of the
standard simplex at `y`, whose values on the face, read in the ambient space, are those of a
function `f` with derivative `f'` within the face at `y`.  Then, on every direction of the face,
a vector `v` vanishing outside the face with coordinates of sum zero, the differential of the
inclusion of the sphere composed with `L` is `f'`. -/
theorem mvfderiv_coe_sphere_apply_of_sum_eq_zero {ι : Type*} [Fintype ι] {s : Finset ι}
    {g : (ι → ℝ) → sphere (0 : E) 1} {f : (ι → ℝ) → E} {f' : (ι → ℝ) →L[ℝ] E} {y : ι → ℝ}
    {L : TangentSpace 𝓘(ℝ, ι → ℝ) y →L[ℝ] TangentSpace (𝓡 n) (g y)}
    (hL : HasMFDerivWithinAt 𝓘(ℝ, ι → ℝ) (𝓡 n) g (closedFace s) y L)
    (hgf : ∀ w ∈ closedFace s, (g w : E) = f w) (hf : HasFDerivWithinAt f f' (closedFace s) y)
    (hy : y ∈ closedFace s) {v : ι → ℝ} (hv : ∀ i, i ∉ s → v i = 0) (hsum : ∑ i, v i = 0) :
    mvfderiv (𝓡 n) (Subtype.val : sphere (0 : E) 1 → E) (g y) (L v) = f' v := by
  classical
  -- the barycentre of the face, and a point of the face near it in the direction `v`
  have hs : s.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have h1 := hy.1.2
    rw [Finset.sum_eq_zero fun i _ => hy.2 i (by rw [hne]; exact Finset.notMem_empty i)] at h1
    exact zero_ne_one h1
  have hcard : (0 : ℝ) < (s.card : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (Finset.card_pos.2 hs))
  set c : ι → ℝ := fun i => if i ∈ s then ((s.card : ℝ))⁻¹ else 0 with hc
  have hcmem : c ∈ closedFace s := by
    refine ⟨⟨fun i => ?_, ?_⟩, fun i hi => if_neg hi⟩
    · show 0 ≤ (if i ∈ s then ((s.card : ℝ))⁻¹ else 0)
      split_ifs
      · exact hcard.le
      · exact le_rfl
    · show ∑ i, (if i ∈ s then ((s.card : ℝ))⁻¹ else 0) = 1
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Finset.card_pos.2 hs).ne')
  set ε : ℝ := (s.card : ℝ)⁻¹ / (1 + ‖v‖) with hε
  have hnorm : (0 : ℝ) < 1 + ‖v‖ := by positivity
  have hεpos : 0 < ε := div_pos hcard hnorm
  have hzmem : c + ε • v ∈ closedFace s := by
    refine ⟨⟨fun i => ?_, ?_⟩, fun i hi => ?_⟩
    · show 0 ≤ c i + ε * v i
      by_cases hi : i ∈ s
      · have h1 : |v i| ≤ ‖v‖ := norm_le_pi_norm v i
        have h2 : ε * ‖v‖ ≤ (s.card : ℝ)⁻¹ := by
          rw [hε, div_mul_eq_mul_div, div_le_iff₀ hnorm]
          nlinarith [norm_nonneg v]
        have h3 : -(ε * ‖v‖) ≤ ε * v i := by
          have := neg_abs_le (v i)
          nlinarith
        have h4 : c i = (s.card : ℝ)⁻¹ := if_pos hi
        linarith
      · rw [hv i hi, mul_zero, add_zero]
        exact hcmem.1.1 i
    · show ∑ i, (c i + ε * v i) = 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, mul_zero, add_zero]
      exact hcmem.1.2
    · show c i + ε * v i = 0
      rw [hv i hi, mul_zero, add_zero]
      exact hcmem.2 i hi
  let D : (ι → ℝ) →L[ℝ] E :=
    (mvfderiv (𝓡 n) (Subtype.val : sphere (0 : E) 1 → E) (g y)).comp L
  have h1 : D (c + ε • v - y) = f' (c + ε • v - y) :=
    mvfderiv_coe_sphere_apply_sub hL hgf hf hy ((convex_closedFace s).segment_subset hy hzmem)
  have h2 : D (c - y) = f' (c - y) :=
    mvfderiv_coe_sphere_apply_sub hL hgf hf hy ((convex_closedFace s).segment_subset hy hcmem)
  have h3 : ε • v = (c + ε • v - y) - (c - y) := by abel
  have h4 : D (ε • v) = f' (ε • v) := by
    rw [h3, map_sub, h1, h2]
    exact (map_sub f' _ _).symm
  rw [map_smul, map_smul] at h4
  exact smul_right_injective E hεpos.ne' h4

end Ambient

section Radial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The radial projection of a linear map `A` is differentiable where `A` does not vanish. -/
theorem differentiableAt_norm_inv_smul (A : F →L[ℝ] E) {y : F} (hy : A y ≠ 0) :
    DifferentiableAt ℝ (fun w => ‖A w‖⁻¹ • A w) y := by
  have h1 : DifferentiableAt ℝ (fun z : E => ‖z‖⁻¹ • z) (A y) :=
    ((SphereCone.contDiffOn_norm_inv_smul (E := E)).contDiffAt
      (isOpen_ne.mem_nhds hy)).differentiableAt (by simp)
  exact h1.comp y A.differentiableAt

/-- **The differential of a radial projection.**  If `f'` is the derivative at `y` of the radial
projection `w ↦ A w / ‖A w‖` of a linear map `A`, then `A v` is a multiple of `A y` plus
`‖A y‖ • f' v`. -/
theorem exists_eq_smul_add_of_hasFDerivAt_norm_inv_smul (A : F →L[ℝ] E) {y : F} (hy : A y ≠ 0)
    {f' : F →L[ℝ] E} (hf : HasFDerivAt (fun w => ‖A w‖⁻¹ • A w) f' y) (v : F) :
    ∃ ν : ℝ, A v = ν • A y + ‖A y‖ • f' v := by
  have h1 : HasFDerivAt (fun w => ‖A w‖) (fderiv ℝ (fun w => ‖A w‖) y) y :=
    (((contDiffAt_norm ℝ hy : ContDiffAt ℝ 1 _ _).differentiableAt one_ne_zero).comp y
      A.differentiableAt).hasFDerivAt
  have h2 := h1.smul hf
  have h3 : ((fun w => ‖A w‖) • fun w => ‖A w‖⁻¹ • A w) = A := by
    funext w
    show ‖A w‖ • ‖A w‖⁻¹ • A w = A w
    by_cases hw : A w = 0
    · rw [hw, smul_zero, smul_zero]
    · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hw), one_smul]
  rw [h3] at h2
  have h4 := congrArg (fun B : F →L[ℝ] E => B v) (A.hasFDerivAt.unique h2)
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] at h4
  exact ⟨fderiv ℝ (fun w => ‖A w‖) y v * ‖A y‖⁻¹, by rw [h4, ← smul_smul, add_comm]⟩

end Radial

section Simplex

variable {n : ℕ}

/-- The point of `ℝⁿ⁺¹` with barycentric coordinates `y` in the simplex with the vertices
`simplexVertex n`, as a linear function of `y`. -/
noncomputable def simplexPoint (n : ℕ) :
    (Fin (n + 2) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  ∑ i, (ContinuousLinearMap.proj i : (Fin (n + 2) → ℝ) →L[ℝ] ℝ).smulRight (simplexVertex n i)

/-- The value of `simplexPoint n`. -/
theorem simplexPoint_apply (y : Fin (n + 2) → ℝ) :
    simplexPoint n y = ∑ i, y i • simplexVertex n i := by
  simp [simplexPoint]

/-- A combination of the vertices `simplexVertex n` that vanishes, with a vanishing coefficient,
has all its coefficients zero: the only relation between the vertices is that their sum is
zero. -/
theorem eq_zero_of_simplexPoint_eq_zero {w : Fin (n + 2) → ℝ} (h : simplexPoint n w = 0)
    {i : Fin (n + 2)} (hi : w i = 0) : w = 0 := by
  rw [simplexPoint_apply] at h
  have hk : ∀ k : Fin (n + 1), w k.succ = w 0 := fun k => by
    have h1 := sum_smul_simplexVertex_apply n w k
    rw [h] at h1
    have h2 : (0 : EuclideanSpace ℝ (Fin (n + 1))) k = 0 := rfl
    linarith
  have hall : ∀ j, w j = w 0 := fun j => Fin.cases rfl hk j
  funext j
  rw [hall j, ← hall i, hi]
  rfl

/-- The point of a point of the boundary of the simplex is not the origin. -/
theorem simplexPoint_ne_zero {y : Fin (n + 2) → ℝ}
    (hy : y ∈ (AbstractSimplicialComplex.simplexBoundaryB n).stdRealization) :
    simplexPoint n y ≠ 0 := by
  rw [simplexPoint_apply]
  exact sum_smul_simplexVertex_ne_zero hy

/-- The radial projection to the sphere `Sⁿ` of the point with barycentric coordinates `y` in the
simplex with the vertices `simplexVertex n`.  On the boundary of the simplex it is the
triangulation of the sphere. -/
noncomputable def sphereTriangulationMap (n : ℕ) (y : Fin (n + 2) → ℝ) :
    sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  SphereCone.radial ⟨EuclideanSpace.single 0 1, by simp⟩ (simplexPoint n y)

/-- The value of `sphereTriangulationMap n` in `ℝⁿ⁺¹`. -/
theorem coe_sphereTriangulationMap {y : Fin (n + 2) → ℝ} (h : simplexPoint n y ≠ 0) :
    (sphereTriangulationMap n y : EuclideanSpace ℝ (Fin (n + 1))) =
      ‖simplexPoint n y‖⁻¹ • simplexPoint n y :=
  SphereCone.coe_radial _ h

/-- The value of the triangulation of the sphere in `ℝⁿ⁺¹`. -/
theorem coe_sphereTriangulation_toHomeomorph
    (y : (AbstractSimplicialComplex.simplexBoundaryB n).stdRealization) :
    ((sphereTriangulation n).toHomeomorph y : EuclideanSpace ℝ (Fin (n + 1))) =
      ‖simplexPoint n y‖⁻¹ • simplexPoint n y := by
  rw [simplexPoint_apply]
  exact coe_simplexBoundaryHomeomorphSphere n y

/-- On the boundary of the simplex the map `sphereTriangulationMap n` is the triangulation of the
sphere. -/
theorem sphereTriangulationMap_eq
    (y : (AbstractSimplicialComplex.simplexBoundaryB n).stdRealization) :
    sphereTriangulationMap n y = (sphereTriangulation n).toHomeomorph y :=
  Subtype.ext ((coe_sphereTriangulationMap (simplexPoint_ne_zero y.2)).trans
    (coe_sphereTriangulation_toHomeomorph y).symm)

/-- The map `sphereTriangulationMap n` is smooth where `simplexPoint n` does not vanish. -/
theorem contMDiffOn_sphereTriangulationMap :
    ContMDiffOn 𝓘(ℝ, Fin (n + 2) → ℝ) (𝓡 n) ∞ (sphereTriangulationMap n)
      {y | simplexPoint n y ≠ 0} := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  exact (SphereCone.contMDiffOn_radial (n := n) _).comp
    (simplexPoint n).contMDiff.contMDiffOn fun y hy => hy

/-- A closed face of the boundary of the simplex lies in the boundary. -/
theorem closedFace_subset_simplexBoundary {s : Finset (Fin (n + 2))}
    (hs : s ∈ (AbstractSimplicialComplex.simplexBoundaryB n).faces) :
    closedFace s ⊆ (AbstractSimplicialComplex.simplexBoundaryB n).stdRealization :=
  closedFace_subset_realization _ hs

/-- **The differential of the triangulation of the sphere along a closed simplex.**  Let `g`
agree with the triangulation of the sphere `Sⁿ` on the closed face spanned by a simplex `s`, and
let `L` be a derivative of `g` within this face at `y`.  For every direction `v` of the face, the
point `simplexPoint n v` is a multiple of `simplexPoint n y` plus `‖simplexPoint n y‖` times the
vector `L v` read in `ℝⁿ⁺¹`. -/
theorem exists_simplexPoint_eq_smul_add {s : Finset (Fin (n + 2))}
    (hs : s ∈ (AbstractSimplicialComplex.simplexBoundaryB n).faces)
    {g : (Fin (n + 2) → ℝ) → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hg : ∀ y : (AbstractSimplicialComplex.simplexBoundaryB n).stdRealization,
      (y : Fin (n + 2) → ℝ) ∈ closedFace s → g y = (sphereTriangulation n).toHomeomorph y)
    {y : Fin (n + 2) → ℝ} (hy : y ∈ closedFace s)
    {L : TangentSpace 𝓘(ℝ, Fin (n + 2) → ℝ) y →L[ℝ] TangentSpace (𝓡 n) (g y)}
    (hL : HasMFDerivWithinAt 𝓘(ℝ, Fin (n + 2) → ℝ) (𝓡 n) g (closedFace s) y L)
    {v : Fin (n + 2) → ℝ} (hv : ∀ i, i ∉ s → v i = 0) (hsum : ∑ i, v i = 0) :
    ∃ ν : ℝ, simplexPoint n v = ν • simplexPoint n y + ‖simplexPoint n y‖ •
      mvfderiv (𝓡 n) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
        EuclideanSpace ℝ (Fin (n + 1))) (g y) (L v) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  have hy0 : simplexPoint n y ≠ 0 := simplexPoint_ne_zero (closedFace_subset_simplexBoundary hs hy)
  have hd := (differentiableAt_norm_inv_smul (simplexPoint n) hy0).hasFDerivAt
  have hgf : ∀ w ∈ closedFace s, (g w : EuclideanSpace ℝ (Fin (n + 1))) =
      ‖simplexPoint n w‖⁻¹ • simplexPoint n w := fun w hw => by
    rw [hg ⟨w, closedFace_subset_simplexBoundary hs hw⟩ hw]
    exact coe_sphereTriangulation_toHomeomorph _
  rw [mvfderiv_coe_sphere_apply_of_sum_eq_zero (n := n) hL hgf hd.hasFDerivWithinAt hy hv hsum]
  exact exists_eq_smul_add_of_hasFDerivAt_norm_inv_smul (simplexPoint n) hy0 hd v

/-- **The triangulation of the sphere is an immersion on every closed simplex.**  Let `g` agree
with the triangulation of the sphere `Sⁿ` on the closed face spanned by a simplex `s`.  A
derivative `L` of `g` within this face, at any of its points, is injective on the directions of
the face: a vector vanishing outside `s`, with coordinates of sum zero, which `L` sends to zero,
is zero. -/
theorem eq_zero_of_hasMFDerivWithinAt_sphereTriangulation {s : Finset (Fin (n + 2))}
    (hs : s ∈ (AbstractSimplicialComplex.simplexBoundaryB n).faces)
    {g : (Fin (n + 2) → ℝ) → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hg : ∀ y : (AbstractSimplicialComplex.simplexBoundaryB n).stdRealization,
      (y : Fin (n + 2) → ℝ) ∈ closedFace s → g y = (sphereTriangulation n).toHomeomorph y)
    {y : Fin (n + 2) → ℝ} (hy : y ∈ closedFace s)
    {L : TangentSpace 𝓘(ℝ, Fin (n + 2) → ℝ) y →L[ℝ] TangentSpace (𝓡 n) (g y)}
    (hL : HasMFDerivWithinAt 𝓘(ℝ, Fin (n + 2) → ℝ) (𝓡 n) g (closedFace s) y L)
    {v : Fin (n + 2) → ℝ} (hv : ∀ i, i ∉ s → v i = 0) (hsum : ∑ i, v i = 0) (hLv : L v = 0) :
    v = 0 := by
  obtain ⟨ν, hν⟩ := exists_simplexPoint_eq_smul_add hs hg hy hL hv hsum
  rw [hLv, map_zero, smul_zero, add_zero, ← map_smul, ← sub_eq_zero, ← map_sub] at hν
  obtain ⟨i, hi⟩ : ∃ i, i ∉ s := by
    by_contra hcon
    exact hs.2 (Finset.eq_univ_iff_forall.2 fun i => by_contra fun hi => hcon ⟨i, hi⟩)
  have h0 : v - ν • y = 0 := eq_zero_of_simplexPoint_eq_zero hν (i := i) (by
    show v i - ν * y i = 0
    rw [hv i hi, hy.2 i hi, mul_zero, sub_zero])
  have h1 : ∑ j, (v - ν • y) j = 0 := by rw [h0]; simp
  have h2 : ∑ j, (v - ν • y) j = -ν := by
    show ∑ j, (v j - ν * y j) = -ν
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, hy.1.2, mul_one, zero_sub]
  have hν0 : ν = 0 := by linarith
  rw [hν0, zero_smul, sub_zero] at h0
  exact h0

end Simplex

end Manifold
