/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Geometry.Conifold.CotangentSphere
import Canon.KnotContact.Conormal
import Canon.Lemmas.Knot.Stereographic

/-!
# Conormals in three-space and in the three-sphere

The unit conormal of a knot is defined in the unit cotangent bundle of `ℝ³` and in that of the
three-sphere.  The inverse stereographic projection is conformal, so it takes unit covectors to unit
covectors after a rescaling, and the contact form `p dq` to a positive multiple of itself.  It
carries the one conormal onto the other.

## Main definitions

* `SharedLemmasB.sphereCovector`: the map of the unit cotangent bundles.

## Main results

* `SharedLemmasB.inner_sphereCovector_deriv`: the contact form is multiplied by `2 / (‖q‖² + 1)`.
* `SharedLemmasB.unitConormal_stereoInv`: the unit conormal of a knot of `ℝ³` goes onto that of its
  image in the sphere.
-/

open scoped RealInnerProductSpace

noncomputable section

namespace SharedLemmasB

open KnotContact Knot

/-- The map of the unit cotangent bundles over the inverse stereographic projection: the covector
`p` at `q` goes to its image under the differential, rescaled to the norm of `p`. -/
def sphereCovector (x : Phase) : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
  (stereoInv x.1, !₂[x.2 0, x.2 1, x.2 2, ⟪x.1, x.2⟫] - ⟪x.1, x.2⟫ • (stereoInv x.1).1)

/-- The inner product of three-space in coordinates. -/
private theorem inner_three (x y : Space) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [mul_comm]

/-- The inner product of four-space in coordinates. -/
private theorem inner_four (x y : EuclideanSpace ℝ (Fin 4)) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp [mul_comm]

/-- The coordinates of the covector on the sphere. -/
theorem sphereCovector_snd (q p : Space) :
    (sphereCovector (q, p)).2 =
      !₂[p 0 - 2 * ⟪q, p⟫ / (‖q‖ ^ 2 + 1) * q 0, p 1 - 2 * ⟪q, p⟫ / (‖q‖ ^ 2 + 1) * q 1,
        p 2 - 2 * ⟪q, p⟫ / (‖q‖ ^ 2 + 1) * q 2, 2 * ⟪q, p⟫ / (‖q‖ ^ 2 + 1)] := by
  have h : ‖q‖ ^ 2 + 1 ≠ 0 := by positivity
  ext i
  fin_cases i <;> simp [sphereCovector, stereoInv_apply] <;> field_simp
  ring

/-- The covectors on the sphere have the inner products of those in space. -/
theorem inner_sphereCovector (q p p' : Space) :
    ⟪(sphereCovector (q, p)).2, (sphereCovector (q, p')).2⟫ = ⟪p, p'⟫ := by
  have h : ‖q‖ ^ 2 + 1 ≠ 0 := by positivity
  have hq := norm_sq_eq_sum_three q
  rw [sphereCovector_snd, sphereCovector_snd, inner_four]
  simp only [Matrix.cons_val]
  have hp := inner_three q p
  have hp' := inner_three q p'
  rw [inner_three p p']
  generalize ⟪q, p⟫ = a at *
  generalize ⟪q, p'⟫ = b at *
  generalize ‖q‖ ^ 2 = n at *
  field_simp
  subst hp hp' hq
  ring

/-- The covectors on the sphere have the norms of those in space. -/
theorem norm_sphereCovector (q p : Space) : ‖(sphereCovector (q, p)).2‖ = ‖p‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_sphereCovector]

/-- The covectors on the sphere are tangent to it. -/
theorem inner_stereoInv_sphereCovector (q p : Space) :
    ⟪(stereoInv q : EuclideanSpace ℝ (Fin 4)), (sphereCovector (q, p)).2⟫ = 0 := by
  have h : ‖q‖ ^ 2 + 1 ≠ 0 := by positivity
  have hq := norm_sq_eq_sum_three q
  rw [sphereCovector_snd, stereoInv_apply, inner_four]
  simp only [Matrix.cons_val]
  have hp := inner_three q p
  generalize ⟪q, p⟫ = a at *
  generalize ‖q‖ ^ 2 = n at *
  field_simp
  subst hp hq
  ring

/-- Every covector of the sphere at a point other than the pole comes from space. -/
theorem exists_sphereCovector_eq (q : Space) {r : EuclideanSpace ℝ (Fin 4)}
    (hr : ⟪(stereoInv q : EuclideanSpace ℝ (Fin 4)), r⟫ = 0) :
    ∃ p : Space, (sphereCovector (q, p)).2 = r := by
  have h : ‖q‖ ^ 2 + 1 ≠ 0 := by positivity
  have hq := norm_sq_eq_sum_three q
  rw [stereoInv_apply, inner_four] at hr
  simp only [Matrix.cons_val] at hr
  field_simp at hr
  refine ⟨!₂[r 0 + r 3 * q 0, r 1 + r 3 * q 1, r 2 + r 3 * q 2], ?_⟩
  have hc : 2 * ⟪q, (!₂[r 0 + r 3 * q 0, r 1 + r 3 * q 1, r 2 + r 3 * q 2] : Space)⟫ /
      (‖q‖ ^ 2 + 1) = r 3 := by
    rw [inner_three, div_eq_iff h]
    simp only [Matrix.cons_val]
    linear_combination hr - 2 * r 3 * hq
  rw [sphereCovector_snd, hc]
  ext i
  fin_cases i <;> simp

/-- The velocity on the sphere of a curve of three-space. -/
theorem hasDerivAt_stereoInv {c : ℝ → Space} {v : Space} {t : ℝ} (hc : HasDerivAt c v t) :
    HasDerivAt (fun s => (stereoInv (c s) : EuclideanSpace ℝ (Fin 4)))
      ((2 / (‖c t‖ ^ 2 + 1)) • (sphereCovector (c t, v)).2) t := by
  have h : ‖c t‖ ^ 2 + 1 ≠ 0 := by positivity
  have hn : HasDerivAt (fun s => ‖c s‖ ^ 2) (2 * ⟪c t, v⟫) t := hc.norm_sq
  have hi (i : Fin 3) : HasDerivAt (fun s => c s i) (v i) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hc
  rw [hasDerivAt_iff_hasFDerivAt, ← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
  intro i
  rw [hasFDerivWithinAt_univ, hasFDerivAt_iff_hasDerivAt]
  simp only [stereoInv_apply, sphereCovector_snd]
  fin_cases i
  · refine (((hi 0).const_mul 2).div (hn.add_const 1) h).congr_deriv ?_
    simp
    field_simp
  · refine (((hi 1).const_mul 2).div (hn.add_const 1) h).congr_deriv ?_
    simp
    field_simp
  · refine (((hi 2).const_mul 2).div (hn.add_const 1) h).congr_deriv ?_
    simp
    field_simp
  · refine ((hn.sub_const 1).div (hn.add_const 1) h).congr_deriv ?_
    simp
    field_simp
    ring

/-- The contact form `p dq` of the sphere is that of three-space times `2 / (‖q‖² + 1)`. -/
theorem inner_sphereCovector_deriv {c : ℝ → Space} {t : ℝ} (hc : DifferentiableAt ℝ c t)
    (p : Space) :
    ⟪(sphereCovector (c t, p)).2,
      deriv (fun s => (stereoInv (c s) : EuclideanSpace ℝ (Fin 4))) t⟫ =
      2 / (‖c t‖ ^ 2 + 1) * ⟪p, deriv c t⟫ := by
  rw [(hasDerivAt_stereoInv hc.hasDerivAt).deriv, real_inner_smul_right, inner_sphereCovector]

/-- **Conormals and stereographic projection.** The unit conormal of a knot of three-space goes onto
the unit conormal of its image in the three-sphere. -/
theorem unitConormal_stereoInv (K : SpaceKnot) :
    ConifoldTransition.unitConormal (fun s => stereoInv (K 0 s)) =
      sphereCovector '' KnotContact.unitConormal K := by
  have hK (s : ℝ) : DifferentiableAt ℝ (K 0) s :=
    ((K.contMDiff 0).contDiff.differentiable (by simp)) s
  have hpos (s : ℝ) : 2 / (‖K 0 s‖ ^ 2 + 1) ≠ 0 := by positivity
  ext ⟨y, r⟩
  constructor
  · rintro ⟨⟨⟨-, hr⟩, s, rfl : y = _, hs⟩, hr1⟩
    obtain ⟨p, rfl⟩ := exists_sphereCovector_eq _ hr
    exact ⟨(K 0 s, p), ⟨s, rfl, (norm_sphereCovector _ p).symm.trans hr1,
      (mul_eq_zero.1 ((inner_sphereCovector_deriv (hK s) p).symm.trans hs)).resolve_left (hpos s)⟩,
      rfl⟩
  · rintro ⟨⟨q, p⟩, ⟨s, rfl : _ = q, hp, hs⟩, h⟩
    rw [← h]
    exact ⟨⟨⟨norm_eq_of_mem_sphere _, inner_stereoInv_sphereCovector _ p⟩, s, rfl,
      (inner_sphereCovector_deriv (hK s) p).trans (mul_eq_zero_of_right _ hs)⟩,
      (norm_sphereCovector _ p).trans hp⟩

end SharedLemmasB
