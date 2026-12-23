/-
Cone coordinates of space off a ray.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Plane
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Cone coordinates of space

The stereographic coordinates of the direction of a point, from the south pole, and the logarithm of
its distance from the centre are coordinates of space off the ray to the south pole.

## Main definitions and results

* `Links5.cone`: the point with given coordinates.
* `Links5.bijective_fderiv_cone`: its differential is bijective.
-/

open Canon.SpherePlane Function
open scoped ContDiff

noncomputable section

namespace Links5

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The point of space whose direction has the stereographic coordinates `p.1` from the south pole
and whose distance from the centre has the logarithm `p.2`. -/
def cone (p : EuclideanSpace ℝ (Fin 2) × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  Real.exp p.2 • embedding p.1

theorem contDiff_cone : ContDiff ℝ ∞ cone :=
  (Real.contDiff_exp.comp contDiff_snd).smul (contDiff_embedding.comp contDiff_fst)

theorem norm_embedding (w : EuclideanSpace ℝ (Fin 2)) : ‖embedding w‖ = 1 :=
  mem_sphere_zero_iff_norm.1 (embedding_mem w)

theorem norm_cone (p : EuclideanSpace ℝ (Fin 2) × ℝ) : ‖cone p‖ = Real.exp p.2 := by
  rw [cone, norm_smul, norm_embedding, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]

theorem cone_ne_zero (p : EuclideanSpace ℝ (Fin 2) × ℝ) : cone p ≠ 0 := fun h => by
  have := norm_cone p
  rw [h, norm_zero] at this
  exact (Real.exp_pos _).ne this

/-- The coordinates of a point off the ray to the south pole. -/
private def coneInv (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) × ℝ :=
  (projection (‖v‖⁻¹ • v), Real.log ‖v‖)

private theorem coneInv_cone (p : EuclideanSpace ℝ (Fin 2) × ℝ) : coneInv (cone p) = p := by
  rw [coneInv, norm_cone, Real.log_exp, cone, smul_smul, inv_mul_cancel₀ (Real.exp_pos _).ne',
    one_smul, projection_embedding]

theorem injective_cone : Injective cone :=
  LeftInverse.injective coneInv_cone

/-- The differential of the coordinates in the two directions. -/
theorem fderiv_cone (p q : EuclideanSpace ℝ (Fin 2) × ℝ) :
    fderiv ℝ cone p q =
      Real.exp p.2 • (fderiv ℝ embedding p.1 q.1 + q.2 • embedding p.1) := by
  have h1 : HasFDerivAt (fun p : E2 × ℝ => Real.exp p.2)
      (Real.exp p.2 • ContinuousLinearMap.snd ℝ E2 ℝ) p :=
    (Real.hasDerivAt_exp p.2).comp_hasFDerivAt p (ContinuousLinearMap.snd ℝ E2 ℝ).hasFDerivAt
  have h2 : HasFDerivAt (fun p : E2 × ℝ => embedding p.1)
      ((fderiv ℝ embedding p.1).comp (ContinuousLinearMap.fst ℝ E2 ℝ)) p :=
    (contDiff_embedding.differentiable (by simp) p.1).hasFDerivAt.comp p
      (ContinuousLinearMap.fst ℝ E2 ℝ).hasFDerivAt
  refine (DFunLike.congr_fun (h1.smul h2).fderiv q).trans ?_
  simp [smul_add, smul_smul]

/-- The differential of the coordinates is bijective. -/
theorem bijective_fderiv_cone (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    Bijective (fderiv ℝ cone p) := by
  have hd : DifferentiableAt ℝ coneInv (cone p) := by
    have hn : DifferentiableAt ℝ (fun v : E3 => ‖v‖) (cone p) :=
      (contDiffAt_norm ℝ (cone_ne_zero p) (n := 1)).differentiableAt (by simp)
    have h0 : ‖cone p‖ ≠ 0 := norm_ne_zero_iff.2 (cone_ne_zero p)
    have hu : DifferentiableAt ℝ (fun v : E3 => ‖v‖⁻¹ • v) (cone p) :=
      (hn.inv h0).smul differentiableAt_id
    have hp : DifferentiableAt ℝ projection (embedding p.1) := by
      have h1 : 1 + embedding p.1 2 ≠ 0 := by
        rw [one_add_embedding]
        exact (div_pos two_pos (denominator_pos p.1)).ne'
      refine differentiableAt_euclidean.2 fun i => ?_
      fin_cases i <;> simp [projection] <;> fun_prop (disch := exact h1)
    have he : ‖cone p‖⁻¹ • cone p = embedding p.1 := by
      rw [norm_cone, cone, smul_smul, inv_mul_cancel₀ (Real.exp_pos _).ne', one_smul]
    exact (DifferentiableAt.comp (g := projection) (cone p) (he ▸ hp) hu).prodMk (hn.log h0)
  have hc := (contDiff_cone.differentiable (by simp) p).hasFDerivAt
  have hid := (hd.hasFDerivAt.comp p hc).unique
    ((hasFDerivAt_id p).congr_of_eventuallyEq (.of_forall coneInv_cone))
  have hinj : Injective (fderiv ℝ cone p) := LeftInverse.injective (DFunLike.congr_fun hid)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ cone p).toLinearMap) (by simp)).1 hinj⟩

/-- The second coordinate of the differential of the stereographic parametrisation on the great
circle. -/
theorem fderiv_embedding_apply_one (a : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ embedding !₂[a, 0] u 1 = 2 * u 1 / (1 + a ^ 2) := by
  have hd := contDiff_embedding.differentiable (by simp) (!₂[a, 0] : E2)
  have h1 : HasFDerivAt (fun w : E2 => embedding w 1)
      ((EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).comp (fderiv ℝ embedding !₂[a, 0]))
      !₂[a, 0] :=
    ((EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt.comp _ hd.hasFDerivAt :)
  have hl : HasDerivAt (fun t : ℝ => (!₂[a, 0] : E2) + t • u) u 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add (!₂[a, 0] : E2)
  refine ((h1.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)).unique (f := _) ?_ :)
  have hx : HasDerivAt (fun t : ℝ => a + t * u 0) (u 0) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (u 0)).const_add a
  have hy : HasDerivAt (fun t : ℝ => t * u 1) (u 1) 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).mul_const (u 1)
  have hq := ((hx.fun_pow 2).fun_add (hy.fun_pow 2)).const_add 1
  refine (((hy.const_mul 2).fun_div hq (by positivity)).congr_deriv ?_).congr_of_eventuallyEq
    (.of_forall fun t => ?_)
  · simp
    field_simp
  · simp [embedding]

end Links5

end
