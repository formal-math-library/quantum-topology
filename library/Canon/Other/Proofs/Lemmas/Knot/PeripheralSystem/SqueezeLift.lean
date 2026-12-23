import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.InjectiveTorus
import Canon.Other.Proofs.Lemmas.Knot.Tube.Precomp

/-!
# The lift of a narrowing of the cylinder

Narrowing the cylinder to radius less than `r` is covered, in the coordinates
`(exp (i t), x + i y)`, by a smooth map of space of positive Jacobian.

## Main results

* `Canon.exists_lift_squeezeTube`
-/

noncomputable section

open Real
open scoped ContDiff

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Narrowing the cylinder has a smooth lift of positive Jacobian. -/
theorem exists_lift_squeezeTube {r : ℝ} (hr : 0 < r) :
    ∃ G : E → E, ContDiff ℝ ∞ G ∧
      (∀ u, squeezeTube r (squeezeTube 1 (circlePlane u)) = circlePlane (G u)) ∧
      ∀ u, 0 < (fderiv ℝ G u).det := by
  let Q : E → ℝ := fun u => √(1 + 2 * (u 1 ^ 2 + u 2 ^ 2))
  let G : E → E := fun u => !₂[u 0, r * u 1 / Q u, r * u 2 / Q u]
  have hp : ∀ i : Fin 3, ContDiff ℝ ∞ fun u : E => u i := fun i => contDiff_piLp_apply (p := 2)
  have hQpos : ∀ a b : ℝ, 0 < 1 + 2 * (a ^ 2 + b ^ 2) := fun a b => by positivity
  have hQ : ContDiff ℝ ∞ Q :=
    (contDiff_const.add (contDiff_const.mul (((hp 1).pow 2).add ((hp 2).pow 2)))).sqrt
      fun u => (hQpos _ _).ne'
  have hQ0 : ∀ u, Q u ≠ 0 := fun u => (Real.sqrt_pos.2 (hQpos _ _)).ne'
  have hG : ContDiff ℝ ∞ G := contDiff_euclidean.2 fun j => by
    fin_cases j
    · exact hp 0
    · exact (contDiff_const.mul (hp 1)).div hQ hQ0
    · exact (contDiff_const.mul (hp 2)).div hQ hQ0
  refine ⟨G, hG, fun u => ?_, fun u => ?_⟩
  · rw [squeezeTube_squeezeTube hr]
    have hn : ‖(circlePlane u).2‖ ^ 2 = u 1 ^ 2 + u 2 ^ 2 := by
      rw [Complex.sq_norm, circlePlane_apply, Complex.normSq_mk]; ring
    rw [hn]
    refine Prod.ext (by simp [circlePlane_apply, G]) (Complex.ext ?_ ?_) <;>
      simp [circlePlane_apply, G, Q] <;> ring
  · have hd := (hG.differentiable (by simp) u).hasFDerivAt
    have hc : ∀ (i : Fin 3) (v : E), fderiv ℝ G u v i =
        deriv (fun s : ℝ => G (u + s • v) i) 0 := fun i v => by
      have h1 : HasDerivAt (fun s : ℝ => G (u + s • v)) (fderiv ℝ G u v) 0 := by
        refine (hd.comp_hasDerivAt_of_eq (0 : ℝ) (f' := v) ?_ (by simp))
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
      exact (((EuclideanSpace.proj i : E →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt _ h1).deriv).symm
    set a := u 1
    set b := u 2
    set q := √(1 + 2 * (a ^ 2 + b ^ 2))
    have hq : 0 < q := Real.sqrt_pos.2 (hQpos a b)
    have hqq : q ^ 2 = 1 + 2 * (a ^ 2 + b ^ 2) := Real.sq_sqrt (hQpos a b).le
    -- the derivative of a narrowed coordinate along a line
    have key : ∀ a b x y : ℝ, deriv
        (fun s : ℝ => r * (a + s * x) / √(1 + 2 * ((a + s * x) ^ 2 + (b + s * y) ^ 2))) 0 =
        r * (x * (1 + 2 * (a ^ 2 + b ^ 2)) - a * (2 * (a * x + b * y))) /
          √(1 + 2 * (a ^ 2 + b ^ 2)) ^ 3 := fun a b x y => by
      have hl : ∀ a x : ℝ, HasDerivAt (fun s : ℝ => a + s * x) x 0 := fun a x => by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const x).const_add a
      have hS := (((hl a x).pow 2).add ((hl b y).pow 2)).const_mul 2 |>.const_add 1
      have hsq := hS.sqrt (by simpa using (hQpos a b).ne')
      have h := (((hl a x).const_mul r).div hsq (by
        simpa using (Real.sqrt_pos.2 (hQpos a b)).ne')).deriv
      refine h.trans ?_
      have hne := (Real.sqrt_pos.2 (hQpos a b)).ne'
      have hsq2 := Real.sq_sqrt (hQpos a b).le
      simp only [Pi.pow_apply, Pi.add_apply, zero_mul, add_zero, Nat.cast_ofNat,
        Nat.add_one_sub_one, pow_one]
      field_simp
      rw [hsq2]
    have k1 : ∀ v : E, fderiv ℝ G u v 1 =
        r * (v 1 * q ^ 2 - a * (2 * (a * v 1 + b * v 2))) / q ^ 3 := fun v => by
      rw [hc, hqq, ← key a b (v 1) (v 2)]
      simp [G, Q, a, b]
    have k2 : ∀ v : E, fderiv ℝ G u v 2 =
        r * (v 2 * q ^ 2 - b * (2 * (b * v 2 + a * v 1))) / q ^ 3 := fun v => by
      rw [hc, hqq, show q = √(1 + 2 * (b ^ 2 + a ^ 2)) by rw [add_comm (b ^ 2)],
        show a ^ 2 + b ^ 2 = b ^ 2 + a ^ 2 from add_comm _ _, ← key b a (v 2) (v 1)]
      congr 1
      funext s
      simp [G, Q, a, b, add_comm]
    have k0 : ∀ v : E, fderiv ℝ G u v 0 = v 0 := fun v => by
      rw [hc]
      simp [G]
    set B := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix B, Matrix.det_fin_three]
    simp only [LinearMap.toMatrix_apply, B, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr, ContinuousLinearMap.coe_coe, k0, k1, k2]
    simp
    field_simp
    nlinarith [sq_nonneg a, sq_nonneg b, hqq, mul_pos hq hq]

end Canon
