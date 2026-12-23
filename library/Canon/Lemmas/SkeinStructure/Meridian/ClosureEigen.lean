/-
The meridian on the closures of the elements of Aiston and Morton.
-/
import Canon.Lemmas.Hecke.Seminormal.AdmissibleField
import Canon.Lemmas.SkeinStructure.Independence.AxisAction
import Canon.Lemmas.SkeinStructure.Independence.Skein
import Canon.Lemmas.SkeinStructure.Meridian.Eigen
import Canon.Lemmas.SkeinStructure.Meridian.EmptyLink
import Canon.Lemmas.SkeinStructure.Meridian.TwistIdempotent
import Canon.Lemmas.SkeinStructure.TorusCurves.SlopePowerSum
import Canon.Lemmas.SymmetricFunction.SmallDiagrams

/-!
# The meridian has the closed idempotents as eigenvectors

The twist of the solid torus takes the closure of the element of Aiston and Morton of `μ` to
`v ^ |μ| s ^ (-2 c(μ))` times itself and carries `P_(1,0)` to `P_(1,1)`, fixing `P_(0,1)`.  So,
where the closures are the images of the Schur functions, `P_(0,1)` multiplies the one of `μ` by
`(v⁻¹ - v) / (s - s⁻¹) - (s - s⁻¹) v ∑ s ^ (-2 c)`, the sum over the cells, `c` the content.

## Main results

* `SkeinStructure.Meridian.admissible_sq`: the parameter of the Hecke algebras is admissible.
* `SkeinStructure.Meridian.boundaryAction_meridian_schur`: the eigenvalues of the meridian.
-/

noncomputable section

namespace SkeinStructure.Meridian

open Homfly Homfly.FramedAnnulus SymmetricFunction Braid
open EllipticHall (moveVec)

variable {K : Type*} [Field K] {v s : Kˣ}

/-- The square of a unit of infinite order is admissible. -/
theorem admissible_sq (hs : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1) :
    HeckeAlgebraB.ContentRep.Admissible (s * s) := by
  rw [← pow_two]
  exact HeckeAlgebraB.ContentRep.admissible_sq_of_not_isOfFinOrder s fun h => by
    obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 h
    exact hs n (by omega) (by rwa [zpow_natCast])

variable (τ : ∀ n, SkeinAlgebra K ((1⁻¹ : Kˣ) : K) ((s : K) - ↑s⁻¹) n →ₗ[K] AnnulusAlgebra v s)
  (hτ : ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
    τ n (SkeinAlgebra.ofBraid _ _ (BraidGroup.mk n (FreeGroup.mk w))) = closure _ _ _ w)

include hτ in
/-- The meridian has the images of the Schur functions as eigenvectors, when these are the closed
idempotents. -/
theorem boundaryAction_meridian_schur (hs : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1)
    {W : ℤ × ℤ → TorusAlgebra v s}
    (hP : ∀ x Q, TorusAlgebra.IsSlopePowerSum v s x Q → Q = W x)
    (hW : ∀ x y, W x * W y - W y * W x =
      EllipticHall.qDiff s (EllipticHall.det x y) • W (x + y))
    (ι : MvPolynomial ℕ K →ₐ[K] AnnulusAlgebra v s)
    (hcore : ι (complete K 1) = closure _ _ _ (n := 1) [])
    (hschur : ∀ μ : YoungDiagram, IsIdempotentClosure v s μ (ι (schur K μ))) (μ : YoungDiagram) :
    boundaryAction v s (W (0, 1)) (ι (schur K μ)) =
      (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹) + -(EllipticHall.qDiff s 1 * (v : K)) *
        ∑ a ∈ μ.cells, (((s ^ (-2 : ℤ)) ^ ((a.2 : ℤ) - a.1) : Kˣ) : K)) • ι (schur K μ) := by
  have h10 := hP _ _ (isSlopePowerSum_decorate_one v s hs)
  obtain ⟨P, hP01, -⟩ := existsUnique_isSlopePowerSum v s (x := (0, 1)) (by simp)
    fun j hj _ => pow_two_mul_ne_one hs j hj
  obtain rfl := hP _ _ hP01
  have htwist : moveVec (twistMatrix 1) (1, 0) = (1, 1) ∧
      moveVec (twistMatrix 1) (0, 1) = (0, 1) := by simp [moveVec, twistMatrix]
  have h11 := hP _ _ (isSlopePowerSum_map v s (isSlopePowerSum_decorate_one v s hs) (twistMatrix 1))
  have h01 := hP _ _ (isSlopePowerSum_map v s hP01 (twistMatrix 1))
  rw [htwist.1] at h11
  rw [htwist.2] at h01
  refine apply_eq_smul_of_twist (T := annulusTwist _ _ _ 1) (e := fun μ => ι (schur K μ))
    (A := boundaryAction v s (W (1, 0))) (C := boundaryAction v s (W (1, 1)))
    (fun n hn h => hs ((-2) * n) (by omega) (by rw [zpow_mul, h])) ?_ ?_ ?_ (fun μ => ?_)
    (fun μ => ?_) ?_ μ
  · exact bracket_boundaryAction hW (1, 0) (0, 1)
  · refine LinearMap.ext fun c => ?_
    simp only [Module.End.mul_apply]
    rw [annulusTwist_boundaryAction, h01]
  · refine LinearMap.ext fun c => ?_
    simp only [Module.End.mul_apply]
    rw [annulusTwist_boundaryAction, ← h10, h11]
  · rw [annulusTwist_eq_smul_of_isIdempotentClosure
      (admissible_sq hs) (τ _) (hτ _) (hschur μ) 1, ← zpow_natCast, ← zpow_mul, one_mul, mul_one,
      neg_mul]
  · rw [← h10]
    exact boundaryAction_longitude_schur v s ι hcore μ
  · rw [SmallDiagrams.schur_bot, map_one,
      isSlopePowerSum_eq_slopeBand v s isCoprime_one_right hP01]
    exact boundaryAction_meridian_one v s

end SkeinStructure.Meridian
