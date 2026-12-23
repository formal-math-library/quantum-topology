import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Perturbing the identity of three-space by a Lipschitz map

A Lipschitz map given on part of three-space extends, one coordinate at a time, to a Lipschitz map
of the whole space, at the price of a factor `√3` in the constant. If the constant so obtained is
below one, then adding the extension to the identity yields a homeomorphism of space.
-/

namespace TrefoilR3.Extension

open Set
open scoped NNReal

local notation "E3" =>
  EuclideanSpace ℝ (Fin 3)

variable {S : Set E3} {f : E3 → E3} {L : ℝ≥0}

/-- Each coordinate of a Lipschitz map into space is Lipschitz on the same set, with the same
constant. -/
theorem lipschitzOnWith_coord (hf : LipschitzOnWith L f S) (j : Fin 3) :
    LipschitzOnWith L (fun x => f x j) S :=
  LipschitzOnWith.of_dist_le_mul fun x hx y hy =>
    (PiLp.dist_apply_le (f x) (f y) j).trans (hf.dist_le_mul x hx y hy)

/-- A Lipschitz map on a subset of space extends to a Lipschitz map on all of space, the constant
growing by the factor `√3`. -/
theorem exists_lipschitzWith_extension (hf : LipschitzOnWith L f S) :
    ∃ F : E3 → E3,
      LipschitzWith (L * NNReal.sqrt 3) F ∧ EqOn f F S := by
  have hcard :
      ((Fintype.card (Fin 3) : ℝ≥0) ^ (1 / (2 : ENNReal)).toReal) = NNReal.sqrt 3 := by
    rw [NNReal.sqrt_eq_rpow]
    simp
  -- Going from the sup metric to the Euclidean one stretches distances by at most `√3`.
  have hstretch : ∀ u v : Fin 3 → ℝ,
      dist (WithLp.toLp 2 u : E3) (WithLp.toLp 2 v) ≤ (NNReal.sqrt 3 : ℝ) * dist u v := by
    intro u v
    have hraw := (PiLp.antilipschitzWith_ofLp 2 fun _ : Fin 3 => ℝ).le_mul_dist
      (WithLp.toLp 2 u) (WithLp.toLp 2 v)
    rw [hcard] at hraw
    exact hraw
  -- In the sup metric the map extends with its constant unchanged.
  have hflat : LipschitzOnWith L (fun x => WithLp.ofLp (f x)) S :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy =>
      (dist_pi_le_iff (by positivity)).2 fun j =>
        (lipschitzOnWith_coord hf j).dist_le_mul x hx y hy
  obtain ⟨G, hG, hGS⟩ := hflat.extend_pi
  refine ⟨fun x => WithLp.toLp 2 (G x),
    LipschitzWith.of_dist_le_mul fun x y => ?_, fun x hx => ?_⟩
  · rw [NNReal.coe_mul, mul_comm (L : ℝ), mul_assoc]
    exact (hstretch (G x) (G y)).trans
      (mul_le_mul_of_nonneg_left (hG.dist_le_mul x y) (NNReal.coe_nonneg _))
  · exact congrArg (WithLp.toLp 2) (hGS hx)

/-- Given a map on a subset of space that is Lipschitz with constant below `1 / √3`, there is a
homeomorphism of space moving every point of the subset by the value of the map at it. -/
theorem exists_homeomorph_add_of_lipschitzOnWith
    (hL : (L : ℝ) * √3 < 1)
    (hf : LipschitzOnWith L f S) :
    ∃ Φ : E3 ≃ₜ E3,
      ∀ y ∈ S, Φ y = y + f y := by
  obtain ⟨F, hF, hFS⟩ := exists_lipschitzWith_extension hf
  have hsmall : L * NNReal.sqrt 3 < 1 := NNReal.coe_lt_coe.1 (by simpa using hL)
  let J : E3 ≃L[ℝ] E3 := .refl ℝ E3
  have hJ : Subsingleton E3 ∨ L * NNReal.sqrt 3 < ‖(J.symm : E3 →L[ℝ] E3)‖₊⁻¹ :=
    Or.inr (by simpa [J] using hsmall)
  have happrox : ApproximatesLinearOn (fun x => x + F x) (J : E3 →L[ℝ] E3) univ
      (L * NNReal.sqrt 3) := by
    intro x _ y _
    simpa [J, dist_eq_norm, add_sub_add_comm] using hF.dist_le_mul x y
  refine ⟨happrox.toHomeomorph _ hJ, fun y hy => ?_⟩
  change y + F y = y + f y
  rw [← hFS hy]

end TrefoilR3.Extension
