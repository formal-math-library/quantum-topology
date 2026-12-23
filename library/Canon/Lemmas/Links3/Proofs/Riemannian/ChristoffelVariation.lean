import Canon.Lemmas.Links3.Proofs.Riemannian.RicciEvolution
import Canon.Published3.Riemannian.ChristoffelVariation

/-!
# The variation of the Christoffel symbols under the Ricci flow

The rate of change of the Christoffel symbols that the proofs compute for the Ricci flow is the
official variation for the velocity `-2 Ric` of the metric.
-/

open Riemannian Riemannian.Coord

namespace Published3.Links.ChristoffelVariation

variable {n : ℕ} (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ)

/-- The covariant derivative of a tensor with two indices. -/
theorem covariantDerivative_two (S : Fin n → Fin n → Space n → ℝ) :
    Published3.Riemannian.covariantDerivative g (fun J : Fin 2 → Fin n => S (J 0) (J 1)) =
      fun I => cov2 g S (I 0) (I 1) (I 2) := by
  funext I y
  simp only [Published3.Riemannian.covariantDerivative, Fin.sum_univ_two, ← sub_sub]
  rfl

/-- The covariant derivative of a multiple of a tensor with two indices. -/
theorem cov2_const_mul (c : ℝ) (S : Fin n → Fin n → Space n → ℝ) (i j k : Fin n) (y : Space n) :
    cov2 g (fun j k y => c * S j k y) i j k y = c * cov2 g S i j k y := by
  have h : pd i (fun z => c * S j k z) y = c * pd i (S j k) y :=
    congrArg (fun F => F y (vec i)) (fderiv_const_smul_field (𝕜 := ℝ) (f := S j k) c)
  simp only [cov2, h, mul_sub, Finset.mul_sum, mul_left_comm c]

/-- **The variation of the Christoffel symbols, with the upper index lowered.** -/
theorem gammaRateLower_eq (a b c : Fin n) (y : Space n) :
    gammaRateLower g a b c y = Published3.Riemannian.christoffelVariationLower g
      (fun I y => -2 * Published3.Riemannian.ricciComponents g I y) ![a, b, c] y := by
  have h : (fun I y => -2 * Published3.Riemannian.ricciComponents g I y) =
      fun J : Fin 2 → Fin n => (fun j k y => -2 * ric g j k y) (J 0) (J 1) := by
    funext J y
    have hJ : ![J 0, J 1] = J := List.ofFn_inj.1 rfl
    exact congrArg (-2 * ·) ((ric_eq_ricciComponents g (J 0) (J 1) y).trans (by rw [hJ])).symm
  have e : ∀ i j k, Published3.Riemannian.covariantDerivative g
      (fun I y => -2 * Published3.Riemannian.ricciComponents g I y) ![i, j, k] y =
        -2 * cov2 g (ric g) i j k y := fun i j k => by
    rw [h]
    exact (congrFun (congrFun (covariantDerivative_two g _) ![i, j, k]) y).trans
      (cov2_const_mul g _ _ i j k y)
  refine Eq.trans ?_ (congrArg (· / 2) (congrArg₂ (· - ·) (congrArg₂ (· + ·) (e a b c) (e b a c))
    (e c a b))).symm
  rw [gammaRateLower]
  ring

/-- **The variation of the Christoffel symbols.** -/
theorem gammaRate_eq (k i j : Fin n) (y : Space n) :
    gammaRate g k i j y = Published3.Riemannian.christoffelVariation g
      (fun I y => -2 * Published3.Riemannian.ricciComponents g I y) y k i j :=
  Finset.sum_congr rfl fun l _ => congrArg (ginv g k l y * ·) (gammaRateLower_eq g i j l y)

end Published3.Links.ChristoffelVariation
