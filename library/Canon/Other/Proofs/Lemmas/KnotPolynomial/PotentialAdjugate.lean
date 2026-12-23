import Canon.Other.Proofs.Lemmas.KnotPolynomial.PotentialInversion
import Mathlib.Topology.Instances.Matrix

/-!
# The Alexander–Conway function through the adjugate of the coloured Burau matrix

On a labelled closed braid the function times the difference of the variable at any position and
its inverse is an exponential times the diagonal entry there of the adjugate of one less the
coloured Burau matrix. Both sides are continuous, so for two or more components this holds also
where variables are one.

## Main results

* `Canon.Link.IsAlexanderConwayFunction.mul_eq_adjugate`
* `Canon.Link.IsAlexanderConwayFunction.mul_eq_adjugate_of_ne_one`
-/

noncomputable section

open Complex Matrix

namespace Canon

/-- One less a square through the difference of a variable and its inverse. -/
theorem one_sub_exp_two_mul (z : ℂ) : 1 - exp (2 * z) = -exp z * (exp z - exp (-z)) := by
  simp only [neg_mul, mul_sub, ← exp_add, add_neg_cancel, exp_zero, two_mul]
  ring

namespace BraidWord

open BraidGroup

variable {N n : ℕ}

/-- The squares of the variables with logarithms `u`, as units. -/
def squareUnits (u : Fin N → ℂ) (p : Fin N) : ℂˣ :=
  Units.mk0 (exp (2 * u p)) (exp_ne_zero _)

theorem continuous_burauMatrix_squareUnits {X : Type*} [TopologicalSpace X] :
    ∀ (w : BraidWord N) {g : X → Fin N → ℂ}, Continuous g →
      Continuous fun x => burauMatrix w (squareUnits (g x))
  | [], g, _ => by simpa [burauMatrix] using continuous_const
  | (i, b) :: w, g, hg => by
    have h : ∀ x, labelBelow (i, b) (squareUnits (g x)) = squareUnits (labelBelow (i, b) (g x)) :=
      fun _ => rfl
    simp only [burauMatrix, h]
    refine (continuous_burauMatrix_squareUnits w ?_).matrix_mul (continuous_matrix fun p q => ?_)
    · exact continuous_pi fun p => (continuous_apply _).comp hg
    · simp only [burauLetter, squareUnits, Matrix.of_apply]
      split_ifs <;> simp [Pi.single_apply, ← exp_neg] <;> split_ifs <;> fun_prop

theorem continuous_crossingSum {X : Type*} [TopologicalSpace X] :
    ∀ (w : BraidWord N) {g : X → Fin N → ℂ}, Continuous g →
      Continuous fun x => crossingSum w (g x)
  | [], g, _ => continuous_const
  | (i, b) :: w, g, hg => by
    have := continuous_crossingSum w (g := fun x => labelBelow (i, b) (g x))
      (continuous_pi fun p => (continuous_apply _).comp hg)
    simp only [crossingSum]
    fun_prop

theorem crossingSum_zero : ∀ w : BraidWord N, crossingSum w 0 = 0
  | [] => rfl
  | (i, b) :: w => by
    have h : labelBelow (i, b) (0 : Fin N → ℂ) = 0 := rfl
    simp [crossingSum, h, crossingSum_zero w]

/-- The factor between the diagonal entry at `q` of the adjugate and the Alexander–Conway
function of the closure times `t - t⁻¹` for the variable at `q`. -/
def adjugateFactor (w : BraidWord (n + 1)) (q : Fin (n + 1)) (u : Fin (n + 1) → ℂ) : ℂ :=
  (-1) ^ (n + w.length) * exp (∑ p, u p - u q - crossingSum w u) *
    (∏ s ∈ Finset.Ioi q, (squareUnits u s : ℂ))⁻¹

theorem continuous_adjugateFactor {X : Type*} [TopologicalSpace X] (w : BraidWord (n + 1))
    (q : Fin (n + 1)) {g : X → Fin (n + 1) → ℂ} (hg : Continuous g) :
    Continuous fun x => adjugateFactor w q (g x) := by
  have h1 := continuous_crossingSum w hg
  have h2 : Continuous fun x => (∏ s ∈ Finset.Ioi q, (squareUnits (g x) s : ℂ))⁻¹ :=
    (show Continuous fun x => ∏ s ∈ Finset.Ioi q, (squareUnits (g x) s : ℂ) by
      simp only [squareUnits, Units.val_mk0]
      fun_prop).inv₀ fun x => Finset.prod_ne_zero_iff.2 fun s _ => Units.ne_zero _
  exact Continuous.mul (by fun_prop) h2

end BraidWord

namespace Link.IsAlexanderConwayFunction

open BraidGroup BraidWord

variable {L : Link} {f : (Fin L.numComponents → ℂ) → ℂ}

/-- For two or more components the function is continuous. -/
theorem continuous_of_ne_one (hf : L.IsAlexanderConwayFunction f) (hm : L.numComponents ≠ 1) :
    Continuous f := by
  obtain ⟨⟨-, p, -, -, rfl⟩, -⟩ := hf
  unfold alexanderConwayValue
  simp only [if_neg hm, div_one, Finsupp.sum]
  fun_prop

variable (hf : L.IsAlexanderConwayFunction f)
  {φ : Fin L.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
  {hφ : ∀ i, IsFraming (L.curve i) (φ i)} {n : ℕ} {w : BraidWord (n + 1)}
  {c : Fin (n + 1) → Fin L.numComponents}

include hf

/-- Where no variable equals its inverse, the function times `t - t⁻¹` at a position is the
factor times the diagonal entry of the adjugate. -/
theorem mul_eq_adjugate (hc : IsLabelledClosure (ofWord w) ⟨L, φ, hφ⟩ c) (q : Fin (n + 1))
    {v : Fin L.numComponents → ℂ} (hv : ∀ j, exp (v j) ≠ exp (-v j)) :
    f v * (exp (v (c q)) - exp (-v (c q))) = adjugateFactor w q (v ∘ c) *
      (1 - burauMatrix w (squareUnits (v ∘ c))).adjugate q q := by
  set T := squareUnits (v ∘ c) with hT
  have hd := sub_ne_zero.2 (hv (c (Fin.last n)))
  have hnum := hf.2 φ hφ n w c hc v (hv _)
  have hTfix : labelThrough w T = T := by
    rw [labelThrough_eq_comp_toPerm]
    funext p
    have e : c (toPerm (ofWord w) p) = c p := (hc.apply_eq_iff _ _).2 ⟨-1, by simp⟩
    exact Units.ext (by simp [T, squareUnits, e])
  have hA := adjugate_one_sub_burauMatrix hTfix q q
  have hone : ∀ p, (1 : ℂ) - (T p : ℂ) = -exp (v (c p)) * (exp (v (c p)) - exp (-v (c p))) :=
    fun p => one_sub_exp_two_mul _
  rw [hone, hone, tailProduct, Units.coe_prod] at hA
  have hminor : ((burauMatrix w T - 1).submatrix Fin.castSucc Fin.castSucc).det =
      (-1) ^ n * burauMinor w T := by
    rw [burauMinor, show burauMatrix w T - 1 = -(1 - burauMatrix w T) from (neg_sub _ _).symm,
      Matrix.submatrix_neg, Pi.neg_apply, Pi.neg_apply, Matrix.det_neg, Fintype.card_fin]
  rw [BraidWord.potentialNumerator,
    show (fun p => Units.mk0 (exp (2 * (v ∘ c) p)) (exp_ne_zero _)) = T from rfl, hminor]
    at hnum
  simp only [Function.comp_apply] at hnum
  have hsum : exp (∑ p, v (c p) - v (c q) - crossingSum w (v ∘ c)) * exp (v (c q)) =
      exp (∑ p : Fin n, v (c p.castSucc) - crossingSum w (v ∘ c)) *
        exp (v (c (Fin.last n))) := by
    rw [← exp_add, ← exp_add, Fin.sum_univ_castSucc]
    ring_nf
  have hP : ∏ s ∈ Finset.Ioi q, (T s : ℂ) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun s _ => Units.ne_zero _
  simp only [adjugateFactor, Function.comp_apply, ← hT]
  rw [mul_right_comm, ← div_eq_mul_inv, eq_div_iff hP]
  refine mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hd (exp_ne_zero (v (c (Fin.last n)))))
    (exp_ne_zero (v (c q)))) ?_
  linear_combination ((exp (v (c q)) - exp (-v (c q))) * (∏ s ∈ Finset.Ioi q, (T s : ℂ)) *
      exp (v (c q)) * exp (v (c (Fin.last n)))) * hnum +
    (-1) ^ (n + w.length) * exp (∑ p : Fin n, v (c p.castSucc) - crossingSum w (v ∘ c)) *
      exp (v (c (Fin.last n))) * hA -
    (-1) ^ (n + w.length) * (1 - burauMatrix w T).adjugate q q *
      (exp (v (c (Fin.last n))) - exp (-v (c (Fin.last n)))) * exp (v (c (Fin.last n))) * hsum

/-- For two or more components the same holds at every point. -/
theorem mul_eq_adjugate_of_ne_one (hm : L.numComponents ≠ 1)
    (hc : IsLabelledClosure (ofWord w) ⟨L, φ, hφ⟩ c) (q : Fin (n + 1))
    (v : Fin L.numComponents → ℂ) :
    f v * (exp (v (c q)) - exp (-v (c q))) = adjugateFactor w q (v ∘ c) *
      (1 - burauMatrix w (squareUnits (v ∘ c))).adjugate q q := by
  refine congrFun (Continuous.ext_on (dense_exp_ne_exp_neg _) ?_ ?_ fun v hv =>
    hf.mul_eq_adjugate hc q hv) v
  · have := hf.continuous_of_ne_one hm
    fun_prop
  · exact (continuous_adjugateFactor w q (by fun_prop)).mul
      ((continuous_const.sub (continuous_burauMatrix_squareUnits w
        (by fun_prop))).matrix_adjugate.matrix_elem q q)

end Link.IsAlexanderConwayFunction

end Canon
