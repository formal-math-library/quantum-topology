/-
Values of the surgery bracket.
-/
import Canon.QuantumRep.OperatorSpace
import Canon.Lemmas.QuantumRep.Level
import Canon.Lemmas.Skein.FlatUnknot
import Canon.Lemmas.WRT.ChebyshevSumTwoMul
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Values of the surgery bracket

`QuantumRep.OperatorSpace.surgeryBracket A N` is the combination of the classes of the framed
links `N k` of `ℝ³` weighted by the coefficients of the Kirby colour of the level of `A`.  This
file computes the surgery bracket for one surgery component at level three, and the surgery
bracket of the flat unknot, which is the value of the Kirby colour at the value of a loop.  The
level and the Kirby colour at roots of unity are computed in `Canon.Lemmas.QuantumRep.Level`.

## Main results

* `QuantumRep.surgeryBracket_eq_threadSum`, `QuantumRep.surgeryBracket_fin_one`: the surgery
  bracket as a sum over the monomials of the Kirby colour.
* `QuantumRep.surgeryBracket_of_isPrimitiveRoot_twelve`: at a primitive twelfth root of unity
  the surgery bracket with one surgery component is `[N 0] - [N 1]`.
* `QuantumRep.surgeryBracket_cable_flatUnknotBand`: the surgery bracket of the flat unknot is
  the value of the Kirby colour at `-A² - A⁻²` times the class of the empty link.
* `QuantumRep.surgeryBracket_cable_flatUnknotBand_of_isPrimitiveRoot_twelve`: it is twice the
  class of the empty link at a primitive twelfth root of unity.
* `QuantumRep.surgeryBracket_cable_flatUnknotBand_ne_zero`,
  `QuantumRep.surgeryBracket_cable_flatUnknotBand_ne_zero_of_odd`: it does not vanish at a
  primitive `4r`-th root of unity, `r ≥ 2`, nor at a primitive `2r`-th root with `r ≥ 3` odd.
-/

open Polynomial
open scoped Manifold ContDiff

namespace QuantumRep

open OperatorSpace (level surgeryBracket)

/-- The surgery bracket is the sum, over the multi-degrees of the Kirby colour, of the classes
of the framed links `N k`. -/
theorem surgeryBracket_eq_threadSum (A : ℂˣ) {m : ℕ}
    (N : (Fin m → ℕ) → Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    surgeryBracket A N = Skein.threadSum (fun _ : Fin m => WRT.kirbyColor A (level A))
      fun k => Skein.SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ A (N k) :=
  rfl

/-- The surgery bracket with one surgery component: the sum over the monomials `a • X ^ k` of
the Kirby colour of `a` times the class of the framed link `N k`. -/
theorem surgeryBracket_fin_one (A : ℂˣ)
    (N : (Fin 1 → ℕ) → Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    surgeryBracket A N = (WRT.kirbyColor A (level A)).sum fun k a =>
      a • Skein.SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ A (N fun _ => k) := by
  rw [surgeryBracket_eq_threadSum, Skein.threadSum_unique]

/-- At a primitive twelfth root of unity a loop has the value `-1`. -/
theorem loopValue_of_isPrimitiveRoot_twelve {A : ℂˣ} (hA : IsPrimitiveRoot (A : ℂ) 12) :
    -((A ^ 2 : ℂˣ) : ℂ) - ((A ^ 2)⁻¹ : ℂˣ) = -1 := by
  have hAB : (A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) = 1 := by simp
  have h6 : (A : ℂ) ^ 6 = -1 :=
    WRT.pow_two_mul_eq_neg_one (r := 3) (by simpa using hA) (by norm_num)
  have h4 : (A : ℂ) ^ 4 ≠ 1 := hA.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have hcyc : (A : ℂ) ^ 4 - (A : ℂ) ^ 2 + 1 = 0 := by
    have hfac : ((A : ℂ) ^ 2 + 1) * ((A : ℂ) ^ 4 - (A : ℂ) ^ 2 + 1) = 0 := by
      linear_combination h6
    rcases mul_eq_zero.1 hfac with h | h
    · exfalso
      apply h4
      have : (A : ℂ) ^ 2 = -1 := by linear_combination h
      calc (A : ℂ) ^ 4 = ((A : ℂ) ^ 2) ^ 2 := by ring
        _ = 1 := by rw [this]; norm_num
    · exact h
  have e : -((A ^ 2 : ℂˣ) : ℂ) - ((A ^ 2)⁻¹ : ℂˣ)
      = -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 := by simp
  rw [e]
  have hB2 : (A : ℂ) ^ 2 * ((A⁻¹ : ℂˣ) : ℂ) ^ 2 = 1 := by rw [← mul_pow, hAB, one_pow]
  linear_combination (-((A⁻¹ : ℂˣ) : ℂ) ^ 2) * hcyc + ((A : ℂ) ^ 2 - 1) * hB2

/-- **The surgery bracket at level three.**  At a primitive twelfth root of unity, where the
Kirby colour is `1 - X`, the surgery bracket with one surgery component is the class of the link
without the surgery component minus the class of the link with one copy of it. -/
theorem surgeryBracket_of_isPrimitiveRoot_twelve {A : ℂˣ} (hA : IsPrimitiveRoot (A : ℂ) 12)
    (N : (Fin 1 → ℕ) → Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    surgeryBracket A N =
      Skein.SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ A (N fun _ => 0) -
        Skein.SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ A (N fun _ => 1) := by
  rw [surgeryBracket_fin_one, kirbyColor_level_of_isPrimitiveRoot_twelve hA]
  have h1 : (1 - X : ℂ[X]) = C 1 + monomial 1 (-1) := by
    rw [← C_mul_X_eq_monomial]
    simp [sub_eq_add_neg]
  set g : ℕ → ℂ → Skein.SkeinModule (Manifold.Orientation.euclidean 3) ℂ A := fun k a =>
    a • Skein.SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ A (N fun _ => k) with hg
  rw [h1, sum_add_index _ _ g (fun i => zero_smul _ _) (fun a b₁ b₂ => add_smul _ _ _),
    sum_C_index (f := g) (zero_smul _ _), sum_monomial_index _ g (zero_smul _ _), hg]
  beta_reduce
  rw [one_smul, neg_one_smul, sub_eq_add_neg]

/-! ### The surgery bracket of the flat unknot -/

/-- **The surgery bracket of the flat unknot.**  For the surgery link consisting of the flat
unknot with its framing of linking number zero, and no other link, the surgery bracket is the
value of the Kirby colour of the level of `A` at the value `-A² - A⁻²` of a loop, times the
class of the empty link: the `k`-th cable of the flat unknot is an unlink of `k` components. -/
theorem surgeryBracket_cable_flatUnknotBand (A : ℂˣ) :
    surgeryBracket A (fun k => Skein.cable (𝓡 3) Skein.flatUnknotBand k) =
      (WRT.kirbyColor A (level A)).eval (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) •
        Skein.SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ A ∅ := by
  rw [surgeryBracket_eq_threadSum, Skein.threadSum_mk_cable_flatUnknotBand, neg_add']

/-- The value of a loop in the two forms in which it is written. -/
theorem loopValue_eq (A : ℂˣ) :
    -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 = -((A ^ 2 : ℂˣ) : ℂ) - ((A ^ 2)⁻¹ : ℂˣ) := by
  simp

/-- At a primitive twelfth root of unity the surgery bracket of the flat unknot is twice the
class of the empty link: the Kirby colour `1 - X` takes the value `2` at the value `-1` of a
loop. -/
theorem surgeryBracket_cable_flatUnknotBand_of_isPrimitiveRoot_twelve {A : ℂˣ}
    (hA : IsPrimitiveRoot (A : ℂ) 12) :
    surgeryBracket A (fun k => Skein.cable (𝓡 3) Skein.flatUnknotBand k) =
      (2 : ℂ) • Skein.SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ A ∅ := by
  rw [surgeryBracket_cable_flatUnknotBand, loopValue_eq, loopValue_of_isPrimitiveRoot_twelve hA,
    kirbyColor_level_of_isPrimitiveRoot_twelve hA]
  norm_num

/-- At a primitive `4r`-th root of unity with `r ≥ 2` the value `⟨ω⟩` of the Kirby colour of the
level of `A` at the value of a loop satisfies `(A² - A⁻²)² ⟨ω⟩ = -2r`. -/
theorem sq_mul_eval_kirbyColor_level {A : ℂˣ} {r : ℕ} (hA : IsPrimitiveRoot (A : ℂ) (4 * r))
    (hr : 2 ≤ r) :
    ((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 *
        (WRT.kirbyColor A (level A)).eval (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) =
      -2 * (r : ℂ) := by
  have hAB : (A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) = 1 := by simp
  have h := WRT.sq_mul_sum_eval_S_sq hA hAB hr
  rw [level_of_isPrimitiveRoot_four_mul hA]
  simp only [WRT.kirbyColor, eval_finsetSum, eval_mul, eval_C, ← loopValue_eq]
  simpa only [sq] using h

/-- At a primitive `2r`-th root of unity `A` with `r ≥ 3` odd, the parameter of the SO(3)
theory, the value `⟨ω⟩` of the Kirby colour of the level of `A` at the value `-A² - A⁻²` of a
loop satisfies `(A² - A⁻²)² ⟨ω⟩ = -2r`, as at a primitive `4r`-th root of unity. -/
theorem sq_mul_eval_kirbyColor_level_of_odd {A : ℂˣ} {r : ℕ}
    (hA : IsPrimitiveRoot (A : ℂ) (2 * r)) (hr : Odd r) (hr3 : 3 ≤ r) :
    ((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 *
        (WRT.kirbyColor A (level A)).eval (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) =
      -2 * (r : ℂ) := by
  have hAB : (A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) = 1 := by simp
  have h := WRT.sq_mul_sum_range_eval_S_sq hA hr3 hAB
  rw [level_of_isPrimitiveRoot_two_mul hA hr]
  simp only [WRT.kirbyColor, eval_finsetSum, eval_mul, eval_C, ← loopValue_eq]
  simpa only [sq] using h

/-- **The surgery bracket of the flat unknot does not vanish at the roots of unity of the
theory.**  At a primitive `4r`-th root of unity with `r ≥ 2` the surgery bracket of the flat
unknot is not zero. -/
theorem surgeryBracket_cable_flatUnknotBand_ne_zero {A : ℂˣ} {r : ℕ}
    (hA : IsPrimitiveRoot (A : ℂ) (4 * r)) (hr : 2 ≤ r) :
    surgeryBracket A (fun k => Skein.cable (𝓡 3) Skein.flatUnknotBand k) ≠ 0 := by
  rw [surgeryBracket_cable_flatUnknotBand, Ne,
    Skein.SkeinModule.smul_mk_empty_euclidean_eq_zero_iff]
  intro h0
  have h := sq_mul_eval_kirbyColor_level hA hr
  rw [h0, mul_zero] at h
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  exact hr0 (by linear_combination (1 / 2 : ℂ) * h)

/-- **The surgery bracket of the flat unknot does not vanish at the roots of unity of the SO(3)
theory.**  At a primitive `2r`-th root of unity with `r ≥ 3` odd the surgery bracket of the flat
unknot is not zero. -/
theorem surgeryBracket_cable_flatUnknotBand_ne_zero_of_odd {A : ℂˣ} {r : ℕ}
    (hA : IsPrimitiveRoot (A : ℂ) (2 * r)) (hr : Odd r) (hr3 : 3 ≤ r) :
    surgeryBracket A (fun k => Skein.cable (𝓡 3) Skein.flatUnknotBand k) ≠ 0 := by
  rw [surgeryBracket_cable_flatUnknotBand, Ne,
    Skein.SkeinModule.smul_mk_empty_euclidean_eq_zero_iff]
  intro h0
  have h := sq_mul_eval_kirbyColor_level_of_odd hA hr hr3
  rw [h0, mul_zero] at h
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  exact hr0 (by linear_combination (1 / 2 : ℂ) * h)

end QuantumRep
