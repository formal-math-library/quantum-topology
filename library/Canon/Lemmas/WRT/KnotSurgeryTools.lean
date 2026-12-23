/-
Tools for the surgery formula for a knot: the root of unity `-exp(πi/(2r))`, the reflection of the
colours at an odd level, the level `3` on the round circle, and surgery diagrams without crossings.
-/
import Canon.LinkPoly.ColoredJonesRatio
import Canon.WRT.WittenRoot
import Canon.Lemmas.WRT.KnotSurgeryValue
import Canon.Lemmas.WRT.ChebyshevSum
import Canon.Lemmas.WRT.ColouredSum
import Canon.Lemmas.WRT.Crossingless
import Canon.Lemmas.Diagram.FramedUnlink
import Canon.Lemmas.Kirby.SurgeryExistence
import Canon.Lemmas.Kirby.SurgeryUnknot

/-!
# Tools for the surgery formula for a knot

The surgery formula for a knot with positive framing is computed at the Kauffman bracket variable
`A = -exp(πi/(2r))`.  This file collects what its tests need and what does not depend on the
formula itself: the loop value and the twist factors at this `A`, the reflection `i ↦ r - 2 - i`
of the colours at an odd level `r`, explicit values at the level `3` on the round circle, and
the surgery diagrams without crossings.

## Main results

* `WRT.loopValue_wittenRoot`, `WRT.coe_twistFactor_wittenRoot`: the loop value and the twist
  factors at `A = -exp(πi/(2r))`.
* `WRT.sum_range_eq_sum_even_add_reflect`, `WRT.coe_twistFactor_wittenRoot_reflect`: the
  reflection of the colours at an odd level.
* `WRT.eval₂_coloredJones_roundCircle`: the coloured Jones polynomials of the round circle at
  `A = -exp(πi/(2r))` are the quantum integers.
* `WRT.isSurgeryDiagram_roundCircle_sphere`, `WRT.exists_isSurgeryDiagram_unlink`: the round
  circle with framing `±1` is a surgery diagram of the 3-sphere, and every code without crossings
  with one framing on all its circles is a surgery diagram of some oriented 3-manifold.
-/

open Polynomial Finset Complex
open scoped Real

namespace WRT

/-- The number `exp(πi/r) - exp(-πi/r) = 2i sin(π/r)` is not zero for `r ≥ 2`. -/
theorem exp_sub_exp_neg_ne_zero {r : ℕ} (hr : 2 ≤ r) :
    cexp (π * I / r) - cexp (-(π * I / r)) ≠ 0 := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have h1 : cexp (π * I / r) - cexp (-(π * I / r)) = 2 * I * Complex.sin ((π / r : ℝ) : ℂ) := by
    have h2 := Complex.two_sin ((π / r : ℝ) : ℂ)
    have e1 : (π : ℂ) * I / r = ((π / r : ℝ) : ℂ) * I := by push_cast; ring
    rw [e1, show -(((π / r : ℝ) : ℂ) * I) = -((π / r : ℝ) : ℂ) * I by ring]
    linear_combination (-I) * h2 + (cexp (((π / r : ℝ) : ℂ) * I) - cexp (-((π / r : ℝ) : ℂ) * I))
      * Complex.I_mul_I
  rw [h1, ← Complex.ofReal_sin]
  have hpos : 0 < Real.sin (π / r) := by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ hr0]
    have h2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
    nlinarith [Real.pi_pos]
  exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr hpos.ne')


/-- The loop value `-A² - A⁻²` at `A = -exp(πi/(2r))` is `-exp(πi/r) - exp(-πi/r)`. -/
theorem loopValue_wittenRoot (r : ℕ) :
    -((wittenRoot r ^ 2 : ℂˣ) : ℂ) - ((wittenRoot r ^ 2)⁻¹ : ℂˣ)
      = -cexp (π * I / r) - cexp (-(π * I / r)) := by
  have h : ((wittenRoot r ^ 2 : ℂˣ) : ℂ) = cexp (π * I / r) := by
    rw [Units.val_pow_eq_pow_val]
    exact neg_exp_sq r
  rw [Units.val_inv_eq_inv_val, h, ← Complex.exp_neg]


/-- The twist factor `μ_n = (-1)^n A^(n(n+2))` at `A = -exp(πi/(2r))` is
`exp(πi/(2r))^(n(n+2))`, the power `q^(((n+1)²-1)/4)` of `q = exp(2πi/r)`. -/
theorem coe_twistFactor_wittenRoot (r n : ℕ) :
    ((twistFactor (wittenRoot r) n : ℂˣ) : ℂ) = cexp (π * I / (2 * r)) ^ (n * (n + 2)) := by
  unfold twistFactor
  have h : ((wittenRoot r : ℂˣ) : ℂ) = -cexp (π * I / (2 * r)) := rfl
  rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, h, neg_pow]
  have h2 : (-1 : ℂ) ^ (n * (n + 2)) = (-1) ^ n := neg_one_pow_mul_add_two_eq n
  have hs : (-1 : ℂ) ^ n * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  rw [h2]
  push_cast
  linear_combination cexp (π * I / (2 * r)) ^ (n * (n + 2)) * hs


/-- The colours `0 < n < r` are the colours `n + 1` with `0 ≤ n ≤ r - 2`. -/
theorem Ioo_zero_eq_map_succ (r : ℕ) :
    Finset.Ioo 0 r = (range (r - 1)).map ⟨Nat.succ, Nat.succ_injective⟩ := by
  ext n
  simp only [mem_Ioo, mem_map, mem_range, Function.Embedding.coeFn_mk, Nat.succ_eq_add_one]
  constructor
  · intro h
    exact ⟨n - 1, by omega, by omega⟩
  · rintro ⟨m, hm, rfl⟩
    omega


/-- The odd colours `0 < n < r` are the colours `n + 1` with `n` even and `0 ≤ n ≤ r - 2`. -/
theorem filter_odd_Ioo_zero_eq_map_succ (r : ℕ) :
    (Finset.Ioo 0 r).filter Odd
      = ((range (r - 1)).filter Even).map ⟨Nat.succ, Nat.succ_injective⟩ := by
  ext n
  simp only [mem_filter, mem_Ioo, mem_map, mem_range, Function.Embedding.coeFn_mk,
    Nat.succ_eq_add_one]
  constructor
  · rintro ⟨h, ho⟩
    refine ⟨n - 1, ⟨by omega, ?_⟩, by omega⟩
    obtain ⟨k, rfl⟩ := ho
    exact ⟨k, by omega⟩
  · rintro ⟨m, ⟨hm, he⟩, rfl⟩
    exact ⟨by omega, he.add_one⟩


/-- The coloured bracket of the round circle with the framing `p` is the value of the colour on
the unknot with framing `p`. -/
theorem colouredSum_roundCircle {R : Type*} [CommRing R] (A : Rˣ) (s : Finset ℕ)
    (o : LinkPoly.roundCircle.Orientation) (p : ℤ) :
    colouredSum A s LinkPoly.roundCircle o (fun _ => p) = colouredStabilizer A s p := by
  have hc : Fintype.card LinkPoly.roundCircle.Component = 1 :=
    card_component_of_numCrossings_eq_zero LinkPoly.roundCircle rfl
  obtain ⟨u⟩ := Fintype.card_eq_one_iff_nonempty_unique.1 hc
  rw [colouredSum_of_numCrossings_eq_zero A s LinkPoly.roundCircle o _ rfl]
  simp


/-- For `r` odd, a sum over `0 ≤ i ≤ r - 2` is the sum over the even `i` of the terms at `i` and
at `r - 2 - i`: the reflection `i ↦ r - 2 - i` exchanges the even and the odd indices. -/
theorem sum_range_eq_sum_even_add_reflect {M : Type*} [AddCommMonoid M] {r : ℕ} (hr : Odd r)
    (g : ℕ → M) :
    ∑ i ∈ range (r - 1), g i = ∑ i ∈ (range (r - 1)).filter Even, (g i + g (r - 2 - i)) := by
  rw [← sum_filter_add_sum_filter_not (range (r - 1)) Even, sum_add_distrib]
  congr 1
  refine sum_bij' (fun i _ => r - 2 - i) (fun i _ => r - 2 - i) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    rw [mem_filter, mem_range] at hi ⊢
    obtain ⟨N, rfl⟩ := hr
    refine ⟨by omega, ?_⟩
    rw [Nat.not_even_iff_odd] at hi
    obtain ⟨k, hk⟩ := hi.2
    exact ⟨N - 1 - k, by omega⟩
  · intro i hi
    rw [mem_filter, mem_range] at hi ⊢
    obtain ⟨N, rfl⟩ := hr
    refine ⟨by omega, ?_⟩
    rw [Nat.not_even_iff_odd]
    obtain ⟨k, hk⟩ := hi.2
    exact ⟨N - 1 - k, by omega⟩
  · intro i hi
    rw [mem_filter, mem_range] at hi
    omega
  · intro i hi
    rw [mem_filter, mem_range] at hi
    omega
  · intro i hi
    rw [mem_filter, mem_range] at hi
    congr 1
    omega


/-- The number `exp(πi/(2r))^r` is `i`. -/
theorem exp_pi_div_two_mul_pow (r : ℕ) (hr : r ≠ 0) : cexp (π * I / (2 * r)) ^ r = I := by
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  rw [← Complex.exp_nat_mul, show (r : ℂ) * (π * I / (2 * r)) = ((π / 2 : ℝ) : ℂ) * I by
    push_cast
    field_simp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  simp


/-- At `A = -exp(πi/(2r))` with `r` odd the twist factors of the colours `e_(r-2-i)` and `e_i`,
`i` even, differ by the factor `-iʳ`. -/
theorem coe_twistFactor_wittenRoot_reflect {r i : ℕ} (hi : i < r - 1) (he : Even i) :
    ((twistFactor (wittenRoot r) (r - 2 - i) : ℂˣ) : ℂ)
      = -I ^ r * ((twistFactor (wittenRoot r) i : ℂˣ) : ℂ) := by
  rw [coe_twistFactor_wittenRoot, coe_twistFactor_wittenRoot]
  obtain ⟨k, rfl⟩ : ∃ k, r = k + i + 2 := ⟨r - 2 - i, by omega⟩
  have hk : k + i + 2 - 2 - i = k := by omega
  rw [hk]
  have hI := exp_pi_div_two_mul_pow (k + i + 2) (by omega)
  have key : k * (k + 2) + (k + i + 2) * (2 * i + 2) = i * (i + 2) + (k + i + 2) * (k + i + 2) := by
    ring
  have h1 : cexp (π * I / (2 * ((k + i + 2 : ℕ) : ℂ))) ^ (k * (k + 2))
        * (cexp (π * I / (2 * ((k + i + 2 : ℕ) : ℂ))) ^ (k + i + 2)) ^ (2 * i + 2)
      = cexp (π * I / (2 * ((k + i + 2 : ℕ) : ℂ))) ^ (i * (i + 2))
        * (cexp (π * I / (2 * ((k + i + 2 : ℕ) : ℂ))) ^ (k + i + 2)) ^ (k + i + 2) := by
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, key]
  rw [hI] at h1
  have h2 : I ^ (2 * i + 2) = -1 := by
    obtain ⟨j, rfl⟩ := he
    rw [show 2 * (j + j) + 2 = 2 * (2 * j + 1) by ring, pow_mul, Complex.I_sq, pow_succ, pow_mul]
    norm_num
  rw [h2] at h1
  linear_combination -h1


/-- For `r` odd the number `1 - iʳ` is not zero. -/
theorem one_add_neg_I_pow_ne_zero {r : ℕ} (hr : Odd r) : (1 : ℂ) + -I ^ r ≠ 0 := by
  obtain ⟨k, rfl⟩ := hr
  have h : I ^ (2 * k + 1) = (-1) ^ k * I := by
    rw [pow_succ, pow_mul, Complex.I_sq]
  rw [h]
  rcases neg_one_pow_eq_or ℂ k with h1 | h1 <;> rw [h1] <;> intro h0
  · have := congrArg Complex.re h0
    simp at this
  · have := congrArg Complex.re h0
    simp at this


/-! ### The quantum integers at `q = exp(2πi/r)` -/

/-- For `x = exp(πi/r)`, `r ≥ 2`, the quotient `(x^(n+1) - x^(-(n+1))) / (x - x⁻¹)` is `(-1)^n`
times the value `⟨e_n⟩` of the Chebyshev polynomial `e_n` at the loop value `-A² - A⁻²`,
`A = -exp(πi/(2r))`. -/
theorem exp_pow_sub_div_eq_eval_S {r : ℕ} (hr : 2 ≤ r) (n : ℕ) :
    (cexp (π * I / r) ^ (n + 1) - cexp (-(π * I / r)) ^ (n + 1))
        / (cexp (π * I / r) - cexp (-(π * I / r)))
      = (-1) ^ n * (Chebyshev.S ℂ n).eval
        (-((wittenRoot r ^ 2 : ℂˣ) : ℂ) - ((wittenRoot r ^ 2)⁻¹ : ℂˣ)) := by
  have hne := exp_sub_exp_neg_ne_zero hr
  have hxy : (-cexp (π * I / r)) * (-cexp (-(π * I / r))) = 1 := by
    rw [neg_mul_neg, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have h := eval_S_mul_sub hxy n
  have e : -cexp (π * I / r) + -cexp (-(π * I / r)) = -cexp (π * I / r) - cexp (-(π * I / r)) := by
    ring
  rw [e] at h
  have hs : (-1 : ℂ) ^ n * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  rw [loopValue_wittenRoot, div_eq_iff hne]
  have h3 : (-cexp (π * I / r)) ^ (n + 1) - (-cexp (-(π * I / r))) ^ (n + 1)
      = -((-1) ^ n * (cexp (π * I / r) ^ (n + 1) - cexp (-(π * I / r)) ^ (n + 1))) := by
    rw [neg_pow, neg_pow (cexp (-(π * I / r)))]
    ring
  rw [h3] at h
  linear_combination (-1 : ℂ) ^ n * h
    - (cexp (π * I / r) ^ (n + 1) - cexp (-(π * I / r)) ^ (n + 1)) * hs

/-- The value at `A = -exp(πi/(2r))`, `r ≥ 2`, of the coloured Jones polynomial of colour `n + 1`
of the round circle is the quantum integer `[n + 1]` at `q = exp(2πi/r)`. -/
theorem eval₂_coloredJones_roundCircle {r : ℕ} (hr : 2 ≤ r) (n : ℕ) :
    LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (wittenRoot r)
        (LinkPoly.coloredJones LinkPoly.roundCircle LinkPoly.roundCircleOrientation (n + 1))
      = (cexp (π * I / r) ^ (n + 1) - cexp (-(π * I / r)) ^ (n + 1))
        / (cexp (π * I / r) - cexp (-(π * I / r))) := by
  rw [LinkPoly.eval₂_coloredJones, coloredJonesAt_roundCircle_succ, exp_pow_sub_div_eq_eval_S hr]

/-- A product of one constant over the components of the round circle is the constant. -/
theorem prod_component_roundCircle (z : ℂ) : ∏ _c : LinkPoly.roundCircle.Component, z = z := by
  rw [Finset.prod_const, Finset.card_univ,
    card_component_of_numCrossings_eq_zero LinkPoly.roundCircle rfl]
  exact pow_one z

/-! ### The level `3` -/

/-- `exp(πi/3) + exp(-πi/3) = 1`. -/
theorem exp_pi_div_three_add : cexp (π * I / (3 : ℕ)) + cexp (-(π * I / (3 : ℕ))) = 1 := by
  have e1 : (π : ℂ) * I / ((3 : ℕ) : ℂ) = ((π / 3 : ℝ) : ℂ) * I := by push_cast; ring
  rw [e1, show -(((π / 3 : ℝ) : ℂ) * I) = -((π / 3 : ℝ) : ℂ) * I by ring]
  have h2 := Complex.two_cos ((π / 3 : ℝ) : ℂ)
  rw [← Complex.ofReal_cos, Real.cos_pi_div_three] at h2
  rw [← h2]
  push_cast
  ring

/-- `exp(πi/3) exp(-πi/3) = 1`. -/
theorem exp_pi_div_three_mul : cexp (π * I / (3 : ℕ)) * cexp (-(π * I / (3 : ℕ))) = 1 := by
  rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

/-- At `q = exp(2πi/3)` the quantum integers `[1]` and `[2]` are `1`. -/
theorem exp_pi_div_three_quotients :
    (cexp (π * I / (3 : ℕ)) ^ 1 - cexp (-(π * I / (3 : ℕ))) ^ 1)
        / (cexp (π * I / (3 : ℕ)) - cexp (-(π * I / (3 : ℕ)))) = 1 ∧
      (cexp (π * I / (3 : ℕ)) ^ 2 - cexp (-(π * I / (3 : ℕ))) ^ 2)
        / (cexp (π * I / (3 : ℕ)) - cexp (-(π * I / (3 : ℕ)))) = 1 := by
  have hne := exp_sub_exp_neg_ne_zero (r := 3) (by norm_num)
  refine ⟨by rw [pow_one, pow_one]; exact div_self hne, ?_⟩
  rw [div_eq_iff hne]
  linear_combination (cexp (π * I / (3 : ℕ)) - cexp (-(π * I / (3 : ℕ)))) * exp_pi_div_three_add

/-- The values at `A = -exp(πi/6)` of the coloured Jones polynomials of colours `1` and `2` of
the round circle are `1`. -/
theorem eval₂_coloredJones_roundCircle_three :
    LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (wittenRoot 3)
        (LinkPoly.coloredJones LinkPoly.roundCircle LinkPoly.roundCircleOrientation 1) = 1 ∧
      LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (wittenRoot 3)
        (LinkPoly.coloredJones LinkPoly.roundCircle LinkPoly.roundCircleOrientation 2) = 1 := by
  have h1 := eval₂_coloredJones_roundCircle (r := 3) (by norm_num) 0
  have h2 := eval₂_coloredJones_roundCircle (r := 3) (by norm_num) 1
  rw [zero_add] at h1
  rw [show 1 + 1 = 2 from rfl] at h2
  exact ⟨h1.trans exp_pi_div_three_quotients.1, h2.trans exp_pi_div_three_quotients.2⟩

/-- The colours `0 < n < 3` are `1` and `2`. -/
theorem sum_Ioo_zero_three (g : ℕ → ℂ) : ∑ n ∈ Finset.Ioo 0 3, g n = g 1 + g 2 := by
  rw [show Finset.Ioo 0 3 = {1, 2} by decide, Finset.sum_pair (by norm_num)]

/-- The `3p`-th power of `exp(πi/6)` is `iᵖ`. -/
theorem exp_pi_div_six_zpow (p : ℤ) : cexp (π * I / (2 * (3 : ℕ))) ^ (p * 3) = I ^ p := by
  rw [mul_comm p 3, zpow_mul, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast,
    exp_pi_div_six_pow_three]

/-! ### Surgery diagrams without crossings -/

section Witnesses

open Metric
open scoped Manifold ContDiff

/-- The round circle with the framing `1` or `-1` is a surgery diagram of the 3-sphere. -/
theorem isSurgeryDiagram_roundCircle_sphere {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (o : LinkPoly.roundCircle.Orientation) :
    IsSurgeryDiagram LinkPoly.roundCircle o (fun _ => ε)
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) :=
  ⟨1, _, Diagram.PD.isFramedDiagramOfSphere_unknot ε o, Kirby.isSurgery_unlink_one_toSphere hε⟩


/-- The round circle with the framing `0` is a surgery diagram of `S¹ × S²`, with any
orientation. -/
theorem isSurgeryDiagram_roundCircle_circle_prod_sphere (o : LinkPoly.roundCircle.Orientation)
    (oM : Manifold.Orientation ((𝓡 1).prod (𝓡 2))
      (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    IsSurgeryDiagram LinkPoly.roundCircle o (fun _ => 0)
      (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) oM :=
  ⟨1, _, Diagram.PD.isFramedDiagramOfSphere_unknot 0 o,
    Kirby.isSurgery_unlink_one_toSphere_zero oM⟩


/-- The code without crossings with `k` circles, all with the framing `p`, is a surgery diagram
of some oriented smooth 3-manifold: the result of surgery on the trivial link with `k` components
framed by `p`. -/
theorem exists_isSurgeryDiagram_unlink (k : ℕ) (p : ℤ)
    (o : (⟨0, fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
      Diagram.PD.overOfOdd (fun c => c.elim0), Diagram.PD.overOfOdd_rot _, k⟩ :
        Diagram.PD).Orientation) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (oM : Manifold.Orientation (𝓡 3) M),
      IsSurgeryDiagram (⟨0, fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
        Diagram.PD.overOfOdd (fun c => c.elim0), Diagram.PD.overOfOdd_rot _, k⟩ : Diagram.PD) o
          (fun _ => p) M oM := by
  obtain ⟨e, he⟩ := Diagram.PD.isFramedDiagramOfSphere_unlink k (fun _ => p) o
  obtain ⟨M, _, _, _, oM, -, h⟩ :=
    Kirby.exists_isSurgery_of_intFramedLink ⟨(Knot.unlink k).toSphere, fun _ => p⟩
  exact ⟨M, inferInstance, inferInstance, inferInstance, oM, k, _, he, h⟩


/-- The round circle with the framing `p` is a surgery diagram of some oriented smooth
3-manifold, the result of surgery on the unknot with framing `p`. -/
theorem exists_isSurgeryDiagram_roundCircle (p : ℤ) (o : LinkPoly.roundCircle.Orientation) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (oM : Manifold.Orientation (𝓡 3) M),
      IsSurgeryDiagram LinkPoly.roundCircle o (fun _ => p) M oM :=
  exists_isSurgeryDiagram_unlink 1 p o

end Witnesses

end WRT
