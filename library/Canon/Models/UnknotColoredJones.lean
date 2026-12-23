import Canon.Topology.Knot.ColoredJones.KauffmanBracket.ColoredJonesValue
import Canon.Models.UnknotCable

noncomputable section

namespace UnknotColoredJonesModel

open Set LaurentPolynomial Polynomial.Chebyshev ConcentricCirclesModel UnknotCableModel
open scoped TensorProduct

/-- The components of the standing unknot: one.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
-/
instance uniqueUnknot : Unique FramedLink.unknot.ι := inferInstanceAs (Unique Unit)

/-- The cable `U(zⁿ)` of the standing unknot has the bracket value `(-A² - A⁻²)ⁿ`, computed on its
diagram of `n` concentric circles.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 5.
-/
theorem unknot_cable_isBracketValue (n : ℕ) :
    (FramedLink.unknot.cable fun _ => n).IsBracketValue ((-T 2 - T (-2)) ^ n) :=
  ⟨_, ⟨_, ⟨ContinuousMap.id _, ContinuousMap.HomotopicWith.refl _ ⟨Homeomorph.refl _, rfl⟩,
    image_id _⟩, unknot_cable_isBlackboardRibbon n⟩, concentricDiagram_kauffmanBracket⟩

/-- `⟨P(z)⟩_U` has the value `P(-A² - A⁻²)`, for every `P ∈ ℤ[A^{±1}][z]`.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
-/
theorem isUnknotBracketValue_eval (P : Polynomial ℤ[T;T⁻¹]) :
    Kauffman.IsUnknotBracketValue P (P.eval (-T 2 - T (-2))) := by
  refine ⟨fun i => (-T 2 - T (-2)) ^ (i default), fun i _ => ?_, ?_⟩
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = fun _ => n :=
      ⟨i default, funext fun k => by rw [Subsingleton.elim k default]⟩
    exact unknot_cable_isBracketValue n
  · have hrepr : ∀ i : FramedLink.unknot.ι → ℕ,
        (Basis.piTensorProduct fun _ : FramedLink.unknot.ι =>
          Polynomial.basisMonomials ℤ[T;T⁻¹]).repr (⨂ₜ[ℤ[T;T⁻¹]] _, P) i = P.coeff (i default) := by
      intro i
      rw [Basis.piTensorProduct_repr_tprod_apply, Fintype.prod_unique]
      rfl
    rw [Finsupp.sum, Polynomial.eval_eq_sum, Polynomial.sum_def]
    refine (Finset.sum_nbij' (fun i => i default) (fun n => fun _ => n) ?_ ?_ ?_ ?_ ?_).symm
    · intro i hi
      rw [Finsupp.mem_support_iff, hrepr] at hi
      exact Polynomial.mem_support_iff.2 hi
    · intro n hn
      rw [Finsupp.mem_support_iff, hrepr]
      exact Polynomial.mem_support_iff.1 hn
    · intro i _
      exact funext fun k => by rw [Subsingleton.elim k default]
    · intro n _
      rfl
    · intro i _
      rw [hrepr]

/-- The framed coloured Jones polynomial of `U` at colour `n` has the value `e_{n-1}(A² + A⁻²)`
(`= [n]`), for every `n ∈ ℤ`.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §1.1, pdf p. 2.
-/
theorem isFramedColoredJonesValue_unknot (n : ℤ) :
    FramedLink.unknot.IsFramedColoredJonesValue (fun _ => n)
      ((S ℤ[T;T⁻¹] (n - 1)).eval (T 2 + T (-2))) := by
  have hsq : (((n - 1).negOnePow : ℤ) : ℤ[T;T⁻¹]) * (((n - 1).negOnePow : ℤ) : ℤ[T;T⁻¹]) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add, ← two_mul, Int.negOnePow_two_mul,
      Units.val_one, Int.cast_one]
  have e : ((n - 1).negOnePow : ℤ) • (S ℤ[T;T⁻¹] (n - 1)).eval (-T 2 - T (-2)) =
      (S ℤ[T;T⁻¹] (n - 1)).eval (T 2 + T (-2)) := by
    rw [show -T 2 - T (-2) = -(T 2 + T (-2) : ℤ[T;T⁻¹]) by ring, Kauffman.chebyshevS_eval_neg,
      zsmul_eq_mul, ← mul_assoc, hsq, one_mul]
  rw [← e]
  exact ⟨_, isUnknotBracketValue_eval (S ℤ[T;T⁻¹] (n - 1)), by rw [Fintype.sum_unique]⟩

/-- The framed coloured Jones polynomial of `U` at colour `2` has the value `[2] = A² + A⁻²`.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §1.1, pdf p. 2.
-/
theorem isFramedColoredJonesValue_unknot_two :
    FramedLink.unknot.IsFramedColoredJonesValue (fun _ => 2) (T 2 + T (-2)) := by
  have h := isFramedColoredJonesValue_unknot 2
  norm_num [S_one] at h
  exact h

/-- The framed coloured Jones polynomial of `U` at colour `3` has the value `[3] = A⁴ + 1 + A⁻⁴`.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §1.1, pdf p. 2.
-/
theorem isFramedColoredJonesValue_unknot_three :
    FramedLink.unknot.IsFramedColoredJonesValue (fun _ => 3) (T 4 + 1 + T (-4)) := by
  have h := isFramedColoredJonesValue_unknot 3
  have e : (S ℤ[T;T⁻¹] (3 - 1)).eval (T 2 + T (-2)) = T 4 + 1 + T (-4) := by
    have h1 : (T 2 * T 2 : ℤ[T;T⁻¹]) = T 4 := by rw [← T_add]; norm_num
    have h2 : (T (-2) * T (-2) : ℤ[T;T⁻¹]) = T (-4) := by rw [← T_add]; norm_num
    have h3 : (T 2 * T (-2) : ℤ[T;T⁻¹]) = 1 := by rw [← T_add]; norm_num
    rw [show (3 : ℤ) - 1 = 2 by norm_num, S_two]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    linear_combination h1 + h2 + 2 * h3
  rwa [e] at h

/-- At colour `1` on every component every framed link has the framed coloured Jones value `1`,
and no other.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §1.1, pdf p. 2.
-/
theorem isFramedColoredJonesValue_one_iff (L : FramedLink (ℝ × ℝ × ℝ)) (c : ℤ[T;T⁻¹]) :
    L.IsFramedColoredJonesValue (fun _ => 1) c ↔ c = 1 := by
  have ht : (⨂ₜ[ℤ[T;T⁻¹]] k, S ℤ[T;T⁻¹] ((fun _ : L.ι => (1 : ℤ)) k - 1)) =
      ⨂ₜ[ℤ[T;T⁻¹]] k, Polynomial.X ^ (fun _ : L.ι => 0) k := by
    simp only [sub_self, S_zero, pow_zero]
  have hv : ∀ c', L.IsMultiBracketValue
      (⨂ₜ[ℤ[T;T⁻¹]] k, S ℤ[T;T⁻¹] ((fun _ : L.ι => (1 : ℤ)) k - 1)) c' ↔ c' = 1 := by
    intro c'
    rw [ht, FramedLink.isMultiBracketValue_tprod_X_pow_iff]
    exact isBracketValue_iff_of_isEmpty (L.cable fun _ => 0) ⟨fun x => Fin.elim0 x.2⟩ c'
  rw [FramedLink.IsFramedColoredJonesValue]
  simp_rw [hv]
  simp only [sub_self, Finset.sum_const_zero, Int.negOnePow_zero, Units.val_one, one_smul,
    exists_eq_left]

/-- The Chebyshev polynomial at `x + x⁻¹` is the symmetric sum of powers:
`e_m(x + x⁻¹) = Σ_{j ≤ m} x^{m - 2j}`, for every `x ≠ 0` in `ℂ` and `m ∈ ℕ`.
See more: Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §7.1, pdf p. 99.
-/
theorem chebyshevS_eval_add_inv {x : ℂ} (hx : x ≠ 0) (m : ℕ) :
    (S ℂ m).eval (x + x⁻¹) = ∑ j ∈ Finset.range (m + 1), x ^ ((m : ℤ) - 2 * j) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m with
    | 0 => simp
    | 1 =>
      simp [Finset.sum_range_succ]
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h0 := ih m (by omega)
      have ec : ((m + 2 : ℕ) : ℤ) = (m : ℤ) + 2 := by push_cast; ring
      have ec1 : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
      rw [ec, S_add_two, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, ← ec1, h1,
        h0]
      have eA : x * ∑ j ∈ Finset.range (m + 1 + 1), x ^ (((m + 1 : ℕ) : ℤ) - 2 * j) =
          ∑ j ∈ Finset.range (m + 2), x ^ ((m : ℤ) + 2 - 2 * j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← zpow_one_add₀ hx, ec1]
        ring_nf
      have eB : x⁻¹ * ∑ j ∈ Finset.range (m + 1 + 1), x ^ (((m + 1 : ℕ) : ℤ) - 2 * j) =
          ∑ j ∈ Finset.range (m + 2), x ^ ((m : ℤ) - 2 * j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← zpow_neg_one, ← zpow_add₀ hx, ec1]
        ring_nf
      have eC : ∑ j ∈ Finset.range (m + 2), x ^ ((m : ℤ) - 2 * j) =
          ∑ j ∈ Finset.range (m + 1), x ^ ((m : ℤ) - 2 * j) + x ^ (-(m : ℤ) - 2) := by
        rw [Finset.sum_range_succ]
        congr 2
        push_cast
        ring
      have eD : ∑ j ∈ Finset.range (m + 2 + 1), x ^ (((m : ℤ) + 2) - 2 * j) =
          ∑ j ∈ Finset.range (m + 2), x ^ ((m : ℤ) + 2 - 2 * j) + x ^ (-(m : ℤ) - 2) := by
        rw [Finset.sum_range_succ]
        congr 2
        push_cast
        ring
      rw [eD]
      linear_combination eA + eB + eC

end UnknotColoredJonesModel
