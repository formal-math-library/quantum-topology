/-
The leading exponents and the one-loop invariant at other quad types.
-/
import Canon.KnotResurgence.GaloisFamily
import Canon.Lemmas.ExtendedBloch.TurnedSheets
import Canon.Lemmas.FurtherTheory.KnotResurgence.QuadType.OtherQuadTypes

/-!
# The leading exponents and the one-loop invariant at other quad types

The quad types of a triangulation are an auxiliary choice.  The leading exponents of the
Neumann–Zagier datum with other quad types are those of the datum, up to one multiple of `π² / 6`
and multiples of `4 π²`, and its one-loop invariant is the same up to its sign.  The multiple of
`π² / 6` and the sign depend on the flattening alone, so they are the same at all solutions of the
gluing equations.

## Main results

* `Supplements.NeumannZagierDatum.exists_isLeadingValue_withQuadTypes_iff`
* `Supplements.NeumannZagierDatum.oneLoop_withQuadTypes`
-/

noncomputable section

open Complex Finset FurtherTheory.QuadType

open scoped Real

namespace Supplements.NeumannZagierDatum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open RogersSheets in
/-- The summand of a tetrahedron in the leading exponent, at turned logarithms. -/
theorem summand_turn {z Z Z'' : ℂ} (hZ : exp Z = z) (hZ'' : exp Z'' = 1 - 1 / z) (f f'' : ℤ) :
    ∃ k : ℤ, dilog (1 / (1 - 1 / z)) +
        (π * I - Z - Z'' - log (1 - 1 / (1 - 1 / z))) * Z'' -
        (Z'' - π * I * f'') * (π * I - Z - Z'' + π * I * (1 - f - f'' : ℤ)) / 2 =
      dilog (1 / z) + (Z'' - log (1 - 1 / z)) * Z - (Z - π * I * f) * (Z'' + π * I * f'') / 2 +
        (1 + 3 * f'' * (2 * f + f'' - 2) : ℤ) * (π ^ 2 / 6 : ℝ) + 4 * π ^ 2 * k := by
  have ha : exp (-Z) = 1 / z := by rw [exp_neg, hZ, one_div]
  have hb : exp (-Z'') = 1 / (1 - 1 / z) := by rw [exp_neg, hZ'', one_div (1 - 1 / z)]
  have h : exp (-Z) + exp Z'' = 1 := by rw [ha, hZ'']; ring
  have h' : exp (-Z'') + exp (π * I + -Z - Z'') = 1 := by
    have := exp_inv_mem ((add_comm _ _).trans h)
    rwa [show -Z - Z'' + π * I = π * I + -Z - Z'' by ring] at this
  have e := value_turn h
  rw [value_eq_mk_sheet h', value_eq_mk_sheet h, ← QuotientAddGroup.mk_add, QuotientAddGroup.eq,
    AddSubgroup.mem_zmultiples_iff] at e
  obtain ⟨k, hk⟩ := e
  refine ⟨-k, ?_⟩
  simp only [sheet, ha, hb, zsmul_eq_mul] at hk
  push_cast
  linear_combination hk + (π : ℂ) ^ 2 * (f'' - f'' * f - (f'' : ℂ) ^ 2 / 2) * I_sq

/-- The leading exponent at turned logarithms. -/
theorem turned_logarithms (D : NeumannZagierDatum ι) (s : Finset ι) {Z Z'' : ι → ℂ}
    (hexp : ∀ j, exp (Z j) = D.z j ∧ exp (Z'' j) = 1 - 1 / D.z j) :
    (∀ j, exp (if j ∈ s then Z'' j else Z j) = (withQuadTypes D s).z j ∧
      exp (if j ∈ s then π * I - Z j - Z'' j else Z'' j) = 1 - 1 / (withQuadTypes D s).z j) ∧
    ((∀ i, ∑ j, (((withQuadTypes D s).A i j : ℂ) * (if j ∈ s then Z'' j else Z j) +
        ((withQuadTypes D s).B i j : ℂ) * if j ∈ s then π * I - Z j - Z'' j else Z'' j) =
          π * I * (withQuadTypes D s).ν i) ↔
      ∀ i, ∑ j, ((D.A i j : ℂ) * Z j + (D.B i j : ℂ) * Z'' j) = π * I * D.ν i) := by
  refine ⟨fun j => ?_, forall_congr' fun i => ?_⟩
  · by_cases hj : j ∈ s
    · have h0 := (D.z_ne j).1
      have h1 : D.z j - 1 ≠ 0 := sub_ne_zero.2 (D.z_ne j).2
      simp only [withQuadTypes, if_pos hj, (hexp j).2, true_and]
      rw [exp_sub, exp_sub, exp_pi_mul_I, (hexp j).1, (hexp j).2]
      field_simp
      ring
    · simpa only [withQuadTypes, if_neg hj] using hexp j
  · have e (j : ι) : ((withQuadTypes D s).A i j : ℂ) * (if j ∈ s then Z'' j else Z j) +
        ((withQuadTypes D s).B i j : ℂ) * (if j ∈ s then π * I - Z j - Z'' j else Z'' j) =
        (D.A i j : ℂ) * Z j + (D.B i j : ℂ) * Z'' j -
          π * I * ((if j ∈ s then D.A i j else 0 : ℤ) : ℂ) := by
      by_cases hj : j ∈ s
      · simp only [withQuadTypes, Matrix.of_apply, if_pos hj]
        push_cast
        ring
      · simp [withQuadTypes, hj]
    simp only [e, sum_sub_distrib, ← mul_sum]
    simp only [withQuadTypes, Int.cast_sub, Int.cast_sum, mul_sub, sub_left_inj]

/-- **The leading exponents** of the datum with other quad types are those of the datum, up to one
multiple of `π² / 6` and multiples of `4 π²`. -/
theorem exists_isLeadingValue_withQuadTypes_iff (D : NeumannZagierDatum ι) (s : Finset ι) {m : ℤ}
    {V : ℂ} : (∃ k : ℤ, (withQuadTypes D s).IsLeadingValue m (V + 4 * π ^ 2 * k)) ↔
      ∃ k : ℤ, D.IsLeadingValue
        (m + ∑ j, if j ∈ s then 1 + 3 * D.f'' j * (2 * D.f j + D.f'' j - 2) else 0)
        (V + 4 * π ^ 2 * k) := by
  have key (Z Z'' : ι → ℂ) (hexp : ∀ j, exp (Z j) = D.z j ∧ exp (Z'' j) = 1 - 1 / D.z j) :
      ∃ k : ℤ, ∑ j, (dilog (1 / (withQuadTypes D s).z j) +
          ((if j ∈ s then π * I - Z j - Z'' j else Z'' j) -
            log (1 - 1 / (withQuadTypes D s).z j)) * (if j ∈ s then Z'' j else Z j) -
          ((if j ∈ s then Z'' j else Z j) - π * I * (withQuadTypes D s).f j) *
            ((if j ∈ s then π * I - Z j - Z'' j else Z'' j) +
              π * I * (withQuadTypes D s).f'' j) / 2) =
        ∑ j, (dilog (1 / D.z j) + (Z'' j - log (1 - 1 / D.z j)) * Z j -
          (Z j - π * I * D.f j) * (Z'' j + π * I * D.f'' j) / 2) +
        (∑ j, if j ∈ s then 1 + 3 * D.f'' j * (2 * D.f j + D.f'' j - 2) else 0 : ℤ) *
          (π ^ 2 / 6 : ℝ) +
        4 * π ^ 2 * k := by
    choose k hk using fun j => summand_turn (hexp j).1 (hexp j).2 (D.f j) (D.f'' j)
    refine ⟨∑ j, if j ∈ s then k j else 0, ?_⟩
    rw [Int.cast_sum, sum_mul, Int.cast_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ s
    · simpa only [withQuadTypes, if_pos hj] using hk j
    · simp [withQuadTypes, hj]
  constructor
  · rintro ⟨l, Y, Y'', hexp, hY, hV⟩
    obtain ⟨Z, Z'', rfl, rfl⟩ : ∃ Z Z'' : ι → ℂ, Y = (fun j => if j ∈ s then Z'' j else Z j) ∧
        Y'' = fun j => if j ∈ s then π * I - Z j - Z'' j else Z'' j := by
      refine ⟨fun j => if j ∈ s then π * I - Y j - Y'' j else Y j,
        fun j => if j ∈ s then Y j else Y'' j, ?_, ?_⟩ <;>
      · funext j
        by_cases hj : j ∈ s <;> simp [hj] <;> ring
    have hexp' (j : ι) : exp (Z j) = D.z j ∧ exp (Z'' j) = 1 - 1 / D.z j := by
      have := hexp j
      by_cases hj : j ∈ s
      · have h0 := (D.z_ne j).1
        have h1 : D.z j - 1 ≠ 0 := sub_ne_zero.2 (D.z_ne j).2
        simp only [withQuadTypes, if_pos hj] at this
        refine ⟨?_, this.1⟩
        have h2 := this.2
        rw [exp_sub, exp_sub, exp_pi_mul_I, this.1] at h2
        have h3 := exp_ne_zero (Z j)
        field_simp at h2
        linear_combination h2
      · simpa only [withQuadTypes, if_neg hj] using this
    obtain ⟨k, hk⟩ := key Z Z'' hexp'
    refine ⟨l - k, Z, Z'', hexp', (turned_logarithms D s hexp').2.1 hY, ?_⟩
    rw [hk] at hV
    push_cast at hV ⊢
    linear_combination hV
  · rintro ⟨l, Z, Z'', hexp, hZ, hV⟩
    obtain ⟨k, hk⟩ := key Z Z'' hexp
    obtain ⟨h1, h2⟩ := turned_logarithms D s hexp
    refine ⟨l + k, _, _, h1, h2.2 hZ, ?_⟩
    rw [hk]
    push_cast at hV ⊢
    linear_combination hV

/-- The factor of a turned shape in the one-loop invariant. -/
theorem monomial_turn {z : ℂ} (h : z ≠ 0 ∧ z ≠ 1) (f f'' : ℤ) :
    -(1 - 1 / z)⁻¹ * ((1 - 1 / z) ^ (1 - f - f'') * (1 - 1 / (1 - 1 / z)) ^ (-f'')) =
      (-1) ^ (1 + f'') * (z ^ f'' * (1 - 1 / z) ^ (-f)) := by
  have h0 := h.1
  have hw : 1 - 1 / z ≠ 0 := (edgeParameters_ne h 2).1
  have e := zpow_mul_zpow_turn h f'' 0
  rw [zero_sub, zpow_zero, mul_one] at e
  rw [show 1 - f - f'' = 1 + (-f + -f'') by ring, zpow_add₀ hw, zpow_add₀ hw, zpow_one,
    zpow_add₀ (by simp), zpow_one]
  linear_combination -(1 - 1 / z) ^ (-f) * e -
    (1 - 1 / z) ^ (-f) * ((1 - 1 / z) ^ (-f'') * (1 - 1 / (1 - 1 / z)) ^ (-f'')) *
      (inv_mul_cancel₀ hw)

/-- **The one-loop invariant** does not depend on the quad types, up to its sign. -/
theorem oneLoop_withQuadTypes (D : NeumannZagierDatum ι) (s : Finset ι) :
    (withQuadTypes D s).oneLoop =
      (((∏ j ∈ s, (1 + D.f'' j).negOnePow : ℤˣ) : ℤ) : ℂ) * D.oneLoop := by
  have hdet : ((withQuadTypes D s).A.map (Int.cast : ℤ → ℂ) *
        Matrix.diagonal (fun j => 1 - 1 / (withQuadTypes D s).z j) +
      (withQuadTypes D s).B.map (Int.cast : ℤ → ℂ) *
        Matrix.diagonal (fun j => ((withQuadTypes D s).z j)⁻¹)) =
      (D.A.map (Int.cast : ℤ → ℂ) * Matrix.diagonal (fun j => 1 - 1 / D.z j) +
        D.B.map (Int.cast : ℤ → ℂ) * Matrix.diagonal (fun j => (D.z j)⁻¹)) *
      Matrix.diagonal fun j => if j ∈ s then -(1 - 1 / D.z j)⁻¹ else 1 := by
    ext i j
    simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.map_apply]
    by_cases hj : j ∈ s
    · have h1 : 1 - 1 / D.z j ≠ 0 := (edgeParameters_ne (D.z_ne j) 2).1
      simp only [withQuadTypes, Matrix.of_apply, if_pos hj, one_div (1 - 1 / D.z j)]
      push_cast
      rw [← one_div (D.z j)]
      linear_combination ((D.A i j : ℂ) - D.B i j) * mul_inv_cancel₀ h1
    · simp [withQuadTypes, hj]
  rw [NeumannZagierDatum.oneLoop, hdet, Matrix.det_mul, Matrix.det_diagonal,
    mul_assoc (Matrix.det _), ← prod_mul_distrib, NeumannZagierDatum.oneLoop]
  have e (j : ι) : (if j ∈ s then -(1 - 1 / D.z j)⁻¹ else 1) *
      ((withQuadTypes D s).z j ^ (withQuadTypes D s).f'' j *
        (1 - 1 / (withQuadTypes D s).z j) ^ (-(withQuadTypes D s).f j)) =
      (if j ∈ s then (-1) ^ (1 + D.f'' j) else 1) *
        (D.z j ^ D.f'' j * (1 - 1 / D.z j) ^ (-D.f j)) := by
    by_cases hj : j ∈ s
    · simpa only [withQuadTypes, if_pos hj] using monomial_turn (D.z_ne j) (D.f j) (D.f'' j)
    · simp [withQuadTypes, hj]
  have hn (n : ℤ) : ((n.negOnePow : ℤ) : ℂ) = (-1) ^ n := by
    rcases Int.even_or_odd n with hn | hn
    · simp [hn.neg_one_zpow, Int.negOnePow_even n hn]
    · simp [hn.neg_one_zpow, Int.negOnePow_odd n hn]
  rw [prod_congr rfl fun j _ => e j, prod_mul_distrib, prod_ite_mem, univ_inter, Units.coe_prod,
    Int.cast_prod, prod_congr rfl fun j _ => hn _]
  ring

end Supplements.NeumannZagierDatum

end
