import Canon.Other.Proofs.KnotPolynomial.ReducedColoredJonesSequence
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ColoredBracketDivisibility
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ColoredJonesExponents
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ColoredJonesSmall

/-!
# The reduced coloured Jones polynomials of a planar knot diagram

The coloured Jones polynomial of a planar knot diagram in colour `n ≥ 1` is `[n]` times a Laurent
polynomial in `q = A⁴`, so the reduced coloured Jones polynomials form a family and a sequence.
-/

noncomputable section

namespace Canon.LinkDiagram

open LaurentPolynomial

variable {D : LinkDiagram}

/-- The quantum integer as a sum of powers of `A`. -/
theorem bracketQInt_natCast (n : ℕ) :
    bracketQInt n = ∑ i ∈ Finset.range n, (T (2 * (n : ℤ) - 2 - 4 * i) : ℤ[T;T⁻¹]) := by
  rw [bracketQInt, qInt, if_pos (Int.natCast_nonneg n), Int.natAbs_natCast, qNat]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [bracketUnit_zpow]
  ring_nf

/-- The coloured Jones polynomial of a planar knot diagram is a multiple of the unknot's. -/
theorem bracketQInt_dvd_coloredJones (hK : D.IsKnotDiagram) (hP : D.IsPlanar) {n : ℕ}
    (hn : 1 ≤ n) : bracketQInt n ∣ D.coloredJones n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨c, hc⟩ := circle_dvd_coloredBracket hK hP m
  have hw : (circles 1).writhe = 0 := Finset.sum_eq_zero fun x _ => x.elim0
  have hcirc := coloredJones_circle m
  rw [coloredJones, hw] at hcirc
  rw [coloredJones, ← hcirc, show ((m + 1 : ℕ) : ℤ) - 1 = m by push_cast; ring, hc, mul_zero,
    neg_zero, T_zero, mul_one, add_zero, mul_one]
  refine ⟨C (((m : ℤ).negOnePow : ℤ) * (((m : ℤ) * (1 + D.writhe)).negOnePow : ℤ)) *
    T (-((((m + 1 : ℕ) : ℤ) ^ 2 - 1) * D.writhe)) * c, ?_⟩
  have hσ : (C ((m : ℤ).negOnePow : ℤ) : ℤ[T;T⁻¹]) * C ((m : ℤ).negOnePow : ℤ) = 1 := by
    rw [← map_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, map_one]
  rw [map_mul]
  linear_combination -(C (((m : ℤ) * (1 + D.writhe)).negOnePow : ℤ) *
    T (-((((m + 1 : ℕ) : ℤ) ^ 2 - 1) * D.writhe)) *
      ((circles 1).coloredBracket fun _ => (m : ℤ)) * c) * hσ

/-- The coloured Jones polynomial of a planar knot diagram in a colour `n ≥ 1` is `[n]` times a
Laurent polynomial in `q = A⁴`. -/
theorem exists_coloredJones_eq_mul (hK : D.IsKnotDiagram) (hP : D.IsPlanar) {n : ℕ}
    (hn : 1 ≤ n) :
    ∃ j : ℤ[T;T⁻¹], D.coloredJones n = bracketQInt n * qToBracketVariable j := by
  classical
  obtain ⟨c, hc⟩ := bracketQInt_dvd_coloredJones hK hP hn
  have hT : ∀ k, qToBracketVariable (T k) = T (4 * k) := fun k => by
    rw [qToBracketVariable, AddMonoidAlgebra.mapDomainAlgHom_apply, LaurentPolynomial.T,
      AddMonoidAlgebra.mapDomain_single]
    rfl
  set j : ℤ[T;T⁻¹] := ∑ e ∈ c.coeff.support.filter (fun e : ℤ => (4 : ℤ) ∣ e),
    (AddMonoidAlgebra.single (e / 4) (c.coeff e) : ℤ[T;T⁻¹])
  have hj : ∀ x, (qToBracketVariable j).coeff x = if (4 : ℤ) ∣ x then c.coeff x else 0 := by
    intro x
    rw [map_sum, AddMonoidAlgebra.coeff_sum, Finset.sum_apply',
      Finset.sum_congr rfl fun e he => show (qToBracketVariable
          (AddMonoidAlgebra.single (e / 4) (c.coeff e))).coeff x =
            if e = x then c.coeff e else 0 by
        have he' : (4 : ℤ) ∣ e := (Finset.mem_filter.1 he).2
        rw [single_eq_C_mul_T, map_mul, hT, show qToBracketVariable (C (c.coeff e)) = C (c.coeff e)
          by simp, show 4 * (e / 4) = e by omega, ← single_eq_C_mul_T,
          AddMonoidAlgebra.coeff_single, Finsupp.single_apply],
      Finset.sum_ite_eq']
    by_cases hx : (4 : ℤ) ∣ x
    · simp [hx, eq_comm]
    · simp [hx]
  refine ⟨j, ?_⟩
  suffices h : bracketQInt n * (c - qToBracketVariable j) = 0 by
    rw [hc]
    exact sub_eq_zero.1 (by rw [← mul_sub, h])
  ext e
  have key : ∀ p : ℤ[T;T⁻¹], (bracketQInt n * p).coeff e =
      ∑ i ∈ Finset.range n, p.coeff (-(2 * (n : ℤ) - 2 - 4 * i) + e) := fun p => by
    rw [bracketQInt_natCast, Finset.sum_mul, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_single_mul_apply, one_mul]
  rw [key, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_cases he : (4 : ℤ) ∣ e - 2 * ((n : ℤ) - 1)
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hj, if_pos (by omega), sub_self]
  · have h0 := coeff_coloredJones_eq_zero hK hP n he
    rw [hc, key] at h0
    refine (Finset.sum_congr rfl fun i _ => ?_).trans h0
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hj, if_neg (by omega), sub_zero]

/-- Every planar knot diagram has a family of reduced coloured Jones polynomials. -/
theorem exists_isReducedColoredJonesFamily (hK : D.IsKnotDiagram) (hP : D.IsPlanar) :
    ∃ j, D.IsReducedColoredJonesFamily j := by
  choose j hj using fun n : ℕ => fun hn : 1 ≤ n => exists_coloredJones_eq_mul hK hP hn
  exact ⟨fun n => if hn : 1 ≤ n then j n hn else 0, fun n hn => by
    simp only [dif_pos hn]; exact hj n hn⟩

/-- Every planar knot diagram has a reduced coloured Jones sequence. -/
theorem exists_isReducedColoredJonesSequence (hK : D.IsKnotDiagram) (hP : D.IsPlanar) :
    ∃ J, D.IsReducedColoredJonesSequence J := by
  obtain ⟨j, hj⟩ := exists_isReducedColoredJonesFamily hK hP
  refine ⟨fun z => if z = 0 then 1 else j z.natAbs, fun z => by simp, if_pos rfl,
    fun N hN => ?_⟩
  simpa [show N ≠ 0 by omega] using hj N hN

end Canon.LinkDiagram

end
