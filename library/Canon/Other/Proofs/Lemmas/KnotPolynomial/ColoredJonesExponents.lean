import Canon.Other.Proofs.Lemmas.Knot.GridCable.Shading
import Canon.Other.Proofs.Lemmas.KnotPolynomial.AdequateColoredJones
import Canon.Other.Proofs.Lemmas.KnotPolynomial.BracketExponents
import Canon.Other.Proofs.Lemmas.LinkHomology.Lee.Degree

/-!
# Exponents of the coloured Jones polynomial of a planar knot diagram

In colour `n` the exponents of `A` agree with `2 (n - 1)` modulo four, as those of `[n]` do. So
the quotient by `[n]`, the reduced coloured Jones polynomial, involves only powers of `q = A⁻⁴`.
-/

open LaurentPolynomial

namespace Canon

/-- The monomials of `S n` have degrees of the parity of `n`. -/
theorem two_dvd_of_coeff_chebyshevS_ne_zero (n : ℤ) : ∀ m : ℕ,
    (Polynomial.Chebyshev.S ℤ n).coeff m ≠ 0 → (2 : ℤ) ∣ m - n := by
  induction n using Polynomial.Chebyshev.induct with
  | zero => intro m hm; obtain rfl : m = 0 := by simpa [Polynomial.coeff_one] using hm
            simp
  | one => intro m hm; obtain rfl : 1 = m := by simpa [Polynomial.coeff_X] using hm
           simp
  | add_two n ih1 ih2 =>
    intro m hm
    rw [Polynomial.Chebyshev.S_add_two, Polynomial.coeff_sub] at hm
    rcases eq_or_ne ((Polynomial.Chebyshev.S ℤ n).coeff m) 0 with h | h
    · rw [h, sub_zero] at hm
      rcases m with - | m
      · simp at hm
      · rw [Polynomial.coeff_X_mul] at hm
        have := ih1 m hm
        push_cast; omega
    · have := ih2 m h; omega
  | neg_add_one n ih1 ih2 =>
    intro m hm
    rw [Polynomial.Chebyshev.S_sub_one, Polynomial.coeff_sub] at hm
    rcases eq_or_ne ((Polynomial.Chebyshev.S ℤ (-(n : ℤ) + 1)).coeff m) 0 with h | h
    · rw [h, sub_zero] at hm
      rcases m with - | m
      · simp at hm
      · rw [Polynomial.coeff_X_mul] at hm
        have := ih1 m hm
        push_cast; omega
    · have := ih2 m h; omega

namespace LinkDiagram

variable {D : LinkDiagram}

/-- The exponents of the bracket of the `m`-cable of a planar knot diagram agree with
`m² c + 2 m s_A` modulo four. -/
theorem coeff_kauffmanBracket_cable_eq_zero (hD : D.IsPlanar) (m : ℕ) {e : ℤ}
    (he : ¬ (4 : ℤ) ∣ e - ((m : ℤ) ^ 2 * D.numCrossings + 2 * m * D.stateCircles ∅)) :
    (D.cable fun _ => m).kauffmanBracket.coeff e = 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : e ≠ 0 := by rintro rfl; simp at he
    simp [cable_zero_kauffmanBracket, ← T_zero, Ne.symm this]
  · have : NeZero m := ⟨hm.ne'⟩
    have h := D.isGridCable_cable m
    obtain ⟨S⟩ := hD.nonempty_shading
    obtain ⟨S'⟩ := h.nonempty_shading S
    refine S'.coeff_kauffmanBracket_eq_zero ?_
    rw [h.stateCircles_empty, h.numCrossings_eq]
    push_cast
    convert he using 3
    ring

/-- In a shaded diagram the writhe, the crossings, the circles of the all-`A` state and the
components `μ` satisfy `c + 2 s_A + w ≡ 2 μ` modulo four. -/
theorem _root_.Canon.UnorientedDiagram.Shading.four_dvd_numCrossings_add_stateCircles_add_writhe
    {D : LinkDiagram} (S : D.Shading) :
    (4 : ℤ) ∣ D.numCrossings + 2 * D.stateCircles ∅ + D.writhe - 2 * D.numComponents := by
  have h1 := S.two_dvd_stateCircles (Finset.univ.filter fun c => D.isPositive c = false)
  have h2 := D.even_numSeifertCircles_add
  have h3 := D.writhe_eq_sub
  have h4 := D.numPositive_add_numNegative
  rw [Nat.even_iff] at h2
  simp only [numSeifertCircles, numNegative] at *
  omega

/-- In a planar diagram `c + 2 s_A + w ≡ 2 μ` modulo four. -/
theorem four_dvd_numCrossings_add_stateCircles_add_writhe (hD : D.IsPlanar) :
    (4 : ℤ) ∣ D.numCrossings + 2 * D.stateCircles ∅ + D.writhe - 2 * D.numComponents :=
  hD.nonempty_shading.some.four_dvd_numCrossings_add_stateCircles_add_writhe

/-- The exponents of the coloured Jones polynomial of a planar knot diagram in colour `n` agree
with `2 (n - 1)` modulo four. -/
theorem coeff_coloredJones_eq_zero (hK : D.IsKnotDiagram) (hD : D.IsPlanar) (n : ℤ) {e : ℤ}
    (he : ¬ (4 : ℤ) ∣ e - 2 * (n - 1)) : (D.coloredJones n).coeff e = 0 := by
  have hcs := four_dvd_numCrossings_add_stateCircles_add_writhe hD
  rw [show (D.numComponents : ℤ) = 1 by exact_mod_cast hK] at hcs
  rw [coloredJones, coloredBracket_eq_sum_cable hK, Polynomial.sum_def, Finset.mul_sum,
    AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  refine Finset.sum_eq_zero fun m hm => ?_
  obtain ⟨k, hk⟩ := two_dvd_of_coeff_chebyshevS_ne_zero _ _ (Polynomial.mem_support_iff.1 hm)
  set σ : ℤ := (((n - 1) * (1 + D.writhe)).negOnePow : ℤ)
  set a : ℤ := (Polynomial.Chebyshev.S ℤ (n - 1)).coeff m
  have hzero : (D.cable fun _ => m).kauffmanBracket.coeff (e + (n ^ 2 - 1) * D.writhe) = 0 := by
    refine coeff_kauffmanBracket_cable_eq_zero hD m fun hdvd => he ?_
    obtain ⟨l, hl⟩ := hdvd
    obtain ⟨r, hr⟩ := hcs
    obtain ⟨i, rfl | rfl⟩ := Int.even_or_odd' n
    · have hmk : (m : ℤ) = 2 * (k + i) - 1 := by linarith
      refine ⟨l + r + ((k + i) ^ 2 - (k + i)) * D.numCrossings + (k + i - 1) * D.stateCircles ∅
        - i ^ 2 * D.writhe - i + 1, ?_⟩
      rw [hmk] at hl
      linear_combination hl + hr
    · have hmk : (m : ℤ) = 2 * (k + i) := by linarith
      refine ⟨l + (k + i) ^ 2 * D.numCrossings + (k + i) * D.stateCircles ∅
        - (i ^ 2 + i) * D.writhe - i, ?_⟩
      rw [hmk] at hl
      linear_combination hl
  rw [show C σ * T (-((n ^ 2 - 1) * D.writhe)) * (C a * (D.cable fun _ => m).kauffmanBracket) =
      C (σ * a) * T (-((n ^ 2 - 1) * D.writhe)) * (D.cable fun _ => m).kauffmanBracket by
    rw [map_mul]; ring,
    ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single_mul_apply,
    show -(-((n ^ 2 - 1) * D.writhe)) + e =
      e + (n ^ 2 - 1) * D.writhe by ring, hzero, mul_zero]

end LinkDiagram

end Canon
