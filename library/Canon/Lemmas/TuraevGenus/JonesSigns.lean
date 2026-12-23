/-
The signs of the Jones polynomial of a diagram of Turaev genus zero.
-/
import Canon.Lemmas.Diagram.ConnectSumAlternating
import Canon.Lemmas.Diagram.UnitCircleStateSum
import Canon.Lemmas.LinkPoly.JonesAlternating
import Canon.Lemmas.TuraevGenus.JonesSpan
import Canon.Lemmas.CombinatorialMap.Orientation

/-!
# The Jones polynomial of a connected sum of alternating diagrams

By Thistlethwaite the Jones polynomial of a connected alternating diagram is, up to a sign and a
power of the variable, the value at `(-t, -t⁻¹)` of a polynomial in two variables without negative
coefficients.  The state sum of a connected sum is the product of the state sums of the summands,
so the same holds for every connected diagram with `s_A + s_B = c + 2`, that is, of Turaev genus
zero.

* `Diagram.PD.HasSignedSum`: the state sum is of this shape.
* `Diagram.PD.HasMaxCircles.coeff_jones_mul_nonneg`: two coefficients whose exponents differ by a
  multiple of `4` do not have opposite signs.
-/

namespace Diagram

namespace PD

open LaurentPolynomial LinkPoly

/-- The Jones state sum `∑ T ^ b * (-T - T⁻¹) ^ (c - 1)` of the code is, up to a sign and a power
of `T`, the value at `(-T², -T⁻²)` of a polynomial without negative coefficients. -/
def HasSignedSum (D : PD) : Prop :=
  ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∃ (k : ℤ) (p : MvPolynomial (Fin 2) ℤ), (∀ m, 0 ≤ p.coeff m) ∧
    ∑ s : D.State, (T 1 : ℤ[T;T⁻¹]) ^ (Finset.univ.filter fun c => s c = true).card *
        (-T 1 - T (-1)) ^ (D.numCircles s - 1) =
      C ε * T k * MvPolynomial.aeval ![-T 2, -T (-2)] p

variable {D D' D₁ D₂ : PD}

/-- The Jones polynomial is the state sum times a sign and a power of `T`. -/
theorem exists_jones_eq_mul_sum (D : PD) (o : D.Orientation) :
    ∃ k : ℤ, jones D o = C ((-1) ^ D.numCrossings) * T k *
      ∑ s : D.State, (T 1 : ℤ[T;T⁻¹]) ^ (Finset.univ.filter fun c => s c = true).card *
        (-T 1 - T (-1)) ^ (D.numCircles s - 1) := by
  refine ⟨((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) -
    2 * (Finset.univ.filter fun c => D.sign o c = -1).card, ?_⟩
  unfold jones jonesAt
  rw [inv_unit_T, IsUnit.unit_spec]
  congr 1
  rw [T_pow, T_pow, mul_assoc, ← T_add, map_pow, map_neg, map_one]
  congr 2
  push_cast
  ring

/-- Every code can be oriented: its components can be directed independently. -/
theorem exists_orientation_of_pairings (D : PD) : Nonempty D.Orientation := by
  have h1 : ∀ d : D.Dart, D.opp (D.opp d) = d := by
    rintro ⟨c, i⟩
    exact congrArg (Prod.mk c) ((by decide : ∀ j : ZMod 4, j + 2 + 2 = j) i)
  have h2 : ∀ d : D.Dart, D.opp d ≠ d := by
    rintro ⟨c, i⟩ h
    exact (by decide : ∀ j : ZMod 4, j + 2 ≠ j) i (congrArg Prod.snd h)
  have h := CombinatorialMapB.card_orientations D.edgePerm D.oppPerm D.edge_edge D.edge_ne h1 h2
  obtain ⟨f, hf, hf'⟩ :=
    (Classical.choice (Fintype.card_pos_iff.1 (h.symm ▸ pow_pos two_pos _)) :
      {o : D.Dart → Bool // (∀ d, o (D.edgePerm d) = !o d) ∧ ∀ d, o (D.oppPerm d) = !o d})
  exact ⟨⟨f, hf, hf', fun _ => true⟩⟩

/-- A connected alternating code has a signed sum. -/
theorem hasSignedSum_of_isAlternating (hc : D.IsConnected) (ha : D.IsAlternating) :
    D.HasSignedSum := by
  obtain ⟨o⟩ := D.exists_orientation_of_pairings
  obtain ⟨ε, hε, k, hk⟩ := jones_eq_aeval_tuttePolynomial_stateGraph D o D.isPlanar hc ha
  obtain ⟨l, hl⟩ := exists_jones_eq_mul_sum D o
  set u : ℤ := (-1) ^ D.numCrossings with hu
  have huu : u * u = 1 := by rw [hu, ← mul_pow]; norm_num
  have hu' : u = 1 ∨ u = -1 := by
    rcases Nat.even_or_odd D.numCrossings with h | h
    · exact Or.inl h.neg_one_pow
    · exact Or.inr h.neg_one_pow
  refine ⟨u * ε, ?_, k - l, (D.stateGraph fun _ : Fin D.numCrossings => true).tuttePolynomialB,
    Graph.coeff_tuttePolynomial_nonneg _, ?_⟩
  · rcases hu' with h | h <;> rcases hε with rfl | rfl <;> simp [h]
  · have h := hk.symm.trans hl
    have h1 : (C u : ℤ[T;T⁻¹]) * C u = 1 := by rw [← map_mul, huu, map_one]
    rw [sub_eq_add_neg k l, T_add, map_mul]
    calc _ = (C u * C u) * (T l * T (-l)) * (∑ s : D.State,
          (T 1 : ℤ[T;T⁻¹]) ^ (Finset.univ.filter fun c => s c = true).card *
            (-T 1 - T (-1)) ^ (D.numCircles s - 1)) := by
            rw [h1, ← T_add, add_neg_cancel, T_zero, one_mul, one_mul]
      _ = C u * T (-l) * (C u * T l * ∑ s : D.State,
          (T 1 : ℤ[T;T⁻¹]) ^ (Finset.univ.filter fun c => s c = true).card *
            (-T 1 - T (-1)) ^ (D.numCircles s - 1)) := by ring
      _ = C u * T (-l) * (C ε * T k * _) := by rw [← h]
      _ = _ := by ring

/-- Relabelled codes have signed sums together. -/
theorem HasSignedSum.of_iso (h : D.Iso D') (hD : D'.HasSignedSum) : D.HasSignedSum := by
  obtain ⟨e, r, hi⟩ := (iso_iff D D').1 h
  obtain ⟨ε, hε, k, p, hp, hs⟩ := hD
  refine ⟨ε, hε, k, p, hp, ?_⟩
  rw [hi.sum_state_eq fun _ b c => (T 1 : ℤ[T;T⁻¹]) ^ b * (-T 1 - T (-1)) ^ (c - 1)]
  exact hs

/-- The state sum of a connected sum of connected codes is the product of those of the
summands. -/
theorem HasSignedSum.connectSum {a : D₁.Dart} {b : D₂.Dart} (h₁ : D₁.HasSignedSum)
    (h₂ : D₂.HasSignedSum) (c₁ : D₁.IsConnected) (c₂ : D₂.IsConnected) :
    (D₁.connectSum a D₂ b).HasSignedSum := by
  obtain ⟨ε₁, hε₁, k₁, p₁, hp₁, hs₁⟩ := h₁
  obtain ⟨ε₂, hε₂, k₂, p₂, hp₂, hs₂⟩ := h₂
  refine ⟨ε₁ * ε₂, ?_, k₁ + k₂, p₁ * p₂, fun m => ?_, ?_⟩
  · rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl <;> norm_num
  · classical
    rw [MvPolynomial.coeff_mul]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (hp₁ _) (hp₂ _)
  · have key : ∑ s : (D₁.connectSum a D₂ b).State,
        (T 1 : ℤ[T;T⁻¹]) ^ (Finset.univ.filter fun c => s c = true).card *
          (-T 1 - T (-1)) ^ ((D₁.connectSum a D₂ b).numCircles s - 1) =
        (∑ s : D₁.State, (T 1 : ℤ[T;T⁻¹]) ^ (Finset.univ.filter fun c => s c = true).card *
            (-T 1 - T (-1)) ^ (D₁.numCircles s - 1)) *
          ∑ s : D₂.State, (T 1 : ℤ[T;T⁻¹]) ^ (Finset.univ.filter fun c => s c = true).card *
            (-T 1 - T (-1)) ^ (D₂.numCircles s - 1) := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ]
      refine (Fintype.sum_equiv (Fin.appendEquiv D₁.numCrossings D₂.numCrossings) _ _ ?_).symm
      rintro ⟨u, v⟩
      have hc := numCircles_connectSum_add_one (a := a) (b := b)
        (Fin.append u v : (D₁.connectSum a D₂ b).State)
      simp only [Fin.append_left, Fin.append_right] at hc
      have hc' : (D₁.connectSum a D₂ b).numCircles (Fin.append u v) + 1 =
          D₁.numCircles u + D₂.numCircles v := hc
      have q1 := LinkPoly.numCircles_pos c₁.crossing_or_loop u
      have q2 := LinkPoly.numCircles_pos c₂.crossing_or_loop v
      have hb : (Finset.univ.filter fun c => (Fin.append u v) c = true).card =
          (Finset.univ.filter fun c => u c = true).card +
            (Finset.univ.filter fun c => v c = true).card := by
        simp only [Finset.card_filter, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
      show _ = (T 1 : ℤ[T;T⁻¹]) ^
        (Finset.univ.filter fun c => (Fin.append u v) c = true).card *
          (-T 1 - T (-1)) ^ ((D₁.connectSum a D₂ b).numCircles (Fin.append u v) - 1)
      rw [hb, show (D₁.connectSum a D₂ b).numCircles (Fin.append u v) - 1 =
        (D₁.numCircles u - 1) + (D₂.numCircles v - 1) by omega, pow_add, pow_add]
      ring
    rw [key, hs₁, hs₂, map_mul, map_mul, T_add]
    ring

/-- A code with the largest number of circles together has a signed sum. -/
theorem HasMaxCircles.hasSignedSum (h : D.HasMaxCircles) : D.HasSignedSum :=
  (HasMaxCircles.induction (motive := fun D => D.HasSignedSum ∧ D.HasMaxCircles)
    (fun _ hc ha => ⟨hasSignedSum_of_isAlternating hc ha, hasMaxCircles_of_isAlternating hc ha⟩)
    (fun _ _ _ _ _ i₁ i₂ hi =>
      ⟨(i₁.1.connectSum i₂.1 i₁.2.isConnected i₂.2.isConnected).of_iso hi,
        (i₁.2.connectSum i₂.2).of_iso hi⟩) h).1

/-- Two coefficients of the Jones polynomial of a connected code with `s_A + s_B = c + 2` whose
exponents, in `T = t ^ (1 / 2)`, differ by a multiple of `4` do not have opposite signs. -/
theorem HasMaxCircles.coeff_jones_mul_nonneg (h : D.HasMaxCircles) (o : D.Orientation) {a b : ℤ}
    (hab : 4 ∣ b - a) : 0 ≤ (jones D o).coeff a * (jones D o).coeff b := by
  obtain ⟨ε, hε, k, p, hp, hs⟩ := h.hasSignedSum
  obtain ⟨l, hl⟩ := exists_jones_eq_mul_sum D o
  set u : ℤ := (-1) ^ D.numCrossings with hu
  have hval : jones D o = C (u * ε) * T (l + k) * MvPolynomial.aeval ![-T 2, -T (-2)] p := by
    rw [hl, hs, map_mul, T_add]
    ring
  have hcoeff : ∀ n, (jones D o).coeff n = (u * ε) *
      (MvPolynomial.aeval ![-T 2, -T (-2)] p : ℤ[T;T⁻¹]).coeff (n - (l + k)) := by
    intro n
    rw [hval, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single_mul_apply]
    congr 2
    ring
  rw [hcoeff a, hcoeff b, mul_mul_mul_comm]
  refine mul_nonneg (mul_self_nonneg _) ?_
  obtain ⟨h1, h2⟩ := coeff_aeval_neg_T_two p hp (a - (l + k))
  obtain ⟨h1', h2'⟩ := coeff_aeval_neg_T_two p hp (b - (l + k))
  by_cases ha2 : 2 ∣ a - (l + k)
  · obtain ⟨j, hj⟩ := ha2
    obtain ⟨q, hq⟩ := hab
    have e1 := h2 j hj
    have e2 := h2' (j + 2 * q) (by omega)
    rw [Int.negOnePow_add, Int.negOnePow_two_mul, mul_one] at e2
    rcases Int.units_eq_one_or j.negOnePow with hj1 | hj1 <;> rw [hj1] at e1 e2 <;>
      simp at e1 e2 <;> nlinarith
  · rw [h1 ha2, zero_mul]

end PD

end Diagram
