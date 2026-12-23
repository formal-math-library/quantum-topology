import Canon.Other.Proofs.Lemmas.KnotPolynomial.AdequateColoredJones
import Canon.Other.Proofs.Lemmas.KnotPolynomial.CableFormula.TorusWord

/-!
# The cabling formula in the framing zero normalisation

Given the weight traces of the torus pattern, the coloured Jones polynomial of the closure of a
satellite word by the pattern of exponent `p` is, with `P = p + q w` for the writhe `w` of the
companion, `A ^ (-P q (n² - 1))` times the sum over `j = 1 - n, 3 - n, …, n - 1` of
`A ^ (P j (q j + 2))` times the polynomial of the companion in dimension `q j + 1`. No sign appears.

## Main results

* `Canon.LinkDiagram.coloredJones_neg`
* `Canon.CableFormula.coloredJones_satellite_of_weightTrace`
-/

noncomputable section

namespace Canon

open LaurentPolynomial Finset

namespace LinkDiagram

variable {D : LinkDiagram} (hD : D.IsKnotDiagram)

include hD

/-- Colour `-c - 2` has minus the coloured bracket of colour `c`. -/
theorem coloredBracket_neg_sub_two (c : ℤ) :
    (D.coloredBracket fun _ => -c - 2) = -D.coloredBracket fun _ => c := by
  simp only [coloredBracket_eq_sum_cable hD, Polynomial.Chebyshev.S_neg_sub_two, Polynomial.sum_def,
    Polynomial.support_neg, Polynomial.coeff_neg, map_neg, neg_mul, Finset.sum_neg_distrib]

/-- The coloured Jones polynomial of a knot diagram is odd in the colour. -/
theorem coloredJones_neg (m : ℤ) : D.coloredJones (-m) = -D.coloredJones m := by
  have e : ((-m - 1) * (1 + D.writhe)).negOnePow = ((m - 1) * (1 + D.writhe)).negOnePow := by
    rw [show (-m - 1) * (1 + D.writhe) = (m - 1) * (1 + D.writhe) + 2 * (-m * (1 + D.writhe)) by
      ring, Int.negOnePow_add, Int.negOnePow_two_mul, mul_one]
  rw [coloredJones, coloredJones, e, neg_sq, show (fun _ : D.Component => -m - 1) =
    fun _ : D.Component => -(m - 1) - 2 from funext fun _ => by ring, coloredBracket_neg_sub_two hD,
    mul_neg]

end LinkDiagram

namespace CableFormula

open QHolonomicity QHolonomicity.WeightModule

/-- The weight `2 i - (n - 1)` of a summand of the cabling formula. -/
def summandWeight (n i : ℕ) : ℤ := 2 * (i : ℤ) - ((n : ℤ) - 1)

theorem summandWeight_reflect {n i : ℕ} (hi : i < n) :
    summandWeight n (n - 1 - i) = -summandWeight n i := by
  simp only [summandWeight]
  omega

/-- A combination of the values at `q j` and `q j - 2` of a function that changes sign under
`c ↦ -c - 2` as a sum over all weights. -/
theorem sum_range_weightTrace_eq {q N : ℕ} (hq : 2 ≤ q) (p : ℤ) (b : ℤ → ℤ[T;T⁻¹])
    (hb : ∀ c, b (-c - 2) = -b c) :
    (∑ k ∈ range (q * (N - 1) + 1), (∑ i ∈ range N,
      ((if (k : ℤ) = q * summandWeight N i then
          T (p * summandWeight N i * (q * summandWeight N i + 2) - p * ((N : ℤ) ^ 2 - 1))
        else 0) -
       (if (k : ℤ) + 2 = q * summandWeight N i then
          T (p * summandWeight N i * (q * summandWeight N i - 2) - p * ((N : ℤ) ^ 2 - 1))
        else 0))) * b k) =
      T (-(p * ((N : ℤ) ^ 2 - 1))) * ∑ i ∈ range N,
        T (p * summandWeight N i * (q * summandWeight N i + 2)) * b (q * summandWeight N i) := by
  set D := q * (N - 1) + 1
  have key : ∀ (i : ℕ), i < N → ∀ (d : ℤ), 0 ≤ d → d ≤ 2 → ∀ X : ℤ[T;T⁻¹],
      ∑ k ∈ range D, (if (k : ℤ) + d = q * summandWeight N i then X else 0) * b k =
        if d ≤ q * summandWeight N i then X * b (q * summandWeight N i - d) else 0 := by
    intro i hi d hd hd2 X
    split_ifs with h
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ q * summandWeight N i - d by omega)
      have hle : (q : ℤ) * summandWeight N i ≤ ((q * (N - 1) : ℕ) : ℤ) := by
        push_cast
        refine mul_le_mul_of_nonneg_left ?_ (by omega)
        simp only [summandWeight]
        omega
      rw [hk, sum_eq_single k (fun l _ hl => by rw [if_neg (by omega), zero_mul])
        (fun hk' => absurd (mem_range.2 (by omega)) hk'), if_pos (by omega)]
    · exact sum_eq_zero fun k _ => by rw [if_neg (by omega), zero_mul]
  have hT : ∀ x : ℤ, (T (x - p * ((N : ℤ) ^ 2 - 1)) : ℤ[T;T⁻¹]) =
      T (-(p * ((N : ℤ) ^ 2 - 1))) * T x := fun x => by rw [← T_add]; congr 1; ring
  have hk0 : ∀ (i k : ℕ), ((k : ℤ) = q * summandWeight N i) =
      ((k : ℤ) + 0 = q * summandWeight N i) := fun i k => by rw [add_zero]
  simp only [hk0, sum_mul, sub_mul]
  rw [sum_comm, sum_congr rfl fun i hi => show _ =
      (if 0 ≤ summandWeight N i then T (-(p * ((N : ℤ) ^ 2 - 1))) *
        (T (p * summandWeight N i * (q * summandWeight N i + 2)) * b (q * summandWeight N i))
      else 0) -
      (if 0 < summandWeight N i then T (-(p * ((N : ℤ) ^ 2 - 1))) *
        (T (p * summandWeight N i * (q * summandWeight N i - 2)) * b (q * summandWeight N i - 2))
      else 0) by
    rw [sum_sub_distrib, key i (mem_range.1 hi) 0 le_rfl (by omega),
      key i (mem_range.1 hi) 2 (by omega) le_rfl, sub_zero, hT, hT]
    simp only [mul_assoc]
    have hq' : (2 : ℤ) ≤ q := by omega
    refine congrArg₂ (· - ·) (if_congr ⟨fun h => ?_, fun h => by positivity⟩ rfl rfl)
      (if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl) <;> nlinarith]
  rw [sum_sub_distrib, ← sum_range_reflect (fun i => if 0 < summandWeight N i then _ else _),
    mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [summandWeight_reflect (mem_range.1 hi)]
  rcases le_or_gt 0 (summandWeight N i) with h | h
  · rw [if_pos h, if_neg (by omega), sub_zero]
  · rw [if_neg (by omega), if_pos (by omega), zero_sub,
      show (q : ℤ) * -summandWeight N i - 2 = -(q * summandWeight N i) - 2 by ring, hb, mul_neg,
      mul_neg, neg_neg,
      show p * -summandWeight N i * (-(q * summandWeight N i) - 2) =
        p * summandWeight N i * (q * summandWeight N i + 2) by ring]

/-- The signs of the framing zero normalisation cancel. -/
theorem negOnePow_cable {q p : ℕ} (hq : 1 ≤ q) (hp : Nat.Coprime p q) (w : ℤ) (N i : ℕ) :
    (((N : ℤ) - 1) * (1 + (((p * (q - 1) : ℕ) : ℤ) + q * q * w))).negOnePow *
      ((q * summandWeight N i) * (1 + w)).negOnePow = 1 := by
  obtain ⟨z, hz⟩ : ∃ z, (1 + (p : ℤ)) * (1 + q) = 2 * z := by
    rcases Nat.even_or_odd p with ⟨a, ha⟩ | ⟨a, ha⟩
    · rcases Nat.even_or_odd q with ⟨b, hb⟩ | ⟨b, hb⟩
      · have h2 : 2 ∣ Nat.gcd p q := Nat.dvd_gcd ⟨a, by omega⟩ ⟨b, by omega⟩
        rw [hp] at h2
        omega
      · exact ⟨(1 + p) * (b + 1), by push_cast [hb]; ring⟩
    · exact ⟨(a + 1) * (1 + q), by push_cast [ha]; ring⟩
  obtain ⟨y, hy⟩ : ∃ y, (q : ℤ) * q * w + q * w = 2 * y := by
    rcases Int.even_or_odd (q : ℤ) with ⟨b, hb⟩ | ⟨b, hb⟩
    · exact ⟨b * q * w + b * w, by rw [hb]; ring⟩
    · exact ⟨q * w * (b + 1), by rw [hb]; ring⟩
  rw [← Int.negOnePow_add, Int.negOnePow_eq_one_iff, even_iff_two_dvd]
  refine ⟨((N : ℤ) - 1) * (z - p + y) + q * i * (1 + w) - q * ((N : ℤ) - 1) * (1 + w), ?_⟩
  push_cast [Nat.cast_sub hq]
  simp only [summandWeight]
  linear_combination ((N : ℤ) - 1) * hz + ((N : ℤ) - 1) * hy

open QHolonomicity (bracketUnit) in
/-- The cabling formula for an ascending closed braid and a positive torus pattern, from the weight
traces of the torus pattern. -/
theorem coloredJones_satellite_of_weightTrace {m r p : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r)
    (hp : Nat.Coprime p (r + 1)) {w : BraidWord (m + 1)}
    (hK : w.closureDiagram.IsKnotDiagram) (hasc : w.IsAscending) (N : ℕ)
    (hT : ∀ k : ℕ,
      ((irreducible bracketUnit N).power bracketUnit (r + 1)).weightTrace
          (torusMatrix bracketUnit N r ^ p) k -
        ((irreducible bracketUnit N).power bracketUnit (r + 1)).weightTrace
          (torusMatrix bracketUnit N r ^ p) (k + 2) =
      intLaurentToRatFunc (∑ i ∈ range N,
        ((if (k : ℤ) = ((r + 1 : ℕ) : ℤ) * summandWeight N i then
            T ((p : ℤ) * summandWeight N i * (((r + 1 : ℕ) : ℤ) * summandWeight N i + 2) -
              (p : ℤ) * ((N : ℤ) ^ 2 - 1))
          else 0) -
         (if (k : ℤ) + 2 = ((r + 1 : ℕ) : ℤ) * summandWeight N i then
            T ((p : ℤ) * summandWeight N i * (((r + 1 : ℕ) : ℤ) * summandWeight N i - 2) -
              (p : ℤ) * ((N : ℤ) ^ 2 - 1))
          else 0)))) :
    (toWord ((m + 1) * (r + 1)) (satelliteLetters (r + 1) (torusLetters (r + 1) p)
        (natLetters w))).closureDiagram.coloredJones N =
      T (-(((p : ℤ) + ((r + 1 : ℕ) : ℤ) * w.closureDiagram.writhe) * ((r + 1 : ℕ) : ℤ) *
          ((N : ℤ) ^ 2 - 1))) *
        ∑ i ∈ range N, T (((p : ℤ) + ((r + 1 : ℕ) : ℤ) * w.closureDiagram.writhe) *
            summandWeight N i * (((r + 1 : ℕ) : ℤ) * summandWeight N i + 2)) *
          w.closureDiagram.coloredJones (((r + 1 : ℕ) : ℤ) * summandWeight N i + 1) := by
  set q := r + 1 with hqdef
  set v := w.closureDiagram.writhe
  set D := w.closureDiagram
  have hq : 2 ≤ q := by omega
  have hbr : ((toWord ((m + 1) * q) (satelliteLetters q (torusLetters q p)
      (natLetters w))).closureDiagram.coloredBracket fun _ => (N : ℤ) - 1) =
      T (-((p : ℤ) * ((N : ℤ) ^ 2 - 1))) * ∑ i ∈ range N,
        T ((p : ℤ) * summandWeight N i * (q * summandWeight N i + 2)) *
          D.coloredBracket fun _ => q * summandWeight N i := by
    refine intLaurentToRatFunc_injective ?_
    rw [← sum_range_weightTrace_eq hq p (fun c => D.coloredBracket fun _ => c)
      (LinkDiagram.coloredBracket_neg_sub_two hK), map_sum]
    have h := coloredBracket_satellite_braid hm hq hK hasc (isKnotDiagram_torusWord hq hp)
      (isAscending_torusWord q p) N
    rw [natLetters_toWord_torusLetters] at h
    refine h.trans (sum_congr rfl fun k _ => ?_)
    rw [map_mul, ← hT k, ← weightTrace_windowAction_torusLetters,
      ← weightTrace_windowAction_torusLetters]
  have hJ : ∀ i, (D.coloredBracket fun _ => (q : ℤ) * summandWeight N i) =
      C ((((q : ℤ) * summandWeight N i) * (1 + v)).negOnePow : ℤ) *
        T ((((q : ℤ) * summandWeight N i + 1) ^ 2 - 1) * v) *
          D.coloredJones ((q : ℤ) * summandWeight N i + 1) := fun i => by
    have hT' : (T ((((q : ℤ) * summandWeight N i + 1) ^ 2 - 1) * v) : ℤ[T;T⁻¹]) *
        T (-((((q : ℤ) * summandWeight N i + 1) ^ 2 - 1) * v)) = 1 := by
      rw [← T_add, add_neg_cancel, T_zero]
    have hC : (C ((((q : ℤ) * summandWeight N i) * (1 + v)).negOnePow : ℤ) : ℤ[T;T⁻¹]) *
        C ((((q : ℤ) * summandWeight N i) * (1 + v)).negOnePow : ℤ) = 1 := by
      rw [← map_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, map_one]
    rw [LinkDiagram.coloredJones, add_sub_cancel_right]
    linear_combination (-(C ((((q : ℤ) * summandWeight N i) * (1 + v)).negOnePow : ℤ) *
      C ((((q : ℤ) * summandWeight N i) * (1 + v)).negOnePow : ℤ) *
        D.coloredBracket fun _ => (q : ℤ) * summandWeight N i)) * hT' -
      (D.coloredBracket fun _ => (q : ℤ) * summandWeight N i) * hC
  rw [LinkDiagram.coloredJones, writhe_satelliteWord_torusLetters, hbr, mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hs : (C ((((N : ℤ) - 1) * (1 + (((p * (q - 1) : ℕ) : ℤ) + q * q * v))).negOnePow : ℤ) :
      ℤ[T;T⁻¹]) * C ((((q : ℤ) * summandWeight N i) * (1 + v)).negOnePow : ℤ) = 1 := by
    rw [← map_mul, ← Units.val_mul, negOnePow_cable (by omega) hp, Units.val_one, map_one]
  have he : (T (-(((N : ℤ) ^ 2 - 1) * (((p * (q - 1) : ℕ) : ℤ) + q * q * v))) : ℤ[T;T⁻¹]) *
      T (-((p : ℤ) * ((N : ℤ) ^ 2 - 1))) *
      T ((p : ℤ) * summandWeight N i * (q * summandWeight N i + 2)) *
      T ((((q : ℤ) * summandWeight N i + 1) ^ 2 - 1) * v) =
    T (-(((p : ℤ) + q * v) * q * ((N : ℤ) ^ 2 - 1))) *
      T (((p : ℤ) + q * v) * summandWeight N i * (q * summandWeight N i + 2)) := by
    simp only [← T_add]
    congr 1
    push_cast [Nat.cast_sub (show 1 ≤ q by omega)]
    ring
  rw [hJ]
  linear_combination (T (-(((N : ℤ) ^ 2 - 1) * (((p * (q - 1) : ℕ) : ℤ) + q * q * v))) *
      T (-((p : ℤ) * ((N : ℤ) ^ 2 - 1))) *
      T ((p : ℤ) * summandWeight N i * (q * summandWeight N i + 2)) *
      T ((((q : ℤ) * summandWeight N i + 1) ^ 2 - 1) * v) *
      D.coloredJones ((q : ℤ) * summandWeight N i + 1)) * hs +
    D.coloredJones ((q : ℤ) * summandWeight N i + 1) * he

end CableFormula

end Canon

end
