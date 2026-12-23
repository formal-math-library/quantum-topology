import Canon.Other.Proofs.Lemmas.KnotPolynomial.GaussSum.JonesPoint
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbySmallDiagrams

/-!
# The bracket at `exp (-5πi/12)` and Gauss sums at three

At `a = exp (-5πi/12)` a circle is worth `√3` and `u = a⁻²` is the point where a straight crossing
of a Gauss sum at three is a unit times the sum of its two smoothings. So the bracket at `a` is a
unit times the Gauss sum with the crossings of any chosen set kept straight and the others
resolved.
-/

noncomputable section

open Finset Module

namespace Canon

/-- The inverse square of `exp (-5πi/12)`. -/
theorem inv_sq_eq_exp_five_pi_div_six {a : ℂˣ}
    (ha : (a : ℂ) = Complex.exp (-(5 * Real.pi * Complex.I) / 12)) :
    ((a : ℂ)⁻¹) ^ 2 = Complex.exp (5 * Real.pi * Complex.I / 6) := by
  rw [ha, ← Complex.exp_neg, sq, ← Complex.exp_add]
  congr 1
  ring

/-- The twelfth power of `exp (-5πi/12)`. -/
theorem pow_twelve_eq_neg_one {a : ℂˣ}
    (ha : (a : ℂ) = Complex.exp (-(5 * Real.pi * Complex.I) / 12)) : (a : ℂ) ^ 12 = -1 := by
  rw [ha, ← Complex.exp_nat_mul, Complex.exp_eq_exp_iff_exists_int.2
    ⟨(-3 : ℤ), show ((12 : ℕ) : ℂ) * (-(5 * Real.pi * Complex.I) / 12) =
      Real.pi * Complex.I + ((-3 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring⟩,
    Complex.exp_pi_mul_I]

/-- At `exp (-5πi/12)` a circle is worth `√3`. -/
theorem bracketEval_circleValue_eq_sqrt_three {a : ℂˣ}
    (ha : (a : ℂ) = Complex.exp (-(5 * Real.pi * Complex.I) / 12)) :
    bracketEval a circleValue = (Real.sqrt 3 : ℂ) := by
  have hq := sq_add_sqrt_three_mul_add_one (inv_sq_eq_exp_five_pi_div_six ha)
  rw [bracketEval_circleValue]
  simp only [zpow_neg, zpow_ofNat]
  have ha0 : (a : ℂ) ≠ 0 := a.ne_zero
  field_simp at hq ⊢
  linear_combination -hq

/-- The unit by which a straight crossing of the Gauss sum at three is short of one of the
bracket, by the shading of its first corner. -/
def straightFactor (a : ℂˣ) (sh : Bool) : ℂ := if sh then -(a : ℂ) ^ 3 else (a : ℂ) ^ 9

/-- The two units are inverse to each other. -/
theorem straightFactor_mul_not {a : ℂˣ}
    (ha : (a : ℂ) = Complex.exp (-(5 * Real.pi * Complex.I) / 12)) (sh : Bool) :
    straightFactor a sh * straightFactor a (!sh) = 1 := by
  have h := pow_twelve_eq_neg_one ha
  cases sh <;> simp [straightFactor] <;> linear_combination -h

namespace UnorientedDiagram

variable {D : UnorientedDiagram}

/-- The resolution that keeps the crossings of `S` straight, gives the second smoothing to those
of `B` and the first to the others. -/
def markedState (D : UnorientedDiagram) (S B : Finset (Fin D.numCrossings))
    (c : Fin D.numCrossings) : Fin 3 :=
  if c ∈ S then 2 else if c ∈ B then 1 else 0

namespace Shading

variable [Fact (Nat.Prime 3)] (s : D.Shading)

/-- At three the Gauss sum of a resolution without straight crossings is `√3` to the number of
circles, less one. -/
theorem sqrt_three_mul_gaussValue (hD : D.IsPlanar) {π : Fin D.numCrossings → Fin 3}
    (hπ : ∀ c, π c ≠ 2) (o : Fin D.numCrossings → Bool) :
    (Real.sqrt 3 : ℂ) * s.gaussValue 3 π o =
      (Real.sqrt 3 : ℂ) ^ (D.resolveCircles π + D.numFreeCircles) := by
  classical
  let w : Fin D.numCrossings → ZMod 3 → ℝ := fun c t =>
    if decide (π c = 0) = s.shaded (c, 0) then (if t = 0 then Real.sqrt 3 else 0) else 1
  set r : ℝ := Real.sqrt 3 ^ ((D.numPieces : ℤ) - 1 - finrank (ZMod 3) (s.faceDiffs (ZMod 3))) *
    ∑ k : s.faceDiffs (ZMod 3), ∏ c, w c (k.1 c) with hr
  have hr0 : 0 ≤ r := mul_nonneg (zpow_nonneg (Real.sqrt_nonneg _) _)
    (sum_nonneg fun k _ => prod_nonneg fun c _ => by
      simp only [w]; split_ifs <;> first | exact Real.sqrt_nonneg _ | norm_num)
  have hg : s.gaussValue 3 π o = r := by
    rw [hr, gaussValue, stateSum]
    push_cast
    congr 1
    refine sum_congr rfl fun k _ => prod_congr rfl fun c _ => ?_
    simp only [crossingWeight, hπ c, if_false, w]
    split_ifs <;> simp
  have h2 := s.normSq_gaussValue (p := 3) (by norm_num) hD π o
  rw [hg, Complex.normSq_ofReal, stateColourings_eq_invariantFunctions hπ,
    finrank_invariantFunctions, zpow_natCast, eq_div_iff (by norm_num)] at h2
  rw [hg, ← Complex.ofReal_mul, ← Complex.ofReal_pow]
  congr 1
  refine (sq_eq_sq₀ (by positivity) (by positivity)).1 ?_
  rw [mul_pow, ← pow_mul, mul_comm (_ + _) 2, pow_mul, Real.sq_sqrt (by norm_num)]
  simp only [Nat.cast_ofNat] at h2
  rw [resolveCircles, ← h2]
  ring

/-- The straight Gauss sum at three is a sum over the resolutions of the crossings outside a
chosen set. -/
theorem stateSum_eq_sum_markedState {u : ℂ}
    (hu : u = Complex.exp (5 * Real.pi * Complex.I / 6)) (S : Finset (Fin D.numCrossings)) :
    s.stateSum 3 (fun _ => 2) (fun _ => false) =
      (∏ c ∈ Sᶜ, if s.shaded (c, 0) then -u else u ^ 4) * ∑ B ∈ Sᶜ.powerset,
        u ^ B.card * s.stateSum 3 (D.markedState S B) (fun _ => false) := by
  classical
  simp only [stateSum, mul_sum]
  rw [sum_comm (γ := Finset (Fin D.numCrossings))]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_sum, ← prod_compl_mul_prod (M := ℂ) S,
    prod_congr rfl fun c _ => crossingWeight_three_straight hu (s.shaded (c, 0)) (k.1 c),
    prod_mul_distrib, mul_assoc]
  congr 1
  rw [prod_congr rfl fun c _ => add_comm _ _, prod_add, sum_mul]
  refine sum_congr rfl fun B hB => ?_
  rw [mem_powerset] at hB
  rw [prod_mul_distrib, prod_const, mul_assoc, mul_assoc, ← prod_compl_mul_prod (M := ℂ) S,
    ← prod_sdiff hB]
  congr 1
  rw [mul_comm (∏ c ∈ Sᶜ \ B, crossingWeight 3 (D.markedState S B c) _ _ _), mul_assoc]
  refine congr_arg₂ (· * ·) (prod_congr rfl fun c hc => ?_)
    (congr_arg₂ (· * ·) (prod_congr rfl fun c hc => ?_) (prod_congr rfl fun c hc => ?_))
  · simp [markedState, hc, mem_compl.1 (hB hc)]
  · simp [markedState, (mem_sdiff.1 hc).2, mem_compl.1 (mem_sdiff.1 hc).1]
  · simp [markedState, hc]

/-- The bracket at `exp (-5πi/12)` by the Gauss sums at three of the resolutions that keep the
crossings of a chosen set straight. -/
theorem bracketEval_kauffmanBracket_eq_sum_markedState {a : ℂˣ}
    (ha : (a : ℂ) = Complex.exp (-(5 * Real.pi * Complex.I) / 12)) (hD : D.IsPlanar)
    (S : Finset (Fin D.numCrossings)) :
    bracketEval a D.kauffmanBracket = (∏ c ∈ S, straightFactor a (s.shaded (c, 0))) *
      ∑ B ∈ Sᶜ.powerset, (a : ℂ) ^ Sᶜ.card * ((a : ℂ)⁻¹ ^ 2) ^ B.card *
        ((Real.sqrt 3 : ℂ) * s.gaussValue 3 (D.markedState S B) (fun _ => false)) := by
  classical
  set u : ℂ := (a : ℂ)⁻¹ ^ 2 with hu'
  have hu := inv_sq_eq_exp_five_pi_div_six ha
  rw [← hu'] at hu
  have ha0 : (a : ℂ) ≠ 0 := a.ne_zero
  let φ : Fin D.numCrossings → ℂ := fun c => if s.shaded (c, 0) then -u else u ^ 4
  have hκ : ∀ c, straightFactor a (s.shaded (c, 0)) * φ c = a := fun c => by
    cases h : s.shaded (c, 0) <;> simp [straightFactor, φ, h, hu'] <;> field_simp
  have hφ : ∀ c, φ c ≠ 0 := fun c h => ha0 (by rw [← hκ c, h, mul_zero])
  have hT : bracketEval a D.kauffmanBracket = (a : ℂ) ^ D.numCrossings *
      ∑ B : Finset (Fin D.numCrossings), u ^ B.card *
        ((Real.sqrt 3 : ℂ) * s.gaussValue 3 (D.markedState ∅ B) (fun _ => false)) := by
    rw [kauffmanBracket, map_sum, mul_sum]
    refine sum_congr rfl fun B _ => ?_
    have hm : D.markedState ∅ B = fun c => if c ∈ B then 1 else 0 :=
      funext fun c => by simp [markedState]
    rw [s.sqrt_three_mul_gaussValue hD (π := D.markedState ∅ B)
        (fun c => by rw [hm]; dsimp only; split_ifs <;> decide),
      map_mul, map_pow, bracketEval_circleValue_eq_sqrt_three ha, bracketEval_T, hm,
      ← D.stateCircles_eq_resolveCircles, zpow_sub₀ ha0, zpow_natCast, zpow_mul, zpow_ofNat,
      zpow_natCast, hu', inv_pow, inv_pow]
    ring
  have h0 := s.stateSum_eq_sum_markedState hu ∅
  have hS := s.stateSum_eq_sum_markedState hu S
  rw [compl_empty, powerset_univ] at h0
  rw [h0] at hS
  set c₀ : ℂ := (Real.sqrt 3 : ℂ) *
    ((Real.sqrt 3 ^ ((D.numPieces : ℤ) - 1 - finrank (ZMod 3) (s.faceDiffs (ZMod 3))) : ℝ) : ℂ)
    with hc₀
  have hg : ∀ T B : Finset (Fin D.numCrossings),
      (Real.sqrt 3 : ℂ) * s.gaussValue 3 (D.markedState T B) (fun _ => false) =
        c₀ * s.stateSum 3 (D.markedState T B) (fun _ => false) := fun T B => by
    rw [hc₀, gaussValue, Nat.cast_ofNat, mul_assoc]
  simp only [hT, hg, mul_left_comm (_ : ℂ) c₀, ← mul_sum, mul_assoc]
  congr 1
  refine mul_left_cancel₀ (prod_ne_zero_iff.2 fun c (_ : c ∈ univ) => hφ c) ?_
  rw [mul_left_comm, hS, show (a : ℂ) ^ D.numCrossings =
    (∏ c ∈ Sᶜ, (a : ℂ)) * ∏ c ∈ S, straightFactor a (s.shaded (c, 0)) * φ c by
      simp only [hκ, prod_const, ← pow_add, card_compl_add_card, Fintype.card_fin],
    prod_const, prod_mul_distrib, ← prod_compl_mul_prod S φ]
  ring

end Shading

end UnorientedDiagram

end Canon

end
