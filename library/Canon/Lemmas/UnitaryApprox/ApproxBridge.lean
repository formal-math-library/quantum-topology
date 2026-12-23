import Canon.Lemmas.Complexity.PolyTime.Bisection
import Canon.Lemmas.Complexity.PolyTime.Raw
import Canon.Lemmas.UnitaryApprox.Algebraic
import Canon.Lemmas.UnitaryApprox.Numeric

/-!
# Sources of numbers approximated in polynomial time

Two families of complex numbers are approximated in polynomial time in the arithmetic of natural
numbers (`UnitaryApprox.IsApproxComputable`): the numbers with algebraic real and imaginary
parts, by bisection (`UnitaryApprox.IsApproxComputable.of_isAlgebraic`), and the efficiently
computable numbers of `Complexity.IsEfficientlyComputable`, whose rational approximations are
brought to a common denominator (`UnitaryApprox.IsApproxComputable.of_isEfficientlyComputable`).
The entries of the braid matrices of the path representation and of their inverses are of the
first kind (`UnitaryApprox.isApproxComputable_braidMatrix`,
`UnitaryApprox.isApproxComputable_star_braidMatrix`).
-/

namespace UnitaryApprox

open Complexity PCode

/-- The two natural numbers whose difference is the number `a` with the sign `σ`. -/
def signedPair (σ : SignType) (a : ℕ) : ℕ × ℕ :=
  match σ with
  | .zero => (0, 0)
  | .pos => (a, 0)
  | .neg => (0, a)

/-- The difference of the two numbers of `UnitaryApprox.signedPair`. -/
theorem signedPair_sub (σ : SignType) (a : ℕ) :
    ((signedPair σ a).1 : ℝ) - (signedPair σ a).2 = (σ : ℝ) * a := by
  cases σ <;> simp [signedPair]

/-- The two numbers of `UnitaryApprox.signedPair` are computed in polynomial time. -/
theorem polyTime_signedPair (σ : SignType) {α : Type} [PCode α] {a : α → ℕ} (ha : PolyTime a) :
    PolyTime fun x => signedPair σ (a x) := by
  cases σ <;> simp only [signedPair] <;> fun_prop

/-- A complex number with algebraic real and imaginary parts is approximated in polynomial
time. -/
theorem IsApproxComputable.of_isAlgebraic {z : ℂ} (hre : IsAlgebraic ℤ z.re)
    (him : IsAlgebraic ℤ z.im) : IsApproxComputable z := by
  obtain ⟨σ, τ, e, a, b, hab, h⟩ := exists_polyTime_approx_complex hre him
  refine ⟨fun p => (((signedPair σ (a (p + 2))).1, (signedPair τ (b (p + 2))).1,
    (signedPair σ (a (p + 2))).2, (signedPair τ (b (p + 2))).2), 2 ^ (e + (p + 2))), ?_,
    fun p => ⟨by positivity, ?_⟩⟩
  · have hshift : PolyTime fun l : List Unit => () :: () :: l := by fun_prop
    have hab' : PolyTime fun l : List Unit => (a (l.length + 2), b (l.length + 2)) :=
      (hab.comp hshift).congr fun l => by simp
    have ha : PolyTime fun l : List Unit => a (l.length + 2) := PolyTime.fst hab'
    have hb : PolyTime fun l : List Unit => b (l.length + 2) := PolyTime.snd hab'
    have hpow : PolyTime fun l : List Unit => 2 ^ (e + (l.length + 2)) := by
      refine PolyTime.two_pow ?_
      have happ : PolyTime fun l : List Unit => List.replicate (e + 2) () ++ l := by fun_prop
      refine happ.congr fun l => ?_
      rw [eq_replicate_length_unit l, ← List.replicate_add, List.length_replicate]
      congr 1
      omega
    have h1 := polyTime_signedPair σ ha
    have h2 := polyTime_signedPair τ hb
    fun_prop
  · have hp := h (p + 2)
    have hval : (NatGauss.val ((signedPair σ (a (p + 2))).1, (signedPair τ (b (p + 2))).1,
        (signedPair σ (a (p + 2))).2, (signedPair τ (b (p + 2))).2)) =
        (((σ : ℝ) * (a (p + 2) : ℝ) : ℝ) : ℂ) + (((τ : ℝ) * (b (p + 2) : ℝ) : ℝ) : ℂ) *
          Complex.I := by
      apply Complex.ext
      · simp [NatGauss.val, signedPair_sub]
      · simp [NatGauss.val, signedPair_sub]
    change ‖NatGauss.val _ / ((2 ^ (e + (p + 2)) : ℕ) : ℂ) - z‖ ≤ 2⁻¹ ^ p
    rw [hval, Nat.cast_pow, Nat.cast_ofNat, norm_sub_rev]
    refine hp.trans ?_
    rw [inv_pow, pow_add, pow_add]
    rw [div_le_iff₀ (by positivity)]
    have h2e : (1 : ℝ) ≤ 2 ^ e := one_le_pow₀ one_le_two
    have h2p : (0 : ℝ) < 2 ^ p := by positivity
    field_simp
    nlinarith

/-- An efficiently computable complex number is approximated in polynomial time: the two rational
numbers of an approximation are brought to a common denominator. -/
theorem IsApproxComputable.of_isEfficientlyComputable {z : ℂ}
    (h : Complexity.IsEfficientlyComputable z) : IsApproxComputable z := by
  obtain ⟨f, hf, hz⟩ := h
  have hP := polyTime_rat_pair_of_inFP hf
  refine ⟨fun p =>
    ((bif decide ((f p).1.num < 0) then 0 else (f p).1.num.natAbs * (f p).2.den,
      bif decide ((f p).2.num < 0) then 0 else (f p).2.num.natAbs * (f p).1.den,
      bif decide ((f p).1.num < 0) then (f p).1.num.natAbs * (f p).2.den else 0,
      bif decide ((f p).2.num < 0) then (f p).2.num.natAbs * (f p).1.den else 0),
      (f p).1.den * (f p).2.den), ?_, fun p => ⟨?_, ?_⟩⟩
  · have key : ∀ L : List Unit → ((ℕ × Bool) × ℕ) × ((ℕ × Bool) × ℕ), PolyTime L →
        PolyTime fun l =>
          ((bif (L l).1.1.2 then 0 else (L l).1.1.1 * (L l).2.2,
            bif (L l).2.1.2 then 0 else (L l).2.1.1 * (L l).1.2,
            bif (L l).1.1.2 then (L l).1.1.1 * (L l).2.2 else 0,
            bif (L l).2.1.2 then (L l).2.1.1 * (L l).1.2 else 0),
            (L l).1.2 * (L l).2.2) := by
      intro L hL
      fun_prop
    exact key _ hP
  · exact Nat.mul_pos (f p).1.den_pos (f p).2.den_pos
  · have hsign : ∀ q : ℚ, ∀ d : ℕ,
        (((bif decide (q.num < 0) then 0 else q.num.natAbs * d : ℕ) : ℝ) -
          ((bif decide (q.num < 0) then q.num.natAbs * d else 0 : ℕ) : ℝ)) = (q.num : ℝ) * d := by
      intro q d
      by_cases hq : q.num < 0
      · simp only [hq, decide_true, cond_true, Nat.cast_zero, zero_sub, Nat.cast_mul]
        rw [Nat.cast_natAbs, abs_of_neg hq]
        push_cast
        ring
      · simp only [hq, decide_false, cond_false, Nat.cast_zero, sub_zero, Nat.cast_mul]
        rw [Nat.cast_natAbs, abs_of_nonneg (not_lt.mp hq)]
    have hd1 : ((f p).1.den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (f p).1.den_nz
    have hd2 : ((f p).2.den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (f p).2.den_nz
    have hval : NatGauss.val
        (bif decide ((f p).1.num < 0) then 0 else (f p).1.num.natAbs * (f p).2.den,
          bif decide ((f p).2.num < 0) then 0 else (f p).2.num.natAbs * (f p).1.den,
          bif decide ((f p).1.num < 0) then (f p).1.num.natAbs * (f p).2.den else 0,
          bif decide ((f p).2.num < 0) then (f p).2.num.natAbs * (f p).1.den else 0) =
        ((f p).1.num : ℂ) * (f p).2.den + ((f p).2.num : ℂ) * (f p).1.den * Complex.I := by
      apply Complex.ext
      · rw [NatGauss.re_val]
        change ((bif decide ((f p).1.num < 0) then 0 else (f p).1.num.natAbs * (f p).2.den : ℕ) :
          ℝ) - ((bif decide ((f p).1.num < 0) then (f p).1.num.natAbs * (f p).2.den else 0 : ℕ) :
          ℝ) = _
        rw [hsign]
        simp
      · rw [NatGauss.im_val]
        change ((bif decide ((f p).2.num < 0) then 0 else (f p).2.num.natAbs * (f p).1.den : ℕ) :
          ℝ) - ((bif decide ((f p).2.num < 0) then (f p).2.num.natAbs * (f p).1.den else 0 : ℕ) :
          ℝ) = _
        rw [hsign]
        simp
    change ‖NatGauss.val _ / (((f p).1.den * (f p).2.den : ℕ) : ℂ) - z‖ ≤ 2⁻¹ ^ p
    rw [hval, norm_sub_rev]
    refine le_of_eq_of_le ?_ (hz p)
    congr 2
    rw [Nat.cast_mul]
    conv_rhs => rw [Rat.cast_def (f p).1, Rat.cast_def (f p).2]
    field_simp

/-- The entries of the braid matrices of the path representation are approximated in polynomial
time. -/
theorem isApproxComputable_braidMatrix {r n ℓ : ℕ} (i : Fin (n - 1)) (p q : JonesRep.Path r n ℓ) :
    IsApproxComputable (JonesRep.braidMatrix r n ℓ i p q) :=
  .of_isAlgebraic (JonesRep.isAlgebraic_braidMatrix_re i p q)
    (JonesRep.isAlgebraic_braidMatrix_im i p q)

/-- The entries of the inverses of the braid matrices of the path representation are approximated
in polynomial time. -/
theorem isApproxComputable_star_braidMatrix {r n ℓ : ℕ} (i : Fin (n - 1))
    (p q : JonesRep.Path r n ℓ) :
    IsApproxComputable (star (JonesRep.braidMatrix r n ℓ i) p q) :=
  .of_isAlgebraic (JonesRep.isAlgebraic_star_braidMatrix_re i p q)
    (JonesRep.isAlgebraic_star_braidMatrix_im i p q)

end UnitaryApprox
