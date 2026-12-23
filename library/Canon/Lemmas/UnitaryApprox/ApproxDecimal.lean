import Canon.Complexity.ComputableNumber
import Canon.Lemmas.Complexity.BitsFP
import Canon.Lemmas.Complexity.PolyTime.CoordinateList
import Canon.Lemmas.Complexity.PolyTime.NatGcd
import Canon.Lemmas.Complexity.PolyTime.NatSub
import Canon.Lemmas.JonesCounting.WriteWord
import Canon.Lemmas.UnitaryApprox.ApproxBridge
import Canon.Lemmas.UnitaryApprox.ApproxComputable

/-!
# Efficiently computable numbers: dyadic, rational and decimal approximations

The efficiently computable numbers of `Complexity.IsEfficientlyComputable` are the numbers that
are approximated in polynomial time in the arithmetic of natural numbers
(`Complexity.isEfficientlyComputable_iff_isApproxComputable`). From this they are closed under
products, are given by their real and imaginary parts, and, for real numbers, are the numbers
with a decimal black box that answers in time polynomial in the number of places
(`Complexity.isEfficientlyComputable_ofReal_iff_decimal`).
-/

namespace Complexity

open PCode Computability UnitaryApprox

attribute [local instance] Complexity.instPCodeMachineLetter

/-- Different lists of integers are written by different words: the parser reads them back. -/
theorem eq_of_intListCode_eq {l l' : List ℤ} (h : intListCode l = intListCode l') : l = l' := by
  have h₁ := congrArg parseInts h
  rw [parseInts_intListCode, parseInts_intListCode] at h₁
  have h₂ := enc_injective h₁
  refine List.reverse_injective (List.map_injective_iff.2 (fun a b hab => ?_) h₂)
  simp only [Prod.mk.injEq, decide_eq_decide] at hab
  omega

/-- A function on numbers in unary whose values are written as lists of integers is in FP as
soon as the absolute values and signs of these integers are computed in polynomial time. -/
theorem inFP_intListCode_of_polyTime {ρ : Type} {ints : ρ → List ℤ}
    (hinj : Function.Injective ints) {f : ℕ → ρ}
    (h : PolyTime fun l : List Unit =>
      (ints (f l.length)).map fun z : ℤ => (z.natAbs, decide (z < 0))) :
    InFP (fun n : ℕ => List.replicate n true) (fun b => intListCode (ints b)) f := by
  have hu : PolyTime fun w : List Bool => w.map fun _ => () :=
    PolyTime.map (g := fun (_ : List Bool) (_ : Bool) => ()) (polyTime_const _) polyTime_id
  refine inFP_of_polyTime_bits (List.replicate_left_injective true)
    (fun a b hab => hinj (eq_of_intListCode_eq hab))
    (F := fun w => intListCode (ints (f w.length))) ?_ fun n => by simp
  refine (polyTime_flatMap_binaryInt.comp (h.comp hu)).congr fun w => ?_
  rw [flatMap_map_natAbs_eq_intListCode, List.length_map]

/-- A number that is approximated in polynomial time is efficiently computable: the two quotients
are brought to lowest terms by Euclid's algorithm. -/
theorem _root_.UnitaryApprox.IsApproxComputable.isEfficientlyComputable {z : ℂ}
    (h : IsApproxComputable z) : IsEfficientlyComputable z := by
  obtain ⟨f, hf, hz⟩ := h
  refine ⟨fun n => ((((f n).1.1 : ℚ) - (f n).1.2.2.1) / (f n).2,
    (((f n).1.2.1 : ℚ) - (f n).1.2.2.2) / (f n).2), ?_, fun n => ?_⟩
  · refine inFP_intListCode_of_polyTime
      (ints := fun q : ℚ × ℚ => [q.1.num, q.1.den, q.2.num, q.2.den]) ?_ ?_
    · intro q q' hq
      simp only [List.cons.injEq, Nat.cast_inj, and_true] at hq
      exact Prod.ext (Rat.ext hq.1 hq.2.1) (Rat.ext hq.2.2.1 hq.2.2.2)
    · have key : ∀ F : List Unit → NatGauss × ℕ, PolyTime F → PolyTime fun l =>
          [((((F l).1.1 - (F l).1.2.2.1 + ((F l).1.2.2.1 - (F l).1.1)) /
              ((F l).1.1 - (F l).1.2.2.1 + ((F l).1.2.2.1 - (F l).1.1)).gcd (F l).2),
              decide ((F l).1.1 < (F l).1.2.2.1)),
            ((F l).2 / ((F l).1.1 - (F l).1.2.2.1 + ((F l).1.2.2.1 - (F l).1.1)).gcd (F l).2,
              false),
            ((((F l).1.2.1 - (F l).1.2.2.2 + ((F l).1.2.2.2 - (F l).1.2.1)) /
              ((F l).1.2.1 - (F l).1.2.2.2 + ((F l).1.2.2.2 - (F l).1.2.1)).gcd (F l).2),
              decide ((F l).1.2.1 < (F l).1.2.2.2)),
            ((F l).2 / ((F l).1.2.1 - (F l).1.2.2.2 + ((F l).1.2.2.2 - (F l).1.2.1)).gcd (F l).2,
              false)] := by
        intro F hF
        fun_prop
      refine (key _ hf).congr fun l => ?_
      have hd : (f l.length).2 ≠ 0 := (hz l.length).1.ne'
      simp only [List.map_cons, List.map_nil, natAbs_num_sub_div _ _ hd, den_sub_div _ _ hd,
        Int.natAbs_natCast, decide_eq_false (not_lt.2 (Int.natCast_nonneg _)),
        decide_eq_decide.2 (num_sub_div_neg_iff _ _ hd)]
  · rw [norm_sub_rev]
    refine le_of_eq_of_le (congrArg (fun w : ℂ => ‖w - z‖) ?_) (hz n).2
    apply Complex.ext <;> simp [NatGauss.val, Complex.div_natCast_re, Complex.div_natCast_im]

/-- The efficiently computable numbers are the numbers approximated in polynomial time by
Gaussian integers over positive denominators. -/
theorem isEfficientlyComputable_iff_isApproxComputable {z : ℂ} :
    IsEfficientlyComputable z ↔ IsApproxComputable z :=
  ⟨IsApproxComputable.of_isEfficientlyComputable, fun h => h.isEfficientlyComputable⟩

/-- The product of two numbers approximated in polynomial time: with `‖z‖ + ‖w‖ + 1 ≤ 2 ^ k` the
factors are taken to within `2⁻ᵖ⁻ᵏ`. -/
theorem _root_.UnitaryApprox.IsApproxComputable.mul {z w : ℂ} (hz : IsApproxComputable z)
    (hw : IsApproxComputable w) : IsApproxComputable (z * w) := by
  obtain ⟨f, hf, hfz⟩ := hz
  obtain ⟨g, hg, hgw⟩ := hw
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (‖z‖ + ‖w‖ + 1) (one_lt_two (α := ℝ))
  refine ⟨fun p => ((f (k + p)).1.mul (g (k + p)).1, (f (k + p)).2 * (g (k + p)).2), ?_,
    fun p => ⟨Nat.mul_pos (hfz (k + p)).1 (hgw (k + p)).1, ?_⟩⟩
  · have hs : PolyTime fun l : List Unit => List.replicate k () ++ l := by fun_prop
    have key : ∀ F G : List Unit → NatGauss × ℕ, PolyTime F → PolyTime G →
        PolyTime fun l => ((F l).1.mul (G l).1, (F l).2 * (G l).2) := by
      intro F G hF hG
      fun_prop
    exact (key _ _ (hf.comp hs) (hg.comp hs)).congr fun l => by simp
  · have ha := (hfz (k + p)).2
    have hb := (hgw (k + p)).2
    dsimp only
    rw [NatGauss.val_mul, Nat.cast_mul, ← div_mul_div_comm]
    generalize (f (k + p)).1.val / ((f (k + p)).2 : ℂ) = a at ha ⊢
    generalize (g (k + p)).1.val / ((g (k + p)).2 : ℂ) = b at hb ⊢
    set ε : ℝ := 2⁻¹ ^ (k + p)
    have hε0 : (0 : ℝ) ≤ ε := by positivity
    have hε1 : ε ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hb' : ‖b‖ ≤ ‖w‖ + 1 := by
      have := norm_le_norm_add_norm_sub' b w
      linarith
    have e : a * b - z * w = (a - z) * b + z * (b - w) := by ring
    calc ‖a * b - z * w‖ ≤ ‖a - z‖ * ‖b‖ + ‖z‖ * ‖b - w‖ := by
          rw [e]
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
      _ ≤ ε * (‖w‖ + 1) + ‖z‖ * ε := add_le_add (mul_le_mul ha hb' (norm_nonneg _) hε0)
          (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
      _ = ε * (‖z‖ + ‖w‖ + 1) := by ring
      _ ≤ ε * 2 ^ k := mul_le_mul_of_nonneg_left hk.le hε0
      _ = 2⁻¹ ^ p := by
          change (2⁻¹ : ℝ) ^ (k + p) * 2 ^ k = 2⁻¹ ^ p
          rw [pow_add, mul_right_comm, ← mul_pow, inv_mul_cancel₀ (two_ne_zero), one_pow, one_mul]

/-- A real number is approximated in polynomial time when it is the real part of such a
number. -/
theorem _root_.UnitaryApprox.IsApproxComputable.ofReal_re {z : ℂ} (hz : IsApproxComputable z) :
    IsApproxComputable (z.re : ℂ) := by
  obtain ⟨f, hf, hfz⟩ := hz
  refine ⟨fun p => (((f p).1.1, 0, (f p).1.2.2.1, 0), (f p).2), ?_,
    fun p => ⟨(hfz p).1, le_trans ?_ (hfz p).2⟩⟩
  · have key : ∀ F : List Unit → NatGauss × ℕ, PolyTime F →
        PolyTime fun l => ((((F l).1.1, 0, (F l).1.2.2.1, 0) : NatGauss), (F l).2) := by
      intro F hF
      fun_prop
    exact key _ hf
  · refine le_of_eq_of_le ?_ (Complex.abs_re_le_norm _)
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    congr 1
    apply Complex.ext <;> simp [NatGauss.val, Complex.div_natCast_re, Complex.div_natCast_im]

/-- An efficiently computable number is one whose real and imaginary parts are efficiently
computable. -/
theorem isEfficientlyComputable_iff_re_im {z : ℂ} :
    IsEfficientlyComputable z ↔
      IsEfficientlyComputable (z.re : ℂ) ∧ IsEfficientlyComputable (z.im : ℂ) := by
  simp only [isEfficientlyComputable_iff_isApproxComputable]
  refine ⟨fun h => ⟨h.ofReal_re, ?_⟩, fun h => ?_⟩
  · have h' := h.mul_I.neg.ofReal_re
    simpa using h'
  · have h' := h.1.add h.2.mul_I
    rwa [Complex.re_add_im] at h'

/-- A real number is efficiently computable exactly when a decimal black box answers for it in
polynomial time: on `m` in unary a machine writes an integer `N` with `|x - N / 10 ^ m| ≤
10⁻ᵐ`. One way, `10⁻ᵐ ≤ 2⁻ᵐ`; the other way, `q * 10 ^ m` is rounded to the nearest integer for
an approximation `q` to within `2 ^ (-4 m - 1) ≤ 10⁻ᵐ / 2`. -/
theorem isEfficientlyComputable_ofReal_iff_decimal {x : ℝ} :
    IsEfficientlyComputable (x : ℂ) ↔ ∃ N : ℕ → ℤ,
      InFP (fun m : ℕ => List.replicate m true) (fun z : ℤ => intListCode [z]) N ∧
        ∀ m : ℕ, |x - (N m : ℝ) / 10 ^ m| ≤ ((10 : ℝ) ^ m)⁻¹ := by
  rw [isEfficientlyComputable_iff_isApproxComputable]
  constructor
  · rintro ⟨f, hf, hfx⟩
    obtain ⟨R, hR⟩ : ∃ R : NatGauss × ℕ → ℕ → ℕ, R = fun v t =>
        (2 * (v.1.1 - v.1.2.2.1 + (v.1.2.2.1 - v.1.1)) * t + v.2) / (2 * v.2) := ⟨_, rfl⟩
    refine ⟨fun m => if (f (4 * m + 1)).1.1 < (f (4 * m + 1)).1.2.2.1
      then -(R (f (4 * m + 1)) (10 ^ m) : ℤ) else R (f (4 * m + 1)) (10 ^ m), ?_, fun m => ?_⟩
    · refine inFP_intListCode_of_polyTime (ints := fun z : ℤ => [z])
        (fun a b hab => by simpa using hab) ?_
      have hs : PolyTime fun l : List Unit => () :: (l ++ (l ++ (l ++ l))) := by fun_prop
      have hlen : PolyTime fun l : List Unit => List.replicate l.length () := polyTime_length
      have ht : PolyTime fun l : List Unit => 10 ^ l.length :=
        PolyTime.natPow (polyTime_const 10) hlen
      have key : ∀ (F : List Unit → NatGauss × ℕ) (T : List Unit → ℕ), PolyTime F → PolyTime T →
          PolyTime fun l => [(R (F l) (T l),
            decide ((F l).1.1 < (F l).1.2.2.1) && decide (0 < R (F l) (T l)))] := by
        intro F T hF hT
        subst hR
        fun_prop
      refine (key _ _ (hf.comp hs) ht).congr fun l => ?_
      have e : (() :: (l ++ (l ++ (l ++ l)))).length = 4 * l.length + 1 := by
        simp only [List.length_cons, List.length_append]
        omega
      rw [e]
      split_ifs with hc
      · simp only [List.map_cons, List.map_nil, hc, decide_true, Bool.true_and, Int.natAbs_neg,
          Int.natAbs_natCast, neg_lt_zero, Nat.cast_pos]
      · simp only [List.map_cons, List.map_nil, hc, decide_false, Bool.false_and,
          Int.natAbs_natCast, decide_eq_false (not_lt.2 (Int.natCast_nonneg _))]
    · obtain ⟨hd, hx⟩ := hfx (4 * m + 1)
      have hx' := (Complex.abs_re_le_norm _).trans hx
      simp only [Complex.sub_re, Complex.div_natCast_re, NatGauss.re_val, Complex.ofReal_re] at hx'
      subst hR
      dsimp only
      generalize (f (4 * m + 1)).1.1 = A at hx' ⊢
      generalize (f (4 * m + 1)).1.2.2.1 = B at hx' ⊢
      generalize (f (4 * m + 1)).2 = d at hd hx' ⊢
      obtain ⟨M, hM⟩ : ∃ M : ℕ, M = A - B + (B - A) := ⟨_, rfl⟩
      obtain ⟨r, hr⟩ : ∃ r : ℕ, r = (2 * M * 10 ^ m + d) / (2 * d) := ⟨_, rfl⟩
      rw [← hM, ← hr]
      have hlo : r * (2 * d) ≤ 2 * M * 10 ^ m + d := hr ▸ Nat.div_mul_le_self _ _
      have hhi : 2 * M * 10 ^ m + d < (r + 1) * (2 * d) :=
        hr ▸ Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) (by omega)
      have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
      have ht : (0 : ℝ) < 10 ^ m := by positivity
      have hlo' : (r : ℝ) * (2 * d) ≤ 2 * M * 10 ^ m + d := by exact_mod_cast hlo
      have hhi' : (2 : ℝ) * M * 10 ^ m + d ≤ ((r : ℝ) + 1) * (2 * d) := by exact_mod_cast hhi.le
      have hround : |(M : ℝ) / d - r / 10 ^ m| ≤ ((10 : ℝ) ^ m)⁻¹ / 2 := by
        rw [div_sub_div _ _ hd'.ne' ht.ne', abs_div, abs_of_pos (mul_pos hd' ht),
          div_le_iff₀ (mul_pos hd' ht)]
        have e : ((10 : ℝ) ^ m)⁻¹ / 2 * (d * 10 ^ m) = d / 2 := by field_simp
        rw [e, abs_le]
        constructor <;> linarith
      have hε : (2⁻¹ : ℝ) ^ (4 * m + 1) ≤ ((10 : ℝ) ^ m)⁻¹ / 2 := by
        rw [pow_succ, pow_mul, ← div_eq_mul_inv, ← inv_pow]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) m)
          (by norm_num)
      rw [abs_sub_comm] at hx'
      by_cases hc : A < B
      · have hMr : (M : ℝ) = (B : ℝ) - A := by
          rw [hM, Nat.sub_eq_zero_of_le hc.le, zero_add, Nat.cast_sub hc.le]
        rw [if_pos hc]
        push_cast
        rw [abs_le] at hx' hround ⊢
        rw [hMr, sub_div] at hround
        rw [sub_div] at hx'
        rw [neg_div]
        constructor <;> linarith [hx'.1, hx'.2, hround.1, hround.2]
      · have hc' := not_lt.1 hc
        have hMr : (M : ℝ) = (A : ℝ) - B := by
          rw [hM, Nat.sub_eq_zero_of_le hc', add_zero, Nat.cast_sub hc']
        rw [if_neg hc]
        push_cast
        rw [abs_le] at hx' hround ⊢
        rw [hMr] at hround
        constructor <;> linarith [hx'.1, hx'.2, hround.1, hround.2]
  · rintro ⟨N, hN, hx⟩
    refine ⟨fun p => ((bif decide (N p < 0) then 0 else (N p).natAbs, 0,
      bif decide (N p < 0) then (N p).natAbs else 0, 0), 10 ^ p), ?_,
      fun p => ⟨pow_pos (by norm_num) p, ?_⟩⟩
    · have hL := polyTime_ints_of_inFP (ints := fun z : ℤ => [z]) hN
      have hlen : PolyTime fun l : List Unit => List.replicate l.length () := polyTime_length
      have key : ∀ (L : List Unit → List (ℕ × Bool)) (T : List Unit → ℕ), PolyTime L → PolyTime T →
          PolyTime fun l => ((((bif ((L l).head?.getD (0, false)).2 then 0
              else ((L l).head?.getD (0, false)).1), 0,
            (bif ((L l).head?.getD (0, false)).2 then ((L l).head?.getD (0, false)).1 else 0),
            0) : NatGauss), T l) := by
        intro L T hL hT
        fun_prop
      exact (key _ _ hL (PolyTime.natPow (polyTime_const 10) hlen)).congr fun l => by simp
    · have e : ∀ n : ℤ, NatGauss.val (bif decide (n < 0) then 0 else n.natAbs, 0,
          bif decide (n < 0) then n.natAbs else 0, 0) = (n : ℂ) := by
        intro n
        apply Complex.ext
        · by_cases h : n < 0
          · simp [NatGauss.val, h, Nat.cast_natAbs, abs_of_neg h]
          · simp [NatGauss.val, h, Nat.cast_natAbs, abs_of_nonneg (not_lt.1 h)]
        · simp [NatGauss.val]
      have e' : (N p : ℂ) / ((10 ^ p : ℕ) : ℂ) - (x : ℂ) =
          (((N p : ℝ) / 10 ^ p - x : ℝ) : ℂ) := by
        push_cast
        rfl
      dsimp only
      rw [e, e', Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      refine (hx p).trans ?_
      rw [inv_pow]
      gcongr
      norm_num

end Complexity
