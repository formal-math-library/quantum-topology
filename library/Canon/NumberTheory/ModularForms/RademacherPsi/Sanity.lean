/-
Tests for Rademacher's functions on modular matrices.
-/
import Canon.NumberTheory.ModularForms.RademacherPsi
import Canon.Lemmas.NumberTheory.DedekindReciprocity
import Canon.Lemmas.TorusBundle.HyperbolicPsi
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Tests for Rademacher's `Φ` and `Ψ`

For `Φ`: computed values, its values at the two generators, invariance under `A ↦ -A`, the change
of sign under inversion, integrality and the cocycle law at the generators, so that it is no
homomorphism.

For `Ψ`: computed values, among them one with a non-zero Dedekind sum, both signs of `c` and of the
trace, one at `c = 0` and three of trace `0`, `2` and `-2`; invariance under `A ↦ -A` and under all
conjugations, integrality and the change of sign under inversion, all on the whole of `SL(2, ℤ)`;
agreement with the formula with `s(a, |c|)`, and on hyperbolic matrices with three times Meyer's
function, whose sign is that of `c (a + d - 2)`; the two differ only if `c ≠ 0` and the trace is
`0`, `1` or `2`.
-/

namespace Matrix.SpecialLinearGroup.RademacherPsiSanity

open Matrix.SpecialLinearGroup Finset


/-- The matrix with rows `(2, 1)` and `(1, 1)`. -/
def catMap : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![2, 1; 1, 1], by norm_num [Matrix.det_fin_two_of]⟩

/-- The matrix with rows `(3, 1)` and `(2, 1)`. -/
def fourTrace : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![3, 1; 2, 1], by norm_num [Matrix.det_fin_two_of]⟩

/-- The matrix with rows `(4, 1)` and `(3, 1)`. -/
def fiveTrace : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![4, 1; 3, 1], by norm_num [Matrix.det_fin_two_of]⟩

/-- The value read from the entries of a matrix with `c ≠ 0`. -/
theorem rademacherPsi_of_entries {A : Matrix.SpecialLinearGroup (Fin 2) ℤ} {a c d : ℤ}
    (ha : A 0 0 = a) (hc : A 1 0 = c) (hd : A 1 1 = d) (h : c ≠ 0) :
    rademacherPsi A = ((a + d : ℤ) : ℚ) / (c : ℚ) -
      12 * (c.sign : ℚ) * dedekindSum d c.natAbs - 3 * ((c * (a + d)).sign : ℚ) := by
  subst ha hc hd
  rw [rademacherPsi, rademacherPhi, if_neg h, Int.cast_add]

/-- The Dedekind sum `s(1, 3) = 1/18`. -/
theorem dedekindSum_one_three : dedekindSum 1 3 = 1 / 18 := by
  norm_num [dedekindSum, Int.sawtooth, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]

/-- Value. `Ψ(2 1; 1 1) = 3 - 3 = 0`, as it must be for a matrix conjugate to its inverse. -/
theorem rademacherPsi_catMap : rademacherPsi catMap = 0 := by
  rw [rademacherPsi_of_entries (a := 2) (c := 1) (d := 1) rfl rfl rfl (by norm_num),
    Int.sign_eq_one_of_pos (by norm_num), Int.sign_eq_one_of_pos (by norm_num)]
  norm_num [dedekindSum]

/-- Value. `Ψ(3 1; 2 1) = 4/2 - 3 = -1`. -/
theorem rademacherPsi_fourTrace : rademacherPsi fourTrace = -1 := by
  rw [rademacherPsi_of_entries (a := 3) (c := 2) (d := 1) rfl rfl rfl (by norm_num),
    Int.sign_eq_one_of_pos (by norm_num), Int.sign_eq_one_of_pos (by norm_num)]
  norm_num [dedekindSum, Int.sawtooth, Finset.sum_Ico_eq_sum_range]

/-- Value, with a Dedekind sum `s(1, 3) = 1/18`: `Ψ(4 1; 3 1) = 5/3 - 2/3 - 3 = -2`. -/
theorem rademacherPsi_fiveTrace : rademacherPsi fiveTrace = -2 := by
  rw [rademacherPsi_of_entries (a := 4) (c := 3) (d := 1) rfl rfl rfl (by norm_num),
    Int.sign_eq_one_of_pos (by norm_num), Int.sign_eq_one_of_pos (by norm_num),
    show (3 : ℤ).natAbs = 3 from rfl, dedekindSum_one_three]
  norm_num

/-- Value, negative trace and negative `c`: `Ψ(-4 -1; -3 -1) = 5/3 - 2/3 - 3 = -2`. -/
theorem rademacherPsi_neg_fiveTrace : rademacherPsi (-fiveTrace) = -2 := by
  rw [rademacherPsi_of_entries (a := -4) (c := -3) (d := -1) rfl rfl rfl (by norm_num),
    Int.sign_eq_neg_one_of_neg (by norm_num), Int.sign_eq_one_of_pos (by norm_num),
    show (-3 : ℤ).natAbs = 3 from rfl, dedekindSum_neg 1 3, dedekindSum_one_three]
  norm_num

/-- Value, negative `c` and positive trace: the inverse of `(4 1; 3 1)` has `Ψ = 2`. -/
theorem rademacherPsi_inv_fiveTrace : rademacherPsi fiveTrace⁻¹ = 2 := by
  have h4 : dedekindSum 4 3 = 1 / 18 := by
    rw [show (4 : ℤ) = 1 + 1 * ((3 : ℕ) : ℤ) from rfl, dedekindSum_add_intCast_mul,
      dedekindSum_one_three]
  rw [rademacherPsi_of_entries (a := 1) (c := -3) (d := 4)
      (by rw [Matrix.SpecialLinearGroup.coe_inv]; simp [fiveTrace, Matrix.adjugate_fin_two]) (by rw [Matrix.SpecialLinearGroup.coe_inv]; simp [fiveTrace, Matrix.adjugate_fin_two])
      (by rw [Matrix.SpecialLinearGroup.coe_inv]; simp [fiveTrace, Matrix.adjugate_fin_two])
      (by norm_num),
    Int.sign_eq_neg_one_of_neg (by norm_num), Int.sign_eq_neg_one_of_neg (by norm_num),
    show (-3 : ℤ).natAbs = 3 from rfl, h4]
  norm_num

/-- The matrix with rows `(0, -1)` and `(1, 0)`. -/
def quarterTurn : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![0, -1; 1, 0], by norm_num [Matrix.det_fin_two_of]⟩

/-- The matrix with rows `(-1, 0)` and `(1, -1)`. -/
def negShear : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![-1, 0; 1, -1], by norm_num [Matrix.det_fin_two_of]⟩

/-- The matrix with rows `(1, 0)` and `(1, 1)`. -/
def lowerShear : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![1, 0; 1, 1], by norm_num [Matrix.det_fin_two_of]⟩

/-- Value of trace `0`: `Ψ(0 -1; 1 0) = 0`, as it must be for a matrix whose inverse is its
negative; the sign of `c (a + d - 2)` would give `3`. -/
theorem rademacherPsi_quarterTurn : rademacherPsi quarterTurn = 0 := by
  rw [rademacherPsi_of_entries (a := 0) (c := 1) (d := 0) rfl rfl rfl (by norm_num)]
  norm_num [dedekindSum]

/-- Value of trace `-2`: `Ψ(-1 0; 1 -1) = -2 + 3 = 1`. -/
theorem rademacherPsi_negShear : rademacherPsi negShear = 1 := by
  rw [rademacherPsi_of_entries (a := -1) (c := 1) (d := -1) rfl rfl rfl (by norm_num)]
  norm_num [dedekindSum, Int.sign_eq_one_of_pos]

/-- Value of trace `2`: `Ψ(1 0; 1 1) = 2 - 3 = -1`, that of its conjugate `(1 -1; 0 1)`; the sign
of `c (a + d - 2)` would give `2`. -/
theorem rademacherPsi_lowerShear : rademacherPsi lowerShear = -1 := by
  rw [rademacherPsi_of_entries (a := 1) (c := 1) (d := 1) rfl rfl rfl (by norm_num)]
  norm_num [dedekindSum, Int.sign_eq_one_of_pos]

/-- A hyperbolic matrix has `c ≠ 0`. -/
theorem lowerLeft_ne_zero (A : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hA : 2 < |A 0 0 + A 1 1|) : A 1 0 ≠ 0 := fun h => by
  have hdet := (Matrix.det_fin_two (A : Matrix (Fin 2) (Fin 2) ℤ)).symm.trans A.det_coe
  rw [h, mul_zero, sub_zero] at hdet
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet with ⟨ha, hd⟩ | ⟨ha, hd⟩ <;>
    rw [ha, hd] at hA <;> norm_num at hA

/-- Link. On hyperbolic matrices `Ψ` is three times Meyer's function as modified by Turaev,
`Φ(A) - 3 sgn(c (a + d - 2))`. -/
theorem rademacherPsi_of_hyperbolic (A : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hA : 2 < |A 0 0 + A 1 1|) :
    rademacherPsi A = ((A 0 0 + A 1 1 : ℤ) : ℚ) / (A 1 0 : ℚ) -
      12 * ((A 1 0).sign : ℚ) * dedekindSum (A 1 1) (A 1 0).natAbs -
      3 * ((A 1 0 * (A 0 0 + A 1 1 - 2)).sign : ℚ) := by
  rw [rademacherPsi, rademacherPhi, if_neg (lowerLeft_ne_zero A hA), Int.cast_add]
  congr 3
  rw [Int.sign_mul, Int.sign_mul]
  congr 1
  rcases lt_abs.1 hA with h | h
  · rw [Int.sign_eq_one_of_pos (by omega), Int.sign_eq_one_of_pos (by omega)]
  · rw [Int.sign_eq_neg_one_of_neg (by omega), Int.sign_eq_neg_one_of_neg (by omega)]

/-- Link. `Ψ(A)` is three times Meyer's function as modified by Turaev exactly where `c = 0` or the
trace is none of `0`, `1`, `2`. -/
theorem rademacherPsi_eq_meyer_iff (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    rademacherPsi A = rademacherPhi A - 3 * ((A 1 0 * (A 0 0 + A 1 1 - 2)).sign : ℚ) ↔
      A 1 0 = 0 ∨ A 0 0 + A 1 1 < 0 ∨ 2 < A 0 0 + A 1 1 := by
  rw [rademacherPsi, sub_right_inj, mul_right_inj' three_ne_zero, Int.cast_inj, Int.sign_mul,
    Int.sign_mul, mul_eq_mul_left_iff, Int.sign_eq_zero_iff_zero, or_comm]
  refine or_congr_right ⟨fun h => ?_, ?_⟩
  · by_contra! ht
    obtain h0 | h0 | h0 : A 0 0 + A 1 1 = 0 ∨ A 0 0 + A 1 1 = 1 ∨ A 0 0 + A 1 1 = 2 := by omega
    all_goals simp [h0] at h
  · rintro (h | h)
    · rw [Int.sign_eq_neg_one_of_neg h, Int.sign_eq_neg_one_of_neg (by omega)]
    · rw [Int.sign_eq_one_of_pos (by omega), Int.sign_eq_one_of_pos (by omega)]

/-- Property. `Ψ(-A) = Ψ(A)`: it is a function on the projective group. -/
theorem rademacherPsi_neg (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    rademacherPsi (-A) = rademacherPsi A := by
  have h : ∀ i j, (-A) i j = -A i j := fun i j => by simp
  by_cases hc : A 1 0 = 0
  · simp [rademacherPsi, rademacherPhi, hc, neg_div_neg_eq]
  · rw [rademacherPsi, rademacherPsi, rademacherPhi, rademacherPhi, h 1 0,
      if_neg (neg_ne_zero.2 hc), if_neg hc, h, h,
      Int.sign_neg, Int.natAbs_neg, dedekindSum_neg, ← neg_add, neg_mul_neg, Int.cast_neg,
      Int.cast_neg, Int.cast_neg, Int.cast_neg, ← neg_add, neg_div_neg_eq]
    ring

/-- The unit translation, with rows `(1, m)` and `(0, 1)`. -/
def translation (m : ℤ) : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![1, m; 0, 1], by norm_num [Matrix.det_fin_two_of]⟩

/-- Value at `c = 0`: `Ψ(1 m; 0 1) = m`, the value `b / d`. -/
theorem rademacherPsi_translation (m : ℤ) : rademacherPsi (translation m) = m := by
  simp [rademacherPsi, rademacherPhi, translation]

/-- The sign of `c (a + d - 2)` gives no class function on the whole group: `Φ(A) - 3 sgn(c (a + d - 2))`
is `2` at `(1 0; 1 1)` and `-1` at its conjugate `(1 -1; 0 1)`. -/
theorem meyer_formula_not_isConj_invariant :
    IsConj (translation (-1)) lowerShear ∧
      rademacherPhi (translation (-1)) - 3 * ((translation (-1) 1 0 *
        (translation (-1) 0 0 + translation (-1) 1 1 - 2)).sign : ℚ) = -1 ∧
      rademacherPhi lowerShear - 3 * ((lowerShear 1 0 *
        (lowerShear 0 0 + lowerShear 1 1 - 2)).sign : ℚ) = 2 := by
  refine ⟨isConj_iff.2 ⟨quarterTurn, ?_⟩, ?_, ?_⟩
  · apply Subtype.ext
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv]
    simp [translation, lowerShear, quarterTurn, Matrix.adjugate_fin_two]
  · simp [rademacherPhi, translation]
  · norm_num [rademacherPhi, lowerShear, dedekindSum]

/-- The entries of a conjugate by a translation. -/
theorem coe_conj_translation (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) (m : ℤ) :
    ((translation m * A * (translation m)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
        Matrix (Fin 2) (Fin 2) ℤ) =
      !![1, m; 0, 1] * (A : Matrix (Fin 2) (Fin 2) ℤ) * !![1, -m; 0, 1] := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_inv]
  simp [translation, Matrix.adjugate_fin_two]

/-- Property. Conjugation by translations leaves `Ψ` unchanged. -/
theorem rademacherPsi_conj_translation (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) (m : ℤ) :
    rademacherPsi (translation m * A * (translation m)⁻¹) = rademacherPsi A := by
  have h11 : (translation m * A * (translation m)⁻¹) 1 1 = A 1 1 + (-m * A 1 0) := by
    rw [coe_conj_translation]; simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]; ring_nf
  have h10 : (translation m * A * (translation m)⁻¹) 1 0 = A 1 0 := by
    rw [coe_conj_translation]; simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have h00 : (translation m * A * (translation m)⁻¹) 0 0 = A 0 0 + m * A 1 0 := by
    rw [coe_conj_translation]; simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hper : ∀ h m k : ℤ, dedekindSum (h + m * k) k.natAbs = dedekindSum h k.natAbs := by
    intro h m k
    obtain ⟨j, hj⟩ : ∃ j : ℤ, m * k = j * (k.natAbs : ℤ) := by
      rcases Int.natAbs_eq k with hk | hk
      · exact ⟨m, congrArg (m * ·) hk⟩
      · exact ⟨-m, by rw [neg_mul, ← mul_neg, ← hk]⟩
    rw [hj, dedekindSum_add_intCast_mul]
  by_cases hc : A 1 0 = 0
  · have h01 : (translation m * A * (translation m)⁻¹) 0 1 = A 0 1 := by
      have hdet := (Matrix.det_fin_two (A : Matrix (Fin 2) (Fin 2) ℤ)).symm.trans A.det_coe
      rw [hc, mul_zero, sub_zero] at hdet
      rw [coe_conj_translation]
      simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hc]
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet with ⟨ha, hd⟩ | ⟨ha, hd⟩ <;>
        rw [ha, hd] <;> ring
    simp only [rademacherPsi, rademacherPhi, h10, hc, if_true, h11, h01, mul_zero, add_zero,
      zero_mul]
  · simp only [rademacherPsi, rademacherPhi, h11, h10, h00, hper, hc, if_false, ← Int.cast_add]
    rw [show A 0 0 + m * A 1 0 + (A 1 1 + -m * A 1 0) = A 0 0 + A 1 1 by ring]

/-- Inverse residues have the same Dedekind sum. -/
theorem dedekindSum_eq_of_mul_eq_one {k : ℕ} {a d : ℤ} (h : (a : ZMod k) * d = 1) :
    dedekindSum a k = dedekindSum d k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [dedekindSum]
  have : NeZero k := ⟨hk.ne'⟩
  let f : ZMod k → ℚ := fun x => Int.sawtooth ((x.val : ℚ) / k)
  have hf : ∀ n : ℤ, f (n : ZMod k) = Int.sawtooth ((n : ℚ) / k) := by
    intro n
    have hv : (((n : ZMod k).val : ℤ) : ℚ) = ((n % (k : ℤ) : ℤ) : ℚ) := by
      rw [ZMod.val_intCast]
    have hn : (n : ℚ) / k = ((n % (k : ℤ) : ℤ) : ℚ) / k + ((n / (k : ℤ) : ℤ) : ℚ) := by
      have hk' : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
      field_simp
      rw [mul_comm (k : ℚ)]
      exact_mod_cast (Int.emod_add_mul_ediv n k).symm.trans (by ring)
    rw [hn]
    simp only [f, Int.sawtooth, Int.fract_add_intCast, ← hv, Int.cast_natCast]
  have key : ∀ b : ℤ, dedekindSum b k = ∑ x : ZMod k, f x * f ((b : ZMod k) * x) := by
    intro b
    have hrange : dedekindSum b k = ∑ r ∈ Finset.range k,
        Int.sawtooth ((r : ℚ) / k) * Int.sawtooth ((b * r : ℚ) / k) := by
      rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hk]
      simp [dedekindSum, Int.sawtooth]
    rw [hrange]
    refine Finset.sum_bij' (fun r _ => (r : ZMod k)) (fun x _ => x.val)
      (fun _ _ => Finset.mem_univ _) (fun x _ => Finset.mem_range.2 (ZMod.val_lt x))
      (fun r hr => ZMod.val_cast_of_lt (Finset.mem_range.1 hr))
      (fun x _ => ZMod.natCast_zmod_val x) (fun r hr => ?_)
    have h1 := hf (r : ℤ)
    have h2 := hf (b * r)
    push_cast at h1 h2
    rw [h1, h2]
  rw [key, key]
  refine Fintype.sum_equiv
    ⟨fun x => (a : ZMod k) * x, fun x => (d : ZMod k) * x,
      fun x => by simp only; rw [← mul_assoc, mul_comm (d : ZMod k), h, one_mul],
      fun x => by simp only; rw [← mul_assoc, h, one_mul]⟩ _ _ fun x => ?_
  simp only [Equiv.coe_fn_mk]
  rw [← mul_assoc, mul_comm (d : ZMod k), h, one_mul, mul_comm]

/-- The entries `a` and `d` are inverse residues modulo `|c|`. -/
theorem intCast_mul_eq_one (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    ((A 0 0 : ℤ) : ZMod (A 1 0).natAbs) * ((A 1 1 : ℤ) : ZMod (A 1 0).natAbs) = 1 := by
  have hc : ((A 1 0 : ℤ) : ZMod (A 1 0).natAbs) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 Int.natAbs_dvd_self
  have hdet := (Matrix.det_fin_two (A : Matrix (Fin 2) (Fin 2) ℤ)).symm.trans A.det_coe
  have := congrArg (fun n : ℤ => (n : ZMod (A 1 0).natAbs)) hdet
  push_cast at this
  rw [hc] at this
  simpa using this

/-- For `c ≠ 0` the formula with `s(a, |c|)` in place of `s(d, |c|)` gives the same number. -/
theorem rademacherPsi_eq_sub (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) (hc : A 1 0 ≠ 0) :
    rademacherPsi A = ((A 0 0 + A 1 1 : ℤ) : ℚ) / (A 1 0 : ℚ) -
      12 * ((A 1 0).sign : ℚ) * dedekindSum (A 0 0) (A 1 0).natAbs -
      3 * ((A 1 0 * (A 0 0 + A 1 1)).sign : ℚ) := by
  rw [rademacherPsi, rademacherPhi, if_neg hc, Int.cast_add,
    dedekindSum_eq_of_mul_eq_one (intCast_mul_eq_one A)]

/-- Property. `Ψ(A⁻¹) = -Ψ(A)`: it is no constant and it sees orientation. -/
theorem rademacherPsi_inv (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    rademacherPsi A⁻¹ = -rademacherPsi A :=
  TorusBundle.rademacherPsi_inv A

/-- Property. `Ψ` is an integer and depends only on the conjugacy class, on all of `SL(2, ℤ)`. -/
theorem rademacherPsi_integer_conj (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    (∃ m : ℤ, rademacherPsi A = m) ∧
      ∀ P : Matrix.SpecialLinearGroup (Fin 2) ℤ, rademacherPsi (P * A * P⁻¹) = rademacherPsi A :=
  ⟨TorusBundle.exists_int_eq_rademacherPsi A, fun P => TorusBundle.rademacherPsi_conj P A⟩

/-- Value, with a Dedekind sum: `Φ(4 1; 3 1) = 5/3 - 12/18 = 1`. -/
theorem rademacherPhi_fiveTrace : rademacherPhi fiveTrace = 1 := by
  rw [rademacherPhi, if_neg (show fiveTrace 1 0 ≠ 0 from show (3 : ℤ) ≠ 0 by norm_num),
    show fiveTrace 0 0 = 4 from rfl, show fiveTrace 1 0 = 3 from rfl,
    show fiveTrace 1 1 = 1 from rfl, show (3 : ℤ).natAbs = 3 from rfl, dedekindSum_one_three]
  norm_num [Int.sign_eq_one_of_pos]

/-- Values at the generators: `Φ(0 -1; 1 0) = 0` and `Φ(1 m; 0 1) = m`. -/
theorem rademacherPhi_generators :
    rademacherPhi quarterTurn = 0 ∧ ∀ m : ℤ, rademacherPhi (translation m) = m :=
  ⟨by simp [rademacherPhi, quarterTurn, dedekindSum], fun m => by
    simp [rademacherPhi, translation]⟩

/-- Property. `Φ(-A) = Φ(A)`: it is a function on the projective group. -/
theorem rademacherPhi_neg :
    ∀ A : Matrix.SpecialLinearGroup (Fin 2) ℤ, rademacherPhi (-A) = rademacherPhi A := by
  intro A
  have h : ∀ i j, (-A) i j = -A i j := fun i j => by simp
  by_cases hc : A 1 0 = 0
  · rw [rademacherPhi, rademacherPhi, h 1 0, if_pos (by rw [hc, neg_zero]), if_pos hc, h, h,
      Int.cast_neg, Int.cast_neg, neg_div_neg_eq]
  · rw [rademacherPhi, rademacherPhi, h 1 0, if_neg (neg_ne_zero.2 hc), if_neg hc, h, h,
      Int.sign_neg, Int.natAbs_neg, dedekindSum_neg, Int.cast_neg, Int.cast_neg, Int.cast_neg,
      Int.cast_neg, ← neg_add, neg_div_neg_eq]
    ring

/-- Property. `Φ` takes integral values and changes its sign under inversion. -/
theorem rademacherPhi_integer_inv (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    (∃ n : ℤ, rademacherPhi A = n) ∧ rademacherPhi A⁻¹ = -rademacherPhi A :=
  ⟨TorusBundle.exists_int_eq_rademacherPhi A, TorusBundle.rademacherPhi_inv A⟩

/-- Property. The cocycle law `Φ(B A) = Φ(A) + Φ(B) - 3 sgn(c c' c'')` at the generators: a
translation on the left adds `m`, the quarter turn takes off `3 sgn(a c)`. -/
theorem rademacherPhi_generators_mul (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    (∀ m : ℤ, rademacherPhi (ModularGroup.T ^ m * A) = rademacherPhi A + m) ∧
      rademacherPhi (ModularGroup.S * A) =
        rademacherPhi A - 3 * ((A 0 0 * A 1 0).sign : ℚ) :=
  ⟨fun m => TorusBundle.rademacherPhi_T_zpow_mul m A, TorusBundle.rademacherPhi_S_mul A⟩

/-- What fails. `Φ` is no homomorphism: `Φ(S A) = -2` for `A = (4 1; 3 1)`, and `Φ(S) + Φ(A) = 1`. -/
theorem rademacherPhi_not_additive :
    rademacherPhi (ModularGroup.S * fiveTrace) = -2 := by
  rw [(rademacherPhi_generators_mul fiveTrace).2, rademacherPhi_fiveTrace,
    show fiveTrace 0 0 * fiveTrace 1 0 = 12 from rfl]
  norm_num [Int.sign_eq_one_of_pos]

/-- Property. `Ψ` differs from `Φ` at `(4 1; 3 1)`, whose value `-2` is `1 - 3`. -/
theorem rademacherPsi_ne_rademacherPhi : rademacherPsi fiveTrace ≠ rademacherPhi fiveTrace := by
  rw [rademacherPsi_fiveTrace, rademacherPhi_fiveTrace]
  norm_num

end Matrix.SpecialLinearGroup.RademacherPsiSanity
