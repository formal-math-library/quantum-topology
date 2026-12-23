/-
Short certificates for extreme solutions.
-/
import Canon.Lemmas.NormalSurfaces.ExtremeRay.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Localization.Module
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Certificates for extreme solutions

That `y` is extreme is witnessed by a modulus `p ≥ 2` and a matrix `N` which, multiplied with the
columns of the system at the support of `y` other than one of them, gives the identity modulo `p`:
then a solution on the support that vanishes at the chosen place is divisible by every power of
`p`, hence zero.  For an extreme solution such a certificate exists with numbers of absolute value
at most `m! * c ^ m`, for `m` unknowns and coefficients of absolute value at most `c`, and the
entries of an extreme solution have the same bound, by Cramer's rule.

## Main definitions and results

* `NormalSurfaces.IsRankCertificate`: the certificate.
* `NormalSurfaces.isExtremeSolution_of_certificate`: it proves a primitive solution extreme.
* `NormalSurfaces.IsExtremeSolution.exists_certificate`: extreme solutions have short ones.
* `NormalSurfaces.IsExtremeSolution.apply_le`: extreme solutions are small.

This file contains lemmas and auxiliary definitions only.
-/

open NormalSurface Matrix

namespace NormalSurfaces

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : List (ι → ℤ)}

/-- Multiplied with the columns of the system at the support of `y` other than `j`, the rows `N`
give the identity modulo `p`. -/
def IsRankCertificate (E : List (ι → ℤ)) (y : ι → ℕ) (j : ι) (p : ℕ)
    (N : ι → Fin E.length → ℤ) : Prop :=
  2 ≤ p ∧ y j ≠ 0 ∧ ∀ i k, y i ≠ 0 → i ≠ j → y k ≠ 0 → k ≠ j →
    (p : ℤ) ∣ (∑ r, N i r * E[r] k) - if i = k then 1 else 0

/-- A solution on the support that vanishes at the chosen place is divisible by every power of
the modulus of a certificate. -/
theorem IsRankCertificate.pow_dvd {y : ι → ℕ} {j : ι} {p : ℕ} {N : ι → Fin E.length → ℤ}
    (h : IsRankCertificate E y j p N) (m : ℕ) :
    ∀ z : ι → ℤ, (∀ a ∈ E, ∑ i, a i * z i = 0) → (∀ i, y i = 0 → z i = 0) → z j = 0 →
      ∀ i, (p : ℤ) ^ m ∣ z i := by
  induction m with
  | zero => intro z _ _ _ i; simp
  | succ m ih =>
    intro z hz hz0 hzj
    have h1 : ∀ i, (p : ℤ) ∣ z i := fun i => by
      by_cases hi : y i = 0
      · simp [hz0 i hi]
      by_cases hij : i = j
      · simp [hij, hzj]
      have key : -z i = ∑ k, ((∑ r, N i r * E[r] k) - if i = k then 1 else 0) * z k := by
        simp only [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
          Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_mul]
        rw [Finset.sum_comm]
        simp only [mul_assoc, ← Finset.mul_sum]
        have he : ∀ r : Fin E.length, ∑ k, E[r] k * z k = 0 := fun r =>
          hz _ (List.getElem_mem r.isLt)
        simp only [Fin.getElem_fin] at he
        simp [he]
      refine dvd_neg.1 (key ▸ Finset.dvd_sum fun k _ => ?_)
      by_cases hk : y k = 0
      · simp [hz0 k hk]
      by_cases hkj : k = j
      · simp [hkj, hzj]
      exact Dvd.dvd.mul_right (h.2.2 i k hi hij hk hkj) _
    choose w hw using h1
    have hp : (p : ℤ) ≠ 0 := by have := h.1; omega
    have hw' := ih w (fun a ha => ?_) (fun i hi => ?_) ?_
    · exact fun i => by rw [hw i, pow_succ']; exact mul_dvd_mul_left _ (hw' i)
    · refine mul_left_cancel₀ hp ?_
      rw [mul_zero, Finset.mul_sum, ← hz a ha]
      exact Finset.sum_congr rfl fun i _ => by rw [hw i]; ring
    · exact mul_left_cancel₀ hp (by rw [mul_zero, ← hw i, hz0 i hi])
    · exact mul_left_cancel₀ hp (by rw [mul_zero, ← hw j, hzj])

/-- A solution on the support that vanishes at the chosen place is zero. -/
theorem IsRankCertificate.eq_zero {y : ι → ℕ} {j : ι} {p : ℕ} {N : ι → Fin E.length → ℤ}
    (h : IsRankCertificate E y j p N) {z : ι → ℤ} (hz : ∀ a ∈ E, ∑ i, a i * z i = 0)
    (hz0 : ∀ i, y i = 0 → z i = 0) (hzj : z j = 0) (i : ι) : z i = 0 := by
  refine Int.natAbs_eq_zero.1 ?_
  by_contra hne
  have hd := Int.natAbs_dvd_natAbs.2 (h.pow_dvd (z i).natAbs z hz hz0 hzj i)
  rw [Int.natAbs_pow, Int.natAbs_natCast] at hd
  exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd)
    (not_le.2 (Nat.lt_pow_self h.1))

/-- A primitive solution with a certificate is extreme. -/
theorem isExtremeSolution_of_certificate {y : ι → ℕ} {j : ι} {p : ℕ}
    {N : ι → Fin E.length → ℤ} (hy : SolvesAll E y) (h1 : Finset.univ.gcd y = 1)
    (h : IsRankCertificate E y j p N) : IsExtremeSolution E y := by
  refine isExtremeSolution_of_proportional hy h1 fun z hz hz0 i k => ?_
  have hw : ∀ i, z i * y j = z j * y i := fun i => by
    refine sub_eq_zero.1 (h.eq_zero (z := fun i => z i * y j - z j * y i) (fun a ha => ?_)
      (fun i hi => ?_) (sub_self _) i)
    · calc ∑ i, a i * (z i * y j - z j * y i)
          = y j * ∑ i, a i * z i - z j * ∑ i, a i * (y i : ℤ) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := by rw [hz a ha, hy a ha]; ring
    · simp [hi, hz0 i hi]
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 h.2.1 : (y j : ℤ) ≠ 0) ?_
  linear_combination (y k : ℤ) * hw i - (y i : ℤ) * hw k

omit [DecidableEq ι] in
/-- The greatest common divisor of an extreme solution is one. -/
theorem IsExtremeSolution.gcd_eq_one {y : ι → ℕ} (h : IsExtremeSolution E y) :
    Finset.univ.gcd y = 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h.1
  obtain ⟨z, hz, hz1⟩ := Finset.extract_gcd y ⟨i, Finset.mem_univ i⟩
  set d := Finset.univ.gcd y
  have hyz : y = d • z := funext fun k => by simpa using hz k (Finset.mem_univ k)
  have hd : d ≠ 0 := fun e => h.1 (by simp [hyz, e])
  obtain ⟨k, hk⟩ := h.2.2 (fun i => (z i : ℤ)) ((solvesAll_nsmul_iff hd).1 (hyz ▸ h.2.1))
    (fun i hi => by simpa [hyz, hd] using hi)
  have hzi : (z i : ℤ) ≠ 0 := fun e => hi (by simp [hyz, Int.natCast_eq_zero.1 e])
  have hkd : k * d = 1 := by
    refine mul_right_cancel₀ hzi ?_
    have e := hk i
    simp only [hyz, Pi.smul_apply, smul_eq_mul, Nat.cast_mul] at e
    rw [one_mul, mul_assoc]
    exact e.symm
  rcases Int.eq_one_or_neg_one_of_mul_eq_one (by rwa [mul_comm] at hkd : (d : ℤ) * k = 1) with
    e | e <;> omega

/-- The columns of the system at the support of an extreme solution, but one, contain an
invertible square, whose determinant is divisible by the entry left out. -/
theorem IsExtremeSolution.exists_minor {y : ι → ℕ} (h : IsExtremeSolution E y) {j : ι}
    (hj : y j ≠ 0) :
    ∃ rows : {i // y i ≠ 0 ∧ i ≠ j} → Fin E.length,
      (Matrix.of fun a b : {i // y i ≠ 0 ∧ i ≠ j} => E[rows a] b.1).det ≠ 0 ∧
        (y j : ℤ) ∣ (Matrix.of fun a b : {i // y i ≠ 0 ∧ i ≠ j} => E[rows a] b.1).det := by
  let B : Matrix (Fin E.length) {i // y i ≠ 0 ∧ i ≠ j} ℚ := Matrix.of fun r b => (E[r] b.1 : ℚ)
  have hinj : ∀ w : {i // y i ≠ 0 ∧ i ≠ j} → ℤ,
      (∀ r : Fin E.length, ∑ b, E[r] b.1 * w b = 0) → w = 0 := by
    intro w hw
    let z : ι → ℤ := fun i => if hi : y i ≠ 0 ∧ i ≠ j then w ⟨i, hi⟩ else 0
    have hz : ∀ a ∈ E, ∑ i, a i * z i = 0 := fun a ha => by
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem ha
      refine Eq.trans ?_ (hw ⟨r, hr⟩)
      rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun i => y i ≠ 0 ∧ i ≠ j)
        (Finset.subset_univ _) (fun i _ hi => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp [z, dif_neg hi]),
        Finset.sum_subtype (p := fun i => y i ≠ 0 ∧ i ≠ j) _ (fun i => by simp)]
      exact Finset.sum_congr rfl fun b _ => by simp [z, dif_pos b.2]
    obtain ⟨k, hk⟩ := h.2.2 z hz (fun i hi => dif_neg fun hh => hh.1 hi)
    have hk0 : k = 0 := by simpa [z, hj] using (hk j).symm
    exact funext fun b => by simpa [z, dif_pos b.2, hk0] using hk b.1
  have hcol : LinearIndependent ℚ B.col := by
    refine LinearIndependent.iff_fractionRing ℤ ℚ |>.1 ?_
    rw [Fintype.linearIndependent_iff]
    intro w hw b
    refine congrFun (hinj w fun r => ?_) b
    have e := congrFun hw r
    simp only [Finset.sum_apply, Pi.zero_apply, zsmul_eq_mul] at e
    refine Int.cast_injective (α := ℚ) ?_
    push_cast
    rw [← e]
    exact Finset.sum_congr rfl fun c _ => mul_comm _ _
  obtain ⟨κ, r, hr, hspan, hli⟩ := exists_linearIndependent' ℚ B.row
  have : Fintype κ := Fintype.ofInjective r hr
  have hcard : Fintype.card κ = Fintype.card {i // y i ≠ 0 ∧ i ≠ j} := by
    rw [← finrank_span_eq_card hli, hspan, ← B.rank_eq_finrank_span_row,
      B.rank_eq_finrank_span_cols, finrank_span_eq_card hcol]
  let e : {i // y i ≠ 0 ∧ i ≠ j} ≃ κ := (Fintype.equivOfCardEq hcard).symm
  refine ⟨fun a => r (e a), ?_, ?_⟩
  · have hu : IsUnit
        ((Matrix.of fun a b : {i // y i ≠ 0 ∧ i ≠ j} => E[r (e a)] b.1).map ((↑) : ℤ → ℚ)) :=
      Matrix.linearIndependent_rows_iff_isUnit.1 (hli.comp e e.injective)
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hu
    intro h0
    refine hu ?_
    rw [← Int.cast_det, h0, Int.cast_zero]
  · set A := Matrix.of fun a b : {i // y i ≠ 0 ∧ i ≠ j} => E[r (e a)] b.1 with hA
    have hmul : ∀ a, ∑ b, A a b * (y b.1 : ℤ) = -(E[r (e a)] j * y j) := fun a => by
      refine eq_neg_of_add_eq_zero_left (Eq.trans ?_ (h.2.1 _ (List.getElem_mem (r (e a)).isLt)))
      rw [show (∑ b, A a b * (y b.1 : ℤ)) = ∑ b : {i // y i ≠ 0 ∧ i ≠ j},
          E[r (e a)] b.1 * (y b.1 : ℤ) from rfl,
        ← Finset.sum_subtype (Finset.univ.filter fun i => y i ≠ 0 ∧ i ≠ j) (by simp)
        (fun i => E[r (e a)] i * (y i : ℤ)), Finset.sum_filter,
        ← Finset.sum_ite_eq' Finset.univ j (fun i => E[r (e a)] i * (y i : ℤ)) |>.trans
          (if_pos (Finset.mem_univ j)), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : y i = 0 <;> by_cases hij : i = j <;> simp_all [Fin.getElem_fin]
    have hadj : ∀ b : {i // y i ≠ 0 ∧ i ≠ j},
        A.det * (y b.1 : ℤ) = -(y j * ∑ a, A.adjugate b a * E[r (e a)] j) :=
      fun b => by
        have h2 := congrFun (congrArg
          (fun M : Matrix {i // y i ≠ 0 ∧ i ≠ j} {i // y i ≠ 0 ∧ i ≠ j} ℤ => M *ᵥ fun b =>
              (y b.1 : ℤ))
          A.adjugate_mul) b
        simp only [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
          smul_eq_mul] at h2
        rw [← h2, Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun a _ => by
          rw [show (A *ᵥ fun b => (y b.1 : ℤ)) a = _ from hmul a]; ring
    have hdvd : ∀ i, (y j : ℤ) ∣ A.det * y i := fun i => by
      by_cases hi : y i = 0
      · simp [hi]
      by_cases hij : i = j
      · rw [hij]; exact dvd_mul_left _ _
      exact ⟨-∑ a, A.adjugate ⟨i, hi, hij⟩ a * E[r (e a)] j, by
        rw [hadj ⟨i, hi, hij⟩]; ring⟩
    obtain ⟨c, hc⟩ := exists_sum_mul_eq_one h.gcd_eq_one
    have hdet : A.det = ∑ i, c i * (A.det * y i) := by
      calc A.det = A.det * ∑ i, c i * (y i : ℤ) := by rw [hc, mul_one]
        _ = _ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
    rw [hdet]
    exact Finset.dvd_sum fun i _ => Dvd.dvd.mul_left (hdvd i) _

omit [DecidableEq ι] in
/-- A minor of a system with small coefficients is small. -/
theorem abs_det_minor_le {c : ℕ} (hc : ∀ a ∈ E, ∀ i, |a i| ≤ c) (hc1 : 1 ≤ c) {K : Type*}
    [Fintype K] [DecidableEq K] (rows : K → Fin E.length) (cols : K ↪ ι) :
    |(Matrix.of fun a b : K => E[rows a] (cols b)).det| ≤
      ((Fintype.card ι).factorial * c ^ Fintype.card ι : ℕ) := by
  refine le_trans (Matrix.det_le (abv := (AbsoluteValue.abs : AbsoluteValue ℤ ℤ)) (x := (c : ℤ))
    fun a b => hc _ (List.getElem_mem (rows a).isLt) _) ?_
  rw [nsmul_eq_mul]
  push_cast
  have hK := Fintype.card_le_of_embedding cols
  gcongr
  exact_mod_cast hc1

/-- An extreme solution of a system with small coefficients is small. -/
theorem IsExtremeSolution.apply_le {c : ℕ} (hc : ∀ a ∈ E, ∀ i, |a i| ≤ c) (hc1 : 1 ≤ c)
    {y : ι → ℕ} (h : IsExtremeSolution E y) (j : ι) :
    y j ≤ (Fintype.card ι).factorial * c ^ Fintype.card ι := by
  by_cases hj : y j = 0
  · simp [hj]
  obtain ⟨rows, hne, hdvd⟩ := h.exists_minor hj
  have hle := Int.le_of_dvd (abs_pos.2 hne) ((dvd_abs _ _).2 hdvd)
  exact_mod_cast hle.trans (abs_det_minor_le hc hc1 rows (Function.Embedding.subtype _))

/-- An extreme solution of a system with small coefficients has a certificate with a small
modulus and with rows reduced modulo it. -/
theorem IsExtremeSolution.exists_certificate {c : ℕ} (hc : ∀ a ∈ E, ∀ i, |a i| ≤ c) (hc1 : 1 ≤ c)
    {y : ι → ℕ} (h : IsExtremeSolution E y) {j : ι} (hj : y j ≠ 0) :
    ∃ (p : ℕ) (N : ι → Fin E.length → ℕ), IsRankCertificate E y j p (fun i r => (N i r : ℤ)) ∧
      p ≤ (Fintype.card ι).factorial * c ^ Fintype.card ι + 1 ∧ ∀ i r, N i r < p := by
  obtain ⟨rows, hne, -⟩ := h.exists_minor hj
  set A := Matrix.of fun a b : {i // y i ≠ 0 ∧ i ≠ j} => E[rows a] b.1 with hA
  set p := A.det.natAbs + 1 with hp
  have hdetp : (p : ℤ) ∣ A.det + A.det.sign := by
    refine ⟨A.det.sign, ?_⟩
    rw [hp]
    push_cast
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [Int.sign_eq_neg_one_of_neg hlt, abs_of_neg hlt]; ring
    · rw [Int.sign_eq_one_of_pos hgt, abs_of_pos hgt]; ring
  let N₀ : ι → Fin E.length → ℤ := fun i r =>
    if hi : y i ≠ 0 ∧ i ≠ j then
      ∑ a ∈ Finset.univ.filter (fun a => rows a = r), -A.det.sign * A.adjugate ⟨i, hi⟩ a
    else 0
  refine ⟨p, fun i r => (N₀ i r % p).toNat, ⟨by have := abs_pos.2 hne; omega, hj,
    fun i k hi hij hk hkj => ?_⟩, ?_, fun i r => ?_⟩
  · have h1 : ∑ r, N₀ i r * E[r] k =
        -A.det.sign * (if i = k then A.det else 0) := by
      simp only [N₀, dif_pos (And.intro hi hij), Finset.sum_mul]
      refine Eq.trans ?_ (Eq.trans (Finset.sum_fiberwise Finset.univ rows
        fun a => -A.det.sign * A.adjugate ⟨i, hi, hij⟩ a * E[rows a] k) ?_)
      · exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a ha => by
          obtain rfl := (Finset.mem_filter.1 ha).2
          rfl
      have := congrFun (congrFun A.adjugate_mul ⟨i, hi, hij⟩) ⟨k, hk, hkj⟩
      rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero] at this
      simp only [Subtype.mk.injEq] at this
      rw [← this, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => mul_assoc _ _ _
    have h2 : (p : ℤ) ∣ ∑ r, (((N₀ i r % p).toNat : ℕ) : ℤ) * E[r] k - ∑ r, N₀ i r * E[r] k := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun r _ => ?_
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), ← sub_mul]
      exact Dvd.dvd.mul_right (Int.dvd_emod_sub_self) _
    have h3 : (p : ℤ) ∣ -A.det.sign * (if i = k then A.det else 0) - if i = k then 1 else 0 := by
      split_ifs
      · have hsq : A.det.sign * A.det.sign = 1 := by
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · simp [Int.sign_eq_neg_one_of_neg hlt]
          · simp [Int.sign_eq_one_of_pos hgt]
        exact (Dvd.dvd.mul_left hdetp (-A.det.sign)).trans
          (dvd_of_eq (show -A.det.sign * (A.det + A.det.sign) = -A.det.sign * A.det - 1 by
            linear_combination -hsq))
      · simp
    rw [← h1] at h3
    have := dvd_add h2 h3
    rwa [sub_add_sub_cancel] at this
  · have := abs_det_minor_le hc hc1 rows (Function.Embedding.subtype _)
    rw [← Int.natCast_natAbs] at this
    exact Nat.add_le_add_right (by exact_mod_cast this) 1
  · have := Int.emod_lt_of_pos (N₀ i r) (show (0 : ℤ) < p by omega)
    have := Int.emod_nonneg (N₀ i r) (show (p : ℤ) ≠ 0 by omega)
    show (N₀ i r % p).toNat < p
    omega

end NormalSurfaces
