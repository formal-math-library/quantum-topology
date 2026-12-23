import Canon.Other.Proofs.Lemmas.Analysis.QuadraticGaussSumValue
import Canon.Other.Proofs.Lemmas.NumberTheory.TernaryGaussSum
import Canon.Other.Proofs.Manifold.IntegralForm
import Canon.Other.Proofs.Lemmas.LinearAlgebra.Unimodular.RealForm
import Mathlib.Algebra.Group.AddChar
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Gauss sums of the discriminant forms of an integral symmetric matrix

For a non-singular symmetric integer matrix `A` the function `y ↦ exp (πi y A⁻¹ y / 2)` on the
cokernel of `2A` has sum `√|det 2A| · exp (πi σ / 4)`, `σ` the signature: a congruence over `ℚ`
reduces this to one variable. The same function restricted to the image of `A` gives the sum of
`i ^ (v A v)` over the vectors modulo two, which is thereby the Gauss sum of the form `A⁻¹` on
the cokernel of `A`, with a sign reversed and up to the factor above.

## Main results

* `Canon.sum_discriminantWeight`
* `Canon.sum_parityWeight`
-/

noncomputable section

open Finset Matrix Complex
open scoped ComplexConjugate

namespace Canon

/-! ### Quadratic functions on finite groups -/

section Abstract

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The sum of a quadratic character times the conjugate sum over a subgroup is the order of the
subgroup times the sum over its orthogonal complement. -/
theorem sum_mul_sum_conj_of_quadratic (e : G → ℂ) (he : ∀ x, conj (e x) * e x = 1)
    (hq : ∀ x y z, e (x + y + z) * e x * e y * e z = e (x + y) * e (x + z) * e (y + z))
    (H : AddSubgroup G) [Fintype H] [DecidablePred fun x => ∀ h ∈ H, e (x + h) = e x * e h] :
    (∑ x, e x) * ∑ h : H, conj (e h) =
      Fintype.card H * ∑ x with (∀ h ∈ H, e (x + h) = e x * e h), e x := by
  have he0 : ∀ x, e x ≠ 0 := fun x h => by simpa [h] using he x
  calc (∑ x, e x) * ∑ h : H, conj (e h)
      = ∑ h : H, ∑ x, e (x + h) * conj (e h) := by
        rw [mul_sum]
        refine sum_congr rfl fun h _ => ?_
        rw [sum_mul]
        exact (Equiv.sum_comp (Equiv.addRight (h : G)) fun x => e x * conj (e h)).symm
    _ = ∑ x, ∑ h : H, e (x + h) * conj (e h) := sum_comm
    _ = ∑ x, if (∀ h ∈ H, e (x + h) = e x * e h) then Fintype.card H * e x else 0 := by
        refine sum_congr rfl fun x _ => ?_
        split_ifs with hx
        · rw [sum_congr rfl fun (h : H) _ => by
            rw [hx h h.2, mul_assoc, mul_comm (e h), he, mul_one]]
          simp
        · push Not at hx
          obtain ⟨h₀, hh₀, hne⟩ := hx
          set c := e (x + h₀) / (e x * e h₀) with hc
          have hc1 : c ≠ 1 := fun h => hne
            ((div_eq_one_iff_eq (mul_ne_zero (he0 x) (he0 h₀))).1 h)
          have hshift : ∀ h : G, e (x + (h + h₀)) * conj (e (h + h₀)) =
              c * (e (x + h) * conj (e h)) := by
            intro h
            refine mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (he0 (h + h₀)) (he0 h))
              (mul_ne_zero (he0 x) (he0 h₀))) ?_
            rw [← add_assoc, hc, div_mul_eq_mul_div]
            field_simp [he0 x, he0 h₀]
            linear_combination conj (e (h + h₀)) * e (h + h₀) * hq x h h₀ +
              e (x + h) * e (x + h₀) * e (h + h₀) * (he (h + h₀)) -
              e (x + h) * e (x + h₀) * e (h + h₀) * (he h)
          have hfix : ∑ h : H, e (x + h) * conj (e h) =
              c * ∑ h : H, e (x + h) * conj (e h) := by
            rw [mul_sum]
            calc ∑ h : H, e (x + h) * conj (e h)
                = ∑ h : H, e (x + (h + ⟨h₀, hh₀⟩ : H)) * conj (e ((h + ⟨h₀, hh₀⟩ : H) : G)) :=
                  (Equiv.sum_comp (Equiv.addRight (⟨h₀, hh₀⟩ : H)) _).symm
              _ = _ := sum_congr rfl fun h _ => hshift h
          exact (mul_eq_zero.1 (show (1 - c) * ∑ h : H, e (x + h) * conj (e h) = 0 by
            rw [sub_mul, one_mul, ← hfix, sub_self])).resolve_left (sub_ne_zero.2 hc1.symm)
    _ = _ := by rw [← sum_filter, mul_sum]

omit [Fintype G] in
/-- Summing a function pulled back along a surjection of finite groups. -/
theorem card_mul_sum_comp [Finite G] {Q : Type*} [AddCommGroup Q] [Fintype Q] [Fintype G]
    (f : G →+ Q) (hf : Function.Surjective f) (g : Q → ℂ) :
    (Fintype.card Q : ℂ) * ∑ x, g (f x) = Fintype.card G * ∑ q, g q := by
  classical
  have hfib : ∀ q, (univ.filter fun x => f x = q).card = (univ.filter fun x => f x = 0).card := by
    intro q
    obtain ⟨x₀, rfl⟩ := hf q
    exact card_bij (fun x _ => x - x₀) (by simp [sub_eq_zero]) (by simp)
      (fun y hy => ⟨y + x₀, by simpa using hy, by simp⟩)
  have hG : Fintype.card G = Fintype.card Q * (univ.filter fun x => f x = 0).card := by
    rw [← card_univ (α := G), card_eq_sum_card_fiberwise (f := f) (t := univ) (by simp),
      sum_congr rfl fun q _ => hfib q, sum_const, smul_eq_mul, card_univ]
  rw [← sum_fiberwise univ f fun x => g (f x),
    sum_congr rfl fun q _ => sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2],
    sum_congr rfl fun q _ => sum_const _, hG, mul_sum, mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [hfib, nsmul_eq_mul]
  push_cast
  ring

end Abstract

/-! ### The dual form of an integral matrix -/

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The character `q ↦ exp (πi q)` of the rational numbers. -/
def expPiI : AddChar ℚ ℂ where
  toFun q := cexp (Real.pi * I * q)
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by rw [← Complex.exp_add]; push_cast; ring_nf

theorem expPiI_apply (q : ℚ) : expPiI q = cexp (Real.pi * I * q) := rfl

theorem prod_expPiI {α : Type*} (s : Finset α) (f : α → ℚ) :
    ∏ i ∈ s, expPiI (f i) = expPiI (∑ i ∈ s, f i) := by
  simp only [expPiI_apply, ← Complex.exp_sum, Rat.cast_sum, mul_sum]

theorem expPiI_eq_one_iff {q : ℚ} : expPiI q = 1 ↔ ∃ k : ℤ, q = 2 * k := by
  rw [expPiI_apply, Complex.exp_eq_one_iff]
  refine exists_congr fun k => ⟨fun h => ?_, fun h => by subst h; push_cast; ring⟩
  have h' : (q : ℂ) = ((2 * k : ℚ) : ℂ) := by
    refine mul_left_cancel₀ (mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero) ?_
    push_cast
    linear_combination h
  exact_mod_cast h'

theorem expPiI_two_mul (k : ℤ) : expPiI (2 * k) = 1 := expPiI_eq_one_iff.2 ⟨k, rfl⟩

theorem conj_expPiI (q : ℚ) : conj (expPiI q) = expPiI (-q) := by
  rw [expPiI_apply, expPiI_apply, ← Complex.exp_conj]
  simp

theorem conj_expPiI_mul_self (q : ℚ) : conj (expPiI q) * expPiI q = 1 := by
  rw [conj_expPiI, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]

/-- An integer vector with rational entries. -/
def ratVec (y : n → ℤ) : n → ℚ := fun i => y i

omit [Fintype n] [DecidableEq n] in
theorem ratVec_add (y z : n → ℤ) : ratVec (y + z) = ratVec y + ratVec z := by
  ext i; simp [ratVec]

omit [Fintype n] [DecidableEq n] in
theorem ratVec_mulVec {m : Type*} [Fintype m] (M : Matrix n m ℤ) (z : m → ℤ) :
    ratVec (M *ᵥ z) = M.map (Int.cast : ℤ → ℚ) *ᵥ ratVec z := by
  ext i; simp [ratVec, mulVec, dotProduct]

/-- The form `y, z ↦ y A⁻¹ z` of an integer matrix on integer vectors. -/
def dualPairing (A : Matrix n n ℤ) (y z : n → ℤ) : ℚ :=
  ratVec y ⬝ᵥ (A.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ ratVec z

theorem dualPairing_add_left (A : Matrix n n ℤ) (x y z : n → ℤ) :
    dualPairing A (x + y) z = dualPairing A x z + dualPairing A y z := by
  simp [dualPairing, ratVec_add, add_dotProduct]

theorem dualPairing_add_right (A : Matrix n n ℤ) (x y z : n → ℤ) :
    dualPairing A x (y + z) = dualPairing A x y + dualPairing A x z := by
  simp [dualPairing, ratVec_add, mulVec_add, dotProduct_add]

theorem dualPairing_comm {A : Matrix n n ℤ} (hA : A.IsSymm) (y z : n → ℤ) :
    dualPairing A y z = dualPairing A z y := by
  rw [dualPairing, dualPairing, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm,
    transpose_nonsing_inv, (hA.map (Int.cast : ℤ → ℚ)).eq]

theorem isUnit_det_map {A : Matrix n n ℤ} (h : A.det ≠ 0) :
    IsUnit (A.map (Int.cast : ℤ → ℚ)).det := by
  rw [isUnit_iff_ne_zero, show (A.map (Int.cast : ℤ → ℚ)).det = (A.det : ℚ) from
    (RingHom.map_det (Int.castRingHom ℚ) A).symm]
  exact_mod_cast h

theorem dualPairing_mulVec_right {A : Matrix n n ℤ} (h : A.det ≠ 0) (y z : n → ℤ) :
    dualPairing A y (A *ᵥ z) = ((y ⬝ᵥ z : ℤ) : ℚ) := by
  rw [dualPairing, ratVec_mulVec, mulVec_mulVec, nonsing_inv_mul _ (isUnit_det_map h), one_mulVec]
  simp [ratVec, dotProduct]

omit [Fintype n] [DecidableEq n] in
/-- An integer multiple of an integer vector, with rational entries. -/
theorem ratVec_smul (c : ℤ) (y : n → ℤ) : ratVec (c • y) = (c : ℚ) • ratVec y := by
  ext i; simp [ratVec]

/-- The pairing is linear in integer factors on the left. -/
theorem dualPairing_smul_left (A : Matrix n n ℤ) (c : ℤ) (y z : n → ℤ) :
    dualPairing A (c • y) z = c * dualPairing A y z := by
  rw [dualPairing, dualPairing, ratVec_smul, smul_dotProduct, smul_eq_mul]

/-- The pairing is linear in integer factors on the right. -/
theorem dualPairing_smul_right (A : Matrix n n ℤ) (c : ℤ) (y z : n → ℤ) :
    dualPairing A y (c • z) = c * dualPairing A y z := by
  rw [dualPairing, dualPairing, ratVec_smul, mulVec_smul, dotProduct_smul, smul_eq_mul]

/-- The cokernel of an integer matrix on integer vectors. -/
abbrev MatrixCokernel (A : Matrix n n ℤ) : Type _ := (n → ℤ) ⧸ LinearMap.range A.mulVecLin

theorem injective_mulVecLin {A : Matrix n n ℤ} (h : A.det ≠ 0) :
    Function.Injective A.mulVecLin := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  exact eq_zero_of_mulVec_eq_zero h (by simpa using hv)

/-- The order of the cokernel of a non-singular matrix is the size of its determinant. -/
theorem natCard_matrixCokernel {A : Matrix n n ℤ} (h : A.det ≠ 0) :
    Nat.card (MatrixCokernel A) = A.det.natAbs := by
  rw [← Submodule.natAbs_det_equiv _ (LinearEquiv.ofInjective _ (injective_mulVecLin h))]
  refine congrArg Int.natAbs ?_
  rw [← LinearMap.det_toLin' A]
  exact congrArg LinearMap.det (LinearMap.ext fun x => by simp [Matrix.toLin'_apply])

theorem finite_matrixCokernel {A : Matrix n n ℤ} (h : A.det ≠ 0) : Finite (MatrixCokernel A) :=
  Nat.finite_of_card_ne_zero (by rw [natCard_matrixCokernel h]; exact Int.natAbs_ne_zero.2 h)

omit [DecidableEq n] in
theorem mem_range_mulVecLin {A : Matrix n n ℤ} {y : n → ℤ} :
    y ∈ LinearMap.range A.mulVecLin ↔ ∃ z, A *ᵥ z = y := by simp

theorem det_two_smul_ne_zero {A : Matrix n n ℤ} (h : A.det ≠ 0) : ((2 : ℤ) • A).det ≠ 0 := by
  rw [det_smul]; exact mul_ne_zero (pow_ne_zero _ two_ne_zero) h

/-- `exp (πi y A⁻¹ y / 2)` on the cokernel of `2A`. -/
def discriminantWeight {A : Matrix n n ℤ} (hA : A.IsSymm) (h : A.det ≠ 0) :
    MatrixCokernel ((2 : ℤ) • A) → ℂ :=
  Quotient.lift (fun y => expPiI (dualPairing A y y / 2)) fun y y' hyy' => by
    obtain ⟨z, hz⟩ := mem_range_mulVecLin.1
      ((Submodule.quotientRel_def _).1 hyy')
    obtain rfl : y = y' + A *ᵥ ((2 : ℤ) • z) := by
      rw [mulVec_smul, ← smul_mulVec, hz, add_sub_cancel]
    show expPiI _ = expPiI _
    rw [dualPairing_add_left, dualPairing_add_right, dualPairing_add_right,
      dualPairing_comm hA (A *ᵥ _) y', dualPairing_mulVec_right h, dualPairing_mulVec_right h,
      ← mul_one (expPiI (dualPairing A y' y' / 2))]
    rw [← expPiI_two_mul (y' ⬝ᵥ z + z ⬝ᵥ A *ᵥ z), ← AddChar.map_add_eq_mul]
    congr 1
    rw [dotProduct_smul, dotProduct_smul, mulVec_smul, smul_dotProduct,
      dotProduct_comm (A *ᵥ z) z]
    simp only [smul_eq_mul, Int.cast_mul, Int.cast_add, Int.cast_ofNat]
    ring

theorem discriminantWeight_mk {A : Matrix n n ℤ} (hA : A.IsSymm) (h : A.det ≠ 0) (y : n → ℤ) :
    discriminantWeight hA h (Submodule.Quotient.mk y) = expPiI (dualPairing A y y / 2) := rfl

theorem discriminantWeight_add {A : Matrix n n ℤ} (hA : A.IsSymm) (h : A.det ≠ 0)
    (x y : n → ℤ) :
    discriminantWeight hA h (Submodule.Quotient.mk x + Submodule.Quotient.mk y) =
      discriminantWeight hA h (Submodule.Quotient.mk x) *
        discriminantWeight hA h (Submodule.Quotient.mk y) * expPiI (dualPairing A x y) := by
  rw [← Submodule.Quotient.mk_add, discriminantWeight_mk, discriminantWeight_mk,
    discriminantWeight_mk, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 1
  rw [dualPairing_add_left, dualPairing_add_right, dualPairing_add_right, dualPairing_comm hA y x]
  ring

theorem conj_discriminantWeight_mul {A : Matrix n n ℤ} (hA : A.IsSymm) (h : A.det ≠ 0)
    (x : MatrixCokernel ((2 : ℤ) • A)) :
    conj (discriminantWeight hA h x) * discriminantWeight hA h x = 1 := by
  induction x using Submodule.Quotient.induction_on with | H y => exact conj_expPiI_mul_self _

theorem discriminantWeight_quadratic {A : Matrix n n ℤ} (hA : A.IsSymm) (h : A.det ≠ 0)
    (x y z : MatrixCokernel ((2 : ℤ) • A)) :
    discriminantWeight hA h (x + y + z) * discriminantWeight hA h x * discriminantWeight hA h y *
        discriminantWeight hA h z =
      discriminantWeight hA h (x + y) * discriminantWeight hA h (x + z) *
        discriminantWeight hA h (y + z) := by
  induction x using Submodule.Quotient.induction_on with | H x => ?_
  induction y using Submodule.Quotient.induction_on with | H y => ?_
  induction z using Submodule.Quotient.induction_on with | H z => ?_
  rw [← Submodule.Quotient.mk_add, discriminantWeight_add, Submodule.Quotient.mk_add,
    discriminantWeight_add, discriminantWeight_add, discriminantWeight_add,
    dualPairing_add_left, AddChar.map_add_eq_mul]
  ring

/-! ### The value of the sum -/

/-- The one variable sum with a multiplier of either sign. -/
theorem sum_expPiI_sq_div (d : ℤ) (hd : d ≠ 0) :
    ∑ k ∈ range (2 * d.natAbs), expPiI ((k : ℚ) ^ 2 / (2 * d)) =
      (Real.sqrt (2 * d.natAbs) : ℂ) * cexp (Real.pi * I / 4 * d.sign) := by
  obtain hd | hd := hd.lt_or_gt
  · have hab : (d : ℚ) = -(d.natAbs : ℚ) := by
      rw [Nat.cast_natAbs, Int.cast_abs, abs_of_neg (by exact_mod_cast hd), neg_neg]
    have hv := congrArg conj (sum_range_exp_sq_div d.natAbs (by omega))
    rw [map_mul, conj_ofReal, map_sum, ← Complex.exp_conj] at hv
    rw [Int.sign_eq_neg_one_of_neg hd]
    convert hv using 2 with k
    · rw [expPiI_apply, ← Complex.exp_conj, hab]
      congr 1
      generalize d.natAbs = m
      simp [div_neg, Complex.conj_ofNat]
      ring
    · congr 1
      simp [Complex.conj_ofNat]
      ring
  · have hab : (d : ℚ) = (d.natAbs : ℚ) := by
      rw [Nat.cast_natAbs, Int.cast_abs, abs_of_pos (by exact_mod_cast hd)]
    have hv := sum_range_exp_sq_div d.natAbs (by omega)
    rw [Int.sign_eq_one_of_pos hd]
    convert hv using 2 with k
    · rw [expPiI_apply, hab]
      congr 1
      push_cast
      ring
    · simp

/-- The value of the sum for a diagonal matrix. -/
theorem sum_discriminantWeight_diagonal {d : n → ℤ} (h : (diagonal d).det ≠ 0)
    [Fintype (MatrixCokernel ((2 : ℤ) • diagonal d))] :
    ∑ x, discriminantWeight (isSymm_diagonal d) h x =
      ∏ i, ((Real.sqrt (2 * (d i).natAbs) : ℂ) * cexp (Real.pi * I / 4 * (d i).sign)) := by
  have hd : ∀ i, d i ≠ 0 := fun i hi => h (by rw [det_diagonal]; exact prod_eq_zero (mem_univ i) hi)
  let r : (∀ i, Fin (2 * (d i).natAbs)) → MatrixCokernel ((2 : ℤ) • diagonal d) :=
    fun k => Submodule.Quotient.mk fun i => ((k i : ℕ) : ℤ)
  have hinj : Function.Injective r := by
    intro k k' hk
    obtain ⟨z, hz⟩ := mem_range_mulVecLin.1 ((Submodule.Quotient.eq _).1 hk)
    funext i
    have hi : 2 * d i * z i = (k i : ℤ) - (k' i : ℤ) := by
      have h := congrFun hz i
      rw [smul_mulVec, Pi.smul_apply, mulVec_diagonal, smul_eq_mul, Pi.sub_apply, ← mul_assoc] at h
      exact h
    refine Fin.ext ?_
    have hdvd : (((2 * (d i).natAbs : ℕ)) : ℤ) ∣ (k i : ℤ) - (k' i : ℤ) := by
      rw [← hi]; push_cast; exact dvd_mul_of_dvd_left (mul_dvd_mul_left 2 (abs_dvd_self _)) _
    have h0 := Int.eq_zero_of_abs_lt_dvd hdvd (by
      have h1 := (k i).isLt
      have h2 := (k' i).isLt
      rw [abs_lt]; omega)
    omega
  have hcard : Fintype.card (MatrixCokernel ((2 : ℤ) • diagonal d)) =
      Fintype.card (∀ i, Fin (2 * (d i).natAbs)) := by
    rw [← Nat.card_eq_fintype_card, natCard_matrixCokernel (det_two_smul_ne_zero h), det_smul,
      det_diagonal, Fintype.card_pi, Int.natAbs_mul, Int.natAbs_pow,
      ← Int.natAbsHom_apply (∏ i, d i), map_prod]
    simp [prod_mul_distrib]
  have hbij : Function.Bijective r :=
    (Fintype.bijective_iff_injective_and_card r).2 ⟨hinj, hcard.symm⟩
  rw [← hbij.sum_comp]
  have hterm : ∀ k : ∀ i, Fin (2 * (d i).natAbs), discriminantWeight (isSymm_diagonal d) h (r k) =
      ∏ i, expPiI (((k i : ℕ) : ℚ) ^ 2 / (2 * d i)) := by
    intro k
    have hinv : ((diagonal d).map (Int.cast : ℤ → ℚ))⁻¹ = diagonal fun i => (d i : ℚ)⁻¹ := by
      refine inv_eq_right_inv ?_
      rw [diagonal_map (Int.cast_zero (R := ℚ)), diagonal_mul_diagonal, ← diagonal_one]
      exact congrArg diagonal (funext fun i => mul_inv_cancel₀ (Int.cast_ne_zero.2 (hd i)))
    rw [discriminantWeight_mk, prod_expPiI, dualPairing, hinv, dotProduct, sum_div]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    simp [ratVec, mulVec_diagonal]
    field_simp
  rw [sum_congr rfl fun k _ => hterm k, ← Fintype.prod_sum
    fun i (t : Fin (2 * (d i).natAbs)) => expPiI (((t : ℕ) : ℚ) ^ 2 / (2 * d i))]
  refine prod_congr rfl fun i _ => ?_
  rw [← sum_expPiI_sq_div _ (hd i), Finset.sum_range]

/-- A congruence multiplies the sum by the size of its determinant. -/
theorem sum_discriminantWeight_congr {A W D : Matrix n n ℤ} (hA : A.IsSymm) (h : A.det ≠ 0)
    (hW : W.det ≠ 0) (hD : D.IsSymm) (hD0 : D.det ≠ 0) (hWD : Wᵀ * A * W = D)
    [Fintype (MatrixCokernel ((2 : ℤ) • A))] [Fintype (MatrixCokernel ((2 : ℤ) • D))] :
    ∑ x, discriminantWeight hD hD0 x = (W.det.natAbs : ℂ) * ∑ x, discriminantWeight hA h x := by
  classical
  have : Finite (MatrixCokernel (((2 : ℤ) • A) * W)) :=
    finite_matrixCokernel (by rw [det_mul]; exact mul_ne_zero (det_two_smul_ne_zero h) hW)
  have : Fintype (MatrixCokernel (((2 : ℤ) • A) * W)) := Fintype.ofFinite _
  set e := discriminantWeight hD hD0
  let H : AddSubgroup (MatrixCokernel ((2 : ℤ) • D)) :=
    (((LinearMap.range ((2 : ℤ) • D).mulVecLin).mkQ.comp
      (Wᵀ * ((2 : ℤ) • A)).mulVecLin).toAddMonoidHom).range
  have hcast : D.map (Int.cast : ℤ → ℚ) =
      (W.map Int.cast)ᵀ * A.map Int.cast * W.map Int.cast := by
    rw [← hWD]
    rw [map_intCast_mul, map_intCast_mul, Matrix.transpose_map]
  have hDinv : (D.map (Int.cast : ℤ → ℚ))⁻¹ * (W.map Int.cast)ᵀ =
      (W.map Int.cast)⁻¹ * (A.map Int.cast)⁻¹ := by
    rw [hcast, Matrix.mul_inv_rev, Matrix.mul_inv_rev, mul_assoc, mul_assoc, nonsing_inv_mul _
      (by rw [det_transpose]; exact isUnit_det_map hW), mul_one]
  have hpair : ∀ x w, dualPairing D x (Wᵀ *ᵥ w) =
      ratVec x ⬝ᵥ (W.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ ((A.map Int.cast)⁻¹ *ᵥ ratVec w) := by
    intro x w
    rw [dualPairing, ratVec_mulVec, Matrix.transpose_map, mulVec_mulVec, hDinv, ← mulVec_mulVec]
  -- the pairing with the subgroup
  have hH : ∀ (x z : n → ℤ), dualPairing D x ((Wᵀ * ((2 : ℤ) • A)) *ᵥ z) =
      2 * (ratVec x ⬝ᵥ (W.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ ratVec z) := by
    intro x z
    rw [← mulVec_mulVec, hpair, smul_mulVec, ← mulVec_smul, ratVec_mulVec,
      mulVec_mulVec _ _ (A.map _), nonsing_inv_mul _ (isUnit_det_map h), one_mulVec,
      show ratVec ((2 : ℤ) • z) = (2 : ℚ) • ratVec z by
        ext i; simp [ratVec], mulVec_smul, dotProduct_smul, smul_eq_mul]
  have hmap : ∀ y w, dualPairing D (Wᵀ *ᵥ y) (Wᵀ *ᵥ w) = dualPairing A y w := by
    intro y w
    rw [hpair, dualPairing, ratVec_mulVec, Matrix.transpose_map, mulVec_transpose,
      ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
      mul_nonsing_inv _ (isUnit_det_map hW), one_mul]
  have heH : ∀ x ∈ H, e x = 1 := by
    rintro _ ⟨z, rfl⟩
    have hz : dualPairing D ((Wᵀ * ((2 : ℤ) • A)) *ᵥ z) ((Wᵀ * ((2 : ℤ) • A)) *ᵥ z) / 2 =
        2 * ((z ⬝ᵥ A *ᵥ z : ℤ) : ℚ) := by
      rw [← mulVec_mulVec, hmap, smul_mulVec, ← mulVec_smul, dualPairing_mulVec_right h,
        mulVec_smul, smul_dotProduct, dotProduct_smul, dotProduct_comm (A *ᵥ z)]
      simp only [smul_eq_mul, Int.cast_mul, Int.cast_ofNat]
      ring
    exact (congrArg expPiI hz).trans (expPiI_two_mul _)
  have eAdd : ∀ x y : n → ℤ, e (Submodule.Quotient.mk x + Submodule.Quotient.mk y) =
      e (Submodule.Quotient.mk x) * e (Submodule.Quotient.mk y) * expPiI (dualPairing D x y) :=
    discriminantWeight_add hD hD0
  -- the complement is the image of `Wᵀ`
  let φ : MatrixCokernel (((2 : ℤ) • A) * W) →ₗ[ℤ] MatrixCokernel ((2 : ℤ) • D) :=
    Submodule.mapQ _ _ Wᵀ.mulVecLin (by
      rintro _ ⟨z, rfl⟩
      refine mem_range_mulVecLin.2 ⟨z, ?_⟩
      simp only [mulVecLin_apply, mulVec_mulVec, ← hWD, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_assoc])
  have hφ : ∀ y, φ (Submodule.Quotient.mk y) = Submodule.Quotient.mk (Wᵀ *ᵥ y) := fun y => rfl
  have hφinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    induction x using Submodule.Quotient.induction_on with | H y => ?_
    rw [hφ, Submodule.Quotient.mk_eq_zero] at hx
    obtain ⟨z, hz⟩ := mem_range_mulVecLin.1 hx
    refine (Submodule.Quotient.mk_eq_zero _).2 (mem_range_mulVecLin.2 ⟨z, ?_⟩)
    have hWt : Wᵀ.det ≠ 0 := by rwa [det_transpose]
    refine injective_mulVecLin hWt ?_
    simp only [mulVecLin_apply, mulVec_mulVec]
    rw [← hz, ← hWD, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  have hperp : ∀ x, (∀ h ∈ H, e (x + h) = e x * e h) ↔ x ∈ univ.image φ := by
    intro x
    induction x using Submodule.Quotient.induction_on with | H x => ?_
    have hne : ∀ v, e (Submodule.Quotient.mk v) ≠ 0 := fun v h0 => by
      simpa [e, h0] using conj_discriminantWeight_mul hD hD0 (Submodule.Quotient.mk v)
    constructor
    · intro hx
      have hint : ∀ i, ∃ k : ℤ, (ratVec x ᵥ* (W.map (Int.cast : ℤ → ℚ))⁻¹) i = k := by
        intro i
        have hi : e (Submodule.Quotient.mk x +
            Submodule.Quotient.mk ((Wᵀ * ((2 : ℤ) • A)) *ᵥ Pi.single i 1)) = _ :=
          hx _ ⟨Pi.single i 1, rfl⟩
        rw [eAdd] at hi
        obtain ⟨k, hk⟩ := expPiI_eq_one_iff.1
          (mul_left_cancel₀ (mul_ne_zero (hne _) (hne _)) (hi.trans (mul_one _).symm))
        rw [hH, show ratVec (Pi.single i (1 : ℤ)) = Pi.single i (1 : ℚ) from
          funext fun j => by by_cases hji : j = i <;> simp [ratVec, hji],
          dotProduct_mulVec, dotProduct_single_one] at hk
        exact ⟨k, mul_left_cancel₀ two_ne_zero hk⟩
      choose y hy using hint
      refine mem_image.2 ⟨Submodule.Quotient.mk y, mem_univ _, ?_⟩
      rw [hφ]
      congr 1
      have hyx : (W.map (Int.cast : ℤ → ℚ))ᵀ *ᵥ ratVec y = ratVec x := by
        rw [show ratVec y = ratVec x ᵥ* (W.map (Int.cast : ℤ → ℚ))⁻¹ from
            funext fun i => (hy i).symm,
          mulVec_transpose, vecMul_vecMul, nonsing_inv_mul _ (isUnit_det_map hW), vecMul_one]
      rw [← Matrix.transpose_map, ← ratVec_mulVec] at hyx
      exact funext fun i => by simpa [ratVec] using congrFun hyx i
    · intro hx
      obtain ⟨x', -, hx'⟩ := mem_image.1 hx
      induction x' using Submodule.Quotient.induction_on with | H y => ?_
      rw [← hx', hφ]
      rintro _ ⟨z, rfl⟩
      show e (Submodule.Quotient.mk (Wᵀ *ᵥ y) +
        Submodule.Quotient.mk ((Wᵀ * ((2 : ℤ) • A)) *ᵥ z)) = _
      rw [eAdd,
        show expPiI (dualPairing D (Wᵀ *ᵥ y) ((Wᵀ * ((2 : ℤ) • A)) *ᵥ z)) = 1 by
          rw [← mulVec_mulVec, hmap, smul_mulVec, ← mulVec_smul, dualPairing_mulVec_right h,
            dotProduct_smul, smul_eq_mul, Int.cast_mul, Int.cast_ofNat]
          exact expPiI_two_mul _,
        mul_one]
      rfl
  have : Fintype H := Fintype.ofFinite _
  have hmain := sum_mul_sum_conj_of_quadratic e (conj_discriminantWeight_mul hD hD0)
    (discriminantWeight_quadratic hD hD0) H
  rw [sum_congr rfl fun (x : H) _ => by rw [heH x x.2, map_one]] at hmain
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at hmain
  rw [mul_comm] at hmain
  rw [mul_left_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero) hmain,
    show (univ.filter fun x => ∀ h ∈ H, e (x + h) = e x * e h) = univ.image φ by
      ext x; simp only [mem_filter, mem_univ, true_and, hperp],
    sum_image hφinj.injOn]
  -- back to the cokernel of `2A`
  let π : MatrixCokernel (((2 : ℤ) • A) * W) →ₗ[ℤ] MatrixCokernel ((2 : ℤ) • A) :=
    Submodule.mapQ _ _ LinearMap.id (by
      rintro _ ⟨z, rfl⟩
      exact mem_range_mulVecLin.2 ⟨W *ᵥ z, by
        rw [mulVecLin_apply, mulVec_mulVec]⟩)
  have hπ : Function.Surjective π.toAddMonoidHom := fun x => by
    induction x using Submodule.Quotient.induction_on with
    | H y => exact ⟨Submodule.Quotient.mk y, rfl⟩
  have hval : ∀ x, e (φ x) = discriminantWeight hA h (π x) := fun x => by
    induction x using Submodule.Quotient.induction_on with | H y => ?_
    exact congrArg (fun q => expPiI (q / 2)) (hmap y y)
  rw [sum_congr rfl fun x _ => hval x]
  have hsum := card_mul_sum_comp π.toAddMonoidHom hπ (discriminantWeight hA h)
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    natCard_matrixCokernel (det_two_smul_ne_zero h), natCard_matrixCokernel
      (by rw [det_mul]; exact mul_ne_zero (det_two_smul_ne_zero h) hW),
    det_mul, Int.natAbs_mul, Nat.cast_mul, mul_assoc] at hsum
  exact mul_left_cancel₀
    (Nat.cast_ne_zero.2 (Int.natAbs_ne_zero.2 (det_two_smul_ne_zero h))) hsum

omit [DecidableEq n] in
/-- A rational matrix has an integral multiple. -/
theorem exists_intCast_eq_smul (P : Matrix n n ℚ) :
    ∃ (c : ℤ) (W : Matrix n n ℤ), c ≠ 0 ∧ W.map (Int.cast : ℤ → ℚ) = (c : ℚ) • P := by
  have key : ∀ i j, ∃ k : ℤ, (k : ℚ) = ((∏ x : n × n, (P x.1 x.2).den : ℕ) : ℚ) * P i j := by
    intro i j
    obtain ⟨l, hl⟩ := dvd_prod_of_mem (fun x : n × n => (P x.1 x.2).den) (mem_univ (i, j))
    refine ⟨(P i j).num * l, ?_⟩
    rw [hl]
    push_cast
    rw [mul_comm ((P i j).den : ℚ), mul_assoc, mul_comm ((P i j).den : ℚ), Rat.mul_den_eq_num]
    ring
  choose k hk using key
  refine ⟨(∏ x : n × n, (P x.1 x.2).den : ℕ), Matrix.of k, ?_, ?_⟩
  · exact_mod_cast prod_ne_zero_iff.2 fun (x : n × n) _ => (P x.1 x.2).den_ne_zero
  · ext i j
    simpa using hk i j

/-- The sum of `exp (πi y A⁻¹ y / 2)` over the cokernel of `2A`. -/
theorem sum_discriminantWeight {A : Matrix n n ℤ} (hA : A.IsSymm) (h : A.det ≠ 0)
    [Fintype (MatrixCokernel ((2 : ℤ) • A))] :
    ∑ x, discriminantWeight hA h x =
      (Real.sqrt (((2 : ℤ) • A).det.natAbs : ℕ) : ℂ) *
        cexp (Real.pi * I / 4 * IntegralForm.signature A) := by
  classical
  obtain ⟨P, d', hP, hd'⟩ :=
    exists_congr_diagonal (show (2 : ℚ) ≠ 0 by norm_num) (hA.map (Int.cast : ℤ → ℚ))
  obtain ⟨c, W, hc, hW⟩ := exists_intCast_eq_smul P
  set D := Wᵀ * A * W with hDdef
  have hDdiag : D = diagonal fun i => D i i := by
    ext i j
    by_cases hij : i = j
    · simp [hij]
    · have hmap : D.map (Int.cast : ℤ → ℚ) = ((c : ℚ) * c) • diagonal d' := by
        rw [hDdef, map_intCast_mul, map_intCast_mul, Matrix.transpose_map, hW,
          transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hd']
      have hij' := congrFun (congrFun hmap i) j
      simp [hij] at hij'
      simp [hij, hij']
  have hWdet : W.det ≠ 0 := by
    have h1 : (W.det : ℚ) = (c : ℚ) ^ Fintype.card n * P.det := by
      rw [← det_smul, ← hW]; exact RingHom.map_det (Int.castRingHom ℚ) W
    exact_mod_cast fun h2 : (W.det : ℚ) = 0 =>
      mul_ne_zero (pow_ne_zero _ (Int.cast_ne_zero.2 hc)) hP (h1.symm.trans h2)
  generalize hd : (fun i => D i i) = d at hDdiag
  have hdet : (diagonal d).det = W.det * A.det * W.det := by
    rw [← hDdiag, hDdef, det_mul, det_mul, det_transpose]
  have hd0 : (diagonal d).det ≠ 0 := by rw [hdet]; exact mul_ne_zero (mul_ne_zero hWdet h) hWdet
  have := finite_matrixCokernel (det_two_smul_ne_zero hd0)
  have : Fintype (MatrixCokernel ((2 : ℤ) • diagonal d)) := Fintype.ofFinite _
  have hkey := sum_discriminantWeight_congr hA h hWdet (isSymm_diagonal d) hd0
    (hDdef.symm.trans hDdiag)
  rw [sum_discriminantWeight_diagonal hd0, prod_mul_distrib, ← Complex.exp_sum,
    ← ofReal_prod] at hkey
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 (Int.natAbs_ne_zero.2 hWdet)) (hkey.symm.trans ?_)
  rw [← mul_assoc]
  congr 1
  · rw [← ofReal_natCast, ← ofReal_mul, ofReal_inj]
    rw [← Real.sqrt_sq (Nat.cast_nonneg (α := ℝ) W.det.natAbs), ← Real.sqrt_mul (by positivity),
      ← Real.sqrt_prod _ (fun i _ => by positivity)]
    congr 1
    have habs : (∏ i, 2 * (d i).natAbs : ℕ) = W.det.natAbs ^ 2 * ((2 : ℤ) • A).det.natAbs := by
      rw [det_smul, prod_mul_distrib, prod_const, card_univ, Int.natAbs_mul, Int.natAbs_pow]
      have := congrArg Int.natAbsHom ((det_diagonal (d := d)).symm.trans hdet)
      simp only [map_prod, map_mul, Int.natAbsHom_apply] at this
      rw [this]
      norm_num
      ring
    exact_mod_cast habs
  · congr 1
    rw [← mul_sum]
    congr 1
    have hsig : IntegralForm.signature A = ∑ i, (d i).sign := by
      have hu : IsUnit (W.map (Int.cast : ℤ → ℝ)).det := by
        rw [isUnit_iff_ne_zero, show (W.map (Int.cast : ℤ → ℝ)).det = (W.det : ℝ) from
          (RingHom.map_det (Int.castRingHom ℝ) W).symm]
        exact_mod_cast hWdet
      let T : (n → ℝ) ≃ₗ[ℝ] (n → ℝ) := (W.map (Int.cast : ℤ → ℝ)).toLinearEquiv'
        ((W.map (Int.cast : ℤ → ℝ)).invertibleOfIsUnitDet hu)
      have hcong : (W.map (Int.cast : ℤ → ℝ))ᵀ * A.map Int.cast * W.map Int.cast =
          diagonal fun i => (d i : ℝ) := by
        rw [← Matrix.transpose_map, ← map_intCast_mul, ← map_intCast_mul, ← hDdef,
          hDdiag, diagonal_map (Int.cast_zero (R := ℝ))]
      have heq : QuadraticMap.Equivalent
          (QuadraticMap.weightedSumSquares ℝ fun i => (d i : ℝ)) (IntegralForm.realForm A) := by
        refine ⟨⟨T, fun z => ?_⟩⟩
        rw [LinearEquiv.toFun_eq_coe, QuadraticMap.weightedSumSquares_apply]
        simp only [smul_eq_mul]
        rw [← dotProduct_mulVec_of_congr hcong z]
        simp [Matrix.toLinearEquiv', mulVec_mulVec, IntegralForm.realForm, Matrix.toQuadraticForm',
          LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toLinearMap₂'_apply', T]
      rw [IntegralForm.signature, ← heq.sigPos_eq, ← heq.sigNeg_eq,
        QuadraticForm.sigPos_weightedSumSquares, QuadraticForm.sigNeg_weightedSumSquares,
        Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card', Finset.card_eq_sum_ones,
        Finset.card_eq_sum_ones]
      simp only [Set.toFinset_ofPred, Int.cast_pos, Int.cast_lt_zero, Nat.cast_sum, sum_filter,
        ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      rcases lt_trichotomy (d i) 0 with hi | hi | hi
      · simp [hi, hi.not_gt, Int.sign_eq_neg_one_of_neg hi]
      · simp [hi]
      · simp [hi, hi.not_gt, Int.sign_eq_one_of_pos hi]
    rw [hsig]
    push_cast
    rfl

/-! ### The sum over vectors modulo two -/

/-- `exp (2πi y A⁻¹ y)` on the cokernel of `A`. -/
def linkingWeight {A : Matrix n n ℤ} (hA : A.IsSymm) (h : A.det ≠ 0) : MatrixCokernel A → ℂ :=
  Quotient.lift (fun y => expPiI (2 * dualPairing A y y)) fun y y' hyy' => by
    obtain ⟨z, hz⟩ := mem_range_mulVecLin.1 ((Submodule.quotientRel_def _).1 hyy')
    obtain rfl : y = y' + A *ᵥ z := by rw [hz, add_sub_cancel]
    show expPiI _ = expPiI _
    rw [dualPairing_add_left, dualPairing_add_right, dualPairing_add_right,
      dualPairing_comm hA (A *ᵥ _) y', dualPairing_mulVec_right h, dualPairing_mulVec_right h,
      ← mul_one (expPiI (2 * dualPairing A y' y')),
      ← expPiI_two_mul (2 * (y' ⬝ᵥ z) + z ⬝ᵥ A *ᵥ z), ← AddChar.map_add_eq_mul,
      dotProduct_comm (A *ᵥ z) z]
    congr 1
    push_cast
    ring

theorem linkingWeight_mk {A : Matrix n n ℤ} (hA : A.IsSymm) (h : A.det ≠ 0) (y : n → ℤ) :
    linkingWeight hA h (Submodule.Quotient.mk y) = expPiI (2 * dualPairing A y y) := rfl

/-- The vector of integers of a vector modulo two. -/
def parityVec (v : n → Fin 2) : n → ℤ := fun i => ((v i : ℕ) : ℤ)

/-- The reduction of an integer vector modulo two. -/
def parityRed (z : n → ℤ) : n → Fin 2 := fun i => if Even (z i) then 0 else 1

omit [Fintype n] [DecidableEq n] in
theorem parityRed_parityVec (v : n → Fin 2) : parityRed (parityVec v) = v := by
  funext i
  simp only [parityRed, parityVec]
  rcases Fin.exists_fin_two.1 ⟨v i, rfl⟩ with h | h <;> simp [h]

omit [Fintype n] [DecidableEq n] in
theorem exists_eq_parityVec_add (z : n → ℤ) :
    ∃ w, z = parityVec (parityRed z) + (2 : ℤ) • w := by
  refine ⟨fun i => (z i - (parityVec (parityRed z) i)) / 2, funext fun i => ?_⟩
  simp only [parityRed, parityVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs with hi
  · simp [Int.mul_ediv_cancel' hi.two_dvd]
  · obtain ⟨k, hk⟩ := Int.not_even_iff_odd.1 hi
    simp [hk]
    ring

omit [Fintype n] [DecidableEq n] in
theorem parityRed_add_two_smul (z w : n → ℤ) : parityRed (z + (2 : ℤ) • w) = parityRed z := by
  funext i
  simp [parityRed, Int.even_add]

/-- `i` to the power `z A z`. -/
def parityWeight (A : Matrix n n ℤ) (z : n → ℤ) : ℂ := I ^ (z ⬝ᵥ A *ᵥ z)

omit [DecidableEq n] in
theorem parityWeight_eq_expPiI (A : Matrix n n ℤ) (z : n → ℤ) :
    parityWeight A z = expPiI (((z ⬝ᵥ A *ᵥ z : ℤ) : ℚ) / 2) := by
  have hI : I = cexp (Real.pi * I / 2) := by
    rw [show (Real.pi : ℂ) * I / 2 = (Real.pi / 2 : ℂ) * I by ring, Complex.exp_pi_div_two_mul_I]
  rw [parityWeight, expPiI_apply]
  conv_lhs => rw [hI, ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

omit [DecidableEq n] in
theorem parityWeight_add_two_smul {A : Matrix n n ℤ} (hA : A.IsSymm) (z w : n → ℤ) :
    parityWeight A (z + (2 : ℤ) • w) = parityWeight A z := by
  have hzw : w ⬝ᵥ A *ᵥ z = z ⬝ᵥ A *ᵥ w := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hA.eq, dotProduct_comm]
  have h4 : (z + (2 : ℤ) • w) ⬝ᵥ A *ᵥ (z + (2 : ℤ) • w) =
      z ⬝ᵥ A *ᵥ z + 4 * (z ⬝ᵥ A *ᵥ w + w ⬝ᵥ A *ᵥ w) := by
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hzw]
    ring
  rw [parityWeight, parityWeight, h4, zpow_add₀ I_ne_zero, _root_.zpow_mul,
    show (4 : ℤ) = (4 : ℕ) from rfl, zpow_natCast, I_pow_four, _root_.one_zpow, mul_one]

/-- The sum of `i ^ (v A v)` over the vectors modulo two is `(√2)ⁿ exp (πi σ / 4) / √|det A|`
times the conjugate of the sum of `exp (2πi y A⁻¹ y)` over the cokernel. -/
theorem sum_parityWeight {A : Matrix n n ℤ} (hA : A.IsSymm) (h : A.det ≠ 0)
    [Fintype (MatrixCokernel A)] :
    ∑ v : n → Fin 2, parityWeight A (parityVec v) =
      (Real.sqrt 2 : ℂ) ^ Fintype.card n * cexp (Real.pi * I / 4 * IntegralForm.signature A) *
        (Real.sqrt (A.det.natAbs : ℕ) : ℂ)⁻¹ * conj (∑ y, linkingWeight hA h y) := by
  classical
  have := finite_matrixCokernel (det_two_smul_ne_zero h)
  have : Fintype (MatrixCokernel ((2 : ℤ) • A)) := Fintype.ofFinite _
  set e := discriminantWeight hA h
  let κ : MatrixCokernel A →ₗ[ℤ] MatrixCokernel ((2 : ℤ) • A) :=
    Submodule.mapQ _ _ ((2 : ℤ) • LinearMap.id) (by
      rintro _ ⟨z, rfl⟩
      exact mem_range_mulVecLin.2 ⟨z, by rw [smul_mulVec]; rfl⟩)
  have hκ : Function.Injective κ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    induction x using Submodule.Quotient.induction_on with | H y => ?_
    obtain ⟨z, hz⟩ := mem_range_mulVecLin.1 ((Submodule.Quotient.mk_eq_zero _).1 hx)
    refine (Submodule.Quotient.mk_eq_zero _).2 (mem_range_mulVecLin.2 ⟨z, ?_⟩)
    exact smul_right_injective (n → ℤ) (two_ne_zero (α := ℤ)) ((smul_mulVec _ _ _).symm.trans hz)
  let K := κ.toAddMonoidHom.range
  let ψ : (n → Fin 2) → MatrixCokernel ((2 : ℤ) • A) :=
    fun v => Submodule.Quotient.mk (A *ᵥ parityVec v)
  have hψinj : Function.Injective ψ := by
    intro v v' hv
    obtain ⟨z, hz⟩ := mem_range_mulVecLin.1 ((Submodule.Quotient.eq _).1 hv)
    have hvz : parityVec v = parityVec v' + (2 : ℤ) • z := by
      refine injective_mulVecLin h ?_
      simp only [mulVecLin_apply, mulVec_add, mulVec_smul, ← smul_mulVec, hz, add_sub_cancel]
    rw [← parityRed_parityVec v, hvz, parityRed_add_two_smul, parityRed_parityVec]
  have hne : ∀ v, e (Submodule.Quotient.mk v) ≠ 0 := fun v h0 => by
    simpa [e, h0] using conj_discriminantWeight_mul hA h (Submodule.Quotient.mk v)
  have eAdd : ∀ x y : n → ℤ, e (Submodule.Quotient.mk x + Submodule.Quotient.mk y) =
      e (Submodule.Quotient.mk x) * e (Submodule.Quotient.mk y) * expPiI (dualPairing A x y) :=
    discriminantWeight_add hA h
  have hperp : ∀ x, (∀ k ∈ K, e (x + k) = e x * e k) ↔ x ∈ univ.image ψ := by
    intro x
    induction x using Submodule.Quotient.induction_on with | H x => ?_
    constructor
    · intro hx
      have hint : ∀ i, ∃ k : ℤ, ((A.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ ratVec x) i = k := by
        intro i
        have hi : e (Submodule.Quotient.mk x +
            Submodule.Quotient.mk ((2 : ℤ) • Pi.single i 1)) = _ :=
          hx _ ⟨Submodule.Quotient.mk (Pi.single i 1), rfl⟩
        rw [eAdd] at hi
        obtain ⟨k, hk⟩ := expPiI_eq_one_iff.1
          (mul_left_cancel₀ (mul_ne_zero (hne _) (hne _)) (hi.trans (mul_one _).symm))
        rw [dualPairing_comm hA, dualPairing, show ratVec ((2 : ℤ) • Pi.single i (1 : ℤ)) =
            (2 : ℚ) • Pi.single i (1 : ℚ) from
          funext fun j => by by_cases hji : j = i <;> simp [ratVec, hji],
          smul_dotProduct, single_one_dotProduct, smul_eq_mul] at hk
        exact ⟨k, mul_left_cancel₀ two_ne_zero hk⟩
      choose z hz using hint
      have hzx : A *ᵥ z = x := by
        have hq : A.map (Int.cast : ℤ → ℚ) *ᵥ ratVec z = ratVec x := by
          rw [show ratVec z = (A.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ ratVec x from
              funext fun i => (hz i).symm,
            mulVec_mulVec, mul_nonsing_inv _ (isUnit_det_map h), one_mulVec]
        rw [← ratVec_mulVec] at hq
        exact funext fun i => by simpa [ratVec] using congrFun hq i
      obtain ⟨w, hw⟩ := exists_eq_parityVec_add z
      refine mem_image.2 ⟨parityRed z, mem_univ _,
        (Submodule.Quotient.eq _).2 (mem_range_mulVecLin.2 ⟨-w, ?_⟩)⟩
      rw [← hzx]
      generalize parityRed z = v at hw ⊢
      subst hw
      rw [mulVec_add, mulVec_smul, smul_mulVec, mulVec_neg, smul_neg]
      abel
    · intro hx
      obtain ⟨v, -, hv⟩ := mem_image.1 hx
      rw [← hv]
      rintro _ ⟨y, rfl⟩
      induction y using Submodule.Quotient.induction_on with | H y => ?_
      show e (Submodule.Quotient.mk (A *ᵥ parityVec v) + Submodule.Quotient.mk ((2 : ℤ) • y)) = _
      rw [eAdd,
        show expPiI (dualPairing A (A *ᵥ parityVec v) ((2 : ℤ) • y)) = 1 by
          rw [dualPairing_comm hA, dualPairing_mulVec_right h, smul_dotProduct, smul_eq_mul,
            Int.cast_mul, Int.cast_ofNat]
          exact expPiI_two_mul _,
        mul_one]
      rfl
  have : Fintype K := Fintype.ofFinite _
  have hmain := sum_mul_sum_conj_of_quadratic e (conj_discriminantWeight_mul hA h)
    (discriminantWeight_quadratic hA h) K
  let q : MatrixCokernel A ≃ K :=
    Equiv.ofBijective (fun y => ⟨κ y, y, rfl⟩)
      ⟨fun a b hab => hκ (congrArg Subtype.val hab), fun ⟨_, y, hy⟩ => ⟨y, Subtype.ext hy⟩⟩
  have hlink : ∑ k : K, conj (e k) = conj (∑ y, linkingWeight hA h y) := by
    rw [map_sum, ← q.sum_comp]
    refine sum_congr rfl fun y _ => ?_
    induction y using Submodule.Quotient.induction_on with | H y => ?_
    refine congrArg conj (congrArg expPiI ?_)
    show dualPairing A ((2 : ℤ) • y) ((2 : ℤ) • y) / 2 = 2 * dualPairing A y y
    rw [two_smul, dualPairing_add_left, dualPairing_add_right]
    ring
  have hcard : Fintype.card K = A.det.natAbs := by
    rw [← Fintype.card_congr q, ← Nat.card_eq_fintype_card, natCard_matrixCokernel h]
  have hval : ∀ v, e (ψ v) = parityWeight A (parityVec v) := fun v => by
    rw [parityWeight_eq_expPiI]
    refine congrArg expPiI ?_
    rw [dualPairing_mulVec_right h, dotProduct_comm]
  rw [hlink, sum_discriminantWeight hA h, hcard,
    show (univ.filter fun x => ∀ k ∈ K, e (x + k) = e x * e k) = univ.image ψ by
      ext x; simp only [mem_filter, mem_univ, true_and, hperp],
    sum_image hψinj.injOn, sum_congr rfl fun v _ => hval v] at hmain
  have hdet : (0 : ℝ) < (A.det.natAbs : ℕ) := by exact_mod_cast Int.natAbs_pos.2 h
  have hsqrt : (Real.sqrt (A.det.natAbs : ℕ) : ℂ) * Real.sqrt (A.det.natAbs : ℕ) =
      (A.det.natAbs : ℂ) := by
    rw [← ofReal_mul, Real.mul_self_sqrt hdet.le, ofReal_natCast]
  have hne0 : (Real.sqrt (A.det.natAbs : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 hdet).ne'
  have h2 : Real.sqrt (((2 : ℤ) • A).det.natAbs : ℕ) =
      Real.sqrt 2 ^ Fintype.card n * Real.sqrt (A.det.natAbs : ℕ) := by
    have h2n : Real.sqrt ((2 : ℝ) ^ Fintype.card n) = Real.sqrt 2 ^ Fintype.card n := by
      rw [← card_univ, ← prod_const, ← prod_const, Real.sqrt_prod _ (fun _ _ => by norm_num)]
    rw [det_smul, Int.natAbs_mul, Int.natAbs_pow, Nat.cast_mul, Nat.cast_pow,
      Real.sqrt_mul (by positivity)]
    norm_num [h2n]
  rw [h2, ofReal_mul, ofReal_pow, ← hsqrt] at hmain
  refine mul_left_cancel₀ (mul_ne_zero hne0 hne0) (hmain.symm.trans ?_)
  field_simp

end Canon

end
