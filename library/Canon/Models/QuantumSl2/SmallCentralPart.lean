import Canon.Models.QuantumSl2.SmallCasimir
import Mathlib.LinearAlgebra.Lagrange

/-!
# The Cartan part on the centre of `u_q(sl₂)`

The Cartan part `h ↦ p₀(h)` is multiplicative on the centre, every Cartan part of a central
element is that of a polynomial in the Casimir element, and central elements with zero Cartan
part multiply to zero. So a central unit is `s + ν` with `s` a polynomial in the Casimir element
and `ν * ν = 0`, and a form that kills the polynomials sees its powers linearly.
-/

noncomputable section

open UqSl2 Polynomial

namespace HenningsSmall

variable {k : Type*} [Field k] {q : kˣ} {ℓ : ℕ} [NeZero ℓ] [IsSmallRoot q ℓ]

/-- The Cartan part is linear. -/
theorem cartanCoeff_add (hζ : IsPrimitiveRoot (q : k) ℓ) (z z' : SmallU q ℓ) (a : ℕ)
    (h : ZMod ℓ) :
    cartanCoeff q hζ (z + z') a h = cartanCoeff q hζ z a h + cartanCoeff q hζ z' a h :=
  map_add (weightCoeff hζ a h a) z z'

/-- The Cartan part of a multiple. -/
theorem cartanCoeff_smul (hζ : IsPrimitiveRoot (q : k) ℓ) (c : k) (z : SmallU q ℓ) (a : ℕ)
    (h : ZMod ℓ) : cartanCoeff q hζ (c • z) a h = c * cartanCoeff q hζ z a h :=
  map_smul (weightCoeff hζ a h a) c z

/-- The Cartan part of a difference. -/
theorem cartanCoeff_sub (hζ : IsPrimitiveRoot (q : k) ℓ) (z z' : SmallU q ℓ) (a : ℕ)
    (h : ZMod ℓ) :
    cartanCoeff q hζ (z - z') a h = cartanCoeff q hζ z a h - cartanCoeff q hζ z' a h := by
  rw [small_sub_eq, cartanCoeff_add, cartanCoeff_smul]
  ring

/-- The Cartan part of `1`. -/
theorem cartanCoeff_one (hζ : IsPrimitiveRoot (q : k) ℓ) (h : ZMod ℓ) :
    cartanCoeff q hζ (1 : SmallU q ℓ) 0 h = 1 := by
  rw [show (1 : SmallU q ℓ) = ∑ g : ZMod ℓ, weightMon q 0 g 0 by
    simp [weightMon, sum_weightIdem hζ], cartanCoeff, map_sum]
  simp [weightCoeff_weightMon hζ (NeZero.pos ℓ) (NeZero.pos ℓ)]

/-- The Cartan part is multiplicative on the centre. -/
theorem cartanCoeff_mul (hζ : IsPrimitiveRoot (q : k) ℓ) (hodd : Odd ℓ) {z z' : SmallU q ℓ}
    (hz : ∀ x, Commute z x) (hz' : ∀ x, Commute z' x) (h : ZMod ℓ) :
    cartanCoeff q hζ (z * z') 0 h = cartanCoeff q hζ z 0 h * cartanCoeff q hζ z' 0 h := by
  have e := eq_weightZeroElt_cartanCoeff hζ hodd hz
  have e' := eq_weightZeroElt_cartanCoeff hζ hodd hz'
  conv_lhs => rw [e, e', weightZeroElt_mul hζ (fun x => e ▸ hz x)]
  rw [cartanCoeff_weightZeroElt hζ _ (NeZero.pos ℓ)]
  simp [hcMul]

/-- The Cartan part of a power. -/
theorem cartanCoeff_pow (hζ : IsPrimitiveRoot (q : k) ℓ) (hodd : Odd ℓ) {z : SmallU q ℓ}
    (hz : ∀ x, Commute z x) (n : ℕ) (h : ZMod ℓ) :
    cartanCoeff q hζ (z ^ n) 0 h = cartanCoeff q hζ z 0 h ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, cartanCoeff_one]
  | succ n ih =>
    rw [pow_succ, pow_succ, cartanCoeff_mul hζ hodd (fun x => (hz x).pow_left n) hz, ih]

/-- The Cartan part of a polynomial in the Casimir element. -/
theorem cartanCoeff_aeval (hζ : IsPrimitiveRoot (q : k) ℓ) (hodd : Odd ℓ) (hℓ : 3 ≤ ℓ)
    (P : k[X]) (h : ZMod ℓ) :
    cartanCoeff q hζ (aeval (casimir q ℓ) P) 0 h = P.eval (casimirValue q h) := by
  have hC : cartanCoeff q hζ (casimir q ℓ) 0 h = casimirValue q h := by
    rw [casimir, cartanCoeff_weightZeroElt hζ _ (NeZero.pos ℓ)]
    rfl
  induction P using Polynomial.induction_on with
  | C a =>
    rw [aeval_C, Algebra.algebraMap_eq_smul_one, cartanCoeff_smul, cartanCoeff_one, eval_C,
      mul_one]
  | add P Q hP hQ => rw [map_add, cartanCoeff_add, hP, hQ, eval_add]
  | monomial n a _ =>
    rw [map_mul, aeval_C, map_pow, aeval_X, ← Algebra.smul_def, cartanCoeff_smul,
      cartanCoeff_pow hζ hodd (commute_casimir hζ hℓ), hC, eval_mul, eval_C, eval_pow, eval_X]

/-- Central elements with zero Cartan part multiply to zero. -/
theorem mul_eq_zero_of_cartanCoeff (hζ : IsPrimitiveRoot (q : k) ℓ) (hodd : Odd ℓ) (hℓ : 3 ≤ ℓ)
    {z z' : SmallU q ℓ} (hz : ∀ x, Commute z x) (hz' : ∀ x, Commute z' x)
    (h0 : ∀ h, cartanCoeff q hζ z 0 h = 0) (h0' : ∀ h, cartanCoeff q hζ z' 0 h = 0) :
    z * z' = 0 := by
  obtain ⟨p, hp, rfl⟩ := exists_isHarishChandra hζ hodd hℓ hz
  obtain ⟨p', hp', rfl⟩ := exists_isHarishChandra hζ hodd hℓ hz'
  simp only [cartanCoeff_weightZeroElt hζ _ (NeZero.pos ℓ)] at h0 h0'
  exact weightZeroElt_mul_eq_zero hζ hodd hℓ hp hp' h0 h0'

omit [IsSmallRoot q ℓ] in
/-- The Casimir value separates `h` from all but `-2 - h`. -/
theorem eq_or_eq_of_casimirValue_eq (hζ : IsPrimitiveRoot (q : k) ℓ) {g h : ZMod ℓ}
    (e : casimirValue q g = casimirValue q h) : g = h ∨ g = -2 - h := by
  have hq := hζ.pow_eq_one
  have e' : (rootExp q (g + 1) - rootExp q (h + 1)) *
      (rootExp q (g + 1) * rootExp q (h + 1) - 1) = 0 := by
    simp only [casimirValue, rootExp_neg hq] at e
    have := rootExp_ne_zero (q := q) (g + 1)
    have := rootExp_ne_zero (q := q) (h + 1)
    field_simp at e
    linear_combination e
  rcases mul_eq_zero.1 e' with e2 | e2
  · left
    have e3 : rootExp q (g + 1 - (h + 1)) = 1 := by
      rw [rootExp_sub hq, sub_eq_zero.1 e2, mul_inv_cancel₀ (rootExp_ne_zero _)]
    linear_combination (rootExp_eq_one_iff hζ).1 e3
  · right
    rw [← rootExp_add hq, sub_eq_zero] at e2
    linear_combination (rootExp_eq_one_iff hζ).1 e2

/-- The Cartan part of a central element is that of a polynomial in the Casimir element. -/
theorem exists_aeval_cartanCoeff_eq (hζ : IsPrimitiveRoot (q : k) ℓ) (hodd : Odd ℓ) (hℓ : 3 ≤ ℓ)
    {z : SmallU q ℓ} (hz : ∀ x, Commute z x) :
    ∃ P : k[X], ∀ h, cartanCoeff q hζ (aeval (casimir q ℓ) P) 0 h = cartanCoeff q hζ z 0 h := by
  classical
  obtain ⟨p, hp, rfl⟩ := exists_isHarishChandra hζ hodd hℓ hz
  set r : k → k := fun t => p 0 (Function.invFun (casimirValue (ℓ := ℓ) q) t)
  refine ⟨Lagrange.interpolate (Finset.univ.image (casimirValue (ℓ := ℓ) q)) id r, fun h => ?_⟩
  rw [cartanCoeff_aeval hζ hodd hℓ, cartanCoeff_weightZeroElt hζ _ (NeZero.pos ℓ)]
  refine (Lagrange.eval_interpolate_at_node (v := id) (i := casimirValue q h) r
    Function.injective_id.injOn (Finset.mem_image_of_mem _ (Finset.mem_univ h))).trans ?_
  rcases eq_or_eq_of_casimirValue_eq hζ
    (Function.invFun_eq (f := casimirValue (ℓ := ℓ) q) ⟨h, rfl⟩) with e | e
  · simp only [r, e]
  · simp only [r, e]
    exact hp.apply_zero_symm hζ hℓ h

/-- A form killing the polynomials in the Casimir element sees the powers of a central element
linearly: if it is `c ω` at the polynomials times `w` then it is `n c ω` at them times `w ^ n`,
where `ω` only depends on the Cartan part. -/
theorem form_mul_pow (hζ : IsPrimitiveRoot (q : k) ℓ) (hodd : Odd ℓ) (hℓ : 3 ≤ ℓ)
    {lam om : SmallU q ℓ →ₗ[k] k} {c : k}
    (hom : ∀ {z z' : SmallU q ℓ}, (∀ h, cartanCoeff q hζ z 0 h = cartanCoeff q hζ z' 0 h) →
      om z = om z')
    (hlam : ∀ P : k[X], lam (aeval (casimir q ℓ) P) = 0)
    {w : SmallU q ℓ} (hw : ∀ x, Commute w x)
    (h1 : ∀ P : k[X], lam (aeval (casimir q ℓ) P * w) = c * om (aeval (casimir q ℓ) P * w))
    (P : k[X]) (n : ℕ) :
    lam (aeval (casimir q ℓ) P * w ^ n) = n * c * om (aeval (casimir q ℓ) P * w ^ n) := by
  obtain ⟨S, hS⟩ := exists_aeval_cartanCoeff_eq hζ hodd hℓ hw
  set s := aeval (casimir q ℓ) S
  set ν := w - s with hν
  have hsc : ∀ x, Commute s x := commute_aeval_casimir hζ hℓ S
  have hνc : ∀ x, Commute ν x := fun x => by
    rw [hν, small_sub_eq]; exact (hw x).add_left ((hsc x).smul_left _)
  have hν0 : ∀ h, cartanCoeff q hζ ν 0 h = 0 := fun h => by
    rw [hν, cartanCoeff_sub, hS, sub_self]
  have hνν : ν * ν = 0 := mul_eq_zero_of_cartanCoeff hζ hodd hℓ hνc hνc hν0 hν0
  have hw' : w = s + ν := by rw [hν, small_sub_eq]; module
  have hpow : ∀ m : ℕ, w ^ (m + 1) = s ^ (m + 1) + ((m + 1 : ℕ) : k) • (s ^ m * ν) := by
    intro m
    induction m with
    | zero => rw [pow_one, pow_one, Nat.cast_one, one_smul, pow_zero, one_mul, ← hw']
    | succ m ih =>
      rw [pow_succ, ih]
      nth_rw 1 [hw']
      rw [add_mul, mul_add, mul_add, smul_mul_assoc, smul_mul_assoc, mul_assoc (s ^ m) ν s,
        (hνc s).eq, ← mul_assoc, ← pow_succ, mul_assoc (s ^ m) ν ν, hνν, mul_zero, smul_zero,
        add_zero, ← pow_succ, Nat.cast_succ (m + 1), add_smul, one_smul, add_assoc,
        add_comm (s ^ (m + 1) * ν)]
  rcases n with _ | m
  · rw [pow_zero, mul_one, hlam]; simp
  have e : aeval (casimir q ℓ) P * w ^ (m + 1) = aeval (casimir q ℓ) (P * S ^ (m + 1)) +
      ((m + 1 : ℕ) : k) • (aeval (casimir q ℓ) (P * S ^ m) * w +
        (-1 : k) • aeval (casimir q ℓ) (P * S ^ m * S)) := by
    rw [hpow, mul_add, mul_smul_comm]
    simp only [map_mul, map_pow, hν, mul_assoc]
    congr 2
    rw [small_sub_eq, mul_add, mul_add, mul_smul_comm, mul_smul_comm]
  rw [e, map_add, map_smul, map_add, map_smul, hlam, hlam, h1, smul_zero, add_zero, zero_add,
    smul_eq_mul, ← mul_assoc]
  congr 1
  refine hom fun h => ?_
  have hc : ∀ R : k[X], ∀ x, Commute (aeval (casimir q ℓ) R) x := commute_aeval_casimir hζ hℓ
  rw [cartanCoeff_add, cartanCoeff_smul, cartanCoeff_add, cartanCoeff_smul,
    cartanCoeff_mul hζ hodd (hc _) hw, ← hS, cartanCoeff_aeval hζ hodd hℓ,
    cartanCoeff_aeval hζ hodd hℓ, cartanCoeff_aeval hζ hodd hℓ, cartanCoeff_aeval hζ hodd hℓ]
  simp only [eval_mul, eval_pow]
  ring

/-- A form killing the polynomials in the Casimir element changes the sign of its ratio to `ω`
from a central unit to its inverse. -/
theorem form_mul_inv (hζ : IsPrimitiveRoot (q : k) ℓ) (hodd : Odd ℓ) (hℓ : 3 ≤ ℓ)
    {lam om : SmallU q ℓ →ₗ[k] k} {c : k}
    (hom : ∀ {z z' : SmallU q ℓ}, (∀ h, cartanCoeff q hζ z 0 h = cartanCoeff q hζ z' 0 h) →
      om z = om z')
    (hlam : ∀ P : k[X], lam (aeval (casimir q ℓ) P) = 0)
    {w v : SmallU q ℓ} (hw : ∀ x, Commute w x) (hv : ∀ x, Commute v x) (hwv : w * v = 1)
    (h1 : ∀ P : k[X], lam (aeval (casimir q ℓ) P * w) = c * om (aeval (casimir q ℓ) P * w))
    (P : k[X]) :
    lam (aeval (casimir q ℓ) P * v) = -c * om (aeval (casimir q ℓ) P * v) := by
  obtain ⟨T, hT⟩ := exists_aeval_cartanCoeff_eq hζ hodd hℓ hv
  set t := aeval (casimir q ℓ) T
  have htc : ∀ x, Commute t x := commute_aeval_casimir hζ hℓ T
  have hνc : ∀ x, Commute (v - t) x := fun x => by
    rw [small_sub_eq]; exact (hv x).add_left ((htc x).smul_left _)
  have hν0 : ∀ h, cartanCoeff q hζ (v - t) 0 h = 0 := fun h => by
    rw [cartanCoeff_sub, hT, sub_self]
  have hνν := mul_eq_zero_of_cartanCoeff hζ hodd hℓ hνc hνc hν0 hν0
  -- `v² w = v` and `v² = t² + 2 t (v - t)`
  have e : v = aeval (casimir q ℓ) (C 2 * T) + (-1 : k) • (t * t * w) := by
    have e1 : (v - t) * (v - t) * w = 0 := by rw [hνν, zero_mul]
    have e2 : v * v * w = v := by rw [mul_assoc, (hv w).eq, hwv, mul_one]
    have e3 : v * t * w = t := by rw [(hv t).eq, mul_assoc, (hv w).eq, hwv, mul_one]
    have e4 : t * v * w = t := by rw [mul_assoc, (hv w).eq, hwv, mul_one]
    rw [small_sub_eq, add_mul, mul_add, mul_add, add_mul, add_mul, add_mul, smul_mul_assoc,
      mul_smul_comm, smul_mul_smul_comm, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, e2, e3,
      e4] at e1
    rw [map_mul, aeval_C, ← Algebra.smul_def]
    refine sub_eq_zero.1 ?_
    rw [small_sub_eq, ← e1]
    module
  have hc : ∀ R : k[X], ∀ x, Commute (aeval (casimir q ℓ) R) x := commute_aeval_casimir hζ hℓ
  have e5 : aeval (casimir q ℓ) P * v =
      aeval (casimir q ℓ) (P * (C 2 * T)) + (-1 : k) • (aeval (casimir q ℓ) (P * T * T) * w) := by
    conv_lhs => rw [e]
    rw [mul_add, mul_smul_comm]
    simp only [map_mul, mul_assoc]
    rfl
  rw [e5, map_add, map_smul, hlam, h1, zero_add, smul_eq_mul, neg_one_mul, neg_mul, ← e5]
  congr 2
  refine hom fun h => ?_
  have hwv' : cartanCoeff q hζ w 0 h * cartanCoeff q hζ v 0 h = 1 := by
    rw [← cartanCoeff_mul hζ hodd hw hv, hwv, cartanCoeff_one]
  rw [cartanCoeff_mul hζ hodd (hc _) hw, cartanCoeff_mul hζ hodd (hc _) hv,
    cartanCoeff_aeval hζ hodd hℓ, cartanCoeff_aeval hζ hodd hℓ, eval_mul, eval_mul,
    ← cartanCoeff_aeval hζ hodd hℓ T, hT]
  linear_combination (P.eval (casimirValue q h) * cartanCoeff q hζ v 0 h) * hwv'

end HenningsSmall

end
