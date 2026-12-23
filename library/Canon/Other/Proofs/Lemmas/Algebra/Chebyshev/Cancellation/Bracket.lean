import Canon.Other.Proofs.Lemmas.Algebra.Chebyshev.Cancellation
import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# The twist derivation on threaded curves

In a skew-commuting triple `a`, `b`, `c` at a primitive `N`-th root of unity let a derivation send
`b` to the difference of the `N`-fold twists of `b` along `a` in the two directions. It sends
`T_N(b)` to `N` times the difference of `T_N` of the two single twists `c` and `A ab - A² c`.
This is the first order term of the commutator of `T_N(a)` and `T_N(b)`.
-/

noncomputable section

namespace Canon.IsSkewCommTriple

open Polynomial SkewCommModel TrivSqZeroExt

variable {B : Type*} [Ring B] [Algebra ℂ B]

/-- The difference of the `N`-fold twists of `b` along `a`. -/
def twistDifference (A : ℂˣ) (N : ℕ) (a b c : B) : B :=
  (upPair A a b c N).1 - (downPair A a b c N).1

/-- The failure of the derivation formula for `T_N(b)`. -/
def bracketDefect (A : ℂˣ) (N : ℕ) (a b c : B) : B :=
  (aeval (inl b + inr (twistDifference A N a b c) : TrivSqZeroExt B B)
      (Chebyshev.C ℂ (N : ℤ))).snd -
    (N : ℂ) • (aeval c (Chebyshev.C ℂ (N : ℤ)) -
      aeval ((A : ℂ) • (a * b) - (A : ℂ) ^ 2 • c) (Chebyshev.C ℂ (N : ℤ)))

variable {B' : Type*} [Ring B'] [Algebra ℂ B'] (φ : B →ₐ[ℂ] B')

/-- The twisted sequence commutes with homomorphisms. -/
lemma map_upPair (A : ℂˣ) (a b c : B) (k : ℕ) :
    upPair A (φ a) (φ b) (φ c) k = Prod.map φ φ (upPair A a b c k) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [upPair, ih, Prod.map]

/-- The twisted sequence in the other direction commutes with homomorphisms. -/
lemma map_downPair (A : ℂˣ) (a b c : B) (k : ℕ) :
    downPair A (φ a) (φ b) (φ c) k = Prod.map φ φ (downPair A a b c k) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [downPair, ih, Prod.map]

/-- Polynomials over a square-zero extension commute with homomorphisms. -/
lemma map_aeval_inl_add_inr (b δ : B) (p : ℂ[X]) :
    φ (aeval (inl b + inr δ : TrivSqZeroExt B B) p).fst =
        (aeval (inl (φ b) + inr (φ δ) : TrivSqZeroExt B' B') p).fst ∧
      φ (aeval (inl b + inr δ : TrivSqZeroExt B B) p).snd =
        (aeval (inl (φ b) + inr (φ δ) : TrivSqZeroExt B' B') p).snd := by
  induction p using Polynomial.induction_on with
  | C r => simp [TrivSqZeroExt.algebraMap_eq_inl']
  | add p q hp hq => simp [map_add, hp.1, hp.2, hq.1, hq.2]
  | monomial k r ih =>
    rw [pow_succ, ← mul_assoc, map_mul (aeval _) (_ * _) X, map_mul (aeval _) (_ * _) X, aeval_X,
      aeval_X]
    constructor
    · simp only [fst_mul, fst_add, fst_inl, fst_inr, map_mul φ, add_zero, ih.1]
    · simp only [snd_mul, fst_add, fst_inl, fst_inr, snd_add, snd_inl, snd_inr, smul_eq_mul,
        MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, map_add φ, map_mul φ, add_zero,
        zero_add, ih.1, ih.2]

/-- The failure commutes with homomorphisms. -/
lemma map_bracketDefect (A : ℂˣ) (N : ℕ) (a b c : B) :
    φ (bracketDefect A N a b c) = bracketDefect A N (φ a) (φ b) (φ c) := by
  simp only [bracketDefect, twistDifference, map_sub, (map_aeval_inl_add_inr φ _ _ _).2, map_smul,
    ← aeval_algHom_apply, map_mul, map_upPair, map_downPair, Prod.map_fst]

/-- For an inner derivation a polynomial is sent to the commutator. -/
lemma snd_aeval_commutator (Φ b : B) (p : ℂ[X]) :
    (aeval (inl b + inr (Φ * b - b * Φ) : TrivSqZeroExt B B) p).fst = aeval b p ∧
      (aeval (inl b + inr (Φ * b - b * Φ) : TrivSqZeroExt B B) p).snd =
        Φ * aeval b p - aeval b p * Φ := by
  induction p using Polynomial.induction_on with
  | C r => simp [TrivSqZeroExt.algebraMap_eq_inl', Algebra.commutes]
  | add p q hp hq =>
    simp only [map_add, fst_add, snd_add, hp.1, hp.2, hq.1, hq.2, mul_add, add_mul]
    exact ⟨trivial, by abel⟩
  | monomial k r ih =>
    rw [pow_succ, ← mul_assoc, map_mul (aeval _) (_ * _) X, aeval_X, map_mul (aeval b) (_ * _) X,
      aeval_X]
    constructor
    · simp only [fst_mul, fst_add, fst_inl, fst_inr, add_zero, ih.1]
    · simp only [snd_mul, fst_add, fst_inl, fst_inr, snd_add, snd_inl, snd_inr, smul_eq_mul,
        MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, add_zero, zero_add, ih.1, ih.2]
      simp only [mul_sub, sub_mul, mul_assoc]
      abel

end Canon.IsSkewCommTriple

namespace Canon.SkewCommModel

open Polynomial Finsupp IsSkewCommTriple

variable {A : ℂˣ} {t : ℂ}

/-- One more twist of a shift of the model. -/
lemma twistShift_step (ht : t ≠ 0) (r : ℂ) (f : ℤ → ℂ) (k : ℤ) :
    (A : ℂ) • (shiftOp (fun n => r * (((A : ℂ) * point A t n) ^ (k + 1))⁻¹)
          (fun n => r * f n * ((point A t n / (A : ℂ)) ^ (k + 1))) * opA A t) -
        (A : ℂ) ^ 2 • shiftOp (fun n => r * (((A : ℂ) * point A t n) ^ k)⁻¹)
          (fun n => r * f n * ((point A t n / (A : ℂ)) ^ k)) =
      shiftOp (fun n => r * (((A : ℂ) * point A t n) ^ (k + 2))⁻¹)
        (fun n => r * f n * ((point A t n / (A : ℂ)) ^ (k + 2))) ∧
    (A : ℂ) • (opA A t * shiftOp (fun n => r * (((A : ℂ) * point A t n) ^ (k + 1))⁻¹)
          (fun n => r * f n * ((point A t n / (A : ℂ)) ^ (k + 1)))) -
        (A : ℂ) ^ 2 • shiftOp (fun n => r * (((A : ℂ) * point A t n) ^ (k + 2))⁻¹)
          (fun n => r * f n * ((point A t n / (A : ℂ)) ^ (k + 2))) =
      shiftOp (fun n => r * (((A : ℂ) * point A t n) ^ k)⁻¹)
        (fun n => r * f n * ((point A t n / (A : ℂ)) ^ k)) := by
  have hA : (A : ℂ) ≠ 0 := A.ne_zero
  constructor <;> refine ext_row fun n => ?_
  all_goals
    have hx : point A t n ≠ 0 := point_ne_zero ht n
    have h1 : (A : ℂ) * point A t n ≠ 0 := mul_ne_zero hA hx
    have h2 : point A t n / (A : ℂ) ≠ 0 := div_ne_zero hx hA
    simp only [row, MulOpposite.unop_sub, MulOpposite.unop_smul, MulOpposite.unop_mul,
      LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, opA, map_add, map_smul,
      shiftOp_apply_e, diagOp_apply_e, diagEntry, point_add_one, point_sub_one,
      zpow_add₀ h1, zpow_add₀ h2, zpow_one, zpow_two]
    match_scalars <;> field_simp <;> ring

/-- The twists of the model in both directions. -/
lemma upPair_downPair_model (ht : t ≠ 0) (r : ℂ) (f : ℤ → ℂ) (k : ℕ) :
    let y : ℤ → RowAlg := fun j => shiftOp (fun n => r * (((A : ℂ) * point A t n) ^ j)⁻¹)
      (fun n => r * f n * ((point A t n / (A : ℂ)) ^ j))
    upPair A (opA A t) (opB r f) (opC A t r f) k = (y k, y (k + 1)) ∧
      downPair A (opA A t) (opB r f) (opC A t r f) k = (y (-k), y (-k + 1)) := by
  intro y
  induction k with
  | zero =>
    have h0 : y 0 = opB r f := congrArg₂ shiftOp (funext fun n => by simp) (funext fun n => by simp)
    have h1 : y 1 = opC A t r f := congrArg₂ shiftOp
      (funext fun n => by rw [zpow_one, Units.val_inv_eq_inv_val]; ring)
      (funext fun n => by rw [zpow_one, Units.val_inv_eq_inv_val]; ring)
    simp [upPair, downPair, h0, h1]
  | succ k ih =>
    refine ⟨?_, ?_⟩
    · simp only [upPair, ih.1, Nat.cast_succ]
      rw [(twistShift_step ht r f k).1, add_assoc]
      rfl
    · simp only [downPair, ih.2, Nat.cast_succ]
      have h := (twistShift_step (A := A) ht r f (-(k : ℤ) - 1)).2
      rw [sub_add_cancel, show -(k : ℤ) - 1 + 2 = -k + 1 by ring] at h
      rw [h, show -((k : ℤ) + 1) = -k - 1 by ring, sub_add_cancel]

/-- The derivation formula holds in the model. -/
lemma bracket_model_identity {N : ℕ} (hN : 0 < N) (hA4 : IsPrimitiveRoot ((A : ℂ) ^ 4) N)
    (hAN : (A : ℂ) ^ N = 1) (hA : ‖(A : ℂ)‖ = 1) (ht : 1 < ‖t‖) {r : ℂ} {f : ℤ → ℂ}
    (h : IsSkewCommTriple A (opA A t) (opB r f) (opC A t r f)) :
    bracketDefect A N (opA A t) (opB r f) (opC A t r f) = 0 := by
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht; linarith
  have hA0 : (A : ℂ) ≠ 0 := A.ne_zero
  have hA4' : (A : ℂ) ^ (4 * N) = 1 := by rw [pow_mul]; exact hA4.pow_eq_one
  have hAN2 : (A : ℂ) ^ (N ^ 2) = 1 := by rw [sq, pow_mul, hAN, one_pow]
  -- the twist difference is a commutator
  set g : ℂ := (((A : ℂ) * t) ^ N)⁻¹ - ((A : ℂ) * t) ^ N with hg
  have hper : ∀ n : ℤ, point A t n ^ N = t ^ N := fun n => by
    rw [point, mul_pow, ← zpow_natCast (((A : ℂ) ^ 2) ^ n), zpow_comm, zpow_natCast, ← pow_mul,
      mul_comm 2, pow_mul, hAN, one_pow, one_zpow, mul_one]
  set Φ : RowAlg := diagOp fun n => -(n : ℂ) * g
  have hδ : twistDifference A N (opA A t) (opB r f) (opC A t r f) =
      Φ * opB r f - opB r f * Φ := by
    obtain ⟨hu, hd⟩ := upPair_downPair_model (A := A) ht0 r f N
    rw [twistDifference, hu, hd]
    refine ext_row fun n => ?_
    simp only [row, MulOpposite.unop_sub, MulOpposite.unop_mul, LinearMap.sub_apply,
      Module.End.mul_apply, Φ, opB, map_add, map_smul, shiftOp_apply_e, diagOp_apply_e, hg,
      zpow_neg, zpow_natCast, mul_pow, div_pow, hper, hAN, Int.cast_add, Int.cast_sub, Int.cast_one]
    match_scalars <;> field_simp <;> ring
  have hb := h.aeval_chebyshev_mul_comm' hA4'
  have hc := h.rotate.rotate.aeval_chebyshev_mul_comm hA4'
  have hz := h.flip.rotate.aeval_chebyshev_mul_comm' hA4'
  rw [opA_opB_third ht0] at hz
  simp only [opB, opC] at hb hc
  rw [bracketDefect, hδ, (snd_aeval_commutator Φ _ _).2, sub_eq_zero, opA_opB_third ht0]
  refine ext_row fun n => ?_
  simp only [row_sub, row_smul, row_mul]
  rw [show row Φ n = (-(n : ℂ) * g) • e n from diagOp_apply_e _ _, map_smul]
  change _ • row (aeval (opB r f) (Chebyshev.C ℂ (N : ℤ))) n - _ = _
  simp only [opB, opC]
  rw [row_chebyshev_shiftOp hN hA4 hA ht hb, row_chebyshev_shiftOp hN hA4 hA ht hc,
    row_chebyshev_shiftOp hN hA4 hA ht hz]
  simp only [map_add, map_smul, diagOp_apply_e, Φ]
  have hpa : ∏ i ∈ Finset.range N, point A t (n + i) = t ^ N := by
    have := prod_point_add (A := A) (t := t) n N
    rwa [hAN, mul_one, hAN2, mul_one, hper] at this
  have hps : ∏ i ∈ Finset.range N, point A t (n - i) = t ^ N := by
    have := prod_point_sub (A := A) (t := t) n N
    rwa [hAN, mul_one, hAN2, mul_one, hper] at this
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, Finset.prod_inv_distrib,
    hpa, hps, hAN, hg, mul_pow, Units.val_inv_eq_inv_val, inv_pow, one_mul, inv_one, Int.cast_add,
    Int.cast_sub, Int.cast_natCast]
  match_scalars <;> ring

end Canon.SkewCommModel

namespace Canon.IsSkewCommTriple

open Polynomial SkewCommModel TrivSqZeroExt

variable {B : Type*} [Ring B] [Algebra ℂ B]

/-- **The twist derivation on threaded curves.** For a triple at `A` with `A⁴` a primitive `N`-th
root of unity and `A ^ N = 1`, a derivation that sends `b` to the difference of its `N`-fold
twists along `a` sends `T_N(b)` to `N` times the difference of `T_N` of its two single twists. -/
theorem snd_aeval_twistDifference {A : ℂˣ} {a b c : B} (h : IsSkewCommTriple A a b c) {N : ℕ}
    (hN : 0 < N) (hA : IsPrimitiveRoot ((A : ℂ) ^ 4) N) (hAN : (A : ℂ) ^ N = 1) :
    (aeval (inl b + inr (twistDifference A N a b c) : TrivSqZeroExt B B)
        (Chebyshev.C ℂ (N : ℤ))).snd =
      (N : ℂ) • (aeval c (Chebyshev.C ℂ (N : ℤ)) -
        aeval ((A : ℂ) • (a * b) - (A : ℂ) ^ 2 • c) (Chebyshev.C ℂ (N : ℤ))) := by
  have hnorm : ‖(A : ℂ)‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hAN hN.ne'
  have ht : ∀ p : Param, 1 < ‖((p.1.1 : ℝ) : ℂ)‖ := fun p => by
    simpa [abs_of_pos (one_pos.trans p.1.2)] using p.1.2
  have hmodel : ∀ p : Param, IsSkewCommTriple A (paramA A p) (paramB A p) (paramC A p) := fun p =>
    isSkewCommTriple_model hnorm (ht p) (inv_mul_cancel₀ p.2.2)
  refine sub_eq_zero.1 (show bracketDefect A N a b c = 0 from ?_)
  have e := lift_eq_zero_of_family hmodel (linearIndependent_monomials hnorm)
    (w := bracketDefect A N (FreeAlgebra.ι ℂ (0 : Fin 3)) (FreeAlgebra.ι ℂ 1)
      (FreeAlgebra.ι ℂ 2))
    (fun p => by
      refine (map_bracketDefect (FreeAlgebra.lift ℂ ![paramA A p, paramB A p, paramC A p]) A N
        (FreeAlgebra.ι ℂ (0 : Fin 3)) (FreeAlgebra.ι ℂ 1) (FreeAlgebra.ι ℂ 2)).trans ?_
      simp only [FreeAlgebra.lift_ι_apply, Matrix.cons_val]
      exact bracket_model_identity hN hA hAN hnorm (ht p) (hmodel p)) h
  refine Eq.trans ?_ ((map_bracketDefect (FreeAlgebra.lift ℂ ![a, b, c]) A N
    (FreeAlgebra.ι ℂ (0 : Fin 3)) (FreeAlgebra.ι ℂ 1) (FreeAlgebra.ι ℂ 2)).symm.trans e)
  simp

end Canon.IsSkewCommTriple

end
