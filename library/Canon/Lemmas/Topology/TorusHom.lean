/-
Continuous endomorphisms of the torus as a group.
-/
import Canon.Lemmas.Topology.TorusExponential
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Continuous endomorphisms of the torus

A continuous multiplicative map of the torus to the circle has no exponential part, so it is a
monomial.  Hence a continuous endomorphism of the torus is the monomial map of an integer matrix,
and the determinant of the matrix is odd when the endomorphism is injective, as otherwise it
would kill a point of order two.

## Main results

* `Torus.eq_zpow_mul_zpow_of_map_mul`: characters are monomials.
* `Torus.exists_eq_monomialMap_of_map_mul`: injective endomorphisms are monomial maps of odd
  determinant.
-/

open scoped Real

noncomputable section

namespace Torus

/-- A continuous character of the torus is the monomial of its two degrees. -/
theorem eq_zpow_mul_zpow_of_map_mul (f : C(Circle × Circle, Circle))
    (h : ∀ x y, f (x * y) = f x * f y) (x : Circle × Circle) :
    f x = x.1 ^ Circle.degree (f.comp loopFst) * x.2 ^ Circle.degree (f.comp loopSnd) := by
  set a := Circle.degree (f.comp loopFst)
  set b := Circle.degree (f.comp loopSnd)
  obtain ⟨G, hG⟩ := exists_eq_zpow_mul_zpow_mul_exp f
  have hexp : ∀ x y, Circle.exp (G (x * y)) = Circle.exp (G x + G y) := fun x y => by
    have hxy := h x y
    rw [hG, hG, hG, Prod.fst_mul, Prod.snd_mul, mul_zpow, mul_zpow] at hxy
    rw [Circle.exp_add]
    refine mul_left_cancel (a := x.1 ^ a * y.1 ^ a * (x.2 ^ b * y.2 ^ b)) ?_
    rw [hxy]
    ac_rfl
  obtain ⟨n, hn⟩ := Circle.exists_int_of_exp_eq
    (F := fun q : (Circle × Circle) × (Circle × Circle) => G (q.1 * q.2))
    (G := fun q => G q.1 + G q.2) (by fun_prop) (by fun_prop) fun q => hexp q.1 q.2
  have hpow : ∀ k : ℕ, G (x ^ k) + n * (2 * π) = k * (G x + n * (2 * π)) := by
    intro k
    induction k with
    | zero =>
      have h1 := hn (1, 1)
      simp only [mul_one] at h1
      simp only [pow_zero, Nat.cast_zero, zero_mul]
      linarith
    | succ k ih =>
      have h1 := hn (x ^ k, x)
      rw [pow_succ]
      push_cast
      linarith
  have hzero : G x + n * (2 * π) = 0 := by
    by_contra hne
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn G.continuous.continuousOn
    obtain ⟨k, hk⟩ := exists_nat_gt ((B + |n * (2 * π)|) / |G x + n * (2 * π)|)
    rw [div_lt_iff₀ (abs_pos.2 hne)] at hk
    have h2 := hB (x ^ k) (Set.mem_univ _)
    rw [Real.norm_eq_abs] at h2
    have h3 := abs_add_le (G (x ^ k)) (n * (2 * π))
    rw [hpow k, abs_mul, Nat.abs_cast] at h3
    linarith
  rw [hG x, show Circle.exp (G x) = 1 from Circle.exp_eq_one.2 ⟨-n, by push_cast; linarith⟩,
    mul_one]

/-- An injective continuous endomorphism of the torus is the monomial map of an integer matrix
with odd determinant. -/
theorem exists_eq_monomialMap_of_map_mul (f : C(Circle × Circle, Circle × Circle))
    (hinj : Function.Injective f) (h : ∀ x y, f (x * y) = f x * f y) :
    ∃ A : Matrix (Fin 2) (Fin 2) ℤ, f = monomialMap A ∧ Odd A.det := by
  set A : Matrix (Fin 2) (Fin 2) ℤ :=
    !![Circle.degree ((ContinuousMap.fst.comp f).comp loopFst),
        Circle.degree ((ContinuousMap.fst.comp f).comp loopSnd);
      Circle.degree ((ContinuousMap.snd.comp f).comp loopFst),
        Circle.degree ((ContinuousMap.snd.comp f).comp loopSnd)]
  have hf : f = monomialMap A := ContinuousMap.ext fun x => Prod.ext
    (eq_zpow_mul_zpow_of_map_mul (ContinuousMap.fst.comp f)
      (fun a b => congrArg Prod.fst (h a b)) x)
    (eq_zpow_mul_zpow_of_map_mul (ContinuousMap.snd.comp f)
      (fun a b => congrArg Prod.snd (h a b)) x)
  refine ⟨A, hf, ?_⟩
  by_contra hodd
  have hdet : ((A.det : ℤ) : ZMod 2) = 0 :=
    (ZMod.intCast_eq_zero_iff_even).2 (Int.not_odd_iff_even.1 hodd)
  rw [Matrix.det_fin_two] at hdet
  push_cast at hdet
  have key : ∀ a b c d : ZMod 2, a * d - b * c = 0 →
      ∃ u v : ZMod 2, (u ≠ 0 ∨ v ≠ 0) ∧ a * u + b * v = 0 ∧ c * u + d * v = 0 := by decide
  obtain ⟨u, v, huv, hu, hv⟩ := key _ _ _ _ hdet
  obtain ⟨m, rfl⟩ : ∃ m : ℤ, (m : ZMod 2) = u := ZMod.intCast_surjective u
  obtain ⟨k, rfl⟩ : ∃ k : ℤ, (k : ZMod 2) = v := ZMod.intCast_surjective v
  have hturn : ∀ j : ℤ, Circle.exp (j * π) = 1 ↔ (j : ZMod 2) = 0 := fun j => by
    rw [Circle.exp_eq_one, ZMod.intCast_eq_zero_iff_even, Int.even_iff]
    constructor
    · rintro ⟨l, hl⟩
      have : (j : ℝ) = 2 * l := mul_right_cancel₀ Real.pi_ne_zero (by linarith)
      have : j = 2 * l := by exact_mod_cast this
      omega
    · intro hj
      obtain ⟨l, rfl⟩ : ∃ l, j = 2 * l := ⟨j / 2, by omega⟩
      exact ⟨l, by push_cast; ring⟩
  have hp : f (Circle.exp (m * π), Circle.exp (k * π)) = f 1 := by
    have hrow : ∀ a b : ℤ, (a : ZMod 2) * m + b * k = 0 →
        Circle.exp (m * π) ^ a * Circle.exp (k * π) ^ b = 1 := fun a b hab => by
      rw [← Circle.exp_intCast_mul, ← Circle.exp_intCast_mul, ← Circle.exp_add,
        show (a : ℝ) * (m * π) + b * (k * π) = ((a * m + b * k : ℤ) : ℝ) * π by push_cast; ring,
        hturn]
      exact_mod_cast hab
    rw [hf, monomialMap_apply, monomialMap_apply]
    simp only [hrow _ _ hu, hrow _ _ hv, Prod.fst_one, Prod.snd_one, one_zpow, mul_one]
  have hp' := hinj hp
  rcases huv with hne | hne
  · exact hne ((hturn m).1 (congrArg Prod.fst hp'))
  · exact hne ((hturn k).1 (congrArg Prod.snd hp'))

end Torus

end
