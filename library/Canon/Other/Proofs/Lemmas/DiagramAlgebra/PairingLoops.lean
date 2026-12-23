import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Gluing
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The loops closed up by two pairings

Two pairings of the same `2n` points, one inside a disc and one outside, close up to at most `n`
loops, and to `n` only if they are equal. So for any finite set of pairings the matrix of the
powers `δ ^ loops` has a monic determinant in `δ`. At a transcendental loop value, in particular
at `-A² - A⁻²` over `ℤ[A, A⁻¹]`, a combination of pairings is therefore determined by its closures.
-/

noncomputable section

namespace Canon.Gluing

open Function Relation Polynomial

variable {V : Type*} {p q : V → V}

/-- The number of loops made up of two pairings: the classes of points joined by arcs of either. -/
def loops (p q : V → V) : ℕ :=
  Nat.card (Quotient (EqvGen.setoid fun a b => p a = b ∨ q a = b))

/-- A class of two pairings has at least two points, and if it has only two then the pairings
agree on it. -/
theorem two_le_card_class [Finite V] (hp : ∀ a, p a ≠ a) (hq : ∀ a, q a ≠ a)
    (c : Quotient (EqvGen.setoid fun a b => p a = b ∨ q a = b)) :
    2 ≤ Nat.card {a // Quotient.mk _ a = c} ∧
      ∀ a, Quotient.mk _ a = c → Nat.card {a // Quotient.mk _ a = c} = 2 → p a = q a := by
  classical
  have := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card]
  have hmem : ∀ {a b}, (p a = b ∨ q a = b) → Quotient.mk _ a = c →
      Quotient.mk (EqvGen.setoid fun a b => p a = b ∨ q a = b) b = c :=
    fun {a b} h ha => (Quotient.sound (EqvGen.rel a b h)).symm.trans ha
  refine ⟨?_, fun a ha h2 => ?_⟩
  · induction c using Quotient.inductionOn with | h a => ?_
    exact Fintype.one_lt_card_iff.2
      ⟨⟨a, rfl⟩, ⟨p a, hmem (.inl rfl) rfl⟩, by simpa using (hp a).symm⟩
  · by_contra hpq
    have h3 : 2 < Fintype.card {a // Quotient.mk _ a = c} :=
      Fintype.two_lt_card_iff.2 ⟨⟨a, ha⟩, ⟨p a, hmem (.inl rfl) ha⟩, ⟨q a, hmem (.inr rfl) ha⟩,
        by simpa using (hp a).symm, by simpa using (hq a).symm, by simpa using hpq⟩
    omega

/-- The points, counted class by class. -/
theorem sum_card_class [Finite V] (s : Setoid V) [Fintype (Quotient s)] :
    ∑ c, Nat.card {a // Quotient.mk s a = c} = Nat.card V := by
  rw [← Nat.card_sigma, Nat.card_congr (Equiv.sigmaFiberEquiv _)]

/-- Two pairings close up to at most half as many loops as there are points. -/
theorem two_mul_loops_le [Finite V] (hp : ∀ a, p a ≠ a) (hq : ∀ a, q a ≠ a) :
    2 * loops p q ≤ Nat.card V := by
  classical
  set s := EqvGen.setoid fun a b => p a = b ∨ q a = b
  have := Fintype.ofFinite (Quotient s)
  calc 2 * loops p q = ∑ _c : Quotient s, 2 := by simp [loops, s, mul_comm]
    _ ≤ ∑ c, Nat.card {a // Quotient.mk s a = c} :=
      Finset.sum_le_sum fun c _ => (two_le_card_class hp hq c).1
    _ = _ := sum_card_class s

/-- A pairing closes up with itself to one loop for each of its arcs. -/
theorem two_mul_loops_self [Finite V] (hp : Involutive p) (hne : ∀ a, p a ≠ a) :
    2 * loops p p = Nat.card V := by
  classical
  have := Fintype.ofFinite V
  set s := EqvGen.setoid fun a b => p a = b ∨ p a = b
  have := Fintype.ofFinite (Quotient s)
  have hrel : ∀ a b, s a b → b = a ∨ b = p a := by
    intro a b h
    induction h with
    | rel a b h => exact .inr (h.elim Eq.symm Eq.symm)
    | refl a => exact .inl rfl
    | symm a b _ ih =>
      rcases ih with rfl | rfl
      · exact .inl rfl
      · exact .inr (hp a).symm
    | trans a b c _ _ ih ih' =>
      rcases ih with rfl | rfl
      · exact ih'
      · rcases ih' with rfl | rfl
        · exact .inr rfl
        · exact .inl (hp a)
  have h2 : ∀ c, Nat.card {a // Quotient.mk s a = c} = 2 := by
    refine fun c => le_antisymm ?_ (two_le_card_class hne hne c).1
    induction c using Quotient.inductionOn with | h a => ?_
    rw [Nat.card_eq_fintype_card]
    by_contra hlt
    obtain ⟨x, y, z, hxy, hxz, hyz⟩ := Fintype.two_lt_card_iff.1 (not_le.1 hlt)
    rcases hrel _ _ (Quotient.exact x.2.symm) with hx | hx <;>
      rcases hrel _ _ (Quotient.exact y.2.symm) with hy | hy <;>
      rcases hrel _ _ (Quotient.exact z.2.symm) with hz | hz <;>
      simp_all [Subtype.ext_iff]
  simp only [← sum_card_class s, h2, Finset.sum_const, Finset.card_univ, smul_eq_mul, loops,
    Nat.card_eq_fintype_card, mul_comm]
  rfl

/-- Different pairings close up to fewer loops than they have arcs. -/
theorem two_mul_loops_lt [Finite V] (hp : ∀ a, p a ≠ a) (hq : ∀ a, q a ≠ a) (h : p ≠ q) :
    2 * loops p q < Nat.card V := by
  classical
  refine lt_of_le_of_ne (two_mul_loops_le hp hq) fun he => h ?_
  set s := EqvGen.setoid fun a b => p a = b ∨ q a = b
  have := Fintype.ofFinite (Quotient s)
  have hsum : ∑ _c : Quotient s, 2 = ∑ c, Nat.card {a // Quotient.mk s a = c} := by
    rw [sum_card_class s, ← he]
    simp [loops, s, mul_comm]
  funext a
  exact (two_le_card_class hp hq _).2 a rfl (((Finset.sum_eq_sum_iff_of_le fun c _ =>
    (two_le_card_class hp hq c).1).1 hsum _ (Finset.mem_univ _)).symm)

/-- A combination of pairings is determined by its closures at a transcendental loop value. -/
theorem eq_zero_of_closure_eq_zero [Finite V] {ι : Type*} [Fintype ι] {P : ι → V → V}
    (hP : ∀ i, Involutive (P i)) (hne : ∀ i a, P i a ≠ a) (hinj : Injective P) {R : Type*}
    [CommRing R] [IsDomain R] {δ : R} (hδ : Injective (aeval (R := ℤ) δ)) {g : ι → R}
    (h : ∀ j, ∑ i, g i * δ ^ loops (P i) (P j) = 0) : g = 0 := by
  classical
  set M : Matrix ι ι ℤ[X] := Matrix.of fun i j => X ^ loops (P i) (P j)
  set N := ∑ i, loops (P i) (P i) with hN
  have hdet : M.det ≠ 0 := by
    intro h0
    have hc := congrArg (fun r : ℤ[X] => r.coeff N) h0
    simp only [M, Matrix.det_apply, Matrix.of_apply, finsetSum_coeff, coeff_smul,
      Finset.prod_pow_eq_pow_sum, coeff_X_pow, Polynomial.coeff_zero] at hc
    rw [Finset.sum_eq_single (1 : Equiv.Perm ι)] at hc
    · simp [N] at hc
    · intro σ _ hσ
      obtain ⟨i, hi⟩ : ∃ i, σ i ≠ i := by
        by_contra hall
        exact hσ (Equiv.ext fun i => not_not.1 fun hi => hall ⟨i, hi⟩)
      have hlt : ∑ j, 2 * loops (P (σ j)) (P j) < ∑ j, 2 * loops (P j) (P j) :=
        Finset.sum_lt_sum
          (fun j _ => (two_mul_loops_le (hne (σ j)) (hne j)).trans_eq
            (two_mul_loops_self (hP j) (hne j)).symm)
          ⟨i, Finset.mem_univ i, (two_mul_loops_lt (hne _) (hne _) (hinj.ne hi)).trans_eq
            (two_mul_loops_self (hP i) (hne i)).symm⟩
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← hN] at hlt
      simp [(show ∑ j, loops (P (σ j)) (P j) < N by omega).ne']
    · simp
  refine Matrix.eq_zero_of_vecMul_eq_zero (M := M.map (aeval (R := ℤ) δ)) ?_ (funext fun j => ?_)
  · rw [← AlgHom.mapMatrix_apply, ← AlgHom.map_det]
    exact fun h0 => hdet (hδ (h0.trans (map_zero _).symm))
  · simpa [Matrix.vecMul, dotProduct, M] using h j

open LaurentPolynomial in
/-- The loop value `-A² - A⁻²` is transcendental in `ℤ[A, A⁻¹]`. -/
theorem injective_aeval_loopValue :
    Injective (aeval (R := ℤ) (-(T 2 : ℤ[T;T⁻¹]) - T (-2))) := by
  refine (injective_iff_map_eq_zero _).2 fun r hr => ?_
  refine Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective ?_
  rw [Polynomial.map_zero]
  refine Polynomial.eq_zero_of_infinite_isRoot _ (Set.Infinite.mono ?_
    (Set.infinite_range_of_injective
      (f := fun k : ℕ => -((k : ℝ) + 1) ^ 2 - (((k : ℝ) + 1) ^ 2)⁻¹) ?_))
  · rintro _ ⟨k, rfl⟩
    let x : ℝˣ := Units.mk0 ((k : ℝ) + 1) (by positivity)
    have := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom ℝ) x) hr
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, map_zero, RingHom.ext_int
      (RingHom.comp _ (algebraMap ℤ ℤ[T;T⁻¹])) (Int.castRingHom ℝ)] at this
    simp only [map_sub, map_neg, LaurentPolynomial.eval₂_T] at this
    simp only [Polynomial.IsRoot, Polynomial.eval_map]
    simp only [zpow_neg, zpow_ofNat, x, Units.val_mk0, Units.val_pow_eq_pow_val,
      Units.val_inv_eq_inv_val] at this
    exact this
  · refine StrictAnti.injective (strictAnti_nat_of_succ_lt fun k => ?_)
    push_cast
    set a : ℝ := ((k : ℝ) + 1) ^ 2 with ha
    set b : ℝ := ((k : ℝ) + 1 + 1) ^ 2 with hb
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have ha1 : 1 ≤ a := by nlinarith
    have hab : a < b := by nlinarith
    have hb0 : (0 : ℝ) < b := by linarith
    have key : (b + b⁻¹) - (a + a⁻¹) = (b - a) * (1 - (a * b)⁻¹) := by
      field_simp
      ring
    have : (a * b)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by nlinarith)
    nlinarith [mul_pos (sub_pos.2 hab) (sub_pos.2 this)]

end Canon.Gluing
