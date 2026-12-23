import Canon.NumberTheory.LegendreSymbol.Elementary
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic.LinearCombination
import Canon.Aliases.RingB

open Polynomial

namespace LegendreSymbolElementarySanity

/-- `5` is prime, so that `ZMod 5` is a field and `legendreSym 5` is defined.
See more: Stein, *Elementary Number Theory*, Definition 4.1.2.
Catalogue: nt-def-legendre-symbol. -/
instance factPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Modulo `5`, `1` and `4` are quadratic residues and
`2` and `3` are quadratic nonresidues.
See more: Stein, *Elementary Number Theory*, Definition 4.1.1.
Catalogue: nt-def-quadratic-residue-2. -/
theorem isQuadraticResidue_mod_five :
    ZMod.IsQuadraticResidue 5 1 ∧ ZMod.IsQuadraticResidue 5 4 ∧
      ZMod.IsQuadraticNonresidue 5 2 ∧ ZMod.IsQuadraticNonresidue 5 3 := by
  simp only [ZMod.IsQuadraticResidue, ZMod.IsQuadraticNonresidue, Int.cast_one, Int.cast_ofNat,
    isUnit_iff_ne_zero]
  unfold IsSquare
  decide

/-- Degenerate case of `nt-def-quadratic-residue-2`: `5`, a multiple of `5`, is neither a
quadratic residue nor a quadratic nonresidue modulo `5`.
See more: Stein, *Elementary Number Theory*, Definition 4.1.1.
Catalogue: nt-def-quadratic-residue-2. -/
theorem five_not_residue_not_nonresidue :
    ¬ZMod.IsQuadraticResidue 5 5 ∧ ¬ZMod.IsQuadraticNonresidue 5 5 := by
  have h : ((5 : ℤ) : ZMod 5) = 0 := by decide
  simp only [ZMod.IsQuadraticResidue, ZMod.IsQuadraticNonresidue, h, not_isUnit_zero,
    false_and, not_false_eq_true, and_self]

/-- The prime `2` in `nt-def-quadratic-residue-2`: `1` is a quadratic residue modulo `2`, and no
integer is a quadratic nonresidue modulo `2`.
See more: Stein, *Elementary Number Theory*, Definition 4.1.1.
Catalogue: nt-def-quadratic-residue-2. -/
theorem residue_mod_two :
    ZMod.IsQuadraticResidue 2 1 ∧ ∀ a : ℤ, ¬ZMod.IsQuadraticNonresidue 2 a := by
  refine ⟨⟨by simp, by simp⟩, fun a ⟨_, h⟩ => h ?_⟩
  generalize (a : ZMod 2) = b
  revert b
  unfold IsSquare
  decide

/-- Agreement for `nt-def-quadratic-residue-2`: modulo a prime `p`, `a` is a quadratic residue
exactly when `(a/p) = 1`, and a quadratic nonresidue exactly when `(a/p) = −1` (Mathlib's
`legendreSym`).
See more: Stein, *Elementary Number Theory*, Definition 4.1.1.
Catalogue: nt-def-quadratic-residue-2. -/
theorem residue_iff_legendreSym (p : ℕ) [Fact p.Prime] (a : ℤ) :
    (ZMod.IsQuadraticResidue p a ↔ legendreSym p a = 1) ∧
      (ZMod.IsQuadraticNonresidue p a ↔ legendreSym p a = -1) := by
  refine ⟨⟨fun ⟨hu, hs⟩ => (legendreSym.eq_one_iff p hu.ne_zero).2 hs, fun h => ?_⟩,
    ⟨fun ⟨_, hs⟩ => (legendreSym.eq_neg_one_iff p).2 hs, fun h => ?_⟩⟩
  · have h0 : (a : ZMod p) ≠ 0 := fun h0 => by
      rw [(legendreSym.eq_zero_iff p a).2 h0] at h
      exact zero_ne_one h
    exact ⟨isUnit_iff_ne_zero.2 h0, (legendreSym.eq_one_iff p h0).1 h⟩
  · have hs := (legendreSym.eq_neg_one_iff p).1 h
    refine ⟨isUnit_iff_ne_zero.2 fun h0 => hs ?_, hs⟩
    rw [h0]
    exact IsSquare.zero

/-- `(1/5) = 1`, `(2/5) = −1`, `(3/5) = −1`, `(4/5) = 1`,
`(5/5) = 0`; and `(1/p) = 1`, `(0/p) = 0` for every prime `p`.
See more: Stein, *Elementary Number Theory*, Definition 4.1.2.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §12.1, unnumbered.
Original citation: Milne, Class Field Theory.
See more: Stein, Elementary Number Theory: Primes, Congruences, and Secrets, Definition 4.1.2.
Original citation: Milne, Algebraic Number Theory.
See more: Stein, Elementary Number Theory: Primes, Congruences, and Secrets, Definition 4.1.2.
Catalogue: nt-def-legendre-symbol. -/
theorem legendreSym_test :
    (legendreSym 5 1 = 1 ∧ legendreSym 5 2 = -1 ∧ legendreSym 5 3 = -1 ∧
      legendreSym 5 4 = 1 ∧ legendreSym 5 5 = 0) ∧
    ∀ (p : ℕ) [Fact p.Prime], legendreSym p 1 = 1 ∧ legendreSym p 0 = 0 := by
  refine ⟨⟨legendreSym.at_one 5, (legendreSym.eq_neg_one_iff 5).2 ?_,
    (legendreSym.eq_neg_one_iff 5).2 ?_, (legendreSym.eq_one_iff 5 (by decide)).2 ?_,
    (legendreSym.eq_zero_iff 5 5).2 (by decide)⟩,
    fun p _ => ⟨legendreSym.at_one p, legendreSym.at_zero p⟩⟩ <;>
  · simp only [Int.cast_ofNat]
    unfold IsSquare
    decide

/-- Characterisation of `nt-con-quadratic-extension-ring-z-pz-x-x-2-a`: the root `α` of `x² − a`
in `R = (ℤ/nℤ)[x]/(x² − a)` satisfies `α² = a`.
See more: Stein, *Elementary Number Theory*, §4.5, unnumbered (prose).
Catalogue: nt-con-quadratic-extension-ring-z-pz-x-x-2-a. -/
theorem adjoinSqrt_root_sq (n : ℕ) (a : ZMod n) :
    (AdjoinRoot.root (X ^ 2 - C a) : ZMod.AdjoinSqrt n a) ^ 2 = AdjoinRoot.of _ a := by
  have h := AdjoinRoot.eval₂_root (X ^ 2 - C a)
  rwa [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at h

/-- Characterisation of `nt-con-quadratic-extension-ring-z-pz-x-x-2-a`: in
`R = (ℤ/nℤ)[x]/(x² − a)`, `(u + vα)(z + wα) = (uz + awv) + (uw + vz)α`.
See more: Stein, *Elementary Number Theory*, §4.5, unnumbered (prose).
Catalogue: nt-con-quadratic-extension-ring-z-pz-x-x-2-a. -/
theorem adjoinSqrt_mul (n : ℕ) (a u v z w : ZMod n) :
    let of := AdjoinRoot.of (X ^ 2 - C a)
    let α : ZMod.AdjoinSqrt n a := AdjoinRoot.root _
    (of u + of v * α) * (of z + of w * α) = of (u * z + a * w * v) + of (u * w + v * z) * α := by
  intro of α
  have hα : α ^ 2 = of a := adjoinSqrt_root_sq n a
  simp only [map_add, map_mul]
  linear_combination of w * of v * hα

/-- Characterisation of `nt-con-quadratic-extension-ring-z-pz-x-x-2-a`: for a prime `p`, the ring
`(ℤ/pℤ)[x]/(x² − a)` has dimension `2` over `ℤ/pℤ` (its elements are the `u + vα`).
See more: Stein, *Elementary Number Theory*, §4.5, unnumbered (prose).
Catalogue: nt-con-quadratic-extension-ring-z-pz-x-x-2-a. -/
theorem adjoinSqrt_finrank (p : ℕ) [Fact p.Prime] (a : ZMod p) :
    Module.finrank (ZMod p) (ZMod.AdjoinSqrt p a) = 2 := by
  rw [(AdjoinRoot.powerBasis' (monic_X_pow_sub_C a two_ne_zero)).finrank]
  exact natDegree_X_pow_sub_C

/-- Degenerate case `a = 0` of `nt-con-quadratic-extension-ring-z-pz-x-x-2-a`: in
`(ℤ/pℤ)[x]/(x²)` the class `α` of `x` is nonzero but `α² = 0`.
See more: Stein, *Elementary Number Theory*, §4.5, unnumbered (prose).
Catalogue: nt-con-quadratic-extension-ring-z-pz-x-x-2-a. -/
theorem adjoinSqrt_zero_root (p : ℕ) [Fact p.Prime] :
    (AdjoinRoot.root (X ^ 2 - C 0) : ZMod.AdjoinSqrt p 0) ≠ 0 ∧
      (AdjoinRoot.root (X ^ 2 - C 0) : ZMod.AdjoinSqrt p 0) ^ 2 = 0 := by
  refine ⟨fun h => ?_, (adjoinSqrt_root_sq p 0).trans (map_zero _)⟩
  rw [← AdjoinRoot.mk_X, AdjoinRoot.mk_eq_zero, map_zero, sub_zero] at h
  have := natDegree_le_of_dvd h X_ne_zero
  rw [natDegree_X_pow, natDegree_X] at this
  omega

/-- Helper for `nt-con-cipolla-s-algorithm`: the coordinates of `vα + u` in the basis `1, α` of
`(ℤ/pℤ)[x]/(x² − a)` are `u, v`.
See more: Stein, *Elementary Number Theory*, §4.5, unnumbered (prose).
Catalogue: nt-con-cipolla-s-algorithm. -/
theorem modByMonicHom_linear (p : ℕ) [Fact p.Prime] (a u v : ZMod p) :
    AdjoinRoot.modByMonicHom (monic_X_pow_sub_C a two_ne_zero)
      (AdjoinRoot.of (X ^ 2 - C a) v * AdjoinRoot.root _ + AdjoinRoot.of _ u) =
      C v * X + C u := by
  have : AdjoinRoot.of (X ^ 2 - C a) v * AdjoinRoot.root _ + AdjoinRoot.of _ u =
      AdjoinRoot.mk _ (C v * X + C u) := by
    rw [map_add, map_mul, AdjoinRoot.mk_X]; rfl
  rw [this, AdjoinRoot.modByMonicHom_mk, modByMonic_eq_self_iff (monic_X_pow_sub_C a two_ne_zero),
    degree_X_pow_sub_C two_pos]
  exact degree_linear_le.trans_lt (by exact_mod_cast Nat.one_lt_two)

/-- Helper for `nt-con-cipolla-s-algorithm`: in `(ℤ/5ℤ)[x]/(x² − 4)`, `5 = 0` and `α² = 4`.
See more: Stein, *Elementary Number Theory*, §4.5, unnumbered (prose).
Catalogue: nt-con-cipolla-s-algorithm. -/
theorem five_eq_zero_and_root_sq :
    (5 : ZMod.AdjoinSqrt 5 4) = 0 ∧
      (AdjoinRoot.root (X ^ 2 - C 4) : ZMod.AdjoinSqrt 5 4) ^ 2 = 4 := by
  have h5 : (5 : ZMod 5) = 0 := by decide
  constructor
  · rw [← map_ofNat (AdjoinRoot.of (X ^ 2 - C (4 : ZMod 5))) 5, h5, map_zero]
  · rw [adjoinSqrt_root_sq, map_ofNat (AdjoinRoot.of (X ^ 2 - C (4 : ZMod 5))) 4]

/-- For `p = 5`, `a = 4` and `z = 1`,
`(1 + α)² = 2α`, so `u = 0`, `v = 2`, and the candidates `0, 3, 2` give the square root `3`.
See more: Stein, *Elementary Number Theory*, §4.5, unnumbered (prose).
Catalogue: nt-con-cipolla-s-algorithm. -/
theorem cipollaTrial_five_four_one : ZMod.cipollaTrial 5 4 1 = some 3 := by
  obtain ⟨h5, hα⟩ := five_eq_zero_and_root_sq
  have hpow : (1 + AdjoinRoot.of (X ^ 2 - C (4 : ZMod 5)) 1 * AdjoinRoot.root _ :
      ZMod.AdjoinSqrt 5 4) ^ 2 = AdjoinRoot.of _ 2 * AdjoinRoot.root _ + AdjoinRoot.of _ 0 := by
    rw [map_one, map_zero, map_ofNat (AdjoinRoot.of (X ^ 2 - C (4 : ZMod 5))) 2]
    linear_combination hα + h5
  have hinv : (2 : ZMod 5)⁻¹ = 3 := inv_eq_of_mul_eq_one_right (by decide)
  simp only [ZMod.cipollaTrial, Nat.reduceSub, Nat.reduceDiv]
  rw [hpow, modByMonicHom_linear]
  simp only [coeff_add, coeff_C_mul_X, coeff_C, one_ne_zero, zero_ne_one, if_true, if_false,
    add_zero, div_eq_mul_inv, hinv]
  decide

/-- For `p = 5`, `a = 4` and `z = 2`,
`(1 + 2α)² = 2 + 4α`, so `u = 2`, `v = 4`, and the first candidate `−2/4 = 2` is a square root.
See more: Stein, *Elementary Number Theory*, §4.5, unnumbered (prose).
Catalogue: nt-con-cipolla-s-algorithm. -/
theorem cipollaTrial_five_four_two : ZMod.cipollaTrial 5 4 2 = some 2 := by
  obtain ⟨h5, hα⟩ := five_eq_zero_and_root_sq
  have hpow : (1 + AdjoinRoot.of (X ^ 2 - C (4 : ZMod 5)) 2 * AdjoinRoot.root _ :
      ZMod.AdjoinSqrt 5 4) ^ 2 = AdjoinRoot.of _ 4 * AdjoinRoot.root _ + AdjoinRoot.of _ 2 := by
    rw [map_ofNat (AdjoinRoot.of (X ^ 2 - C (4 : ZMod 5))) 2,
      map_ofNat (AdjoinRoot.of (X ^ 2 - C (4 : ZMod 5))) 4]
    linear_combination 4 * hα + 3 * h5
  have hinv : (4 : ZMod 5)⁻¹ = 4 := inv_eq_of_mul_eq_one_right (by decide)
  simp only [ZMod.cipollaTrial, Nat.reduceSub, Nat.reduceDiv]
  rw [hpow, modByMonicHom_linear]
  simp only [coeff_add, coeff_C_mul_X, coeff_C, one_ne_zero, zero_ne_one, if_true, if_false,
    add_zero, zero_add, div_eq_mul_inv, hinv]
  decide

/-- Correctness of `nt-con-cipolla-s-algorithm`: every value returned by a trial is a square root
of `a` modulo `p`.
See more: Stein, *Elementary Number Theory*, §4.5, unnumbered (prose).
Catalogue: nt-con-cipolla-s-algorithm. -/
theorem cipollaTrial_sq (p : ℕ) [Fact p.Prime] (a z b : ZMod p)
    (h : ZMod.cipollaTrial p a z = some b) : b ^ 2 = a := by
  simp only [ZMod.cipollaTrial] at h
  split_ifs at h
  simpa using List.find?_some h

/-- Degenerate case of `nt-con-cipolla-s-algorithm`: with `z = 0`, `(1 + 0α)^((p − 1)/2) = 1`
has `v = 0`, and the trial fails (the source takes `z` a unit).
See more: Stein, *Elementary Number Theory*, §4.5, unnumbered (prose).
Catalogue: nt-con-cipolla-s-algorithm. -/
theorem cipollaTrial_zero (p : ℕ) [Fact p.Prime] (a : ZMod p) :
    ZMod.cipollaTrial p a 0 = none := by
  have h : AdjoinRoot.modByMonicHom (monic_X_pow_sub_C a two_ne_zero)
      (1 : ZMod.AdjoinSqrt p a) = 1 := by
    rw [← map_one (AdjoinRoot.mk (X ^ 2 - C a)), AdjoinRoot.modByMonicHom_mk,
      modByMonic_eq_self_iff (monic_X_pow_sub_C a two_ne_zero), degree_one,
      degree_X_pow_sub_C two_pos]
    exact_mod_cast Nat.two_pos
  simp only [ZMod.cipollaTrial, map_zero, zero_mul, add_zero, one_pow, h, coeff_one,
    one_ne_zero, if_true, if_false]

/-- `5 = 1² + 2²` is a primitive representation,
`8 = 2² + 2²` is a representation that is not primitive, and `(1, 2)` does not represent `8`.
See more: Stein, *Elementary Number Theory*, Definition 5.7.3.
See more: Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture
de Weil* (1987), §2.6.2, unnumbered.
Catalogue: nt-def-primitive-representation. -/
theorem isPrimitiveSqAddSq_test :
    Nat.IsPrimitiveSqAddSq 5 1 2 ∧ ¬Nat.IsPrimitiveSqAddSq 8 2 2 ∧
      ¬Nat.IsPrimitiveSqAddSq 8 1 2 := by
  unfold Nat.IsPrimitiveSqAddSq
  decide

/-- Degenerate cases of `nt-def-primitive-representation`: `0` has no primitive representation
(its only representation is `0² + 0²`, and `gcd(0, 0) = 0`), while `1 = 1² + 0²` is primitive.
See more: Stein, *Elementary Number Theory*, Definition 5.7.3.
See more: Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture
de Weil* (1987), §2.6.2, unnumbered.
Catalogue: nt-def-primitive-representation. -/
theorem isPrimitiveSqAddSq_degenerate :
    (∀ x y : ℤ, ¬Nat.IsPrimitiveSqAddSq 0 x y) ∧ Nat.IsPrimitiveSqAddSq 1 1 0 := by
  refine ⟨fun x y ⟨h, hg⟩ => ?_, by unfold Nat.IsPrimitiveSqAddSq; decide⟩
  have hx : x ^ 2 = 0 := by push_cast at h; nlinarith [sq_nonneg x, sq_nonneg y]
  have hy : y ^ 2 = 0 := by push_cast at h; nlinarith [sq_nonneg x, sq_nonneg y]
  rw [pow_eq_zero_iff two_ne_zero] at hx hy
  subst hx hy
  simp at hg

/-- The class of an integer `a` is a unit modulo `n` exactly when `gcd(a, n) = 1`. -/
theorem isUnit_intCast_iff_gcd (n : ℕ) (a : ℤ) :
    IsUnit (a : ZMod n) ↔ Int.gcd a n = 1 := by
  rw [ZMod.coe_int_isUnit_iff_isCoprime, Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]

/-- The class of an integer `a` is a square modulo `n` exactly when `b² ≡ a (mod n)` for
some integer `b`. -/
theorem isSquare_intCast_iff_exists (n : ℕ) (a : ℤ) :
    IsSquare (a : ZMod n) ↔ ∃ b : ℤ, b ^ 2 ≡ a [ZMOD n] := by
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨b, rfl⟩ := ZMod.intCast_surjective r
    refine ⟨b, (ZMod.intCast_eq_intCast_iff _ _ _).1 ?_⟩
    push_cast
    rw [hr, sq]
  · rintro ⟨b, hb⟩
    refine ⟨(b : ZMod n), ?_⟩
    have := (ZMod.intCast_eq_intCast_iff _ _ _).2 hb
    push_cast at this
    rw [← this, sq]

/-- The notion in the integers, for every modulus `n` (composite or prime): `a` is a quadratic
residue modulo `n` exactly when `gcd(a, n) = 1` and `b² ≡ a (mod n)` for some integer `b`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §12.1. -/
theorem isQuadraticResidue_iff_gcd_and_exists (n : ℕ) (a : ℤ) :
    ZMod.IsQuadraticResidue n a ↔ Int.gcd a n = 1 ∧ ∃ b : ℤ, b ^ 2 ≡ a [ZMOD n] := by
  rw [ZMod.IsQuadraticResidue, isUnit_intCast_iff_gcd, isSquare_intCast_iff_exists]

/-- The notion in the integers, for every modulus `n`: `a` is a quadratic nonresidue modulo `n`
exactly when `gcd(a, n) = 1` and no integer `b` has `b² ≡ a (mod n)`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §12.1. -/
theorem isQuadraticNonresidue_iff_gcd_and_not_exists (n : ℕ) (a : ℤ) :
    ZMod.IsQuadraticNonresidue n a ↔ Int.gcd a n = 1 ∧ ¬∃ b : ℤ, b ^ 2 ≡ a [ZMOD n] := by
  rw [ZMod.IsQuadraticNonresidue, isUnit_intCast_iff_gcd, isSquare_intCast_iff_exists]

/-- A composite modulus where the Jacobi symbol does not decide: modulo `15`, `4 = 2²` is a
quadratic residue and `2` is a quadratic nonresidue, although the Jacobi symbol `(2/15)` is `1`. -/
theorem residue_mod_fifteen :
    ZMod.IsQuadraticResidue 15 4 ∧ ZMod.IsQuadraticNonresidue 15 2 ∧ jacobiSym 2 15 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isQuadraticResidue_iff_gcd_and_exists]
    exact ⟨by decide, 2, by decide⟩
  · refine ⟨?_, ?_⟩
    · rw [isUnit_intCast_iff_gcd]; decide
    · simp only [Int.cast_ofNat]
      unfold IsSquare
      decide
  · rw [jacobiSym.at_two (by decide)]
    decide

/-- Non-units modulo the composite `15`: `10 ≡ 5²` is a square but shares the factor `5` with
`15`, so it is neither a quadratic residue nor a quadratic nonresidue; `3` is not a square and
shares the factor `3`, so it is not a quadratic nonresidue either. -/
theorem nonunits_mod_fifteen :
    IsSquare ((10 : ℤ) : ZMod 15) ∧ ¬ZMod.IsQuadraticResidue 15 10 ∧
      ¬ZMod.IsQuadraticNonresidue 15 10 ∧ ¬IsSquare ((3 : ℤ) : ZMod 15) ∧
      ¬ZMod.IsQuadraticResidue 15 3 ∧ ¬ZMod.IsQuadraticNonresidue 15 3 := by
  refine ⟨⟨5, by decide⟩, fun h => ?_, fun h => ?_, ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd ((isUnit_intCast_iff_gcd 15 10).1 h.1) (by decide)
  · exact absurd ((isUnit_intCast_iff_gcd 15 10).1 h.1) (by decide)
  · simp only [Int.cast_ofNat]
    unfold IsSquare
    decide
  · exact absurd ((isUnit_intCast_iff_gcd 15 3).1 h.1) (by decide)
  · exact absurd ((isUnit_intCast_iff_gcd 15 3).1 h.1) (by decide)

/-- A prime power modulus: the quadratic residues modulo `8` are the integers `≡ 1 (mod 8)`, so
`17` is one (it is no square of an integer), and `3`, `5`, `7` are quadratic nonresidues. -/
theorem residue_mod_eight (a : ℤ) : ZMod.IsQuadraticResidue 8 a ↔ a % 8 = 1 := by
  have key : ∀ x : ZMod 8, (IsUnit x ∧ IsSquare x) ↔ x = 1 := by
    unfold IsSquare
    decide
  rw [ZMod.IsQuadraticResidue, key, ← Int.cast_one, ZMod.intCast_eq_intCast_iff,
    Int.ModEq]
  omega

/-- Quadratic nonresidues modulo `8`: the odd integers that are not `≡ 1 (mod 8)`. -/
theorem nonresidue_mod_eight (a : ℤ) :
    ZMod.IsQuadraticNonresidue 8 a ↔ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by
  have key : ∀ x : ZMod 8, (IsUnit x ∧ ¬IsSquare x) ↔ x = 3 ∨ x = 5 ∨ x = 7 := by
    unfold IsSquare
    decide
  have h3 : ((3 : ℤ) : ZMod 8) = 3 := by norm_num
  have h5 : ((5 : ℤ) : ZMod 8) = 5 := by norm_num
  have h7 : ((7 : ℤ) : ZMod 8) = 7 := by norm_num
  rw [ZMod.IsQuadraticNonresidue, key, ← h3, ← h5, ← h7, ZMod.intCast_eq_intCast_iff,
    ZMod.intCast_eq_intCast_iff, ZMod.intCast_eq_intCast_iff, Int.ModEq, Int.ModEq, Int.ModEq]
  omega

/-- The least modulus: modulo `1` every integer is a quadratic residue and none is a quadratic
nonresidue. -/
theorem residue_mod_one (a : ℤ) :
    ZMod.IsQuadraticResidue 1 a ∧ ¬ZMod.IsQuadraticNonresidue 1 a := by
  have h : ∀ x : ZMod 1, IsUnit x ∧ IsSquare x := by
    unfold IsSquare
    decide
  exact ⟨h _, fun hn => hn.2 (h _).2⟩

/-- The modulus `0`, outside the source's positive moduli: congruence modulo `0` is equality, so
the only quadratic residue is `1` and the only quadratic nonresidue is `-1`. -/
theorem residue_mod_zero (a : ℤ) :
    (ZMod.IsQuadraticResidue 0 a ↔ a = 1) ∧ (ZMod.IsQuadraticNonresidue 0 a ↔ a = -1) := by
  constructor
  · rw [isQuadraticResidue_iff_gcd_and_exists]
    constructor
    · rintro ⟨hg, b, hb⟩
      have hb' : b ^ 2 = a := by simpa [Int.ModEq] using hb
      have : a.natAbs = 1 := by simpa using hg
      rcases Int.natAbs_eq_iff.1 this with h | h
      · exact_mod_cast h
      · exfalso; rw [h] at hb'; push_cast at hb'; nlinarith [sq_nonneg b]
    · rintro rfl
      exact ⟨by simp, 1, by simp⟩
  · rw [isQuadraticNonresidue_iff_gcd_and_not_exists]
    constructor
    · rintro ⟨hg, hb⟩
      have : a.natAbs = 1 := by simpa using hg
      rcases Int.natAbs_eq_iff.1 this with h | h
      · exfalso; exact hb ⟨1, by simp [h]⟩
      · exact_mod_cast h
    · rintro rfl
      refine ⟨by simp, ?_⟩
      rintro ⟨b, hb⟩
      have hb' : b ^ 2 = -1 := by simpa [Int.ModEq] using hb
      nlinarith [sq_nonneg b]

end LegendreSymbolElementarySanity

namespace AliasAgreement.RingB
open Polynomial

/-- Agreement with Mathlib, restated from `Canon/Aliases`.
Node: nt-def-legendre-symbol. -/
theorem legendreSym_agreement (p : ℕ) [Fact p.Prime] (a : ℤ) :
    (legendreSym p a = 0 ↔ Int.gcd a p ≠ 1) ∧
      (legendreSym p a = 1 ↔ Int.gcd a p = 1 ∧ ∃ x : ℤ, x ^ 2 ≡ a [ZMOD p]) ∧
      (legendreSym p a = -1 ↔ Int.gcd a p = 1 ∧ ¬∃ x : ℤ, x ^ 2 ≡ a [ZMOD p]) := by
  first
  | exact Aliases.RingB.legendreSym_agreement
      (p := p)
      (a := a)
  | exact Aliases.RingB.legendreSym_agreement
      (p := p)
      (a := a) ..
  | (apply Aliases.RingB.legendreSym_agreement <;> assumption)

end AliasAgreement.RingB
