import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# The Ore condition for algebras with a basis of monomials

Let `T` be an algebra without zero divisors over a nontrivial commutative ring `R`, and suppose
that `T` has an `R`-basis `e` indexed by a commutative additive monoid `Λ` such that every
product `e x * e y` is a scalar multiple of `e (x + y)`. Quantum tori, quantum affine spaces,
Chekhov–Fock algebras and the based quantum tori of quantum cluster algebras are of this kind.
Then any two nonzero elements of `T` have a nonzero common left multiple and a nonzero common
right multiple.

The proof is a growth count. If `a` and `b` had no common left multiple, then for every finite
set `S` of exponents containing the supports of `a` and `b` the products `e x * a` and
`e x * b`, with `x` in the `n`-fold sumset of `S`, would be linearly independent inside the
span of the `e y` with `y` in the `(n + 1)`-fold sumset. So the sumsets would at least double
in size at every step, whereas in a commutative monoid they grow polynomially.

No finiteness hypothesis on `Λ` and no Noetherian hypothesis on `T` is needed, and `R` need not
be a field.
-/

open scoped Pointwise

namespace MonomialBasis

/-- Every element of the `n`-fold sumset of a finite set `S` in a commutative monoid is a
combination of the elements of `S` with natural coefficients at most `n`. -/
theorem exists_coeff_of_mem_nsmul {Λ : Type*} [AddCommMonoid Λ] [DecidableEq Λ] (S : Finset Λ)
    (n : ℕ) {x : Λ} (hx : x ∈ n • S) :
    ∃ c : S → Fin (n + 1), x = ∑ t : S, (c t : ℕ) • (t : Λ) := by
  induction n generalizing x with
  | zero =>
    refine ⟨fun _ => 0, ?_⟩
    simpa using hx
  | succ n ih =>
    rw [succ_nsmul, Finset.mem_add] at hx
    obtain ⟨y, hy, s, hs, rfl⟩ := hx
    obtain ⟨c, rfl⟩ := ih hy
    refine ⟨fun t => if t = ⟨s, hs⟩ then (c t).succ else (c t).castSucc, ?_⟩
    have key : ∀ t : S,
        ((if t = ⟨s, hs⟩ then (c t).succ else (c t).castSucc : Fin (n + 2)) : ℕ) • (t : Λ)
          = (c t : ℕ) • (t : Λ) + if t = ⟨s, hs⟩ then s else 0 := by
      intro t
      split_ifs with h
      · subst h
        simp [succ_nsmul]
      · simp
    simp only [key, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- Polynomial growth of iterated sumsets in a commutative monoid: the `n`-fold sumset of a
finite set `S` has at most `(n + 1) ^ #S` elements. -/
theorem card_nsmul_le {Λ : Type*} [AddCommMonoid Λ] [DecidableEq Λ] (S : Finset Λ) (n : ℕ) :
    (n • S).card ≤ (n + 1) ^ S.card := by
  have h : n • S ⊆ Finset.image (fun c : S → Fin (n + 1) => ∑ t : S, (c t : ℕ) • (t : Λ))
      Finset.univ := by
    intro x hx
    obtain ⟨c, rfl⟩ := exists_coeff_of_mem_nsmul S n hx
    exact Finset.mem_image_of_mem _ (Finset.mem_univ c)
  calc (n • S).card ≤ _ := Finset.card_le_card h
    _ ≤ (Finset.univ : Finset (S → Fin (n + 1))).card := Finset.card_image_le
    _ = (n + 1) ^ S.card := by simp

/-- Exponentials outgrow polynomials: for every exponent `m` some `n` has
`(n + 1) ^ m < 2 ^ n`. -/
theorem exists_pow_lt_two_pow (m : ℕ) : ∃ n : ℕ, (n + 1) ^ m < 2 ^ n := by
  have h1 : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
  have h2 : (m + 1) * (m + 1) ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul h1 h1
  have e : 2 ^ (2 * m + 2) = 4 * (2 ^ m * 2 ^ m) := by ring
  have h3 : (2 * m + 2) * m < 2 ^ (2 * m + 2) - 1 := by
    rw [e]
    have : (2 * m + 2) * m + 2 ≤ 4 * (2 ^ m * 2 ^ m) := by nlinarith
    omega
  refine ⟨2 ^ (2 * m + 2) - 1, ?_⟩
  have hpos : 0 < 2 ^ (2 * m + 2) := by positivity
  rw [Nat.sub_add_cancel hpos, ← pow_mul]
  exact Nat.pow_lt_pow_right (by norm_num) h3

variable {R T Λ : Type*} [CommRing R] [Nontrivial R] [Ring T] [Algebra R T] [AddCommMonoid Λ]

/-- In an algebra with a basis of monomials indexed by a commutative monoid, if only the zero
pair `(u, v)` solves `u * a = v * b`, then the iterated sumsets of the joint support of `a` and
`b` at least double in size at every step. -/
theorem two_mul_card_nsmul_le [DecidableEq Λ] (e : Module.Basis Λ R T)
    (he : ∀ x y, ∃ c : R, e x * e y = c • e (x + y)) {a b : T}
    (key : ∀ u v : T, u * a = v * b → u = 0 ∧ v = 0) (n : ℕ) :
    2 * (n • ((e.repr a).support ∪ (e.repr b).support)).card
      ≤ ((n + 1) • ((e.repr a).support ∪ (e.repr b).support)).card := by
  classical
  set S := (e.repr a).support ∪ (e.repr b).support with hS
  let F : (↥(n • S)) ⊕ (↥(n • S)) → T :=
    Sum.elim (fun x => e x * a) (fun x => e x * b)
  have hli : LinearIndependent R F := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fintype.sum_sum_type] at hg
    simp only [F, Sum.elim_inl, Sum.elim_inr] at hg
    have h1 : (∑ x : ↥(n • S), g (Sum.inl x) • e (x : Λ)) * a
        = (-∑ x : ↥(n • S), g (Sum.inr x) • e (x : Λ)) * b := by
      rw [neg_mul, eq_neg_iff_add_eq_zero, Finset.sum_mul, Finset.sum_mul]
      simpa only [smul_mul_assoc] using hg
    obtain ⟨hu, hv⟩ := key _ _ h1
    rw [neg_eq_zero] at hv
    have hli' : LinearIndependent R (fun x : ↥(n • S) => e (x : Λ)) :=
      e.linearIndependent.comp _ Subtype.val_injective
    rw [Fintype.linearIndependent_iff] at hli'
    rintro (x | x)
    · exact hli' (fun x => g (Sum.inl x)) hu x
    · exact hli' (fun x => g (Sum.inr x)) hv x
  have hmem : ∀ (x : Λ) (t : T), x ∈ n • S → (e.repr t).support ⊆ S →
      e x * t ∈ Submodule.span R (↑(((n + 1) • S).image e) : Set T) := by
    intro x t hx ht
    have ht' : e x * t = ∑ s ∈ (e.repr t).support, e x * ((e.repr t) s • e s) := by
      conv_lhs => rw [← e.linearCombination_repr t, Finsupp.linearCombination_apply,
        Finsupp.sum, Finset.mul_sum]
    rw [ht']
    refine Submodule.sum_mem _ fun s hs => ?_
    obtain ⟨c, hc⟩ := he x s
    rw [mul_smul_comm, hc]
    refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ?_))
    rw [Finset.coe_image]
    refine Set.mem_image_of_mem _ ?_
    rw [Finset.mem_coe, succ_nsmul]
    exact Finset.add_mem_add hx (ht hs)
  have hspan : Set.range F ≤ Submodule.span R (↑(((n + 1) • S).image e) : Set T) := by
    rintro _ ⟨x | x, rfl⟩
    · exact hmem x a x.2 Finset.subset_union_left
    · exact hmem x b x.2 Finset.subset_union_right
  have hcard := linearIndependent_le_span_aux' F hli _ hspan
  simp only [Fintype.card_sum, Finset.coe_sort_coe, Fintype.card_coe] at hcard
  calc 2 * (n • S).card = (n • S).card + (n • S).card := two_mul _
    _ ≤ (((n + 1) • S).image e).card := hcard
    _ ≤ ((n + 1) • S).card := Finset.card_image_le

variable [NoZeroDivisors T]

/-- **Left Ore condition from polynomial growth.** Let `T` be an algebra without zero divisors
over a nontrivial commutative ring `R`, with an `R`-basis `e` indexed by a commutative monoid
such that `e x * e y` is a scalar multiple of `e (x + y)`. Then any two nonzero elements `a`,
`b` of `T` have nonzero left multiples `u * a = v * b`. -/
theorem exists_left_common_multiple (e : Module.Basis Λ R T)
    (he : ∀ x y, ∃ c : R, e x * e y = c • e (x + y)) {a b : T} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ u v : T, u ≠ 0 ∧ v ≠ 0 ∧ u * a = v * b := by
  classical
  by_contra hcon
  push Not at hcon
  have key : ∀ u v : T, u * a = v * b → u = 0 ∧ v = 0 := by
    intro u v h
    by_cases hu : u = 0
    · subst hu
      rw [zero_mul] at h
      exact ⟨rfl, (mul_eq_zero.mp h.symm).resolve_right hb⟩
    · by_cases hv : v = 0
      · subst hv
        rw [zero_mul] at h
        exact absurd ((mul_eq_zero.mp h).resolve_right ha) hu
      · exact absurd h (hcon u v hu hv)
  set S := (e.repr a).support ∪ (e.repr b).support with hS
  have hgrow : ∀ n : ℕ, 2 ^ n ≤ (n • S).card := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc 2 ^ (n + 1) = 2 * 2 ^ n := pow_succ' 2 n
        _ ≤ 2 * (n • S).card := Nat.mul_le_mul_left 2 ih
        _ ≤ ((n + 1) • S).card := two_mul_card_nsmul_le e he key n
  obtain ⟨n, hn⟩ := exists_pow_lt_two_pow S.card
  exact absurd ((hgrow n).trans (card_nsmul_le S n)) (not_le.mpr hn)

/-- **Right Ore condition from polynomial growth**: under the hypotheses of
`exists_left_common_multiple`, any two nonzero elements `a`, `b` have nonzero right multiples
`a * u = b * v`. -/
theorem exists_right_common_multiple (e : Module.Basis Λ R T)
    (he : ∀ x y, ∃ c : R, e x * e y = c • e (x + y)) {a b : T} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ u v : T, u ≠ 0 ∧ v ≠ 0 ∧ a * u = b * v := by
  have he' : ∀ x y, ∃ c : R, (e.map (MulOpposite.opLinearEquiv R)) x *
      (e.map (MulOpposite.opLinearEquiv R)) y
        = c • (e.map (MulOpposite.opLinearEquiv R)) (x + y) := by
    intro x y
    obtain ⟨c, hc⟩ := he y x
    refine ⟨c, ?_⟩
    simp only [Module.Basis.map_apply, MulOpposite.coe_opLinearEquiv]
    rw [← MulOpposite.op_mul, hc, add_comm, MulOpposite.op_smul]
  obtain ⟨u, v, hu, hv, h⟩ := exists_left_common_multiple
    (e.map (MulOpposite.opLinearEquiv R)) he'
    (a := MulOpposite.op a) (b := MulOpposite.op b) (by simpa using ha) (by simpa using hb)
  refine ⟨u.unop, v.unop, by simpa using hu, by simpa using hv, ?_⟩
  simpa using congrArg MulOpposite.unop h

/-- The left Ore condition in the form that Mathlib's `OreLocalization.OreSet` asks of the
non-zero-divisors: for every `r` and every non-zero-divisor `s` there are `r'` and a
non-zero-divisor `s'` with `s' * r = r' * s`. -/
theorem exists_mul_eq_mul_nonZeroDivisors (e : Module.Basis Λ R T)
    (he : ∀ x y, ∃ c : R, e x * e y = c • e (x + y)) (r : T) (s : nonZeroDivisors T) :
    ∃ (r' : T) (s' : nonZeroDivisors T), (s' : T) * r = r' * s := by
  by_cases hr : r = 0
  · exact ⟨0, 1, by simp [hr]⟩
  · have : Nontrivial T := nontrivial_of_ne r 0 hr
    obtain ⟨u, v, hu, -, h⟩ := exists_left_common_multiple e he hr
      (nonZeroDivisors.ne_zero s.2)
    exact ⟨v, ⟨u, mem_nonZeroDivisors_of_ne_zero hu⟩, h⟩

end MonomialBasis
