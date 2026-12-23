import Canon.NumberTheory.PrimalityTest.AKS
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Finite.Basic

open Polynomial

namespace PrimalityTestAKSSanity

/-- For `f ≠ 0` over a finite field `K`, `K[X]/(f)` has `|K| ^ deg f` elements. -/
theorem natCard_adjoinRoot {K : Type*} [Field K] [Finite K] {f : K[X]} (hf : f ≠ 0) :
    Nat.card (AdjoinRoot f) = Nat.card K ^ f.natDegree := by
  have := (AdjoinRoot.powerBasis hf).finite
  rw [Module.natCard_eq_pow_finrank (K := K), (AdjoinRoot.powerBasis hf).finrank,
    AdjoinRoot.powerBasis_dim]

/-- `X² + 1` has degree `2` over `ℤ_3`. -/
theorem natDegree_X_sq_add_one : (X ^ 2 + 1 : (ZMod 3)[X]).natDegree = 2 := by
  compute_degree!

/-- `X² + 1` is irreducible over `ℤ_3`: it has degree `2` and no root. -/
theorem irreducible_X_sq_add_one : Irreducible (X ^ 2 + 1 : (ZMod 3)[X]) := by
  refine irreducible_of_degree_le_three_of_not_isRoot (by rw [natDegree_X_sq_add_one]; decide)
    fun x => ?_
  simp only [IsRoot, eval_add, eval_pow, eval_X, eval_one]
  revert x
  decide

/-- `Q_4 = X² + 1` over `ℤ_3`. -/
theorem cyclotomic_four_zmod_three : cyclotomic 4 (ZMod 3) = X ^ 2 + 1 := by
  rw [show (4 : ℕ) = 2 ^ (1 + 1) from rfl, cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]
  simp [Finset.sum_range_succ]
  ring

/-- `3 = 0` in `ℤ_3[X]`. -/
theorem three_eq_zero_zmod_three : (3 : (ZMod 3)[X]) = 0 := by
  exact_mod_cast CharP.cast_eq_zero (ZMod 3)[X] 3

/-- `2 = 0` in `ℤ_2[X]`. -/
theorem two_eq_zero_zmod_two : (2 : (ZMod 2)[X]) = 0 := by
  exact_mod_cast CharP.cast_eq_zero (ZMod 2)[X] 2

/-- `ℤ_3 = ZMod 3` has `3` elements and `F_3[X]/(X² + 1) = AdjoinRoot (X² + 1)` has `3²`. -/
theorem zmod_adjoinRoot_card : Nat.card (ZMod 3) = 3 ∧
    Nat.card (AdjoinRoot (X ^ 2 + 1 : (ZMod 3)[X])) = 3 ^ 2 := by
  refine ⟨Nat.card_zmod 3, ?_⟩
  rw [natCard_adjoinRoot irreducible_X_sq_add_one.ne_zero, Nat.card_zmod, natDegree_X_sq_add_one]

/-- `X⁴ = 4 (mod X⁴ − 1, 3)`, which is the equation `X⁴ = 4` in `ℤ_3[X]/(X⁴ − 1)`. -/
theorem modEqModulo_X_pow_four : ModEqModulo 3 (X ^ 4 - 1) (X ^ 4) 4 ∧
    AdjoinRoot.mk (X ^ 4 - 1 : (ZMod 3)[X]) (X ^ 4) = AdjoinRoot.mk _ 4 := by
  have key : AdjoinRoot.mk (X ^ 4 - 1 : (ZMod 3)[X]) (X ^ 4) = AdjoinRoot.mk _ 4 := by
    rw [AdjoinRoot.mk_eq_mk]
    exact ⟨1, by linear_combination (-1 : (ZMod 3)[X]) * three_eq_zero_zmod_three⟩
  refine ⟨?_, key⟩
  simpa [ModEqModulo] using key

/-- `X⁴ = 2 (mod X⁴ − 1, 3)` fails: at `X = 1` it would give `1 = 2` in `ℤ_3`. -/
theorem not_modEqModulo_X_pow_four_two : ¬ ModEqModulo 3 (X ^ 4 - 1) (X ^ 4) 2 := by
  intro hm
  simp only [ModEqModulo, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat,
    AdjoinRoot.mk_eq_mk] at hm
  have := eval_dvd (x := (1 : ZMod 3)) hm
  simp only [eval_sub, eval_pow, eval_X, eval_one, one_pow, sub_self, zero_dvd_iff,
    eval_ofNat] at this
  exact absurd this (by decide)

/-- At `h = X^r − 1`, `(X + j)^n = X^n + j (mod X^r − 1, n)` is the congruence `Nat.AKSCongruence`
of step (5) of the algorithm. -/
theorem modEqModulo_iff_aksCongruence (n r j : ℕ) :
    ModEqModulo n (X ^ r - 1) ((X + C (j : ℤ)) ^ n) (X ^ n + C (j : ℤ)) ↔
      Nat.AKSCongruence n r j := by
  simp only [ModEqModulo, AdjoinRoot.mk_eq_mk, Nat.AKSCongruence, Polynomial.map_pow,
    Polynomial.map_add, Polynomial.map_X, eq_intCast, Int.cast_natCast, Polynomial.map_natCast,
    C_eq_natCast]

/-- From the source: a prime `p` is introspective for `X + a`, for every `r` and `a`. -/
theorem isIntrospective_prime_X_add_C (p r : ℕ) (hp : p.Prime) (a : ℤ) :
    IsIntrospective p r (X + C a) p := by
  have := Fact.mk hp
  simp only [IsIntrospective, ModEqModulo, Polynomial.map_pow, Polynomial.map_add,
    Polynomial.map_X, Polynomial.map_C, add_comp, X_comp, C_comp]
  rw [add_pow_char, ← C_pow, ZMod.pow_card]

/-- `3` is introspective for `X + 1` modulo `(X − 1, 2)`: `(X + 1)³ − (X³ + 1) = X(X + 1)` in
`ℤ_2[X]`, divisible by `X − 1` but not zero. -/
theorem isIntrospective_two_one_three : IsIntrospective 2 1 (X + 1) 3 := by
  simp only [IsIntrospective, ModEqModulo, Polynomial.map_pow, Polynomial.map_add,
    Polynomial.map_X, Polynomial.map_one, add_comp, X_comp, one_comp, AdjoinRoot.mk_eq_mk]
  exact ⟨X, by linear_combination (X ^ 2 + 2 * X : (ZMod 2)[X]) * two_eq_zero_zmod_two⟩

/-- `2` is not introspective for `X + 1` modulo `(X⁴ − 1, 3)`: `(X + 1)² − (X² + 1) = 2X` is `2`
at `X = 1`, a root of `X⁴ − 1`. -/
theorem not_isIntrospective_three_four_two : ¬ IsIntrospective 3 4 (X + 1) 2 := by
  intro hm
  simp only [IsIntrospective, ModEqModulo, Polynomial.map_pow, Polynomial.map_add,
    Polynomial.map_X, Polynomial.map_one, add_comp, X_comp, one_comp,
    AdjoinRoot.mk_eq_mk] at hm
  have := eval_dvd (x := (1 : ZMod 3)) hm
  simp only [eval_sub, eval_add, eval_pow, eval_X, eval_one, one_pow, sub_self,
    zero_dvd_iff] at this
  exact absurd this (by decide)

/-- For `n = 6`, `p = 2`, `r = 7`, the residue `n/p = 3` lies in `G`. -/
theorem three_mem_aksResidues : (3 : ZMod 7) ∈ ZMod.aksResidues 6 2 7 :=
  Submonoid.subset_closure (Or.inl (by decide))

/-- For `n = 6`, `p = 2`, `r = 7`, `G` is the submonoid of `ℤ_7` generated by `3` and `2`. -/
theorem aksResidues_six_two_seven :
    ZMod.aksResidues 6 2 7 = Submonoid.closure {3, 2} := by
  rw [ZMod.aksResidues, show ((6 / 2 : ℕ) : ZMod 7) = 3 by decide, Nat.cast_ofNat]

/-- For `n = p = 2`, `r = 7`, `G = ⟨2⟩ = {1, 2, 4}` misses `3`: every element `x` has `x³ = 1`. -/
theorem three_not_mem_aksResidues_two : (3 : ZMod 7) ∉ ZMod.aksResidues 2 2 7 := by
  intro h
  have key : ∀ x ∈ ZMod.aksResidues 2 2 7, x ^ 3 = 1 := by
    intro x hx
    induction hx using Submonoid.closure_induction with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> decide
    | one => exact one_pow 3
    | mul x y _ _ hx hy => rw [mul_pow, hx, hy, one_mul]
  exact absurd (key 3 h) (by decide)

/-- `h = X² + 1`, an irreducible factor (in fact all) of `Q_4` over `F_3`. -/
noncomputable def cyclotomicFactorThreeFour : CyclotomicFactor 3 4 where
  toPolynomial := X ^ 2 + 1
  irreducible := irreducible_X_sq_add_one
  dvd_cyclotomic := by rw [cyclotomic_four_zmod_three]

/-- The field `F = F_3[X]/(X² + 1)`. -/
abbrev F9 : Type := AdjoinRoot cyclotomicFactorThreeFour.toPolynomial

/-- In `F = F_3[X]/(X² + 1)`, `X² + 1 = 0`. -/
theorem root_sq_add_one :
    AdjoinRoot.root cyclotomicFactorThreeFour.toPolynomial ^ 2 + 1 = 0 := by
  have : AdjoinRoot.mk cyclotomicFactorThreeFour.toPolynomial (X ^ 2 + 1) = 0 :=
    AdjoinRoot.mk_self
  simpa [AdjoinRoot.mk_X] using this

/-- `F = F_3[X]/(X² + 1)` has `3² = 9` elements (`d = deg h = o_4(3) = 2`). -/
theorem natCard_threeFour : Nat.card F9 = 9 := by
  rw [natCard_adjoinRoot cyclotomicFactorThreeFour.irreducible.ne_zero, Nat.card_zmod]
  change 3 ^ (X ^ 2 + 1 : (ZMod 3)[X]).natDegree = 9
  rw [natDegree_X_sq_add_one]
  norm_num

/-- `X` is a primitive `4`-th root of unity in `F = F_3[X]/(X² + 1)`. -/
theorem orderOf_root_threeFour :
    orderOf (AdjoinRoot.root cyclotomicFactorThreeFour.toPolynomial) = 4 := by
  have hr := root_sq_add_one
  refine orderOf_eq_prime_pow (p := 2) (n := 1) ?_ ?_
  · rw [pow_one, eq_neg_of_add_eq_zero_left hr]
    intro h
    apply (show (-1 : ZMod 3) ≠ 1 by decide)
    apply (algebraMap (ZMod 3) F9).injective
    simpa using h
  · linear_combination (AdjoinRoot.root cyclotomicFactorThreeFour.toPolynomial ^ 2 - 1) * hr

/-- `X − 1` is not an irreducible factor of `Q_4` over `F_3`, though it divides `X⁴ − 1`. -/
theorem cyclotomicFactor_ne_X_sub_one (h : CyclotomicFactor 3 4) : h.toPolynomial ≠ X - 1 := by
  intro he
  have hd := h.dvd_cyclotomic
  rw [he, cyclotomic_four_zmod_three, ← C_1, dvd_iff_isRoot] at hd
  have : ¬ IsRoot (X ^ 2 + 1 : (ZMod 3)[X]) 1 := by
    simp only [IsRoot, eval_add, eval_pow, eval_X, eval_one]
    decide
  exact this hd

/-- Degenerate case: for `r = 0` (`Q_0 = 1`) there is no irreducible factor, so the type of
choices of `h` is empty, for every `p`. -/
theorem isEmpty_cyclotomicFactor_zero (p : ℕ) : IsEmpty (CyclotomicFactor p 0) :=
  ⟨fun h => h.irreducible.not_isUnit
    (isUnit_of_dvd_one (by simpa only [cyclotomic_zero] using h.dvd_cyclotomic))⟩

/-- With `ℓ = 1`, `X + 1` lies in `𝒢`. -/
theorem root_add_one_mem_aksResidues_one :
    AdjoinRoot.root cyclotomicFactorThreeFour.toPolynomial + 1 ∈
      cyclotomicFactorThreeFour.aksResidues 1 :=
  Submonoid.subset_closure ⟨1, Set.mem_Iic.2 le_rfl, by simp⟩

/-- With `ℓ = 1`, `𝒢` is the submonoid of `F` generated by `X` and `X + 1`. -/
theorem aksResidues_threeFour_one : cyclotomicFactorThreeFour.aksResidues 1 =
    Submonoid.closure {AdjoinRoot.root cyclotomicFactorThreeFour.toPolynomial,
      AdjoinRoot.root cyclotomicFactorThreeFour.toPolynomial + 1} := by
  have hI : Set.Iic 1 = ({0, 1} : Set ℕ) := by
    ext k
    simp only [Set.mem_Iic, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  rw [CyclotomicFactor.aksResidues, hI, Set.image_pair]
  simp

/-- With `ℓ = 0`, `𝒢 = ⟨X⟩` misses `X + 1`: every element has fourth power `1`, while
`(X + 1)⁴ = −4 = 2` in `F_9`. -/
theorem root_add_one_not_mem_aksResidues_zero :
    AdjoinRoot.root cyclotomicFactorThreeFour.toPolynomial + 1 ∉
      cyclotomicFactorThreeFour.aksResidues 0 := by
  have hr := root_sq_add_one
  set x := AdjoinRoot.root cyclotomicFactorThreeFour.toPolynomial
  intro h
  have key : ∀ y ∈ cyclotomicFactorThreeFour.aksResidues 0, y ^ 4 = 1 := by
    intro y hy
    induction hy using Submonoid.closure_induction with
    | mem y hy =>
      obtain ⟨a, ha, rfl⟩ := hy
      obtain rfl : a = 0 := Nat.le_zero.1 ha
      simp only [Nat.cast_zero, add_zero]
      linear_combination (x ^ 2 - 1) * hr
    | one => exact one_pow 4
    | mul y z _ _ hy hz => rw [mul_pow, hy, hz, one_mul]
  have h4 : (x + 1) ^ 4 = -4 := by linear_combination (x ^ 2 + 4 * x + 5) * hr
  have := key _ h
  rw [h4] at this
  apply (show (-4 : ZMod 3) ≠ 1 by decide)
  apply (algebraMap (ZMod 3) F9).injective
  rw [map_neg, map_ofNat, map_one]
  exact this

end PrimalityTestAKSSanity
