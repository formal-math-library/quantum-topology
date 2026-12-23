/-
Small Coxeter groups with every proper set of generators spanning a finite group.
-/
import Canon.Lemmas.Coxeter.SymmetricGroup
import Mathlib.Data.ZMod.QuotientGroup

/-!
# A square and a triangle of generators

Two kinds of Coxeter groups that are infinite although every proper set of generators spans a finite
subgroup: four generators in a square of entries `3`, which are of affine type, and three generators
with finite entries divisible by `3`, which are hyperbolic unless all entries are `3`.  Both groups
act on the integers, the `i`-th generator by the swaps of `x` and `x + 1` for the `x` with residue
`i` modulo the number of generators.

## Main results

* `ShortProofs.CoxeterTypes.infinite_of_square`: four generators in a square span an infinite group.
* `ShortProofs.CoxeterTypes.finite_closure_of_square`: any three of them span a finite group.
* `ShortProofs.CoxeterTypes.infinite_of_triangle`: three generators with entries divisible by `3`.
* `ShortProofs.CoxeterTypes.finite_closure_of_triangle`: any two of them span a finite group.
-/

namespace ShortProofs.CoxeterTypes

open Equiv

/-! ### Infinite groups -/

/-- A Coxeter group is infinite if it acts on some set so that a product of generators moves a point
to infinitely many places. -/
theorem infinite_of_orbit {B X : Type*} {M : CoxeterMatrix B} {f : B → Perm X} (hf : M.IsLiftable f)
    (l : List B) (x : ℕ → X) (hx : Function.Injective x)
    (h : ∀ n, (l.map f).prod (x n) = x (n + 1)) : Infinite M.Group := by
  let φ := M.toCoxeterSystem.lift ⟨f, hf⟩
  let w := (l.map M.toCoxeterSystem.simple).prod
  have hw : φ w = (l.map f).prod := by
    simp only [w, map_list_prod, List.map_map]
    congr 1
  have hpow : ∀ n, φ (w ^ n) (x 0) = x n := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', map_mul, Perm.mul_apply, ih, hw, h]
  refine Infinite.of_injective (fun n : ℕ => w ^ n) fun a b hab => hx ?_
  rw [← hpow a, ← hpow b]
  exact congrArg (fun g => φ g (x 0)) hab

/-- The swaps of `x` and `x + 1` for the `x` with residue `i` modulo `3`, where `(k, r)` stands for
`3 k + r`. -/
def swapThree : Fin 3 → Perm (ℤ × Fin 3) := fun i =>
  { toFun := fun x => ![![(x.1, 1), (x.1, 0), (x.1, 2)], ![(x.1, 0), (x.1, 2), (x.1, 1)],
      ![(x.1 - 1, 2), (x.1, 1), (x.1 + 1, 0)]] i x.2
    invFun := fun x => ![![(x.1, 1), (x.1, 0), (x.1, 2)], ![(x.1, 0), (x.1, 2), (x.1, 1)],
      ![(x.1 - 1, 2), (x.1, 1), (x.1 + 1, 0)]] i x.2
    left_inv := fun ⟨k, r⟩ => by fin_cases i <;> fin_cases r <;> simp
    right_inv := fun ⟨k, r⟩ => by fin_cases i <;> fin_cases r <;> simp }

/-- Three generators with all entries divisible by `3` span an infinite group. -/
theorem infinite_of_triangle {M : CoxeterMatrix (Fin 3)} (h : ∀ i j, i ≠ j → 3 ∣ M i j) :
    Infinite M.Group := by
  have h1 : ∀ i, swapThree i * swapThree i = 1 := fun i => Perm.ext fun x =>
    (swapThree i).left_inv x
  have h3 : ∀ i j, i ≠ j → (swapThree i * swapThree j) ^ 3 = 1 := fun i j hij => by
    refine Perm.ext fun ⟨k, r⟩ => ?_
    simp only [pow_succ, pow_zero, one_mul, Perm.mul_apply, Perm.one_apply]
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | fin_cases r <;> simp [swapThree]
  refine infinite_of_orbit (f := swapThree) (fun i j => ?_) [2, 1, 0] (fun n => ((n : ℤ), 0))
    (fun a b hab => by simpa using hab) fun n => by simp [swapThree]
  rcases eq_or_ne i j with rfl | hij
  · rw [M.diagonal, pow_one, h1]
  · obtain ⟨m, hm⟩ := h i j hij
    rw [hm, pow_mul, h3 i j hij, one_pow]

/-- The swaps of `x` and `x + 1` for the `x` with residue `i` modulo `4`, where `(k, r)` stands for
`4 k + r`. -/
def swapFour : Fin 4 → Perm (ℤ × Fin 4) := fun i =>
  { toFun := fun x => ![![(x.1, 1), (x.1, 0), (x.1, 2), (x.1, 3)],
      ![(x.1, 0), (x.1, 2), (x.1, 1), (x.1, 3)], ![(x.1, 0), (x.1, 1), (x.1, 3), (x.1, 2)],
      ![(x.1 - 1, 3), (x.1, 1), (x.1, 2), (x.1 + 1, 0)]] i x.2
    invFun := fun x => ![![(x.1, 1), (x.1, 0), (x.1, 2), (x.1, 3)],
      ![(x.1, 0), (x.1, 2), (x.1, 1), (x.1, 3)], ![(x.1, 0), (x.1, 1), (x.1, 3), (x.1, 2)],
      ![(x.1 - 1, 3), (x.1, 1), (x.1, 2), (x.1 + 1, 0)]] i x.2
    left_inv := fun ⟨k, r⟩ => by fin_cases i <;> fin_cases r <;> simp
    right_inv := fun ⟨k, r⟩ => by fin_cases i <;> fin_cases r <;> simp }

/-- Four generators in a square, with entries `3` at the sides and `2` at the diagonals, span an
infinite group. -/
theorem infinite_of_square {M : CoxeterMatrix (Fin 4)}
    (h : ∀ i j, i ≠ j → M i j = if i + 2 = j then 2 else 3) : Infinite M.Group := by
  have h1 : ∀ i, swapFour i * swapFour i = 1 := fun i => Perm.ext fun x =>
    (swapFour i).left_inv x
  refine infinite_of_orbit (f := swapFour) (fun i j => ?_) [3, 2, 1, 0] (fun n => ((n : ℤ), 0))
    (fun a b hab => by simpa using hab) fun n => by simp [swapFour]
  rcases eq_or_ne i j with rfl | hij
  · rw [M.diagonal, pow_one, h1]
  · rw [h i j hij]
    refine Perm.ext fun ⟨k, r⟩ => ?_
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | fin_cases r <;> simp [swapFour, pow_succ]

/-! ### Finite subgroups -/

section Group

variable {G : Type*} [Group G] {a b c : G}

/-- Two involutions whose product has finite order span a finite subgroup. -/
theorem finite_closure_pair (ha : a * a = 1) (hb : b * b = 1) {n : ℕ} (hn : n ≠ 0)
    (h : (a * b) ^ n = 1) : Finite (Subgroup.closure {a, b}) := by
  have hfin : IsOfFinOrder (a * b) :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨n, Nat.pos_of_ne_zero hn, h⟩
  have hz := hfin.finite_zpowers
  have hflip : ∀ k : ℤ, a * (a * b) ^ k = (a * b) ^ (-k) * a := fun k => by
    have : SemiconjBy a (a * b) (a * b)⁻¹ := by
      rw [SemiconjBy, mul_inv_rev, inv_eq_of_mul_eq_one_right ha, inv_eq_of_mul_eq_one_right hb,
        ← mul_assoc, ha, one_mul, mul_assoc, ha, mul_one]
    rw [zpow_neg, ← inv_zpow]
    exact this.zpow_right k
  have ha' : ∀ w, (∃ k : ℤ, w = (a * b) ^ k ∨ w = (a * b) ^ k * a) →
      ∃ k : ℤ, a * w = (a * b) ^ k ∨ a * w = (a * b) ^ k * a := by
    rintro _ ⟨k, rfl | rfl⟩
    · exact ⟨-k, Or.inr (hflip k)⟩
    · exact ⟨-k, Or.inl (by rw [← mul_assoc, hflip, mul_assoc, ha, mul_one])⟩
  have key : ∀ w ∈ Subgroup.closure {a, b}, ∃ k : ℤ, w = (a * b) ^ k ∨ w = (a * b) ^ k * a := by
    have hbw : ∀ w, (∃ k : ℤ, w = (a * b) ^ k ∨ w = (a * b) ^ k * a) →
        ∃ k : ℤ, b * w = (a * b) ^ k ∨ b * w = (a * b) ^ k * a := fun w hw => by
      have e : b * w = a * (a * b * w) := by rw [← mul_assoc, ← mul_assoc, ha, one_mul]
      rw [e]
      refine ha' _ ?_
      obtain ⟨k, rfl | rfl⟩ := hw
      · exact ⟨1 + k, Or.inl (by rw [zpow_one_add])⟩
      · exact ⟨1 + k, Or.inr (by rw [zpow_one_add, mul_assoc (a * b)])⟩
    intro w hw
    induction hw using Subgroup.closure_induction_left with
    | one => exact ⟨0, Or.inl (zpow_zero _).symm⟩
    | mul_left x hx y _ ih =>
      rcases hx with rfl | rfl
      · exact ha' _ ih
      · exact hbw _ ih
    | inv_mul_cancel x hx y _ ih =>
      rcases hx with rfl | rfl
      · rw [inv_eq_of_mul_eq_one_right ha]; exact ha' _ ih
      · rw [inv_eq_of_mul_eq_one_right hb]; exact hbw _ ih
  refine ((hz.union (hz.image (· * a))).subset fun w hw => ?_).to_subtype
  obtain ⟨k, rfl | rfl⟩ := key w hw
  · exact Or.inl ⟨k, rfl⟩
  · exact Or.inr ⟨_, ⟨k, rfl⟩, rfl⟩

/-- Three involutions with the relations of the symmetric group on four letters span a finite
subgroup. -/
theorem finite_closure_path (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1)
    (hab : (a * b) ^ 3 = 1) (hbc : (b * c) ^ 3 = 1) (hac : (a * c) ^ 2 = 1) :
    Finite (Subgroup.closure {a, b, c}) := by
  rw [SymmetricCoxeter.mul_pow_three_eq_one_iff ha hb] at hab
  rw [SymmetricCoxeter.mul_pow_three_eq_one_iff hb hc] at hbc
  rw [SymmetricCoxeter.mul_pow_two_eq_one_iff ha hc] at hac
  obtain ⟨φ, hφ⟩ := Perm.exists_lift_of_coxeter_relations ![a, b, c]
    (fun i => by fin_cases i <;> assumption)
    (fun i j hij => by fin_cases i <;> fin_cases j <;> first | exact hac | simp at hij)
    (fun i j hij => by fin_cases i <;> fin_cases j <;> first | exact hab | exact hbc | simp at hij)
  have hle : Subgroup.closure {a, b, c} ≤ φ.range := by
    rw [Subgroup.closure_le]
    rintro _ (rfl | rfl | rfl)
    exacts [⟨_, hφ 0⟩, ⟨_, hφ 1⟩, ⟨_, hφ 2⟩]
  have : Finite φ.range := Finite.of_surjective _ φ.rangeRestrict_surjective
  exact Finite.of_injective _ (Subgroup.inclusion_injective hle)

end Group

/-- Any three generators of a square of entries `3` span a finite subgroup. -/
theorem finite_closure_of_square {M : CoxeterMatrix (Fin 4)}
    (h : ∀ i j, i ≠ j → M i j = if i + 2 = j then 2 else 3) {T : Set (Fin 4)} (hT : T ≠ Set.univ) :
    Finite (Subgroup.closure (M.toCoxeterSystem.simple '' T)) := by
  obtain ⟨i, hi⟩ := (Set.ne_univ_iff_exists_notMem T).1 hT
  let s := M.toCoxeterSystem.simple
  have hs : ∀ j, s j * s j = 1 := M.toCoxeterSystem.simple_mul_simple_self
  have hp : ∀ j k m, M j k = m → (s j * s k) ^ m = 1 := fun j k _ e =>
    e ▸ M.toCoxeterSystem.simple_mul_simple_pow j k
  have hle : Subgroup.closure (s '' T) ≤ Subgroup.closure {s (i + 1), s (i + 2), s (i + 3)} := by
    refine Subgroup.closure_mono ?_
    rintro _ ⟨j, hj, rfl⟩
    have hji : j ≠ i := fun e => hi (e ▸ hj)
    have key : ∀ i j : Fin 4, j ≠ i → j = i + 1 ∨ j = i + 2 ∨ j = i + 3 := by decide
    have := key i j hji
    rcases this with rfl | rfl | rfl <;> simp
  have key : ∀ i : Fin 4, (i + 1 ≠ i + 2 ∧ i + 1 + 2 ≠ i + 2) ∧
      (i + 2 ≠ i + 3 ∧ i + 2 + 2 ≠ i + 3) ∧ i + 1 ≠ i + 3 ∧ i + 1 + 2 = i + 3 := by decide
  obtain ⟨h12, h23, h13⟩ := key i
  have h12' : M (i + 1) (i + 2) = 3 := (h _ _ h12.1).trans (if_neg h12.2)
  have h23' : M (i + 2) (i + 3) = 3 := (h _ _ h23.1).trans (if_neg h23.2)
  have h13' : M (i + 1) (i + 3) = 2 := (h _ _ h13.1).trans (if_pos h13.2)
  have : Finite (Subgroup.closure {s (i + 1), s (i + 2), s (i + 3)}) :=
    finite_closure_path (hs _) (hs _) (hs _) (hp _ _ _ h12') (hp _ _ _ h23') (hp _ _ _ h13')
  exact Finite.of_injective _ (Subgroup.inclusion_injective hle)

/-- Any two of three generators without infinite entries span a finite subgroup. -/
theorem finite_closure_of_triangle {M : CoxeterMatrix (Fin 3)} (h : ∀ i j, M i j ≠ 0)
    {T : Set (Fin 3)} (hT : T ≠ Set.univ) :
    Finite (Subgroup.closure (M.toCoxeterSystem.simple '' T)) := by
  obtain ⟨i, hi⟩ := (Set.ne_univ_iff_exists_notMem T).1 hT
  let s := M.toCoxeterSystem.simple
  have hle : Subgroup.closure (s '' T) ≤ Subgroup.closure {s (i + 1), s (i + 2)} := by
    refine Subgroup.closure_mono ?_
    rintro _ ⟨j, hj, rfl⟩
    have key : ∀ i j : Fin 3, j ≠ i → j = i + 1 ∨ j = i + 2 := by decide
    rcases key i j fun e => hi (e ▸ hj) with rfl | rfl <;> simp
  have := finite_closure_pair (M.toCoxeterSystem.simple_mul_simple_self (i + 1))
    (M.toCoxeterSystem.simple_mul_simple_self (i + 2)) (h _ _)
    (M.toCoxeterSystem.simple_mul_simple_pow (i + 1) (i + 2))
  exact Finite.of_injective _ (Subgroup.inclusion_injective hle)

end ShortProofs.CoxeterTypes
