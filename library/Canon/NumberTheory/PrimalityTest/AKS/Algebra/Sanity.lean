import Canon.NumberTheory.PrimalityTest.AKS.Algebra
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

open Polynomial

namespace PrimalityTestAKSAlgebraSanity

/-- `7` is prime. -/
instance fact_prime_seven : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

/-- In `ℤ_p[X]/(X^r − 1)`, `ξ^r = 1`. -/
theorem root_pow_self (p r : ℕ) : AdjoinRoot.root (X ^ r - 1 : (ZMod p)[X]) ^ r = 1 := by
  have h := AdjoinRoot.mk_self (f := (X ^ r - 1 : (ZMod p)[X]))
  rwa [map_sub, map_pow, AdjoinRoot.mk_X, map_one, sub_eq_zero] at h

/-- For `p` prime, a nonzero polynomial of degree `< r` does not vanish modulo `X^r − 1`. -/
theorem mk_ne_zero_of_natDegree_lt {p r : ℕ} [Fact p.Prime] {g : (ZMod p)[X]} (hg : g ≠ 0)
    (hdeg : g.natDegree < r) : AdjoinRoot.mk (X ^ r - 1 : (ZMod p)[X]) g ≠ 0 := by
  rw [Ne, AdjoinRoot.mk_eq_zero]
  intro h
  refine hg (eq_zero_of_dvd_of_natDegree_lt h ?_)
  rwa [← C_1, natDegree_X_pow_sub_C]

/-- `2 = 0` in `ℤ_2[X]/(X^r − 1)`. -/
theorem two_eq_zero (r : ℕ) : (2 : AdjoinRoot (X ^ r - 1 : (ZMod 2)[X])) = 0 := by
  have h := congrArg (algebraMap (ZMod 2) (AdjoinRoot (X ^ r - 1 : (ZMod 2)[X])))
    (show (2 : ZMod 2) = 0 from rfl)
  rwa [map_ofNat, map_zero] at h

/-- `2` is a primitive `4`-th root of unity in `ℤ_5`. -/
theorem isPrimitiveRoot_two_zmod_five : IsPrimitiveRoot (2 : ZMod 5) 4 :=
  IsPrimitiveRoot.mk_of_lt _ (by norm_num) (by decide) fun l hl hl4 => by
    interval_cases l <;> decide

/-- `4 = −1` is a primitive square root of unity in `ℤ_5`. -/
theorem isPrimitiveRoot_four_zmod_five : IsPrimitiveRoot (4 : ZMod 5) 2 :=
  IsPrimitiveRoot.mk_of_lt _ (by norm_num) (by decide) fun l hl hl2 => by
    interval_cases l
    decide

/-- `2 ∈ Z(5)`. -/
theorem two_mem_coprimeSubmonoid_five : 2 ∈ Nat.coprimeSubmonoid 5 := by
  simp [Nat.coprimeSubmonoid, Nat.Coprime]

/-- `3 ∈ Z(7)`. -/
theorem three_mem_coprimeSubmonoid_seven : 3 ∈ Nat.coprimeSubmonoid 7 := by
  simp [Nat.coprimeSubmonoid, Nat.Coprime]

/-- `3 ∈ Z(2)`. -/
theorem three_mem_coprimeSubmonoid_two : 3 ∈ Nat.coprimeSubmonoid 2 := by
  simp [Nat.coprimeSubmonoid, Nat.Coprime, Nat.odd_iff]

local notation "ξ₅" => AdjoinRoot.root (X ^ 5 - 1 : (ZMod 2)[X])
local notation "ξ₇" => AdjoinRoot.root (X ^ 7 - 1 : (ZMod 2)[X])

/-- For `p` prime and `r > 0`, `ξ = [X]_{X^r − 1}` has multiplicative order exactly `r` in `E`:
`ξ^r = 1` and `ξ^s ≠ 1` for `0 < s < r`. -/
theorem orderOf_root {p r : ℕ} [Fact p.Prime] (hr : 0 < r) :
    orderOf (AdjoinRoot.root (X ^ r - 1 : (ZMod p)[X])) = r := by
  rw [orderOf_eq_iff hr]
  refine ⟨root_pow_self p r, fun m hmr hm h => ?_⟩
  refine mk_ne_zero_of_natDegree_lt (p := p) (r := r) (g := X ^ m - 1) ?_ ?_ ?_
  · rw [← C_1]
    exact X_pow_sub_C_ne_zero hm 1
  · rwa [← C_1, natDegree_X_pow_sub_C]
  · rw [map_sub, map_pow, AdjoinRoot.mk_X, map_one, h, sub_self]

/-- `[2]_7` has multiplicative order `3`, as an element of `ℤ_7` and of `ℤ_7^*`. -/
theorem orderOf_two_zmod_seven : orderOf (2 : ZMod 7) = 3 ∧
    orderOf (ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 7)) = 3 := by
  have h : orderOf (2 : ZMod 7) = 3 := by
    rw [orderOf_eq_iff (by norm_num)]
    refine ⟨by decide, fun m hm h0 => ?_⟩
    interval_cases m <;> decide
  refine ⟨h, ?_⟩
  rw [← orderOf_units, ZMod.coe_unitOfCoprime, Nat.cast_ofNat, h]

/-- `5 ∈ Z(6)`, `4 ∉ Z(6)`, and `0 ∉ Z(1)` although `gcd(1, 0) = 1`. -/
theorem coprimeSubmonoid_examples : 5 ∈ Nat.coprimeSubmonoid 6 ∧ 4 ∉ Nat.coprimeSubmonoid 6 ∧
    0 ∉ Nat.coprimeSubmonoid 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [Nat.coprimeSubmonoid, Nat.Coprime]

/-- `Z(0) = {1}`. -/
theorem coprimeSubmonoid_zero (k : ℕ) : k ∈ Nat.coprimeSubmonoid 0 ↔ k = 1 := by
  show 0 < k ∧ Nat.Coprime 0 k ↔ k = 1
  constructor
  · rintro ⟨-, h⟩
    exact (Nat.coprime_zero_left k).1 h
  · rintro rfl
    exact ⟨Nat.one_pos, Nat.coprime_one_right 0⟩

/-- `σ̂_2(X + 1) = ξ² + 1` in `ℤ_2[X]/(X⁵ − 1)`: it is Mathlib's `aeval` at `ξ²`. -/
theorem aksEval_test : aksEval 2 5 2 (X + 1) = Polynomial.aeval (ξ₅ ^ 2) (X + 1 : (ZMod 2)[X]) ∧
    aksEval 2 5 2 (X + 1) = ξ₅ ^ 2 + 1 :=
  ⟨rfl, by rw [aksEval, map_add, aeval_X, map_one]⟩

/-- `X^r − 1` lies in the kernel of `σ̂_k` for every `k`. -/
theorem aksEval_X_pow_sub_one (p r k : ℕ) : aksEval p r k (X ^ r - 1) = 0 := by
  rw [aksEval, map_sub, map_pow, aeval_X, map_one, ← pow_mul, mul_comm, pow_mul, root_pow_self,
    one_pow, sub_self]

/-- `σ_k(g(ξ)) = σ̂_k(g) = g(ξ^k)`: `σ_k` is the map induced by `σ̂_k`. -/
theorem aksAut_mk {p r k : ℕ} (hk : k ∈ Nat.coprimeSubmonoid r) (g : (ZMod p)[X]) :
    aksAut p r hk (AdjoinRoot.mk _ g) = aksEval p r k g := by
  rfl

/-- `σ_k(ξ) = ξ^k`. -/
theorem aksAut_root {p r k : ℕ} (hk : k ∈ Nat.coprimeSubmonoid r) :
    aksAut p r hk (AdjoinRoot.root _) = AdjoinRoot.root (X ^ r - 1 : (ZMod p)[X]) ^ k := by
  rw [← AdjoinRoot.mk_X, aksAut_mk, aksEval, aeval_X, AdjoinRoot.mk_X]

/-- In `ℤ_2[X]/(X⁵ − 1)`, `σ_2(1 + ξ + ξ³) = 1 + ξ + ξ²`: the coordinate vector `(1,1,0,1,0)` is
permuted by `i ↦ 2i mod 5` to `(1,1,1,0,0)`. -/
theorem aksAut_coords :
    aksAut 2 5 two_mem_coprimeSubmonoid_five (1 + ξ₅ + ξ₅ ^ 3) = 1 + ξ₅ + ξ₅ ^ 2 := by
  rw [map_add, map_add, map_one, map_pow, aksAut_root]
  linear_combination ξ₅ * root_pow_self 2 5

/-- `τ(ξ) = ζ`, an element of multiplicative order `r`. -/
theorem aksTau_root {p r : ℕ} {F : Type*} [CommRing F] [Algebra (ZMod p) F] {ζ : F}
    (hζ : IsPrimitiveRoot ζ r) :
    aksTau p r hζ (AdjoinRoot.root _) = ζ ∧ orderOf (aksTau p r hζ (AdjoinRoot.root _)) = r := by
  have h : aksTau p r hζ (AdjoinRoot.root _) = ζ := AdjoinRoot.liftAlgHom_root _ _ _ _
  refine ⟨h, ?_⟩
  rw [h]
  exact hζ.eq_orderOf.symm

/-- For `ζ = 2 ∈ ℤ_5` of order `4`, `τ` is Mathlib's `AdjoinRoot.liftAlgHom` at `2`, and
`τ(ξ² + ξ) = 4 + 2 = 1`. -/
theorem aksTau_five_four :
    aksTau 5 4 isPrimitiveRoot_two_zmod_five = AdjoinRoot.liftAlgHom (X ^ 4 - 1 : (ZMod 5)[X])
      (Algebra.ofId _ _) 2 (by rw [eval₂_sub, eval₂_X_pow, eval₂_one]; decide) ∧
    aksTau 5 4 isPrimitiveRoot_two_zmod_five
      (AdjoinRoot.root _ ^ 2 + AdjoinRoot.root _) = 1 := by
  refine ⟨rfl, ?_⟩
  rw [map_add, map_pow, (aksTau_root isPrimitiveRoot_two_zmod_five).1]
  decide

/-- `t(n = 3, p = 2, r = 7) = 6 = |ℤ_7^*|`: `[3]_7` generates `ℤ_7^*`. -/
theorem aksGroupOrder_three_two_seven :
    ZMod.aksGroupOrder 3 2 7 = 6 ∧ ZMod.aksGroupOrder 3 2 7 = Nat.card (ZMod 7)ˣ := by
  have hS : ((Submonoid.closure {((3 : ℕ) : ZMod 7), ((2 : ℕ) : ZMod 7)} : Submonoid (ZMod 7)) :
      Set (ZMod 7)) = {x | x ≠ 0} := by
    ext x
    simp only [SetLike.mem_coe, Set.mem_ofPred_eq]
    constructor
    · intro hx
      let T : Submonoid (ZMod 7) :=
        { carrier := {x | x ≠ 0}
          mul_mem' := fun ha hb => mul_ne_zero ha hb
          one_mem' := one_ne_zero }
      refine (Submonoid.closure_le (S := T)).2 ?_ hx
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · show ((3 : ℕ) : ZMod 7) ≠ 0
        decide
      · show ((2 : ℕ) : ZMod 7) ≠ 0
        decide
    · intro hx
      obtain ⟨i, -, rfl⟩ : ∃ i < 6, (3 : ZMod 7) ^ i = x := by
        revert x
        decide
      exact pow_mem (Submonoid.subset_closure (by simp)) i
  have h6 : ZMod.aksGroupOrder 3 2 7 = 6 := by
    unfold ZMod.aksGroupOrder
    refine (Nat.card_congr (Equiv.setCongr hS)).trans ?_
    rw [Nat.card_eq_fintype_card]
    decide
  refine ⟨h6, ?_⟩
  rw [h6, Nat.card_eq_fintype_card, ZMod.card_units]

/-- For `r = 1` (`ℤ_1 = 0`), `t = 1` whatever `n` and `p`. -/
theorem aksGroupOrder_one (n p : ℕ) : ZMod.aksGroupOrder n p 1 = 1 := by
  rw [ZMod.aksGroupOrder]
  exact Nat.card_eq_one_iff_unique.2 ⟨inferInstance, ⟨1⟩⟩

/-- For `p` prime, `σ_p` is the `p`-power map on `E`, so `D(p) = E`. -/
theorem aksD_eq_univ_of_prime {p r : ℕ} [Fact p.Prime] (hp : p ∈ Nat.coprimeSubmonoid r) :
    aksD p r hp = Set.univ := by
  refine Set.eq_univ_of_forall fun α => ?_
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective α
  show aksAut p r hp (AdjoinRoot.mk _ g) = AdjoinRoot.mk _ g ^ p
  rw [aksAut_mk, aksEval, ← expand_aeval, AdjoinRoot.aeval_eq, ZMod.expand_card, map_pow]

/-- `1_E ∈ D(k)` for every `k ∈ Z(r)`. -/
theorem one_mem_aksD {p r k : ℕ} (hk : k ∈ Nat.coprimeSubmonoid r) : (1 : _) ∈ aksD p r hk := by
  show aksAut p r hk 1 = 1 ^ k
  rw [map_one, one_pow]

/-- In `ℤ_2[X]/(X⁷ − 1)`: `ξ ∈ D(3)`, but `ξ + 1 ∉ D(3)` since `σ_3(ξ + 1) − (ξ + 1)³ = ξ² + ξ`
(in characteristic `2`), which is nonzero (`3` is not a power of `2` modulo `7`). -/
theorem aksD_two_seven : ξ₇ ∈ aksD 2 7 three_mem_coprimeSubmonoid_seven ∧
    ξ₇ + 1 ∉ aksD 2 7 three_mem_coprimeSubmonoid_seven := by
  refine ⟨aksAut_root _, fun h => ?_⟩
  have h' : aksAut 2 7 three_mem_coprimeSubmonoid_seven (ξ₇ + 1) = (ξ₇ + 1) ^ 3 := h
  rw [map_add, map_one, aksAut_root] at h'
  have hne : (X ^ 2 + X : (ZMod 2)[X]) ≠ 0 := by
    intro h0
    have := congrArg (coeff · 2) h0
    simp [coeff_X] at this
  have hdeg : (X ^ 2 + X : (ZMod 2)[X]).natDegree < 7 :=
    lt_of_le_of_lt (show (X ^ 2 + X : (ZMod 2)[X]).natDegree ≤ 2 by compute_degree) (by norm_num)
  refine mk_ne_zero_of_natDegree_lt hne hdeg ?_
  rw [map_add, map_pow, AdjoinRoot.mk_X]
  linear_combination h' + (2 * ξ₇ ^ 2 + 2 * ξ₇) * two_eq_zero 7

/-- `1 ∈ C(α)` for every `α ∈ E`, and `p ∈ C(α)` for `p` a prime in `Z(r)`. -/
theorem one_mem_and_prime_mem_aksC {p r : ℕ} [Fact p.Prime] (hp : p ∈ Nat.coprimeSubmonoid r)
    (α : AdjoinRoot (X ^ r - 1 : (ZMod p)[X])) : 1 ∈ aksC p r α ∧ p ∈ aksC p r α := by
  refine ⟨⟨Submonoid.one_mem _, ?_⟩, ⟨hp, ?_⟩⟩
  · obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective α
    rw [aksAut_mk, aksEval]
    simp only [pow_one, AdjoinRoot.aeval_eq]
  · have h : α ∈ aksD p r hp := by
      rw [aksD_eq_univ_of_prime hp]
      trivial
    exact h

/-- In `ℤ_2[X]/(X⁷ − 1)`: `3 ∈ C(ξ)` but `3 ∉ C(ξ + 1)`. -/
theorem aksC_two_seven : 3 ∈ aksC 2 7 ξ₇ ∧ 3 ∉ aksC 2 7 (ξ₇ + 1) := by
  refine ⟨⟨three_mem_coprimeSubmonoid_seven, aksAut_root _⟩, ?_⟩
  rintro ⟨hk, h⟩
  exact aksD_two_seven.2 h

/-- For `p = 5`, `r = 2`, `n = 3`, `ζ = −1 = 4`: `4 = τ(ξ) ∈ S`, but `2 ∉ S`. Here `σ_3 = id`
(`ξ³ = ξ`), so `α ∈ D(3)` forces `α = α³` and `τ(α)³ = τ(α)`, while `2³ = 3` in `ℤ_5`. -/
theorem aksS_five_two :
    (4 : ZMod 5) ∈ aksS 5 2 three_mem_coprimeSubmonoid_two isPrimitiveRoot_four_zmod_five ∧
      (2 : ZMod 5) ∉ aksS 5 2 three_mem_coprimeSubmonoid_two isPrimitiveRoot_four_zmod_five := by
  have hr : AdjoinRoot.root (X ^ 2 - 1 : (ZMod 5)[X]) ^ 3 = AdjoinRoot.root _ := by
    rw [pow_eq_pow_mod 3 (root_pow_self 5 2)]
    simp
  refine ⟨⟨AdjoinRoot.root _, aksAut_root _, (aksTau_root isPrimitiveRoot_four_zmod_five).1⟩, ?_⟩
  rintro ⟨α, hα, h2⟩
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective α
  have h' : aksAut 5 2 three_mem_coprimeSubmonoid_two (AdjoinRoot.mk _ g) =
      AdjoinRoot.mk _ g ^ 3 := hα
  rw [aksAut_mk, aksEval, hr, AdjoinRoot.aeval_eq] at h'
  have h3 := congrArg (aksTau 5 2 isPrimitiveRoot_four_zmod_five) h'
  rw [map_pow, h2] at h3
  exact absurd h3 (by decide)

/-- Degenerate `n = p` for `p` a prime in `Z(r)`: the `σ_p`-condition is vacuous (`D(p) = E`), so
`S = τ(E)`, the image of `τ`. -/
theorem aksS_eq_range_of_prime {p r : ℕ} [Fact p.Prime] (hp : p ∈ Nat.coprimeSubmonoid r)
    {F : Type*} [CommRing F] [Algebra (ZMod p) F] {ζ : F} (hζ : IsPrimitiveRoot ζ r) :
    aksS p r hp hζ = Set.range (aksTau p r hζ) := by
  rw [aksS, aksD_eq_univ_of_prime hp, Set.image_univ]

end PrimalityTestAKSAlgebraSanity
