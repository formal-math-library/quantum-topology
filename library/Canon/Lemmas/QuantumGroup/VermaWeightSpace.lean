/-
Lemmas on the spans of the vectors of a basis with a given value of a function of the index, and
on the vectors of given weight of the PBW basis of a Verma module of a quantum group.
-/
import Canon.QuantumGroup.VermaRMatrix
import Canon.Lemmas.QuantumGroup.CartanProduct
import Canon.Lemmas.QuantumGroup.VermaTypeAOne
import Canon.Lemmas.QuantumGroup.RatFuncInv
import Canon.Lemmas.QuantumGroup.WeightModule
import Canon.Lemmas.RootSystem.LongestWords

/-!
# Spans of the vectors of given weight of the PBW basis of a Verma module

* For a basis `b` and a function `f` of its index: the spans of the vectors `b i` with `f i = j`
  form an internal direct sum, and `b i` lies in the span attached to `j` only if `f i = j`.
* For the PBW basis `f^n η` of the Verma module `M(λ)` and the weights `λ - ∑ r, n r • γ_r`: the
  span of the vectors of weight `μ` is the space of the vectors on which every `K_ν` acts by
  `q ^ (ν | μ)`.
* In type `A₁`, for the word `[0]`: the PBW basis is `F^n η`, of weight `λ - 2 n`.
* In type `A₂`, for the word `[0, 1, 0]`: the weights of the vectors `f^n η`, and the two
  vectors of weight `λ - α_0 - α_1`, of exponents `(0, 1, 0)` and `(1, 0, 1)`.
* In type `B₂`, for the word `[0, 1, 0, 1]`: the weights of the vectors `f^n η`, the only vector
  of weight `λ - α_1`, and a weight that no vector has.
* The indeterminate of `ℚ(v)` is not a root of unity.
-/

namespace QuantumGroup

/-- The spans of the vectors of a basis with a given value of a function of the index form an
internal direct sum decomposition of the module. -/
theorem isInternal_span_image_fiber {ι κ R M : Type*} [DecidableEq κ] [Ring R] [AddCommGroup M]
    [Module R M] (b : Module.Basis ι R M) (f : ι → κ) :
    DirectSum.IsInternal fun j => Submodule.span R (b '' {i | f i = j}) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · rw [iSupIndep_def]
    intro j
    have h : ⨆ j', ⨆ (_ : j' ≠ j), Submodule.span R (b '' {i | f i = j'}) =
        Submodule.span R (b '' {i | f i ≠ j}) := by
      rw [← Submodule.span_iUnion₂, ← Set.image_iUnion₂]
      congr 2
      ext i
      simp
    rw [h]
    refine b.linearIndependent.disjoint_span_image ?_
    rw [Set.disjoint_left]
    intro i hi hi'
    exact hi' hi
  · rw [← Submodule.span_iUnion, ← Set.image_iUnion]
    have h : ⋃ j, {i | f i = j} = Set.univ := by
      ext i
      simp
    rw [h, Set.image_univ, b.span_eq]

/-- A vector `b i` of a basis lies in the span of the vectors `b i'` with `f i' = j` exactly
when `f i = j`. -/
theorem basis_mem_span_image_fiber_iff {ι κ R M : Type*} [Ring R] [Nontrivial R]
    [AddCommGroup M] [Module R M] (b : Module.Basis ι R M) (f : ι → κ) (i : ι) (j : κ) :
    b i ∈ Submodule.span R (b '' {i | f i = j}) ↔ f i = j := by
  constructor
  · intro h
    by_contra hne
    exact b.linearIndependent.notMem_span_image (s := {i | f i = j}) (x := i) hne h
  · intro h
    exact Submodule.subset_span ⟨i, h, rfl⟩

/-- The indeterminate `v` of the field `ℚ(v)`, as a unit, is not a root of unity. -/
theorem ratFuncUnit_pow_ne_one (n : ℕ) (hn : n ≠ 0) :
    Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ n ≠ 1 := by
  intro h
  have h1 := congrArg Units.val h
  rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] at h1
  exact ratFunc_X_pow_ne_one hn h1

namespace VermaModuleB

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k]
  {q : kˣ}

omit [Fintype I] in
/-- The ordered monomial with all exponents `0` is `1`. -/
theorem negPBWMonomial_zero (w : List I) : Uq.negPBWMonomial k q C w 0 = 1 := by
  rw [Uq.negPBWMonomial]
  refine List.prod_eq_one fun u hu => ?_
  rw [List.mem_reverse, List.mem_ofFn] at hu
  obtain ⟨r, rfl⟩ := hu
  rw [Pi.zero_apply, pow_zero]

omit [DecidableEq I] in
/-- The weight of the vector `f^0 η = η` is the highest weight. -/
theorem pbwWeight_zero (w : List I) (x : I → ℤ) : pbwWeight C w x 0 = x := by
  simp [pbwWeight]

variable (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {w : List I} (hw : C.IsLongestWord w) (x : I → ℤ)

/-- The vector of the PBW basis with all exponents `0` is the canonical generator `η`. -/
theorem pbwBasis_zero :
    pbwBasis hq hw x 0 = vermaVac q (RootDatum.rootLattice C) (C.weight x) := by
  rw [pbwBasis, Module.Basis.mk_apply, negPBWMonomial_zero, one_smul]

/-- The vector `f^n η` of the PBW basis is a weight vector of the weight `pbwWeight C w x n`. -/
theorem pbwBasis_mem_weightSpace_pbwWeight (n : Fin w.length → ℕ) :
    pbwBasis hq hw x n ∈ weightSpace q (RootDatum.rootLattice C)
      (VermaModuleB q (RootDatum.rootLattice C) (C.weight x)) (C.weight (pbwWeight C w x n)) := by
  rw [pbwBasis, Module.Basis.mk_apply]
  exact negPBWMonomial_smul_vermaVac_mem_weightSpace hq hw x n

/-- The span of the vectors `f^n η` of the PBW basis of weight `μ` is the weight space of weight
`μ` of the Verma module: the space of the vectors on which every `K_ν` acts by `q ^ (ν | μ)`. -/
theorem span_pbwBasis_image_eq_weightSpace (μ : I → ℤ) :
    Submodule.span k (pbwBasis hq hw x '' {n | pbwWeight C w x n = μ}) =
      weightSpace q (RootDatum.rootLattice C)
        (VermaModuleB q (RootDatum.rootLattice C) (C.weight x)) (C.weight μ) := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨n, hn, rfl⟩
    have hn' : pbwWeight C w x n = μ := hn
    rw [← hn']
    exact pbwBasis_mem_weightSpace_pbwWeight hq hw x n
  · intro y hy
    rw [Module.Basis.mem_span_image]
    intro n hn
    rw [Finset.mem_coe, Finsupp.mem_support_iff] at hn
    exact eq_of_repr_ne_zero_of_mem_weightSpace hq (pbwBasis hq hw x) (pbwWeight C w x)
      (pbwBasis_mem_weightSpace_pbwWeight hq hw x) hy hn

/-! ### Type `A₁` -/

open CartanDatum

/-- In type `A₁` the vector `F^n η` has the weight with coordinate `x 0 - 2 n`. -/
theorem typeAOne_pbwWeight (x : Fin 1 → ℤ) (n : Fin [(0 : Fin 1)].length → ℕ) :
    pbwWeight (typeA 1) [0] x n = fun _ => x 0 - 2 * (n 0 : ℤ) :=
  typeAOne_sub_sum_toWeight_wordRoot x n

/-- In type `A₁` the PBW basis of the word `[0]` consists of the vectors `F^n η`. -/
theorem typeAOne_pbwBasis (x : Fin 1 → ℤ) (n : Fin [(0 : Fin 1)].length → ℕ) :
    pbwBasis hq isLongestWord_typeA_one x n =
      Uq.F k q (RootDatum.rootLattice (typeA 1)) 0 ^ n 0 •
        vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x) := by
  rw [pbwBasis, Module.Basis.mk_apply, typeAOne_negPBWMonomial]

/-- In type `A₁` the sum `∑ r, n r • γ_r` of the word `[0]` has the coordinate `n 0` in the
simple root. -/
theorem typeAOne_coe_sum_wordRoot (n : Fin [(0 : Fin 1)].length → ℕ) :
    ⇑(∑ r, (n r : ℤ) • (typeA 1).wordRoot [0] r) = fun _ => (n 0 : ℤ) := by
  have h1 : (Finset.univ : Finset (Fin [(0 : Fin 1)].length)) = {0} := rfl
  rw [h1, Finset.sum_singleton, typeAOne_wordRoot]
  funext i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  simp

/-- In type `A₁` the span of the vectors `F^n η` of weight `x 0 - 2 a` is the line of
`F^a η`. -/
theorem typeAOne_span_pbwBasis_image (x : Fin 1 → ℤ) (a : ℕ) :
    Submodule.span k (pbwBasis hq isLongestWord_typeA_one x ''
        {n | pbwWeight (typeA 1) [0] x n = fun _ => x 0 - 2 * (a : ℤ)}) =
      Submodule.span k {Uq.F k q (RootDatum.rootLattice (typeA 1)) 0 ^ a •
        vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x)} := by
  have h : {n : Fin [(0 : Fin 1)].length → ℕ |
      pbwWeight (typeA 1) [0] x n = fun _ => x 0 - 2 * (a : ℤ)} = {fun _ => a} := by
    ext n
    rw [Set.mem_singleton_iff]
    constructor
    · intro hn
      have h : pbwWeight (typeA 1) [0] x n = fun _ => x 0 - 2 * (a : ℤ) := hn
      rw [typeAOne_pbwWeight] at h
      have h0 := congrFun h 0
      funext r
      obtain ⟨r, hr⟩ := r
      obtain rfl : r = 0 := by simpa using hr
      change n 0 = a
      omega
    · rintro rfl
      exact typeAOne_pbwWeight x _
  rw [h, Set.image_singleton, typeAOne_pbwBasis]

/-- In type `A₁` no vector `F^n η` has a weight whose coordinate is not `x 0 - 2 a` for a
natural number `a`. -/
theorem typeAOne_span_pbwBasis_image_eq_bot (x : Fin 1 → ℤ) {m : ℤ}
    (hm : ∀ a : ℕ, m ≠ x 0 - 2 * (a : ℤ)) :
    Submodule.span k (pbwBasis hq isLongestWord_typeA_one x ''
        {n | pbwWeight (typeA 1) [0] x n = fun _ => m}) = ⊥ := by
  have h : {n : Fin [(0 : Fin 1)].length → ℕ |
      pbwWeight (typeA 1) [0] x n = fun _ => m} = ∅ := by
    ext n
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hn
    have h : pbwWeight (typeA 1) [0] x n = fun _ => m := hn
    rw [typeAOne_pbwWeight] at h
    exact hm (n 0) (congrFun h 0).symm
  rw [h, Set.image_empty, Submodule.span_empty]

/-! ### Type `A₂` -/

/-- In type `A₂`, for the word `[0, 1, 0]` with the roots `α_0`, `α_0 + α_1`, `α_1`, the vector
`f^n η` has the weight with coordinates `x 0 - 2 n_0 - n_1 + n_2` and
`x 1 + n_0 - n_1 - 2 n_2`. -/
theorem typeATwo_pbwWeight (x : Fin 2 → ℤ) (n : Fin [(0 : Fin 2), 1, 0].length → ℕ) :
    pbwWeight (typeA 2) [0, 1, 0] x n =
      ![x 0 - 2 * (n 0 : ℤ) - (n 1 : ℤ) + (n 2 : ℤ),
        x 1 + (n 0 : ℤ) - (n 1 : ℤ) - 2 * (n 2 : ℤ)] := by
  obtain ⟨h0, h1, h2⟩ := typeA2_wordRoot
  have hs : ∑ r : Fin [(0 : Fin 2), 1, 0].length,
      (n r : ℤ) • (typeA 2).toWeight ⇑((typeA 2).wordRoot [0, 1, 0] r) =
      (n 0 : ℤ) • (typeA 2).toWeight ⇑((typeA 2).wordRoot [0, 1, 0] (0 : Fin 3)) +
      (n 1 : ℤ) • (typeA 2).toWeight ⇑((typeA 2).wordRoot [0, 1, 0] (1 : Fin 3)) +
      (n 2 : ℤ) • (typeA 2).toWeight ⇑((typeA 2).wordRoot [0, 1, 0] (2 : Fin 3)) :=
    Fin.sum_univ_three _
  rw [pbwWeight, hs, h0, h1, h2]
  funext i
  fin_cases i
  · simp [CartanDatum.toWeight, CartanDatum.simpleRoot, typeA, ofSymm, CartanMatrix.A]
    ring
  · simp [CartanDatum.toWeight, CartanDatum.simpleRoot, typeA, ofSymm, CartanMatrix.A]
    ring

/-- In type `A₂`, for the word `[0, 1, 0]`, the vectors `f^n η` of weight `λ - α_0 - α_1` are
those of exponents `(0, 1, 0)` and `(1, 0, 1)`. -/
theorem typeATwo_setOf_pbwWeight (x : Fin 2 → ℤ) :
    {n : Fin [(0 : Fin 2), 1, 0].length → ℕ | pbwWeight (typeA 2) [0, 1, 0] x n =
        x - (typeA 2).simpleRoot 0 - (typeA 2).simpleRoot 1} = {![0, 1, 0], ![1, 0, 1]} := by
  ext n
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hn
    have h : pbwWeight (typeA 2) [0, 1, 0] x n =
        x - (typeA 2).simpleRoot 0 - (typeA 2).simpleRoot 1 := hn
    rw [typeATwo_pbwWeight] at h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [CartanDatum.simpleRoot, typeA, ofSymm, CartanMatrix.A] at h0 h1
    rcases Nat.eq_zero_or_pos (n 1) with h2 | h2
    · right
      funext i
      fin_cases i
      · change n 0 = 1
        omega
      · change n 1 = 0
        omega
      · change n 2 = 1
        omega
    · left
      funext i
      fin_cases i
      · change n 0 = 0
        omega
      · change n 1 = 1
        omega
      · change n 2 = 0
        omega
  · rintro (rfl | rfl)
    · change pbwWeight (typeA 2) [0, 1, 0] x ![0, 1, 0] = _
      rw [typeATwo_pbwWeight]
      funext i
      fin_cases i <;> simp [CartanDatum.simpleRoot, typeA, ofSymm, CartanMatrix.A] <;> ring
    · change pbwWeight (typeA 2) [0, 1, 0] x ![1, 0, 1] = _
      rw [typeATwo_pbwWeight]
      funext i
      fin_cases i <;> simp [CartanDatum.simpleRoot, typeA, ofSymm, CartanMatrix.A]

/-- In type `A₂` the span of the vectors `f^n η` of weight `λ - α_0 - α_1` is the span of the
two vectors of exponents `(0, 1, 0)` and `(1, 0, 1)`. -/
theorem typeATwo_span_pbwBasis_image (x : Fin 2 → ℤ) :
    Submodule.span k (pbwBasis hq isLongestWord_typeA_two x ''
        {n | pbwWeight (typeA 2) [0, 1, 0] x n =
          x - (typeA 2).simpleRoot 0 - (typeA 2).simpleRoot 1}) =
      Submodule.span k {pbwBasis hq isLongestWord_typeA_two x ![0, 1, 0],
        pbwBasis hq isLongestWord_typeA_two x ![1, 0, 1]} := by
  rw [typeATwo_setOf_pbwWeight, Set.image_pair]

/-- In type `A₂` the two vectors of the PBW basis of exponents `(0, 1, 0)` and `(1, 0, 1)` span
a plane. -/
theorem typeATwo_finrank_span_pbwBasis_pair (x : Fin 2 → ℤ) :
    Module.finrank k (Submodule.span k {pbwBasis hq isLongestWord_typeA_two x ![0, 1, 0],
        pbwBasis hq isLongestWord_typeA_two x ![1, 0, 1]}) = 2 := by
  have hinj : Function.Injective
      (![![0, 1, 0], ![1, 0, 1]] : Fin 2 → Fin [(0 : Fin 2), 1, 0].length → ℕ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simpa using congrFun hij 0)
  have hli := (pbwBasis hq isLongestWord_typeA_two x).linearIndependent.comp _ hinj
  have h := finrank_span_eq_card hli
  have hr : Set.range (⇑(pbwBasis hq isLongestWord_typeA_two x) ∘ ![![0, 1, 0], ![1, 0, 1]]) =
      {pbwBasis hq isLongestWord_typeA_two x ![0, 1, 0],
        pbwBasis hq isLongestWord_typeA_two x ![1, 0, 1]} := by
    ext y
    simp [Set.mem_range, Fin.exists_fin_two, eq_comm]
  rw [hr, Fintype.card_fin] at h
  exact h

/-! ### Type `B₂` -/

/-- In type `B₂`, with `α_0` short, for the word `[0, 1, 0, 1]` with the roots `α_0`,
`2α_0 + α_1`, `α_0 + α_1`, `α_1`, the vector `f^n η` has the weight with coordinates
`x 0 - 2 n_0 - 2 n_1 + 2 n_3` and `x 1 + n_0 - n_2 - 2 n_3`. -/
theorem typeBTwo_pbwWeight (x : Fin 2 → ℤ) (n : Fin [(0 : Fin 2), 1, 0, 1].length → ℕ) :
    pbwWeight typeB2 [0, 1, 0, 1] x n =
      ![x 0 - 2 * (n 0 : ℤ) - 2 * (n 1 : ℤ) + 2 * (n 3 : ℤ),
        x 1 + (n 0 : ℤ) - (n 2 : ℤ) - 2 * (n 3 : ℤ)] := by
  obtain ⟨h0, h1, h2, h3⟩ := typeB2_wordRoot
  have hs : ∑ r : Fin [(0 : Fin 2), 1, 0, 1].length,
      (n r : ℤ) • typeB2.toWeight ⇑(typeB2.wordRoot [0, 1, 0, 1] r) =
      (n 0 : ℤ) • typeB2.toWeight ⇑(typeB2.wordRoot [0, 1, 0, 1] (0 : Fin 4)) +
      (n 1 : ℤ) • typeB2.toWeight ⇑(typeB2.wordRoot [0, 1, 0, 1] (1 : Fin 4)) +
      (n 2 : ℤ) • typeB2.toWeight ⇑(typeB2.wordRoot [0, 1, 0, 1] (2 : Fin 4)) +
      (n 3 : ℤ) • typeB2.toWeight ⇑(typeB2.wordRoot [0, 1, 0, 1] (3 : Fin 4)) :=
    Fin.sum_univ_four _
  rw [pbwWeight, hs, h0, h1, h2, h3]
  funext i
  fin_cases i
  · simp [CartanDatum.toWeight, CartanDatum.simpleRoot, typeB2, CartanMatrix.B]
    ring
  · simp [CartanDatum.toWeight, CartanDatum.simpleRoot, typeB2, CartanMatrix.B]
    ring

/-- In type `B₂` the span of the vectors `f^n η` of weight `λ - α_1`, with coordinates
`(x 0 + 2, x 1 - 2)`, is the line of the vector of exponents `(0, 0, 0, 1)`. -/
theorem typeBTwo_span_pbwBasis_image (x : Fin 2 → ℤ) :
    Submodule.span k (pbwBasis hq isLongestWord_typeB2 x ''
        {n | pbwWeight typeB2 [0, 1, 0, 1] x n = ![x 0 + 2, x 1 - 2]}) =
      Submodule.span k {pbwBasis hq isLongestWord_typeB2 x ![0, 0, 0, 1]} := by
  have h : {n : Fin [(0 : Fin 2), 1, 0, 1].length → ℕ |
      pbwWeight typeB2 [0, 1, 0, 1] x n = ![x 0 + 2, x 1 - 2]} = {![0, 0, 0, 1]} := by
    ext n
    rw [Set.mem_singleton_iff]
    constructor
    · intro hn
      have h : pbwWeight typeB2 [0, 1, 0, 1] x n = ![x 0 + 2, x 1 - 2] := hn
      rw [typeBTwo_pbwWeight] at h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp at h0 h1
      funext i
      fin_cases i
      · change n 0 = 0
        omega
      · change n 1 = 0
        omega
      · change n 2 = 0
        omega
      · change n 3 = 1
        omega
    · rintro rfl
      change pbwWeight typeB2 [0, 1, 0, 1] x ![0, 0, 0, 1] = _
      rw [typeBTwo_pbwWeight]
      funext i
      fin_cases i <;> simp
  rw [h, Set.image_singleton]

/-- In type `B₂` no vector `f^n η` has the weight with coordinates `(x 0 + 1, x 1 - 2)`. -/
theorem typeBTwo_span_pbwBasis_image_eq_bot (x : Fin 2 → ℤ) :
    Submodule.span k (pbwBasis hq isLongestWord_typeB2 x ''
        {n | pbwWeight typeB2 [0, 1, 0, 1] x n = ![x 0 + 1, x 1 - 2]}) = ⊥ := by
  have h : {n : Fin [(0 : Fin 2), 1, 0, 1].length → ℕ |
      pbwWeight typeB2 [0, 1, 0, 1] x n = ![x 0 + 1, x 1 - 2]} = ∅ := by
    ext n
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hn
    have h : pbwWeight typeB2 [0, 1, 0, 1] x n = ![x 0 + 1, x 1 - 2] := hn
    rw [typeBTwo_pbwWeight] at h
    have h0 := congrFun h 0
    simp at h0
    omega
  rw [h, Set.image_empty, Submodule.span_empty]

end VermaModuleB

end QuantumGroup
