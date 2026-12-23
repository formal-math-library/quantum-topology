/-
Finite evaluation of `finsum`s and the weight-graded divided-power data of the natural modules
of quantum `sl₂` and quantum `sl₃` and of the three-dimensional module of quantum `sl₂`, as
matrices over a commutative ring.
-/
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic.Abel

/-!
# Explicit weight-graded data

This file depends on Mathlib only.  It provides

* lemmas that turn a `finsum` whose terms vanish outside an explicit finite set into a
  `Finset.sum`;
* the data of the natural module of quantum `sl₂` (`nat2E`, `nat2F`, `nat2P`, `nat2W`): the
  divided powers of `E` and `F` and the projections onto the two weight spaces, as `2 × 2`
  matrices;
* the data of the three-dimensional module of quantum `sl₂` (`adj2E`, `adj2F`, `adj2P`, `adj2W`),
  where the second divided powers do not vanish;
* the data of the natural module of quantum `sl₃` (`nat3E`, `nat3F`, `nat3W`), as `3 × 3`
  matrices, with the weights `ε₁ = (1, 0)`, `ε₂ = (-1, 1)`, `ε₃ = (0, -1)` written in the basis of
  fundamental weights.
-/

namespace QuantumGroup

namespace WeightData

section Finsum

variable {M : Type*} [AddCommMonoid M]

/-- A `finsum` over the natural numbers whose terms vanish from `N` on is a sum over
`Finset.range N`. -/
theorem finsum_nat_eq_sum_range (g : ℕ → M) (N : ℕ) (h : ∀ n, N ≤ n → g n = 0) :
    ∑ᶠ n, g n = ∑ n ∈ Finset.range N, g n := by
  refine finsum_eq_sum_of_support_subset g ?_
  intro n hn
  rw [Function.mem_support] at hn
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra hlt
  exact hn (h n (not_lt.mp hlt))

/-- A `finsum` over triples of natural numbers whose terms vanish as soon as one index is at
least `N` is an iterated sum over `Finset.range N`. -/
theorem finsum_nat3_eq_sum_range (g : ℕ × ℕ × ℕ → M) (N : ℕ)
    (h : ∀ a b c, N ≤ a ∨ N ≤ b ∨ N ≤ c → g (a, b, c) = 0) :
    ∑ᶠ x, g x =
      ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, ∑ c ∈ Finset.range N, g (a, b, c) := by
  rw [finsum_eq_sum_of_support_subset g
    (s := Finset.range N ×ˢ Finset.range N ×ˢ Finset.range N)]
  · rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_product]
  · rintro ⟨a, b, c⟩ hx
    rw [Function.mem_support] at hx
    rw [Finset.coe_product, Finset.coe_product, Set.mem_prod, Set.mem_prod]
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hlt
    refine hx (h a b c ?_)
    by_contra hh
    push Not at hh
    exact hlt ⟨hh.1, hh.2.1, hh.2.2⟩

variable {α β : Type*}

/-- A `finsum` over pairs whose terms vanish outside a product of finite sets is an iterated
sum. -/
theorem finsum_prod_eq_sum (g : α × β → M) (S : Finset α) (T : Finset β)
    (h : ∀ x y, x ∉ S ∨ y ∉ T → g (x, y) = 0) :
    ∑ᶠ p, g p = ∑ x ∈ S, ∑ y ∈ T, g (x, y) := by
  rw [finsum_eq_sum_of_support_subset g (s := S ×ˢ T), Finset.sum_product]
  rintro ⟨x, y⟩ hx
  rw [Function.mem_support] at hx
  rw [Finset.coe_product, Set.mem_prod]
  by_contra hS
  refine hx (h x y ?_)
  by_contra hh
  push Not at hh
  exact hS ⟨hh.1, hh.2⟩

/-- A `finsum` over the elements with a decidable property, of a function that vanishes
outside a finite set `S`, is the sum over the elements of `S` with the property. -/
theorem finsum_mem_eq_sum_filter (g : α → M) (S : Finset α) (p : α → Prop) [DecidablePred p]
    (h : ∀ x, x ∉ S → g x = 0) :
    ∑ᶠ x ∈ {x | p x}, g x = ∑ x ∈ S.filter p, g x := by
  refine finsum_mem_eq_sum_of_inter_support_eq g ?_
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Function.mem_support, Finset.coe_filter]
  constructor
  · rintro ⟨hp, hx⟩
    refine ⟨⟨?_, hp⟩, hx⟩
    by_contra hS
    exact hx (h x hS)
  · rintro ⟨⟨_, hp⟩, hx⟩
    exact ⟨hp, hx⟩

end Finsum

section Data

variable (R : Type*) [CommRing R]

/-- The divided powers `E^(n)` on the natural module of quantum `sl₂`, with basis `x₀` of weight
`1` and `x₁` of weight `-1`: `E x₁ = x₀`, and `E^(n) = 0` for `n ≥ 2`. -/
def nat2E : ℕ → Matrix (Fin 2) (Fin 2) R
  | 0 => 1
  | 1 => Matrix.single 0 1 1
  | _ + 2 => 0

/-- The divided powers `F^(n)` on the natural module of quantum `sl₂`: `F x₀ = x₁`, and
`F^(n) = 0` for `n ≥ 2`. -/
def nat2F : ℕ → Matrix (Fin 2) (Fin 2) R
  | 0 => 1
  | 1 => Matrix.single 1 0 1
  | _ + 2 => 0

/-- The projection of the natural module of quantum `sl₂` onto its vectors of weight `n`. -/
def nat2P (n : ℤ) : Matrix (Fin 2) (Fin 2) R :=
  if n = 1 then Matrix.single 0 0 1 else if n = -1 then Matrix.single 1 1 1 else 0

/-- The weight projections of the natural module of quantum `sl₂`, indexed by functions on the
one-element index set. -/
def nat2W (μ : Fin 1 → ℤ) : Matrix (Fin 2) (Fin 2) R :=
  nat2P R (μ 0)

/-- The divided powers `E_i^(n)` on the natural module of quantum `sl₃`, with basis `x₀, x₁, x₂`:
`E_i x_(i+1) = x_i`, and `E_i^(n) = 0` for `n ≥ 2`. -/
def nat3E (i : Fin 2) : ℕ → Matrix (Fin 3) (Fin 3) R
  | 0 => 1
  | 1 => Matrix.single i.castSucc i.succ 1
  | _ + 2 => 0

/-- The divided powers `F_i^(n)` on the natural module of quantum `sl₃`: `F_i x_i = x_(i+1)`, and
`F_i^(n) = 0` for `n ≥ 2`. -/
def nat3F (i : Fin 2) : ℕ → Matrix (Fin 3) (Fin 3) R
  | 0 => 1
  | 1 => Matrix.single i.succ i.castSucc 1
  | _ + 2 => 0

/-- The weight projections of the natural module of quantum `sl₃`: the basis vectors
`x₀, x₁, x₂` have the weights `(1, 0)`, `(-1, 1)`, `(0, -1)` in the basis of fundamental
weights. -/
def nat3W (μ : Fin 2 → ℤ) : Matrix (Fin 3) (Fin 3) R :=
  if μ = ![1, 0] then Matrix.single 0 0 1
  else if μ = ![-1, 1] then Matrix.single 1 1 1
  else if μ = ![0, -1] then Matrix.single 2 2 1
  else 0

/-- On the natural module of quantum `sl₂` the divided powers `E^(n)` vanish for `n ≥ 2`. -/
theorem nat2E_of_two_le {n : ℕ} (h : 2 ≤ n) : nat2E R n = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm]
  rfl

/-- On the natural module of quantum `sl₂` the divided powers `F^(n)` vanish for `n ≥ 2`. -/
theorem nat2F_of_two_le {n : ℕ} (h : 2 ≤ n) : nat2F R n = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm]
  rfl

/-- On the natural module of quantum `sl₃` the divided powers `E_i^(n)` vanish for `n ≥ 2`. -/
theorem nat3E_of_two_le (i : Fin 2) {n : ℕ} (h : 2 ≤ n) : nat3E R i n = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm]
  rfl

/-- On the natural module of quantum `sl₃` the divided powers `F_i^(n)` vanish for `n ≥ 2`. -/
theorem nat3F_of_two_le (i : Fin 2) {n : ℕ} (h : 2 ≤ n) : nat3F R i n = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm]
  rfl

/-- The weights of the natural module of quantum `sl₂`. -/
def nat2Weights : Finset (Fin 1 → ℤ) :=
  {![1], ![-1]}

/-- The weights of the natural module of quantum `sl₃`. -/
def nat3Weights : Finset (Fin 2 → ℤ) :=
  {![1, 0], ![-1, 1], ![0, -1]}

/-- The weight projection of the natural module of quantum `sl₂` vanishes outside its two
weights. -/
theorem nat2W_of_notMem {μ : Fin 1 → ℤ} (h : μ ∉ nat2Weights) : nat2W R μ = 0 := by
  have h1 : μ 0 ≠ 1 := by
    intro h0
    refine h ?_
    have : μ = ![1] := by
      ext i
      fin_cases i
      exact h0
    rw [this]
    decide
  have h2 : μ 0 ≠ -1 := by
    intro h0
    refine h ?_
    have : μ = ![-1] := by
      ext i
      fin_cases i
      exact h0
    rw [this]
    decide
  rw [nat2W, nat2P, if_neg h1, if_neg h2]

/-- The weight projection of the natural module of quantum `sl₃` vanishes outside its three
weights. -/
theorem nat3W_of_notMem {μ : Fin 2 → ℤ} (h : μ ∉ nat3Weights) : nat3W R μ = 0 := by
  have h1 : μ ≠ ![1, 0] := by
    rintro rfl
    exact h (by decide)
  have h2 : μ ≠ ![-1, 1] := by
    rintro rfl
    exact h (by decide)
  have h3 : μ ≠ ![0, -1] := by
    rintro rfl
    exact h (by decide)
  rw [nat3W, if_neg h1, if_neg h2, if_neg h3]

/-- The `2 × 2` identity matrix is the sum of the diagonal matrix units. -/
theorem one_eq_single_two : (1 : Matrix (Fin 2) (Fin 2) R) =
    Matrix.single 0 0 1 + Matrix.single 1 1 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The `3 × 3` identity matrix is the sum of the diagonal matrix units. -/
theorem one_eq_single_three : (1 : Matrix (Fin 3) (Fin 3) R) =
    Matrix.single 0 0 1 + Matrix.single 1 1 1 + Matrix.single 2 2 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

open TensorProduct in
/-- The diagonal two-tensor `∑ χ(λ, μ) P_λ ⊗ P_μ` of the natural module of quantum `sl₂`. -/
theorem cartan_nat2 (χ : (Fin 1 → ℤ) → (Fin 1 → ℤ) → R) :
    ∑ᶠ x : (Fin 1 → ℤ) × (Fin 1 → ℤ), χ x.1 x.2 • (nat2W R x.1 ⊗ₜ[R] nat2W R x.2) =
      χ ![1] ![1] • (Matrix.single 0 0 1 ⊗ₜ[R] Matrix.single 0 0 1) +
      χ ![1] ![-1] • (Matrix.single 0 0 1 ⊗ₜ[R] Matrix.single 1 1 1) +
      χ ![-1] ![1] • (Matrix.single 1 1 1 ⊗ₜ[R] Matrix.single 0 0 1) +
      χ ![-1] ![-1] • (Matrix.single 1 1 1 ⊗ₜ[R] Matrix.single 1 1 1) := by
  rw [finsum_prod_eq_sum _ nat2Weights nat2Weights]
  · rw [nat2Weights, Finset.sum_pair (by decide), Finset.sum_pair (by decide),
      Finset.sum_pair (by decide)]
    simp [nat2W, nat2P]
    abel
  · rintro x y (h | h)
    · simp [nat2W_of_notMem R h]
    · simp [nat2W_of_notMem R h]

open TensorProduct in
/-- The diagonal two-tensor `∑ χ(λ, μ) P_λ ⊗ P_μ` of the natural module of quantum `sl₃`. -/
theorem cartan_nat3 (χ : (Fin 2 → ℤ) → (Fin 2 → ℤ) → R) :
    ∑ᶠ x : (Fin 2 → ℤ) × (Fin 2 → ℤ), χ x.1 x.2 • (nat3W R x.1 ⊗ₜ[R] nat3W R x.2) =
      χ ![1, 0] ![1, 0] • (Matrix.single 0 0 1 ⊗ₜ[R] Matrix.single 0 0 1) +
      χ ![1, 0] ![-1, 1] • (Matrix.single 0 0 1 ⊗ₜ[R] Matrix.single 1 1 1) +
      χ ![1, 0] ![0, -1] • (Matrix.single 0 0 1 ⊗ₜ[R] Matrix.single 2 2 1) +
      χ ![-1, 1] ![1, 0] • (Matrix.single 1 1 1 ⊗ₜ[R] Matrix.single 0 0 1) +
      χ ![-1, 1] ![-1, 1] • (Matrix.single 1 1 1 ⊗ₜ[R] Matrix.single 1 1 1) +
      χ ![-1, 1] ![0, -1] • (Matrix.single 1 1 1 ⊗ₜ[R] Matrix.single 2 2 1) +
      χ ![0, -1] ![1, 0] • (Matrix.single 2 2 1 ⊗ₜ[R] Matrix.single 0 0 1) +
      χ ![0, -1] ![-1, 1] • (Matrix.single 2 2 1 ⊗ₜ[R] Matrix.single 1 1 1) +
      χ ![0, -1] ![0, -1] • (Matrix.single 2 2 1 ⊗ₜ[R] Matrix.single 2 2 1) := by
  rw [finsum_prod_eq_sum _ nat3Weights nat3Weights]
  · have h3 : ∀ g : (Fin 2 → ℤ) → Matrix (Fin 3) (Fin 3) R ⊗[R] Matrix (Fin 3) (Fin 3) R,
        ∑ μ ∈ nat3Weights, g μ = g ![1, 0] + g ![-1, 1] + g ![0, -1] := by
      intro g
      rw [nat3Weights, Finset.sum_insert (by decide), Finset.sum_pair (by decide), add_assoc]
    simp only [h3]
    simp [nat3W]
    abel
  · rintro x y (h | h)
    · simp [nat3W_of_notMem R h]
    · simp [nat3W_of_notMem R h]

end Data

section Adjoint

variable (R : Type*) [CommRing R]

/-- The divided powers `E^(n)` on the three-dimensional module of quantum `sl₂`, with basis
`x₀, x₁, x₂` of weights `2, 0, -2`, where `c` stands for the quantum integer `[2] = v + v⁻¹`:
`E x₁ = c x₀`, `E x₂ = x₁`, `E^(2) x₂ = x₀`, and `E^(n) = 0` for `n ≥ 3`. -/
def adj2E (c : R) : ℕ → Matrix (Fin 3) (Fin 3) R
  | 0 => 1
  | 1 => c • Matrix.single 0 1 1 + Matrix.single 1 2 1
  | 2 => Matrix.single 0 2 1
  | _ + 3 => 0

/-- The divided powers `F^(n)` on the three-dimensional module of quantum `sl₂`: `F x₀ = x₁`,
`F x₁ = c x₂`, `F^(2) x₀ = x₂`, and `F^(n) = 0` for `n ≥ 3`. -/
def adj2F (c : R) : ℕ → Matrix (Fin 3) (Fin 3) R
  | 0 => 1
  | 1 => Matrix.single 1 0 1 + c • Matrix.single 2 1 1
  | 2 => Matrix.single 2 0 1
  | _ + 3 => 0

/-- The projection of the three-dimensional module of quantum `sl₂` onto its vectors of weight
`n`. -/
def adj2P (n : ℤ) : Matrix (Fin 3) (Fin 3) R :=
  if n = 2 then Matrix.single 0 0 1 else if n = 0 then Matrix.single 1 1 1
  else if n = -2 then Matrix.single 2 2 1 else 0

/-- The weight projections of the three-dimensional module of quantum `sl₂`, indexed by functions
on the one-element index set. -/
def adj2W (μ : Fin 1 → ℤ) : Matrix (Fin 3) (Fin 3) R :=
  adj2P R (μ 0)

/-- The weights of the three-dimensional module of quantum `sl₂`. -/
def adj2Weights : Finset (Fin 1 → ℤ) :=
  {![2], ![0], ![-2]}

/-- On the three-dimensional module of quantum `sl₂` the divided powers `E^(n)` vanish for
`n ≥ 3`. -/
theorem adj2E_of_three_le (c : R) {n : ℕ} (h : 3 ≤ n) : adj2E R c n = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm]
  rfl

/-- On the three-dimensional module of quantum `sl₂` the divided powers `F^(n)` vanish for
`n ≥ 3`. -/
theorem adj2F_of_three_le (c : R) {n : ℕ} (h : 3 ≤ n) : adj2F R c n = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm]
  rfl

/-- The weight projection of the three-dimensional module of quantum `sl₂` vanishes outside its
three weights. -/
theorem adj2W_of_notMem {μ : Fin 1 → ℤ} (h : μ ∉ adj2Weights) : adj2W R μ = 0 := by
  have key : ∀ n : ℤ, ![n] ∈ adj2Weights → μ 0 ≠ n := by
    intro n hn h0
    refine h ?_
    have : μ = ![n] := by
      ext i
      fin_cases i
      exact h0
    rw [this]
    exact hn
  rw [adj2W, adj2P, if_neg (key 2 (by decide)), if_neg (key 0 (by decide)),
    if_neg (key (-2) (by decide))]

open TensorProduct in
/-- The diagonal two-tensor `∑ χ(λ, μ) P_λ ⊗ P_μ` of the three-dimensional module of quantum
`sl₂`. -/
theorem cartan_adj2 (χ : (Fin 1 → ℤ) → (Fin 1 → ℤ) → R) :
    ∑ᶠ x : (Fin 1 → ℤ) × (Fin 1 → ℤ), χ x.1 x.2 • (adj2W R x.1 ⊗ₜ[R] adj2W R x.2) =
      χ ![2] ![2] • (Matrix.single 0 0 1 ⊗ₜ[R] Matrix.single 0 0 1) +
      χ ![2] ![0] • (Matrix.single 0 0 1 ⊗ₜ[R] Matrix.single 1 1 1) +
      χ ![2] ![-2] • (Matrix.single 0 0 1 ⊗ₜ[R] Matrix.single 2 2 1) +
      χ ![0] ![2] • (Matrix.single 1 1 1 ⊗ₜ[R] Matrix.single 0 0 1) +
      χ ![0] ![0] • (Matrix.single 1 1 1 ⊗ₜ[R] Matrix.single 1 1 1) +
      χ ![0] ![-2] • (Matrix.single 1 1 1 ⊗ₜ[R] Matrix.single 2 2 1) +
      χ ![-2] ![2] • (Matrix.single 2 2 1 ⊗ₜ[R] Matrix.single 0 0 1) +
      χ ![-2] ![0] • (Matrix.single 2 2 1 ⊗ₜ[R] Matrix.single 1 1 1) +
      χ ![-2] ![-2] • (Matrix.single 2 2 1 ⊗ₜ[R] Matrix.single 2 2 1) := by
  rw [finsum_prod_eq_sum _ adj2Weights adj2Weights]
  · have h3 : ∀ g : (Fin 1 → ℤ) → Matrix (Fin 3) (Fin 3) R ⊗[R] Matrix (Fin 3) (Fin 3) R,
        ∑ μ ∈ adj2Weights, g μ = g ![2] + g ![0] + g ![-2] := by
      intro g
      rw [adj2Weights, Finset.sum_insert (by decide), Finset.sum_pair (by decide), add_assoc]
    simp only [h3]
    simp [adj2W, adj2P]
    abel
  · rintro x y (h | h)
    · simp [adj2W_of_notMem R h]
    · simp [adj2W_of_notMem R h]

end Adjoint

end WeightData

end QuantumGroup
