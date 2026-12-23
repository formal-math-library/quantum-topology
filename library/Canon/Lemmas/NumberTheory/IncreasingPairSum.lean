import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.PNat.Basic
import Mathlib.Order.Hom.Basic

/-!
# Sums over increasing pairs

Strictly increasing tuples of length one and two in an ordered type, seen as single elements and
as pairs `(a, b)` with `a < b`, and the sum of a symmetric product `f a * f b` over the increasing
pairs: for a non-negative summable real family `f` with sum `S` whose squares have sum `T`, the
sum over the pairs with `a < b` is `(S ^ 2 - T) / 2`, and over the pairs with `a ≤ b` it is
`(S ^ 2 + T) / 2`.
-/

namespace IncreasingPairSum

section Tuples

variable {α : Type*}

/-- A strictly increasing tuple of length one is a single element. -/
def tupleOneEquiv [Preorder α] : (Fin 1 ↪o α) ≃ α where
  toFun n := n 0
  invFun a := OrderEmbedding.ofStrictMono (fun _ => a)
    (fun i j h => absurd h (by rw [Subsingleton.elim i j]; exact lt_irrefl j))
  left_inv n := by
    ext i
    rw [Subsingleton.elim i 0]
    rfl
  right_inv _ := rfl

/-- A strictly increasing tuple of length two is a pair `(a, b)` with `a < b`. -/
def tupleTwoEquiv [LinearOrder α] : (Fin 2 ↪o α) ≃ {p : α × α // p.1 < p.2} where
  toFun n := ⟨(n 0, n 1), n.strictMono (by decide)⟩
  invFun p := OrderEmbedding.ofStrictMono ![p.1.1, p.1.2] (by
    intro i j h
    fin_cases i <;> fin_cases j
    · exact absurd h (by decide)
    · exact p.2
    · exact absurd h (by decide)
    · exact absurd h (by decide))
  left_inv n := by
    ext i
    fin_cases i <;> rfl
  right_inv _ := rfl

/-- A weakly increasing tuple of length two is a pair `(a, b)` with `a ≤ b`. -/
def monoTupleTwoEquiv [LinearOrder α] : (Fin 2 →o α) ≃ {p : α × α // p.1 ≤ p.2} where
  toFun n := ⟨(n 0, n 1), n.monotone (by decide)⟩
  invFun p := ⟨![p.1.1, p.1.2], by
    intro i j h
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · exact p.2
    · exact absurd h (by decide)
    · exact le_rfl⟩
  left_inv n := by
    ext i
    fin_cases i <;> rfl
  right_inv _ := rfl

end Tuples

section Symmetric

variable {ι : Type*} [LinearOrder ι] {f : ι → ℝ}

/-- The sum of `f a * f b` over the pairs with `a < b`, for a non-negative family `f` with sum
`S` whose squares have sum `T`, is `(S ^ 2 - T) / 2`. -/
theorem hasSum_lt (hf : ∀ i, 0 ≤ f i) {S T : ℝ} (hS : HasSum f S)
    (hT : HasSum (fun i => f i * f i) T) :
    HasSum (fun p : {p : ι × ι // p.1 < p.2} => f p.1.1 * f p.1.2) ((S ^ 2 - T) / 2) := by
  set g : ι × ι → ℝ := fun p => f p.1 * f p.2 with hg
  have hgs : Summable g := hS.summable.mul_of_nonneg hS.summable hf hf
  have hgS : HasSum g (S * S) := hS.mul hS hgs
  obtain ⟨A, hA⟩ : ∃ A, HasSum (g ∘ (↑) : {p : ι × ι | p.1 < p.2} → ℝ) A :=
    ⟨_, (hgs.subtype _).hasSum⟩
  have hB : HasSum (g ∘ (↑) : {p : ι × ι | p.2 < p.1} → ℝ) A := by
    let e : {p : ι × ι | p.2 < p.1} ≃ {p : ι × ι | p.1 < p.2} :=
      { toFun := fun p => ⟨p.1.swap, p.2⟩
        invFun := fun p => ⟨p.1.swap, p.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h := (e.hasSum_iff (f := (g ∘ (↑) : {p : ι × ι | p.1 < p.2} → ℝ))).2 hA
    have he : (g ∘ (↑) : {p : ι × ι | p.1 < p.2} → ℝ) ∘ e =
        (g ∘ (↑) : {p : ι × ι | p.2 < p.1} → ℝ) := by
      funext p
      exact mul_comm _ _
    rwa [he] at h
  have hD : HasSum (g ∘ (↑) : {p : ι × ι | p.1 = p.2} → ℝ) T := by
    let d : ι ≃ {p : ι × ι | p.1 = p.2} :=
      { toFun := fun i => ⟨(i, i), rfl⟩
        invFun := fun p => p.1.1
        left_inv := fun _ => rfl
        right_inv := fun p => Subtype.ext (Prod.ext rfl p.2) }
    have h := (d.symm.hasSum_iff (f := fun i => f i * f i)).2 hT
    have he : (fun i => f i * f i) ∘ d.symm = (g ∘ (↑) : {p : ι × ι | p.1 = p.2} → ℝ) := by
      funext p
      have hp : p.1.1 = p.1.2 := p.2
      change f p.1.1 * f p.1.1 = f p.1.1 * f p.1.2
      rw [← hp]
    rwa [he] at h
  have hdisj : Disjoint {p : ι × ι | p.1 < p.2} {p : ι × ι | p.2 < p.1} :=
    Set.disjoint_left.2 fun p h1 h2 => lt_asymm h1 h2
  have hAB := hA.add_disjoint hdisj hB
  have hcompl : IsCompl ({p : ι × ι | p.1 < p.2} ∪ {p : ι × ι | p.2 < p.1})
      {p : ι × ι | p.1 = p.2} := by
    constructor
    · refine Set.disjoint_left.2 fun p h1 h2 => ?_
      have h2' : p.1 = p.2 := h2
      rcases h1 with h | h
      · exact absurd h2' (ne_of_lt h)
      · exact absurd h2'.symm (ne_of_lt h)
    · rw [codisjoint_iff, Set.top_eq_univ, Set.eq_univ_iff_forall]
      intro p
      rcases lt_trichotomy p.1 p.2 with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
  have hall := hAB.add_isCompl hcompl hD
  have hval : S * S = A + A + T := hgS.unique hall
  have hAval : A = (S ^ 2 - T) / 2 := by linarith [hval, sq S]
  rw [← hAval]
  exact hA

/-- The sum of `f a * f b` over the pairs with `a ≤ b`, for a non-negative family `f` with sum
`S` whose squares have sum `T`, is `(S ^ 2 + T) / 2`. -/
theorem hasSum_le (hf : ∀ i, 0 ≤ f i) {S T : ℝ} (hS : HasSum f S)
    (hT : HasSum (fun i => f i * f i) T) :
    HasSum (fun p : {p : ι × ι // p.1 ≤ p.2} => f p.1.1 * f p.1.2) ((S ^ 2 + T) / 2) := by
  set g : ι × ι → ℝ := fun p => f p.1 * f p.2 with hg
  have hA : HasSum (g ∘ (↑) : {p : ι × ι | p.1 < p.2} → ℝ) ((S ^ 2 - T) / 2) :=
    hasSum_lt hf hS hT
  have hD : HasSum (g ∘ (↑) : {p : ι × ι | p.1 = p.2} → ℝ) T := by
    let d : ι ≃ {p : ι × ι | p.1 = p.2} :=
      { toFun := fun i => ⟨(i, i), rfl⟩
        invFun := fun p => p.1.1
        left_inv := fun _ => rfl
        right_inv := fun p => Subtype.ext (Prod.ext rfl p.2) }
    have h := (d.symm.hasSum_iff (f := fun i => f i * f i)).2 hT
    have he : (fun i => f i * f i) ∘ d.symm = (g ∘ (↑) : {p : ι × ι | p.1 = p.2} → ℝ) := by
      funext p
      have hp : p.1.1 = p.1.2 := p.2
      change f p.1.1 * f p.1.1 = f p.1.1 * f p.1.2
      rw [← hp]
    rwa [he] at h
  have hdisj : Disjoint {p : ι × ι | p.1 < p.2} {p : ι × ι | p.1 = p.2} :=
    Set.disjoint_left.2 fun p h1 h2 => ne_of_lt h1 h2
  have hAD := hA.add_disjoint hdisj hD
  have hset : ({p : ι × ι | p.1 < p.2} ∪ {p : ι × ι | p.1 = p.2}) = {p : ι × ι | p.1 ≤ p.2} := by
    ext p
    exact le_iff_lt_or_eq.symm
  rw [hset] at hAD
  have hv : (S ^ 2 - T) / 2 + T = (S ^ 2 + T) / 2 := by ring
  rw [hv] at hAD
  exact hAD

end Symmetric

section PNat

/-- A sum of `1 / n ^ a` over the natural numbers, with `a ≠ 0`, is the sum over the positive
integers: the term at zero vanishes. -/
theorem hasSum_pnat_inv_pow (a : ℕ) (ha : a ≠ 0) {x : ℝ}
    (h : HasSum (fun n : ℕ => 1 / (n : ℝ) ^ a) x) :
    HasSum (fun n : ℕ+ => (((n : ℕ) : ℝ) ^ a)⁻¹) x := by
  have h' := (PNat.coe_injective.hasSum_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ a) (a := x) (by
    intro n hn
    have hn0 : n = 0 := by
      by_contra h0
      exact hn ⟨⟨n, Nat.pos_of_ne_zero h0⟩, rfl⟩
    rw [hn0, Nat.cast_zero, zero_pow ha, div_zero])).2 h
  have he : (fun n : ℕ+ => (((n : ℕ) : ℝ) ^ a)⁻¹) =
      (fun n : ℕ => 1 / (n : ℝ) ^ a) ∘ ((↑) : ℕ+ → ℕ) := by
    funext n
    rw [Function.comp_apply, one_div]
  rw [he]
  exact h'

/-- A series over the strictly increasing tuples of positive integers, with a product of inverse
powers as term, does not converge when the exponent of the largest index is one: along the
tuples `1 < 2 < ⋯ < k - 1 < k + m` it is a multiple of a tail of the harmonic series. -/
theorem not_summable_of_last_eq_one {k : ℕ} (hk : 0 < k) (e : Fin k → ℕ)
    (h : e ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ = 1) :
    ¬ Summable (fun n : Fin k ↪o ℕ+ => ∏ i, (((n i : ℕ) : ℝ) ^ e i)⁻¹) := by
  intro hs
  set l : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ with hl
  have hmono : ∀ m : ℕ, StrictMono fun i : Fin k => if i = l then k - 1 + m else i.val := by
    intro m i j hij
    have hij' : i.val < j.val := hij
    have hj : j.val ≤ k - 1 := by omega
    by_cases hjl : j = l
    · have hil : i ≠ l := fun h => by
        rw [h, hjl] at hij
        exact lt_irrefl _ hij
      simp only [hjl, hil, if_true, if_false]
      omega
    · have hil : i ≠ l := by
        intro h
        rw [h, hl] at hij'
        simp only at hij'
        omega
      simp only [hjl, hil, if_false]
      exact hij'
  let emb : ℕ → (Fin k ↪o ℕ+) := fun m =>
    OrderEmbedding.ofStrictMono (fun i => Nat.succPNat (if i = l then k - 1 + m else i.val))
      (Nat.succPNat_strictMono.comp (hmono m))
  have hemb : ∀ m i, ((emb m i : ℕ+) : ℕ) = (if i = l then k - 1 + m else i.val) + 1 :=
    fun m i => rfl
  have hinj : Function.Injective emb := by
    intro m m' hmm
    have h1 := hemb m l
    have h2 := hemb m' l
    rw [hmm] at h1
    rw [if_pos rfl] at h1 h2
    omega
  have h1 := hs.comp_injective hinj
  set C : ℝ := ∏ i ∈ Finset.univ.erase l, (((i.val + 1 : ℕ) : ℝ) ^ e i)⁻¹ with hC
  have hkm : ∀ m : ℕ, k - 1 + m + 1 = k + m := fun m => by omega
  have hCpos : 0 < C := Finset.prod_pos fun i _ => inv_pos.2 (pow_pos (by positivity) _)
  have hterm : ∀ m, (∏ i, (((emb m i : ℕ) : ℝ) ^ e i)⁻¹) = C * ((k + m : ℕ) : ℝ)⁻¹ := by
    intro m
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l), mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun i hi => ?_
      have hil : i ≠ l := Finset.ne_of_mem_erase hi
      rw [hemb, if_neg hil]
    · rw [hemb, if_pos rfl, h, pow_one, hkm]
  have h2 : Summable (fun m : ℕ => C * ((k + m : ℕ) : ℝ)⁻¹) :=
    h1.congr fun m => hterm m
  have h3 : Summable (fun m : ℕ => ((k + m : ℕ) : ℝ)⁻¹) :=
    (summable_mul_left_iff hCpos.ne').1 h2
  have h4 : Summable (fun m : ℕ => ((m : ℕ) : ℝ)⁻¹) := by
    rw [← summable_nat_add_iff k]
    exact h3.congr fun m => by rw [add_comm]
  exact Real.not_summable_natCast_inv h4

end PNat

end IncreasingPairSum
