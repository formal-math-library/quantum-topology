/-
The state sums of quantum sl₂ over the rational functions, at the value one of the variable.
-/
import Canon.Lemmas.QuantumInvariant.ClassicalLimitEval
import Canon.Lemmas.QuantumInvariant.Sl2BlockCard

/-!
# The classical limit for quantum `sl₂`

For quantum `sl₂` over the rational functions, with the variable for the parameter `s`, the
module `V_k` has dimension `k + 1`, so the classical limit of
`Canon.Lemmas.QuantumInvariant.ClassicalLimitEval` gives numbers: in a sum of highest weight
modules that contains `V_0, …, V_(B - 1)`, the state sum of a braid word whose closure has `m`
components, each coloured by `∑ k < B, g_k V_k`, has at `X = 1` the value
`(∑ k < B, (k + 1) g_k (1)) ^ m`.  With the quantum dimensions as coefficients, which is the
Kirby colour of the surgery formula, the value is `(∑ k < B, (k + 1) ^ 2) ^ m`.

## Main results

* `QuantumInvariant.sum_ite_colour_lt`: a sum over the basis vectors with colour in `[0, B)`.
* `QuantumInvariant.IsLinkValue.IsHighestWeightSum.eval_one_braidValue_sl2`: the value at
  `X = 1` for the colour `∑ k < B, g_k V_k` on every component.
* `QuantumInvariant.IsLinkValue.IsHighestWeightSum.eval_one_braidValue_sl2_dim`: the value at
  `X = 1` for the colour `∑ k < B, dim_q (V_k) V_k` on every component.
-/

open QuantumGroup QuantumGroup.CartanDatum

namespace QuantumInvariant

/-- A sum over the basis vectors of a module whose colours are single integers, with the blocks
of the colours `0, …, B - 1` present and the block of the colour `k` of size `k + 1`: the sum
of a function of the colour, over the basis vectors with colour in `[0, B)`, is the sum over
`k < B` of `k + 1` times the value at `k`. -/
theorem sum_ite_colour_lt {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommSemiring R]
    {col : ι → Fin 1 → ℤ}
    (hcard : ∀ a, Fintype.card {b // col b = col a} = (col a 0).toNat + 1) (B : ℕ)
    (hsub : ∀ μ : Fin 1 → ℤ, 0 ≤ μ 0 → μ 0 < (B : ℤ) → ∃ a, col a = μ)
    (g : (Fin 1 → ℤ) → R) :
    (∑ b, if 0 ≤ col b 0 ∧ col b 0 < (B : ℤ) then g (col b) else 0) =
      ∑ k ∈ Finset.range B, ((k : R) + 1) * g fun _ => (k : ℤ) := by
  classical
  set S : Finset (Fin 1 → ℤ) :=
    (Finset.range B).image (fun (k : ℕ) (_ : Fin 1) => (k : ℤ)) with hS
  have hmem : ∀ μ : Fin 1 → ℤ, (0 ≤ μ 0 ∧ μ 0 < (B : ℤ)) ↔ μ ∈ S := by
    intro μ
    rw [hS, Finset.mem_image]
    constructor
    · rintro ⟨h0, hB⟩
      refine ⟨(μ 0).toNat, Finset.mem_range.2 (by omega), funext fun i => ?_⟩
      rw [Subsingleton.elim i 0, Int.toNat_of_nonneg h0]
    · rintro ⟨k, hk, rfl⟩
      have := Finset.mem_range.1 hk
      exact ⟨Int.natCast_nonneg k, by show (k : ℤ) < B; omega⟩
  have h1 : (∑ b, if 0 ≤ col b 0 ∧ col b 0 < (B : ℤ) then g (col b) else 0) =
      ∑ μ ∈ S, ∑ b ∈ Finset.univ.filter (fun b => col b = μ), g (col b) := by
    rw [← Finset.sum_filter]
    have h2 := Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun b => col b ∈ S)
      (t := S) (g := col) (fun b hb => (Finset.mem_filter.1 hb).2) (fun b => g (col b))
    have h3 : (Finset.univ.filter fun b => 0 ≤ col b 0 ∧ col b 0 < (B : ℤ)) =
        Finset.univ.filter fun b => col b ∈ S :=
      Finset.filter_congr fun b _ => hmem (col b)
    rw [h3, ← h2]
    refine Finset.sum_congr rfl fun μ hμ => Finset.sum_congr ?_ fun _ _ => rfl
    ext b
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    exact ⟨fun hb => ⟨hb.1.1, hb.2⟩, fun hb => ⟨⟨hb.1, by rw [hb.2]; exact hμ⟩, hb.2⟩⟩
  have h4 : ∀ μ ∈ S, (∑ b ∈ Finset.univ.filter (fun b => col b = μ), g (col b)) =
      (((μ 0).toNat : R) + 1) * g μ := by
    intro μ hμ
    obtain ⟨a₀, ha₀⟩ := hsub μ ((hmem μ).2 hμ).1 ((hmem μ).2 hμ).2
    rw [Finset.sum_congr rfl fun b hb => by rw [(Finset.mem_filter.1 hb).2], Finset.sum_const,
      nsmul_eq_mul, ← Fintype.card_subtype, ← ha₀, hcard a₀]
    push_cast
    rfl
  rw [h1, Finset.sum_congr rfl h4, hS, Finset.sum_image]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Int.toNat_natCast]
  · intro k _ k' _ hkk
    have h6 : (k : ℤ) = (k' : ℤ) := congrFun hkk 0
    exact_mod_cast h6

variable {F : Type*} [Field F]

/-- The variable of a field of rational functions, as a unit, is not a root of unity. -/
theorem not_isOfFinOrder_ratFuncX :
    ¬ IsOfFinOrder (Units.mk0 (RatFunc.X : RatFunc F) RatFunc.X_ne_zero) := fun h => by
  obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  rw [← zpow_natCast] at h1
  exact hn.ne' (by exact_mod_cast ratFuncX_zpow_eq_one (n : ℤ) h1)

namespace IsLinkValue.IsHighestWeightSum

variable [CharZero F] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {ρ : Uq (RatFunc F) (Units.mk0 (RatFunc.X : RatFunc F) RatFunc.X_ne_zero ^ (typeA 1).index)
    (RootDatum.rootLattice (typeA 1)) →ₐ[RatFunc F] Matrix ι ι (RatFunc F)}
  {col : ι → Fin 1 → ℤ}

/-- **The classical limit for `sl₂`.**  In a sum of highest weight modules of quantum `sl₂` over
the rational functions that contains `V_0, …, V_(B - 1)`, the state sum of a braid word with
every component of the closure coloured by `∑ k < B, g_k V_k`, the `g_k` Laurent polynomials,
has at `X = 1` the value `(∑ k < B, (k + 1) g_k (1)) ^ m`, where `m` is the number of
components: `k + 1` is the dimension of `V_k`. -/
theorem eval_one_braidValue_sl2
    (hρ : IsHighestWeightSum (typeA 1) (Units.mk0 (RatFunc.X : RatFunc F) RatFunc.X_ne_zero) ρ
      col)
    {w₀ : List (Fin 1)} (hw₀ : (typeA 1).IsLongestWord w₀) {B : ℕ}
    (hsub : ∀ μ : Fin 1 → ℤ, 0 ≤ μ 0 → μ 0 < (B : ℤ) → ∃ a, col a = μ)
    {g : (Fin 1 → ℤ) → RatFunc F} (hg : ∀ μ, g μ ∈ laurentRing F) {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) :
    RatFunc.eval (RingHom.id F) 1
        (braidValue (typeA 1) (Units.mk0 (RatFunc.X : RatFunc F) RatFunc.X_ne_zero) ρ col
          (braiding (typeA 1) (Units.mk0 (RatFunc.X : RatFunc F) RatFunc.X_ne_zero) ρ ρ w₀) w
          fun _ μ => if 0 ≤ μ 0 ∧ μ 0 < (B : ℤ) then g μ else 0) =
      (∑ k ∈ Finset.range B,
          ((k : F) + 1) * RatFunc.eval (RingHom.id F) 1 (g fun _ => (k : ℤ))) ^
        Fintype.card (ReshetikhinTuraev.Component w) := by
  rw [eval_one_braidValue hρ hw₀ w _ fun _ μ => by
    split_ifs
    · exact hg μ
    · exact Subring.zero_mem _]
  rw [Finset.prod_const, Finset.card_univ,
    ← sum_ite_colour_lt (fun a => hρ.card_sl2 not_isOfFinOrder_ratFuncX a) B hsub
      fun μ => RatFunc.eval (RingHom.id F) 1 (g μ)]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · rfl
  · exact RatFunc.eval_zero _ _

/-- The value at `X = 1` of the quantum dimension of the block of colour `k` of a sum of
highest weight modules of quantum `sl₂` over the rational functions: the dimension `k + 1` of
the module `V_k`, when the block is present. -/
theorem eval_one_sum_K_neg_twoRho_sl2
    (hρ : IsHighestWeightSum (typeA 1) (Units.mk0 (RatFunc.X : RatFunc F) RatFunc.X_ne_zero) ρ
      col)
    (hC : (typeA 1).IsFiniteType) {k : ℕ} (hk : ∃ a, col a = fun _ => (k : ℤ)) :
    RatFunc.eval (RingHom.id F) 1
        (∑ a, if (fun _ => (k : ℤ)) = col a then
          ρ (Uq.K (RatFunc F)
            (Units.mk0 (RatFunc.X : RatFunc F) RatFunc.X_ne_zero ^ (typeA 1).index)
            (RootDatum.rootLattice (typeA 1)) (-(typeA 1).twoRho)) a a
        else 0) =
      (k : F) + 1 := by
  obtain ⟨a, ha⟩ := hk
  rw [eval_one_sum_K_neg_twoRho hC hρ, ← ha, hρ.card_sl2 not_isOfFinOrder_ratFuncX a, ha,
    Int.toNat_natCast]
  push_cast
  rfl

/-- **The Kirby colour of `sl₂` at `X = 1`.**  In a sum of highest weight modules of quantum
`sl₂` over the rational functions that contains `V_0, …, V_(B - 1)`, the state sum of a braid
word with every component of the closure coloured by `∑ k < B, dim_q (V_k) V_k` has at `X = 1`
the value `(∑ k < B, (k + 1) ^ 2) ^ m`, where `m` is the number of components. -/
theorem eval_one_braidValue_sl2_dim
    (hρ : IsHighestWeightSum (typeA 1) (Units.mk0 (RatFunc.X : RatFunc F) RatFunc.X_ne_zero) ρ
      col)
    {w₀ : List (Fin 1)} (hw₀ : (typeA 1).IsLongestWord w₀) {B : ℕ}
    (hsub : ∀ μ : Fin 1 → ℤ, 0 ≤ μ 0 → μ 0 < (B : ℤ) → ∃ a, col a = μ) {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) :
    RatFunc.eval (RingHom.id F) 1
        (braidValue (typeA 1) (Units.mk0 (RatFunc.X : RatFunc F) RatFunc.X_ne_zero) ρ col
          (braiding (typeA 1) (Units.mk0 (RatFunc.X : RatFunc F) RatFunc.X_ne_zero) ρ ρ w₀) w
          fun _ μ => if 0 ≤ μ 0 ∧ μ 0 < (B : ℤ) then
            ∑ a, if μ = col a then
              ρ (Uq.K (RatFunc F)
                (Units.mk0 (RatFunc.X : RatFunc F) RatFunc.X_ne_zero ^ (typeA 1).index)
                (RootDatum.rootLattice (typeA 1)) (-(typeA 1).twoRho)) a a
            else 0
          else 0) =
      (∑ k ∈ Finset.range B, ((k : F) + 1) ^ 2) ^
        Fintype.card (ReshetikhinTuraev.Component w) := by
  have hC : (typeA 1).IsFiniteType := IsLongestWord.isFiniteType _ hw₀
  rw [hρ.eval_one_braidValue_sl2 hw₀ hsub
    (fun μ => sum_K_neg_twoRho_mem_laurentRing hC hρ μ) w]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [hρ.eval_one_sum_K_neg_twoRho_sl2 hC
    (hsub _ (Int.natCast_nonneg k) (by exact_mod_cast Finset.mem_range.1 hk)), sq]

end IsLinkValue.IsHighestWeightSum

end QuantumInvariant
