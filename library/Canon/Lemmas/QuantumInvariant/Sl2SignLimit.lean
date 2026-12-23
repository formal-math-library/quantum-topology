/-
The state sums of quantum sl₂ over the rational functions, at the value minus one of the variable.
-/
import Canon.Lemmas.QuantumInvariant.Sl2ClassicalLimit
import Canon.Lemmas.QuantumInvariant.SignedFlipValue
import Canon.Lemmas.ReshetikhinTuraev.LinkingMatrix
import Canon.Lemmas.RootSystem.LongestWords

/-!
# Quantum `sl₂` at `s = -1`

For quantum `sl₂` over the rational functions, with the variable `X` for the parameter
`s = v ^ (1 / 2)`, the value `X = -1` gives `v = 1`: the quantum group is classical there, but
the diagonal factor `s ^ (μ ν)` of the R-matrix is the sign `(-1) ^ (μ ν)`.  The braiding is
then the flip with the sign `-1` on the pairs of vectors of odd weight, and the state sum of a
braid word is the product over the components of the closure of the sums of the colours, where
the vectors of odd colour on a component of framing `f` carry the sign `(-1) ^ f`.

## Main results

* `QuantumInvariant.exists_zpow_eq_ite_add_mul`: `X ^ e` is `1` or `-1` modulo `X + 1`.
* `QuantumInvariant.even_toWeight_typeA_one`: the weights of the root lattice are even.
* `QuantumInvariant.IsLinkValue.IsHighestWeightSum.eval_neg_one_braidValue_sl2`: the value at
  `X = -1` of the state sum of a braid word.
* `QuantumInvariant.IsLinkValue.IsHighestWeightSum.eval_neg_one_sum_K_neg_twoRho_sl2`: the value
  at `X = -1` of the quantum dimension of a block is its number of basis vectors.
* `QuantumInvariant.IsLinkValue.IsHighestWeightSum.eval_neg_one_braidValue_sl2_dim_four`: with
  the colour `∑ k < 4, dim_q (V_k) V_k` on every component the value at `X = -1` is the product
  over the components of `30` for an even framing and `-10` for an odd one.
-/

open QuantumGroup QuantumGroup.CartanDatum

namespace QuantumInvariant

open IsLinkValue

variable {F : Type*} [Field F]

/-- Every power of the variable is congruent to a sign modulo `X + 1` in the ring of Laurent
polynomials: to `-1` for an odd exponent and to `1` for an even one. -/
theorem exists_zpow_eq_ite_add_mul (e : ℤ) :
    ∃ a : ↥(laurentRing F),
      (RatFunc.X : RatFunc F) ^ e =
        (if Odd e then -1 else 1) + (RatFunc.X + 1) * (a : RatFunc F) := by
  have hX : (RatFunc.X : RatFunc F) ≠ 0 := RatFunc.X_ne_zero
  have hXm : (RatFunc.X : RatFunc F) ∈ laurentRing F := by
    simpa using zpow_mem_laurentRing (F := F) 1
  have hnat : ∀ d : ℕ, ∃ a : ↥(laurentRing F),
      (RatFunc.X : RatFunc F) ^ (2 * d) = 1 + (RatFunc.X + 1) * (a : RatFunc F) := by
    intro d
    induction d with
    | zero => exact ⟨0, by rw [mul_zero, pow_zero, Subring.coe_zero, mul_zero, add_zero]⟩
    | succ d ih =>
      obtain ⟨a, ha⟩ := ih
      refine ⟨⟨RatFunc.X, hXm⟩ * ⟨RatFunc.X, hXm⟩ * a + (⟨RatFunc.X, hXm⟩ - 1), ?_⟩
      rw [show 2 * (d + 1) = 2 * d + 2 by ring, pow_add, ha]
      push_cast
      ring
  have heven : ∀ m : ℤ, ∃ a : ↥(laurentRing F),
      (RatFunc.X : RatFunc F) ^ (2 * m) = 1 + (RatFunc.X + 1) * (a : RatFunc F) := by
    intro m
    obtain ⟨d, rfl | rfl⟩ := m.eq_nat_or_neg
    · obtain ⟨a, ha⟩ := hnat d
      refine ⟨a, ?_⟩
      rw [← ha, ← zpow_natCast]
      congr 1
    · obtain ⟨a, ha⟩ := hnat d
      refine ⟨-(⟨(RatFunc.X : RatFunc F) ^ (2 * -(d : ℤ)), zpow_mem_laurentRing _⟩ * a), ?_⟩
      push_cast
      have hd : (RatFunc.X : RatFunc F) ^ (2 * -(d : ℤ)) =
          ((RatFunc.X : RatFunc F) ^ (2 * d))⁻¹ := by
        rw [mul_neg, zpow_neg, ← zpow_natCast]
        congr 2
      rw [hd]
      have h0 : (RatFunc.X : RatFunc F) ^ (2 * d) ≠ 0 := pow_ne_zero _ hX
      field_simp
      rw [ha]
      ring
  rcases Int.even_or_odd' e with ⟨m, rfl | rfl⟩
  · obtain ⟨a, ha⟩ := heven m
    exact ⟨a, by rw [if_neg (by simp), ha]⟩
  · obtain ⟨a, ha⟩ := heven m
    refine ⟨1 + a * ⟨RatFunc.X, hXm⟩, ?_⟩
    rw [if_pos (odd_two_mul_add_one m), zpow_add₀ hX, zpow_one, ha]
    push_cast
    ring

/-- The weights of the root lattice of `sl₂` are even. -/
theorem even_toWeight_typeA_one (β : Fin 1 → ℤ) : Even ((typeA 1).toWeight β 0) := by
  have hc : (typeA 1).cartan = !![2] := by decide
  have h : (typeA 1).toWeight β 0 = 2 * β 0 := by simp [toWeight, simpleRoot, hc, mul_comm]
  rw [h]
  exact even_two_mul _

variable [CharZero F] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {ρ : Uq (RatFunc F) (Units.mk0 (RatFunc.X : RatFunc F) RatFunc.X_ne_zero ^ (typeA 1).index)
    (RootDatum.rootLattice (typeA 1)) →ₐ[RatFunc F] Matrix ι ι (RatFunc F)}
  {col : ι → Fin 1 → ℤ}

namespace IsLinkValue.IsHighestWeightSum

/-- Over the rational functions, with the variable for the parameter `s`, the state sum of a
braid word in a sum of highest weight modules of quantum `sl₂`, with colours that are Laurent
polynomials, is, up to a multiple of `X + 1` by a Laurent polynomial, the product over the
components `k` of the closure of the sums of the colours, where the basis vectors of odd colour
carry the sign `(-1) ^ f`, `f` being the framing of `k`. -/
theorem exists_braidValue_eq_prod_add_sl2
    (hρ : IsHighestWeightSum (typeA 1) (Units.mk0 (RatFunc.X : RatFunc F) RatFunc.X_ne_zero) ρ
      col)
    {w₀ : List (Fin 1)} (hw₀ : (typeA 1).IsLongestWord w₀) {n : ℕ}
    (w : List (Fin (n - 1) × Bool))
    (ω : ReshetikhinTuraev.Component w → (Fin 1 → ℤ) → RatFunc F)
    (hω : ∀ k μ, ω k μ ∈ laurentRing F) :
    ∃ a : ↥(laurentRing F),
      braidValue (typeA 1) (Units.mk0 (RatFunc.X : RatFunc F) RatFunc.X_ne_zero) ρ col
          (braiding (typeA 1) (Units.mk0 (RatFunc.X : RatFunc F) RatFunc.X_ne_zero) ρ ρ w₀) w ω =
        ∏ k : ReshetikhinTuraev.Component w, ∑ b : ι, ω k (col b) *
            (if Odd (col b 0) then (-1 : RatFunc F) ^ ReshetikhinTuraev.linkingMatrix w k k
              else 1) +
          (RatFunc.X + 1) * (a : RatFunc F) := by
  have hq := pow_index_typeA_one_pow_ne_one (not_isOfFinOrder_ratFuncX (F := F))
  have hπmem : (RatFunc.X : RatFunc F) + 1 ∈ laurentRing F :=
    Subring.add_mem _ (by simpa using zpow_mem_laurentRing 1) (Subring.one_mem _)
  have hπ : algebraMap ↥(laurentRing F) (RatFunc F) ⟨RatFunc.X + 1, hπmem⟩ ≠ 0 := by
    change (RatFunc.X : RatFunc F) + 1 ≠ 0
    intro h
    have h1 : (Units.mk0 (RatFunc.X : RatFunc F) RatFunc.X_ne_zero) ^ (2 : ℤ) = 1 := by
      refine Units.ext ?_
      rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, Units.val_one, eq_neg_of_add_eq_zero_left h]
      norm_num
    exact two_ne_zero (ratFuncX_zpow_eq_one 2 h1)
  have hswf : ∀ μ ν : Fin 1 → ℤ, (typeA 1).scaledWeightForm μ ν = μ 0 * ν 0 := fun μ ν => by
    have hc : (typeA 1).cartan = !![2] := by decide
    have hd : ∀ i, (typeA 1).d i = 1 := fun _ => rfl
    simp [scaledWeightForm, hc, hd, Matrix.adjugate_fin_one, dotProduct, Matrix.mulVec]
  have hodd : ∀ (μ β : Fin 1 → ℤ), Odd ((μ - (typeA 1).toWeight β) 0) ↔ Odd (μ 0) := fun μ β => by
    rw [Pi.sub_apply, Int.odd_sub]
    exact iff_true_right (even_toWeight_typeA_one β)
  obtain ⟨a, ha⟩ := braidValue_eq_sum_add (A := ↥(laurentRing F)) Subtype.val_injective hq hπ
    (χ₀ := fun μ ν => if Odd (μ 0) ∧ Odd (ν 0) then (-1 : RatFunc F) else 1)
    (fun μ ν => by
      split_ifs
      · exact Subring.neg_mem _ (Subring.one_mem _)
      · exact Subring.one_mem _)
    (fun μ ν => by split_ifs <;> norm_num)
    (fun μ ν β => by simp only [hodd])
    (fun μ ν β => by simp only [hodd])
    (fun μ ν => by
      obtain ⟨a, ha⟩ := exists_zpow_eq_ite_add_mul (F := F) (μ 0 * ν 0)
      refine ⟨a, ?_⟩
      rw [hswf, Units.val_zpow_eq_zpow_val]
      simp only [Int.odd_mul] at ha
      exact ha)
    (fun e => by
      obtain ⟨a, ha⟩ := exists_zpow_eq_ite_add_mul (F := F) (2 * e)
      refine ⟨a, ?_⟩
      rw [index_typeA_one, Units.val_zpow_eq_zpow_val]
      rw [if_neg (by simp)] at ha
      exact ha)
    hρ hw₀ w ω fun k μ => ⟨⟨_, hω k μ⟩, rfl⟩
  refine ⟨a, ?_⟩
  rw [ha]
  exact congrArg (· + _)
    (sum_prod_mul_wordOp_diagonal_mul_flipMatrix col (fun a => Odd (col a 0)) w ω)

/-- **Quantum `sl₂` at `s = -1`.**  Over the rational functions, with the variable for the
parameter `s = v ^ (1 / 2)`, the value at `X = -1` of the state sum of a braid word in a sum of
highest weight modules of quantum `sl₂` is the product over the components `k` of the closure of
the sums over the basis of the values of the colours at `X = -1`, where the basis vectors of odd
colour carry the sign `(-1) ^ f`, `f` being the framing of `k`: its entry on the diagonal of the
linking matrix of the word. -/
theorem eval_neg_one_braidValue_sl2
    (hρ : IsHighestWeightSum (typeA 1) (Units.mk0 (RatFunc.X : RatFunc F) RatFunc.X_ne_zero) ρ
      col)
    {w₀ : List (Fin 1)} (hw₀ : (typeA 1).IsLongestWord w₀) {n : ℕ}
    (w : List (Fin (n - 1) × Bool))
    (ω : ReshetikhinTuraev.Component w → (Fin 1 → ℤ) → RatFunc F)
    (hω : ∀ k μ, ω k μ ∈ laurentRing F) :
    RatFunc.eval (RingHom.id F) (-1)
        (braidValue (typeA 1) (Units.mk0 (RatFunc.X : RatFunc F) RatFunc.X_ne_zero) ρ col
          (braiding (typeA 1) (Units.mk0 (RatFunc.X : RatFunc F) RatFunc.X_ne_zero) ρ ρ w₀) w ω) =
      ∏ k : ReshetikhinTuraev.Component w,
        ∑ b : ι, RatFunc.eval (RingHom.id F) (-1) (ω k (col b)) *
          (if Odd (col b 0) then (-1 : F) ^ ReshetikhinTuraev.linkingMatrix w k k else 1) := by
  obtain ⟨a, ha⟩ := hρ.exists_braidValue_eq_prod_add_sl2 hw₀ w ω hω
  have hne : (-1 : F) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have hπmem : (RatFunc.X : RatFunc F) + 1 ∈ laurentRing F :=
    Subring.add_mem _ (by simpa using zpow_mem_laurentRing 1) (Subring.one_mem _)
  have hsgn : ∀ (k : ReshetikhinTuraev.Component w) (b : ι),
      (if Odd (col b 0) then (-1 : RatFunc F) ^ ReshetikhinTuraev.linkingMatrix w k k else 1) ∈
        laurentRing F := by
    intro k b
    split_ifs
    · rcases Int.even_or_odd (ReshetikhinTuraev.linkingMatrix w k k) with he | ho
      · rw [he.neg_one_zpow]
        exact Subring.one_mem _
      · rw [ho.neg_one_zpow]
        exact Subring.neg_mem _ (Subring.one_mem _)
    · exact Subring.one_mem _
  have h1 : braidValue (typeA 1) (Units.mk0 (RatFunc.X : RatFunc F) RatFunc.X_ne_zero) ρ col
      (braiding (typeA 1) (Units.mk0 (RatFunc.X : RatFunc F) RatFunc.X_ne_zero) ρ ρ w₀) w ω =
      ((∏ k : ReshetikhinTuraev.Component w, ∑ b : ι,
          (⟨ω k (col b), hω k _⟩ : ↥(laurentRing F)) * ⟨_, hsgn k b⟩ +
        ⟨RatFunc.X + 1, hπmem⟩ * a : ↥(laurentRing F)) : RatFunc F) := by
    rw [ha]
    push_cast
    rfl
  rw [h1, ← laurentEval_apply (-1) hne, map_add, map_mul, map_prod]
  have h2 : laurentEval (-1) hne ⟨RatFunc.X + 1, hπmem⟩ = 0 := by
    rw [laurentEval_apply]
    change RatFunc.eval (RingHom.id F) (-1) (RatFunc.X + 1) = 0
    have h3 : (RatFunc.X : RatFunc F) + 1 =
        algebraMap (Polynomial F) (RatFunc F) (Polynomial.X + 1) := by
      rw [map_add, map_one, RatFunc.algebraMap_X]
    rw [h3, RatFunc.eval_algebraMap]
    simp
  rw [h2, zero_mul, add_zero]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_mul]
  congr 1
  rw [laurentEval_apply]
  change RatFunc.eval (RingHom.id F) (-1)
    (if Odd (col b 0) then (-1 : RatFunc F) ^ ReshetikhinTuraev.linkingMatrix w k k else 1) = _
  have hm1 : RatFunc.eval (RingHom.id F) (-1) (-1 : RatFunc F) = -1 := by
    have h4 : (-1 : RatFunc F) = algebraMap (Polynomial F) (RatFunc F) (-1) := by
      rw [map_neg, map_one]
    rw [h4, RatFunc.eval_algebraMap]
    simp
  split_ifs
  · rcases Int.even_or_odd (ReshetikhinTuraev.linkingMatrix w k k) with he | ho
    · rw [he.neg_one_zpow, he.neg_one_zpow, RatFunc.eval_one]
    · rw [ho.neg_one_zpow, ho.neg_one_zpow, hm1]
  · exact RatFunc.eval_one _ _

/-- The value at `X = -1` of the state sum of a braid word whose components, named by a
bijection `e`, carry colours `κ a` with Laurent polynomials as coefficients, in a sum of highest
weight modules of quantum `sl₂`: the product over the components `a` of the sums over the basis
of the values of the coefficients at `X = -1`, the basis vectors of odd colour with the sign
`(-1) ^ f`, `f` being the framing of the component `a`. -/
theorem eval_neg_one_braidValue_sl2_of_bijective
    (hρ : IsHighestWeightSum (typeA 1) (Units.mk0 (RatFunc.X : RatFunc F) RatFunc.X_ne_zero) ρ
      col)
    {w₀ : List (Fin 1)} (hw₀ : (typeA 1).IsLongestWord w₀) {n m : ℕ}
    (w : List (Fin (n - 1) × Bool)) {e : Fin m → ReshetikhinTuraev.Component w}
    (he : Function.Bijective e) (κ : Fin m → (Fin 1 → ℤ) → RatFunc F)
    (hκ : ∀ a μ, κ a μ ∈ laurentRing F) :
    RatFunc.eval (RingHom.id F) (-1)
        (braidValue (typeA 1) (Units.mk0 (RatFunc.X : RatFunc F) RatFunc.X_ne_zero) ρ col
          (braiding (typeA 1) (Units.mk0 (RatFunc.X : RatFunc F) RatFunc.X_ne_zero) ρ ρ w₀) w
          fun k μ => ∑ a, if e a = k then κ a μ else 0) =
      ∏ a, ∑ b : ι, RatFunc.eval (RingHom.id F) (-1) (κ a (col b)) *
        (if Odd (col b 0) then (-1 : F) ^ ReshetikhinTuraev.linkingMatrix w (e a) (e a)
          else 1) := by
  have hω : ∀ (k : ReshetikhinTuraev.Component w) (μ : Fin 1 → ℤ),
      (∑ a, if e a = k then κ a μ else 0) ∈ laurentRing F := fun k μ =>
    Subring.sum_mem _ fun a _ => by
      split_ifs
      · exact hκ a μ
      · exact Subring.zero_mem _
  rw [hρ.eval_neg_one_braidValue_sl2 hw₀ w _ hω, ← (Equiv.ofBijective e he).prod_comp]
  refine Finset.prod_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Equiv.ofBijective_apply]
  have h2 : (∑ a', if e a' = e a then κ a' (col b) else 0) = κ a (col b) := by
    rw [Finset.sum_eq_single a]
    · rw [if_pos rfl]
    · intro a' _ ha'
      rw [if_neg fun h' => ha' (he.1 h')]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  rw [h2]

/-- The value at `X = -1` of the quantum dimension of the block of colour `μ` of a sum of
highest weight modules of quantum `sl₂` over the rational functions is the number of basis
vectors of the block: the dimension of the module `V_μ`. -/
theorem eval_neg_one_sum_K_neg_twoRho_sl2
    (hρ : IsHighestWeightSum (typeA 1) (Units.mk0 (RatFunc.X : RatFunc F) RatFunc.X_ne_zero) ρ
      col)
    (μ : Fin 1 → ℤ) :
    RatFunc.eval (RingHom.id F) (-1)
        (∑ a, if μ = col a then
          ρ (Uq.K (RatFunc F)
            (Units.mk0 (RatFunc.X : RatFunc F) RatFunc.X_ne_zero ^ (typeA 1).index)
            (RootDatum.rootLattice (typeA 1)) (-(typeA 1).twoRho)) a a
        else 0) =
      (Fintype.card {a : ι // col a = μ} : F) := by
  have h := hρ.eval_neg_one_braidValue_sl2 isLongestWord_typeA_one
    ([] : List (Fin (1 - 1) × Bool)) (fun _ ν => if μ = ν then 1 else 0) fun _ ν => by
      split_ifs
      · exact Subring.one_mem _
      · exact Subring.zero_mem _
  rw [braidValue_nil_one] at h
  have hl : (∑ a, if μ = col a then
      ρ (Uq.K (RatFunc F) (Units.mk0 (RatFunc.X : RatFunc F) RatFunc.X_ne_zero ^ (typeA 1).index)
        (RootDatum.rootLattice (typeA 1)) (-(typeA 1).twoRho)) a a else 0) =
      ∑ a, (if μ = col a then (1 : RatFunc F) else 0) *
        ρ (Uq.K (RatFunc F) (Units.mk0 (RatFunc.X : RatFunc F) RatFunc.X_ne_zero ^ (typeA 1).index)
          (RootDatum.rootLattice (typeA 1)) (-(typeA 1).twoRho)) a a :=
    Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
  rw [hl, h]
  have huniq : ∀ k : ReshetikhinTuraev.Component ([] : List (Fin (1 - 1) × Bool)),
      k = ReshetikhinTuraev.Component.mk [] 0 := by
    intro k
    obtain ⟨j, rfl⟩ := Quotient.exists_rep k
    rw [Subsingleton.elim j 0]
    rfl
  rw [Fintype.prod_eq_single (ReshetikhinTuraev.Component.mk [] 0) fun k hk =>
    absurd (huniq k) hk]
  have hr : ∀ b : ι, RatFunc.eval (RingHom.id F) (-1) (if μ = col b then (1 : RatFunc F) else 0) *
      (if Odd (col b 0) then (-1 : F) ^ ReshetikhinTuraev.linkingMatrix
        ([] : List (Fin (1 - 1) × Bool)) (ReshetikhinTuraev.Component.mk [] 0)
        (ReshetikhinTuraev.Component.mk [] 0) else 1) =
      if col b = μ then (1 : F) else 0 := by
    intro b
    rw [ReshetikhinTuraev.linkingMatrix_nil, Matrix.zero_apply, zpow_zero, ite_self, mul_one]
    by_cases hb : col b = μ
    · rw [if_pos hb.symm, if_pos hb, RatFunc.eval_one]
    · rw [if_neg fun h => hb h.symm, if_neg hb, RatFunc.eval_zero]
  rw [Finset.sum_congr rfl fun b _ => hr b, Finset.sum_boole, Fintype.card_subtype]

/-- The value at `X = -1` of the state sum of a braid word when every component of the closure
carries the colour `∑ μ ∈ S, dim_q (V_μ) V_μ`, for a set `S` of weights, in a sum of highest
weight modules of quantum `sl₂`: the product over the components `k` of the sums, over the basis
vectors with colour in `S`, of the numbers of basis vectors of their blocks, those of odd colour
with the sign `(-1) ^ f`, `f` being the framing of `k`. -/
theorem eval_neg_one_braidValue_sl2_dim
    (hρ : IsHighestWeightSum (typeA 1) (Units.mk0 (RatFunc.X : RatFunc F) RatFunc.X_ne_zero) ρ
      col)
    {w₀ : List (Fin 1)} (hw₀ : (typeA 1).IsLongestWord w₀) {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) (S : Set (Fin 1 → ℤ)) [DecidablePred (· ∈ S)] :
    RatFunc.eval (RingHom.id F) (-1)
        (braidValue (typeA 1) (Units.mk0 (RatFunc.X : RatFunc F) RatFunc.X_ne_zero) ρ col
          (braiding (typeA 1) (Units.mk0 (RatFunc.X : RatFunc F) RatFunc.X_ne_zero) ρ ρ w₀) w
          fun _ μ => if μ ∈ S then
            ∑ a, if μ = col a then
              ρ (Uq.K (RatFunc F)
                (Units.mk0 (RatFunc.X : RatFunc F) RatFunc.X_ne_zero ^ (typeA 1).index)
                (RootDatum.rootLattice (typeA 1)) (-(typeA 1).twoRho)) a a
            else 0
          else 0) =
      ∏ k : ReshetikhinTuraev.Component w,
        ∑ b : ι, (if col b ∈ S then (Fintype.card {a : ι // col a = col b} : F) else 0) *
          (if Odd (col b 0) then (-1 : F) ^ ReshetikhinTuraev.linkingMatrix w k k else 1) := by
  have hC : (typeA 1).IsFiniteType := IsLongestWord.isFiniteType _ hw₀
  rw [hρ.eval_neg_one_braidValue_sl2 hw₀ w _ fun _ μ => by
    split_ifs
    · exact sum_K_neg_twoRho_mem_laurentRing hC hρ μ
    · exact Subring.zero_mem _]
  refine Finset.prod_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => ?_
  congr 1
  split_ifs
  · exact hρ.eval_neg_one_sum_K_neg_twoRho_sl2 (col b)
  · exact RatFunc.eval_zero _ _

omit [CharZero F] in
/-- In a sum of highest weight modules of quantum `sl₂` that contains `V_0, …, V_3`, the sum over
the basis vectors with colour in `{0, 1, 2, 3}` of the numbers of basis vectors of their blocks,
those of odd colour multiplied by `σ`, is `10 + 20 σ = 1 ^ 2 + 3 ^ 2 + (2 ^ 2 + 4 ^ 2) σ`. -/
theorem sum_card_mul_sign_sl2
    (hρ : IsHighestWeightSum (typeA 1) (Units.mk0 (RatFunc.X : RatFunc F) RatFunc.X_ne_zero) ρ
      col)
    (S : Set (Fin 1 → ℤ)) [DecidablePred (· ∈ S)] (hS : ∀ μ, μ ∈ S ↔ 0 ≤ μ 0 ∧ μ 0 < 4)
    (hsub : S ⊆ Set.range col) (σ : F) :
    (∑ b : ι, (if col b ∈ S then (Fintype.card {a : ι // col a = col b} : F) else 0) *
        (if Odd (col b 0) then σ else 1)) = 10 + 20 * σ := by
  have hcard := fun a => hρ.card_sl2 (not_isOfFinOrder_ratFuncX (F := F)) a
  have h1 := sum_ite_colour_lt (R := F) hcard 4
    (fun μ h0 h4 => hsub ((hS μ).2 ⟨h0, by exact_mod_cast h4⟩))
    (fun μ => (((μ 0).toNat : F) + 1) * (if Odd (μ 0) then σ else 1))
  have h2 : (∑ b : ι, (if col b ∈ S then (Fintype.card {a : ι // col a = col b} : F) else 0) *
      (if Odd (col b 0) then σ else 1)) =
      ∑ b, if 0 ≤ col b 0 ∧ col b 0 < ((4 : ℕ) : ℤ) then
        (((col b 0).toNat : F) + 1) * (if Odd (col b 0) then σ else 1) else 0 := by
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : col b ∈ S
    · have hb' : 0 ≤ col b 0 ∧ col b 0 < ((4 : ℕ) : ℤ) := by exact_mod_cast (hS _).1 hb
      rw [if_pos hb, if_pos hb', hcard b, Nat.cast_add, Nat.cast_one]
    · have hb' : ¬ (0 ≤ col b 0 ∧ col b 0 < ((4 : ℕ) : ℤ)) := fun h =>
        hb ((hS _).2 (by exact_mod_cast h))
      rw [if_neg hb, if_neg hb', zero_mul]
  rw [h2, h1, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  have e0 : ¬ Odd (((0 : ℕ) : ℤ)) := by decide
  have e1 : Odd (((1 : ℕ) : ℤ)) := by decide
  have e2 : ¬ Odd (((2 : ℕ) : ℤ)) := by decide
  have e3 : Odd (((3 : ℕ) : ℤ)) := by decide
  simp only [Int.toNat_natCast, if_neg e0, if_pos e1, if_neg e2, if_pos e3]
  push_cast
  ring

/-- **The Kirby colour of `sl₂` at `X = -1`.**  In a sum of highest weight modules of quantum
`sl₂` over the rational functions that contains `V_0, …, V_3`, the state sum of a braid word with
every component of the closure coloured by `∑ k < 4, dim_q (V_k) V_k` has at `X = -1` the value
`∏ (10 + 20 (-1) ^ f)`, the product over the components of the closure, `f` being the framing
of the component: a factor `30` for an even framing and `-10` for an odd one. -/
theorem eval_neg_one_braidValue_sl2_dim_four
    (hρ : IsHighestWeightSum (typeA 1) (Units.mk0 (RatFunc.X : RatFunc F) RatFunc.X_ne_zero) ρ
      col)
    {w₀ : List (Fin 1)} (hw₀ : (typeA 1).IsLongestWord w₀) {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) (S : Set (Fin 1 → ℤ)) [DecidablePred (· ∈ S)]
    (hS : ∀ μ, μ ∈ S ↔ 0 ≤ μ 0 ∧ μ 0 < 4) (hsub : S ⊆ Set.range col) :
    RatFunc.eval (RingHom.id F) (-1)
        (braidValue (typeA 1) (Units.mk0 (RatFunc.X : RatFunc F) RatFunc.X_ne_zero) ρ col
          (braiding (typeA 1) (Units.mk0 (RatFunc.X : RatFunc F) RatFunc.X_ne_zero) ρ ρ w₀) w
          fun _ μ => if μ ∈ S then
            ∑ a, if μ = col a then
              ρ (Uq.K (RatFunc F)
                (Units.mk0 (RatFunc.X : RatFunc F) RatFunc.X_ne_zero ^ (typeA 1).index)
                (RootDatum.rootLattice (typeA 1)) (-(typeA 1).twoRho)) a a
            else 0
          else 0) =
      ∏ k : ReshetikhinTuraev.Component w,
        if Even (ReshetikhinTuraev.linkingMatrix w k k) then (30 : F) else -10 := by
  rw [hρ.eval_neg_one_braidValue_sl2_dim hw₀ w S]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [hρ.sum_card_mul_sign_sl2 S hS hsub]
  rcases Int.even_or_odd (ReshetikhinTuraev.linkingMatrix w k k) with he | ho
  · rw [if_pos he, he.neg_one_zpow]
    norm_num
  · rw [if_neg (Int.not_even_iff_odd.2 ho), ho.neg_one_zpow]
    norm_num

end IsLinkValue.IsHighestWeightSum

end QuantumInvariant
