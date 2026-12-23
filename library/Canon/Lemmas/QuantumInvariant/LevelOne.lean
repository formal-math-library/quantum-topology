/-
The invariant of Witten, Reshetikhin and Turaev of a simple Lie algebra at the level `ζ = 1`.
-/
import Canon.Lemmas.QuantumInvariant.StrongKirbyLevel
import Canon.QuantumInvariant.WRT
import Canon.Lemmas.QuantumInvariant.Sl2ClassicalLimit
import Canon.Lemmas.QuantumInvariant.IndexQuotient
import Canon.Lemmas.QuantumInvariant.HighestWeightDominant
import Canon.Lemmas.Braid.ClosureSurgery
import Canon.Lemmas.Inertia.Basic
import Canon.Lemmas.QuantumInvariant.Modules
import Canon.Lemmas.ReshetikhinTuraev.LinkingMatrix

/-!
# The level `ζ = 1`

At `X = 1` the quantum link invariants of a sum of highest weight modules are products over the
components of the link (`QuantumInvariant.eval_one_braidValue`).  So at the level `ζ = 1` the
invariant of a closed braid coloured by the Kirby colour is a power of a positive integer, the
number `1` is a strong Kirby level as soon as a colour module exists, and the surgery formula
gives a power of that integer.

## Main results

* `WRT.Lie.kirbyValue_one`: the invariant of a closed braid with `m` components coloured by
  `Ω(1)` is `c ^ m`, where `c` is the sum over the weights of the box of the squares of the
  sizes of the blocks.
* `WRT.Lie.isStrongKirbyLevel_one`: `1` is a strong Kirby level of a simple Cartan datum that
  has a colour module.
* `WRT.Lie.surgeryValue_one`: the surgery formula gives `c ^ (m - σ₊ - σ₋)`.
* `WRT.Lie.kirbyValue_typeA_one_one`, `WRT.Lie.surgeryValue_typeA_one_one`: for `sl₂`, where the
  box is `{0, 1, 2, 3}`, the integer is `30 = 1 ^ 2 + 2 ^ 2 + 3 ^ 2 + 4 ^ 2`.
* `WRT.Lie.colouredValue_typeA_one_one`: for `sl₂`, with the Kirby colour on one component and
  modules of highest weights `2 β a` on the others, the invariant is `30 * ∏ (2 β a + 1)`.
-/

open scoped Manifold ContDiff
open QuantumGroup QuantumInvariant QuantumInvariant.IsLinkValue

namespace WRT

namespace Lie

open IsStrongKirbyLevel IsValue

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {N : ℕ}
  {ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
    Matrix (Fin N) (Fin N) (RatFunc ℂ)}
  {col : Fin N → I → ℤ} {w₀ : List I}

open Classical in
/-- At the level `ζ = 1` the invariant of a closed braid with all components coloured by the
Kirby colour is the power, with the number of components as exponent, of the sum over the
basis vectors with colour in the box of the sizes of their blocks. -/
theorem kirbyValue_one (h : IsColourModule C 1 ρ col w₀) {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) :
    kirbyValue C 1 ρ col (braiding C ratParam ρ ρ w₀) w =
      (∑ b, if col b ∈ box C 1 then (Fintype.card {a // col a = col b} : ℂ) else 0) ^
        Fintype.card (ReshetikhinTuraev.Component w) :=
  eval_one_braidValue_dim h.1 h.2.1 w (box C 1)

/-- The box of the Kirby colour at the level `ζ = 1`: the weights with coordinates in
`[0, 2 D)`. -/
theorem mem_box_one_iff (μ : I → ℤ) :
    μ ∈ box C 1 ↔ ∀ i, 0 ≤ μ i ∧ μ i < 2 * C.index := by
  simp [box]

open Classical in
/-- At the level `ζ = 1` the sum over the basis vectors with colour in the box of the sizes of
their blocks is a positive integer. -/
theorem exists_sum_box_card_eq (h : IsColourModule C 1 ρ col w₀) :
    ∃ c : ℕ, 0 < c ∧
      (∑ b, if col b ∈ box C 1 then (Fintype.card {a // col a = col b} : ℂ) else 0) =
        (c : ℂ) := by
  refine ⟨∑ b, if col b ∈ box C 1 then Fintype.card {a // col a = col b} else 0, ?_,
    ?_⟩
  · have hD : 0 < C.index :=
      CartanDatum.index_pos C (CartanDatum.IsLongestWord.isFiniteType C h.2.1)
    have h0 : (0 : I → ℤ) ∈ box C 1 :=
      (mem_box_one_iff 0).2 fun i => ⟨le_rfl, by simpa using hD⟩
    obtain ⟨b₀, hb₀⟩ := h.2.2 h0
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun b =>
      if col b ∈ box C 1 then Fintype.card {a // col a = col b} else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ b₀))
    rw [if_pos (by rw [hb₀]; exact h0)]
    exact Fintype.card_pos_iff.2 ⟨⟨b₀, rfl⟩⟩
  · push_cast
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> simp

/-- The Kirby colour at the level `ζ = 1` has Laurent polynomials as coefficients. -/
theorem kirbyColor_one_mem_laurentRing (h : IsColourModule C 1 ρ col w₀) (μ : I → ℤ) :
    kirbyColor C 1 ρ col μ ∈ laurentRing ℂ := by
  unfold kirbyColor
  split_ifs
  · exact sum_K_neg_twoRho_mem_laurentRing (CartanDatum.IsLongestWord.isFiniteType C h.2.1) h.1 μ
  · exact Subring.zero_mem _

open Classical in
/-- The value at `X = 1` of the coefficients of the Kirby colour at the level `ζ = 1`: the size
of the block for the weights of the box, zero for the others. -/
theorem eval_one_kirbyColor_one (h : IsColourModule C 1 ρ col w₀) (μ : I → ℤ) :
    RatFunc.eval (RingHom.id ℂ) 1 (kirbyColor C 1 ρ col μ) =
      if μ ∈ box C 1 then (Fintype.card {a // col a = μ} : ℂ) else 0 := by
  unfold kirbyColor
  split_ifs
  · exact eval_one_sum_K_neg_twoRho (CartanDatum.IsLongestWord.isFiniteType C h.2.1) h.1 μ
  · exact RatFunc.eval_zero _ _

/-- At the level `ζ = 1` the invariant of a closed braid whose components, named by a bijection
`e`, carry colours `κ a` with Laurent polynomials as coefficients is the product over the
components of the sums, over the basis, of the values of the coefficients at `X = 1`. -/
theorem colouredValue_one (h : IsColourModule C 1 ρ col w₀) {n m : ℕ}
    (w : List (Fin (n - 1) × Bool)) {e : Fin m → ReshetikhinTuraev.Component w}
    (he : Function.Bijective e) (κ : Fin m → (I → ℤ) → RatFunc ℂ)
    (hκ : ∀ a μ, κ a μ ∈ laurentRing ℂ) :
    colouredValue C 1 ρ col w₀ w e κ =
      ∏ a, ∑ b, RatFunc.eval (RingHom.id ℂ) 1 (κ a (col b)) := by
  have hω : ∀ (k : ReshetikhinTuraev.Component w) (μ : I → ℤ),
      (∑ a, if e a = k then κ a μ else 0) ∈ laurentRing ℂ := fun k μ =>
    Subring.sum_mem _ fun a _ => by
      split_ifs
      · exact hκ a μ
      · exact Subring.zero_mem _
  have h1 := eval_one_braidValue h.1 h.2.1 w (fun k μ => ∑ a, if e a = k then κ a μ else 0) hω
  unfold colouredValue
  refine h1.trans ?_
  rw [← (Equiv.ofBijective e he).prod_comp]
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

/-- **The level `ζ = 1`.**  For the Cartan datum of a simple Lie algebra, `ζ = 1` is a strong
Kirby level as soon as there is a sum of highest weight modules that contains `V_μ` for all `μ`
in the box `0 ≤ μ i < 2 D`: at `X = 1` all link invariants are products over the components, so
they depend only on the colours of the components, and the invariant of the unknot coloured by
`Ω` is a positive integer. -/
theorem isStrongKirbyLevel_one (hC : C.IsSimple)
    (hex : ∃ (N : ℕ)
      (ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
        Matrix (Fin N) (Fin N) (RatFunc ℂ))
      (col : Fin N → I → ℤ) (w₀ : List I), IsColourModule C 1 ρ col w₀) :
    IsStrongKirbyLevel C 1 := by
  classical
  refine isStrongKirbyLevel_iff.2 ⟨hC, IsOfFinOrder.one, hex, fun N ρ col w₀ h => ?_⟩
  obtain ⟨c, hc0, hc⟩ := exists_sum_box_card_eq h
  have hk : ∀ {n : ℕ} (w : List (Fin (n - 1) × Bool)),
      kirbyValue C 1 ρ col (braiding C ratParam ρ ρ w₀) w =
        (c : ℂ) ^ Fintype.card (ReshetikhinTuraev.Component w) := fun w => by
    rw [kirbyValue_one h w, hc]
  have hcne : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hc0.ne'
  refine ⟨?_, ?_, fun n n' m m' w w' L L' e e' hL hL' => ?_⟩
  · rw [hk]
    exact pow_ne_zero _ hcne
  · rw [hk]
    exact pow_ne_zero _ hcne
  · have hm : Fintype.card (ReshetikhinTuraev.Component w) = m := by
      rw [← Fintype.card_of_bijective hL.bijective, Fintype.card_fin]
    have hm' : Fintype.card (ReshetikhinTuraev.Component w') = m' := by
      rw [← Fintype.card_of_bijective hL'.bijective, Fintype.card_fin]
    refine ⟨fun hiso => ?_, fun hs => ?_, fun f i j β _ _ _ => ?_⟩
    · obtain ⟨g, -⟩ := hiso
      rw [hk, hk, hm, hm', Fin.equiv_iff_eq.1 ⟨g⟩]
    · obtain ⟨g, -⟩ := hs
      rw [hk, hk, hm, hm', Fin.equiv_iff_eq.1 ⟨g⟩]
    · have hκ : ∀ (t : Fin m → I → ℤ) (a : Fin m) (μ : I → ℤ),
          (if a = j then kirbyColor C 1 ρ col else Pi.single (t a) 1) μ ∈ laurentRing ℂ := by
        intro t a μ
        split_ifs
        · exact kirbyColor_one_mem_laurentRing h μ
        · rw [Pi.single_apply]
          split_ifs
          · exact Subring.one_mem _
          · exact Subring.zero_mem _
      rw [colouredValue_one h w hL.bijective _ (hκ fun a => C.toWeight (β a)),
        colouredValue_one h w' hL'.bijective _
          fun b μ => hκ (fun a => C.toWeight (β a)) (f.symm b) μ]
      exact (Fintype.prod_equiv f.symm _ _ fun b => rfl).symm

open Classical in
/-- At the level `ζ = 1` the surgery formula on a closed braid has the value
`c ^ (m - σ₊ - σ₋)`, where `c` is the invariant of the unknot with framing `0` coloured by the
Kirby colour, `m` is the number of components, and `σ₊`, `σ₋` are the numbers of positive and
negative eigenvalues of the linking matrix. -/
theorem surgeryValue_one (h : IsColourModule C 1 ρ col w₀) {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) :
    surgeryValue C 1 ρ col (braiding C ratParam ρ ρ w₀) w =
      (∑ b, if col b ∈ box C 1 then (Fintype.card {a // col a = col b} : ℂ) else 0) ^
        (Fintype.card (ReshetikhinTuraev.Component w) -
          ((ReshetikhinTuraev.linkingMatrix w).map (Int.cast : ℤ → ℝ)).posInertia -
          ((ReshetikhinTuraev.linkingMatrix w).map (Int.cast : ℤ → ℝ)).negInertia) := by
  obtain ⟨c, hc0, hc⟩ := exists_sum_box_card_eq h
  have hcne : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hc0.ne'
  have hle := Matrix.posInertia_add_negInertia_le
    ((ReshetikhinTuraev.linkingMatrix w).map (Int.cast : ℤ → ℝ))
  unfold surgeryValue
  rw [kirbyValue_one h, kirbyValue_one h, kirbyValue_one h, hc,
    ReshetikhinTuraev.card_component_pos_kink, ReshetikhinTuraev.card_component_neg_kink,
    pow_one, ← pow_add, Nat.sub_sub, pow_sub₀ _ hcne hle, div_eq_mul_inv]

section Sl2

open CartanDatum

variable {N : ℕ}
  {ρ : Uq (RatFunc ℂ) (ratParam ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) →ₐ[RatFunc ℂ]
    Matrix (Fin N) (Fin N) (RatFunc ℂ)}
  {col : Fin N → Fin 1 → ℤ} {w₀ : List (Fin 1)}

/-- The box of the Kirby colour of `sl₂` at the level `ζ = 1`: the weights `0, 1, 2, 3`. -/
theorem mem_box_typeA_one_one_iff (μ : Fin 1 → ℤ) :
    μ ∈ box (typeA 1) 1 ↔ 0 ≤ μ 0 ∧ μ 0 < ((4 : ℕ) : ℤ) := by
  rw [mem_box_one_iff, index_typeA_one]
  constructor
  · intro h
    exact ⟨(h 0).1, by have := (h 0).2; omega⟩
  · intro h i
    rw [Subsingleton.elim i 0]
    exact ⟨h.1, by omega⟩

/-- For `sl₂` at the level `ζ = 1` the invariant of a closed braid with `m` components, all
coloured by the Kirby colour, is `30 ^ m`, in every sum of highest weight modules that contains
`V_0, …, V_3`: the number `30 = 1 ^ 2 + 2 ^ 2 + 3 ^ 2 + 4 ^ 2` is the sum of the squares of the
dimensions of these modules. -/
theorem kirbyValue_typeA_one_one (h : IsColourModule (typeA 1) 1 ρ col w₀) {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) :
    kirbyValue (typeA 1) 1 ρ col (braiding (typeA 1) ratParam ρ ρ w₀) w =
      30 ^ Fintype.card (ReshetikhinTuraev.Component w) := by
  have hbox : (fun (_ : ReshetikhinTuraev.Component w) => kirbyColor (typeA 1) 1 ρ col) =
      fun _ μ => if 0 ≤ μ 0 ∧ μ 0 < ((4 : ℕ) : ℤ) then quantumDim (typeA 1) ratParam ρ col μ
        else 0 := by
    funext _ μ
    exact @if_congr _ _ _ (Classical.propDecidable _) _ _ _ _ _ (mem_box_typeA_one_one_iff μ)
      rfl rfl
  unfold kirbyValue IsStrongKirbyColor.value
  rw [hbox]
  refine (h.1.eval_one_braidValue_sl2_dim h.2.1
    (fun μ h0 h4 => h.2.2 ((mem_box_typeA_one_one_iff μ).2 ⟨h0, h4⟩)) w).trans ?_
  norm_num [Finset.sum_range_succ]

/-- For `sl₂` at the level `ζ = 1` the surgery formula on a closed braid has the value
`30 ^ (m - σ₊ - σ₋)`, where `m` is the number of components and `σ₊`, `σ₋` are the numbers of
positive and negative eigenvalues of the linking matrix. -/
theorem surgeryValue_typeA_one_one (h : IsColourModule (typeA 1) 1 ρ col w₀) {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) :
    surgeryValue (typeA 1) 1 ρ col (braiding (typeA 1) ratParam ρ ρ w₀) w =
      30 ^ (Fintype.card (ReshetikhinTuraev.Component w) -
        ((ReshetikhinTuraev.linkingMatrix w).map (Int.cast : ℤ → ℝ)).posInertia -
        ((ReshetikhinTuraev.linkingMatrix w).map (Int.cast : ℤ → ℝ)).negInertia) := by
  have hle := Matrix.posInertia_add_negInertia_le
    ((ReshetikhinTuraev.linkingMatrix w).map (Int.cast : ℤ → ℝ))
  unfold surgeryValue
  rw [kirbyValue_typeA_one_one h, kirbyValue_typeA_one_one h, kirbyValue_typeA_one_one h,
    ReshetikhinTuraev.card_component_pos_kink, ReshetikhinTuraev.card_component_neg_kink,
    pow_one, ← pow_add, Nat.sub_sub, pow_sub₀ _ (by norm_num) hle, div_eq_mul_inv]

/-- The weight of `sl₂` with root lattice coordinate `β` is `2 β`. -/
theorem toWeight_typeA_one (β : Fin 1 → ℤ) : (typeA 1).toWeight β 0 = 2 * β 0 := by
  have hc : (typeA 1).cartan = !![2] := by decide
  simp [toWeight, simpleRoot, hc, mul_comm]

/-- For `sl₂` at the level `ζ = 1`, a closed braid whose component `j` carries the Kirby colour
and whose other components `a` carry the modules of highest weight `2 β a`, in the root lattice,
has the invariant `30 * ∏ a ≠ j, (2 β a + 1)`: the product of the value of the Kirby colour on
the unknot and of the dimensions of the modules. -/
theorem colouredValue_typeA_one_one (h : IsColourModule (typeA 1) 1 ρ col w₀) {n m : ℕ}
    (w : List (Fin (n - 1) × Bool)) {e : Fin m → ReshetikhinTuraev.Component w}
    (he : Function.Bijective e) (j : Fin m) (β : Fin m → Fin 1 → ℤ)
    (hβ : ∀ a, a ≠ j → (typeA 1).toWeight (β a) ∈ Set.range col) :
    colouredValue (typeA 1) 1 ρ col w₀ w e
        (fun a => if a = j then kirbyColor (typeA 1) 1 ρ col
          else Pi.single ((typeA 1).toWeight (β a)) 1) =
      ∏ a, if a = j then (30 : ℂ) else 2 * (β a 0 : ℂ) + 1 := by
  classical
  have hκ : ∀ (a : Fin m) (μ : Fin 1 → ℤ),
      (if a = j then kirbyColor (typeA 1) 1 ρ col
        else Pi.single ((typeA 1).toWeight (β a)) 1) μ ∈ laurentRing ℂ := by
    intro a μ
    split_ifs
    · exact kirbyColor_one_mem_laurentRing h μ
    · rw [Pi.single_apply]
      split_ifs
      · exact Subring.one_mem _
      · exact Subring.zero_mem _
  rw [colouredValue_one h w he _ hκ]
  refine Finset.prod_congr rfl fun a _ => ?_
  by_cases ha : a = j
  · simp only [if_pos ha]
    have h1 := kirbyValue_one h ([] : List (Fin (1 - 1) × Bool))
    rw [kirbyValue_typeA_one_one h, ReshetikhinTuraev.card_component_nil_one, pow_one,
      pow_one] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [eval_one_kirbyColor_one h]
  · simp only [if_neg ha]
    obtain ⟨b₀, hb₀⟩ := hβ a ha
    have hs : ¬ IsOfFinOrder (ratParam : (RatFunc ℂ)ˣ) := not_isOfFinOrder_ratFuncX
    have hq : ∀ n : ℕ, n ≠ 0 → ((ratParam : (RatFunc ℂ)ˣ) ^ (typeA 1).index) ^ n ≠ 1 := by
      intro n hn h1
      rw [index_typeA_one, ← zpow_natCast, ← zpow_mul] at h1
      have := ratFuncX_zpow_eq_one (F := ℂ) _ h1
      omega
    have hnn : 0 ≤ col b₀ 0 := h.1.nonneg hq b₀ 0
    have hcard := h.1.card_sl2 hs b₀
    have hsum : (∑ b, RatFunc.eval (RingHom.id ℂ) 1
        ((Pi.single ((typeA 1).toWeight (β a)) (1 : RatFunc ℂ) : (Fin 1 → ℤ) → RatFunc ℂ)
          (col b))) = (Fintype.card {b // col b = col b₀} : ℂ) := by
      rw [Fintype.card_subtype, Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Pi.single_apply, ← hb₀]
      split_ifs
      · exact RatFunc.eval_one _ _
      · exact RatFunc.eval_zero _ _
    rw [hsum, hcard]
    have h2 : col b₀ 0 = 2 * β a 0 := by rw [hb₀, toWeight_typeA_one]
    have h3 : ((col b₀ 0).toNat : ℤ) = 2 * β a 0 := by rw [Int.toNat_of_nonneg hnn, h2]
    have h4 : (((col b₀ 0).toNat : ℤ) : ℂ) = 2 * (β a 0 : ℂ) := by rw [h3]; push_cast; ring
    push_cast
    rw [← h4]
    norm_cast

end Sl2

end Lie

end WRT
