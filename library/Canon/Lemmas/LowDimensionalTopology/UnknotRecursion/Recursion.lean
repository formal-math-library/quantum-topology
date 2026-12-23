/-
The recursion in Young's lattice solved by the hook and content products.
-/
import Canon.Lemmas.LowDimensionalTopology.UnknotRecursion.Interpolation
import Canon.Lemmas.Homfly.TorusKnot.QuantumDimension
import Canon.Lemmas.Young.Covers
import Mathlib.RingTheory.Algebraic.Basic

/-!
# The recursion of the coefficients of the unknot

Let `f μ = ∏ (L u^c - L⁻¹ u^(-c)) / (u^h - u^(-h))`, over the cells with content `c` and hook
length `h`.  In the basis of Schur functions the meridian acts on `μ` by `∑ u^(2c)`, up to a scalar
and a shift, and the core circle adds a cell.  So the skein recursion of the unknot reads
`(u - u⁻¹) (∑_{cells of μ} u^(2c)) f μ = ∑_{ν ⋖ μ} (L u^(2c) - L⁻¹) f ν`, with `c` the content of
the cell of `μ` outside `ν`.  Here it is proved that `f` solves it, and that with `f ⊥ = 1` it is
the only solution for transcendental `u`.

The factor at a removed cell is a ratio of hook products, which in the shifted row lengths is a
term of the difference operator of Macdonald, summed by interpolation.

## Main results

* `LowDimensionalTopology.contentPowerSum_mul_hookContent`: the recursion;
* `LowDimensionalTopology.eq_hookContent_of_recursion`: its uniqueness.
-/

noncomputable section

open Finset Homfly.TorusKnot

namespace LowDimensionalTopology

variable {F : Type*} [Field F] (u : Fˣ)

/-- The sum `∑ u^(2c)` over the cells, `c` the content. -/
def contentPowerSum (μ : YoungDiagram) : F :=
  ∑ c ∈ μ.cells, ((u ^ (2 * ((c.2 : ℤ) - c.1)) : Fˣ) : F)

/-- The product of the quotients `(L u^c - L⁻¹ u^(-c)) / (u^h - u^(-h))` over the cells. -/
def hookContent (L : Fˣ) (μ : YoungDiagram) : F :=
  ∏ c ∈ μ.cells, bracket (L * u ^ ((c.2 : ℤ) - c.1)) 1 / bracket u (μ.hookLength c)

/-- The shifted length of a row among `N` rows. -/
def shiftedRow (μ : YoungDiagram) (N i : ℕ) : ℤ :=
  (μ.rowLen i : ℤ) + N - 1 - i

/-- The product over the pairs of the brackets of differences. -/
def pairProd (N : ℕ) (l : ℕ → ℤ) : F :=
  ∏ a ∈ range N, ∏ b ∈ Ico (a + 1) N, bracket u (l a - l b)

/-- The bracket is odd. -/
theorem bracket_neg (m : ℤ) : bracket u (-m) = -bracket u m := by
  simp [bracket]

/-- The indices other than `i` are those below and those above. -/
theorem erase_range_eq {N i : ℕ} (hi : i < N) :
    (range N).erase i = range i ∪ Ico (i + 1) N := by
  ext k
  simp only [mem_erase, mem_range, mem_union, mem_Ico]
  omega

/-- Lowering one of the numbers by one. -/
theorem pairProd_update_mul {N i : ℕ} (hi : i < N) (l : ℕ → ℤ) :
    pairProd u N (Function.update l i (l i - 1)) *
        ∏ k ∈ (range N).erase i, bracket u (l i - l k) =
      pairProd u N l * ∏ k ∈ (range N).erase i, bracket u (l i - 1 - l k) := by
  set l' := Function.update l i (l i - 1) with hl'
  have hii : l' i = l i - 1 := Function.update_self ..
  have hne : ∀ k, k ≠ i → l' k = l k := fun k hk => Function.update_of_ne hk ..
  -- a row other than the `i`-th
  have hrow : ∀ a ∈ (range N).erase i,
      (∏ b ∈ Ico (a + 1) N, bracket u (l' a - l' b)) *
          (if a < i then bracket u (l i - l a) else 1) =
        (∏ b ∈ Ico (a + 1) N, bracket u (l a - l b)) *
          (if a < i then bracket u (l i - 1 - l a) else 1) := by
    intro a ha
    obtain ⟨hai, -⟩ := mem_erase.1 ha
    split_ifs with h
    · have hm : i ∈ Ico (a + 1) N := mem_Ico.2 ⟨h, hi⟩
      rw [← mul_prod_erase _ _ hm, ← mul_prod_erase _ _ hm, hne a hai, hii,
        show l a - (l i - 1) = -(l i - 1 - l a) by ring,
        show l a - l i = -(l i - l a) by ring, bracket_neg, bracket_neg,
        prod_congr rfl fun b hb => by rw [hne b (ne_of_mem_erase hb)]]
      ring
    · congr 1
      refine prod_congr rfl fun b hb => ?_
      rw [hne a hai, hne b (by have := (mem_Ico.1 hb).1; omega)]
  have hite : ∀ g : ℕ → F, (∏ a ∈ (range N).erase i, if a < i then g a else 1) =
      ∏ a ∈ range i, g a := fun g => by
    rw [prod_ite, prod_const_one, mul_one]
    congr 1
    ext k
    simp only [mem_filter, mem_erase, mem_range]
    omega
  have hprod := prod_congr rfl hrow
  rw [prod_mul_distrib, prod_mul_distrib, hite, hite] at hprod
  have hrow_i : ∏ b ∈ Ico (i + 1) N, bracket u (l' i - l' b) =
      ∏ b ∈ Ico (i + 1) N, bracket u (l i - 1 - l b) :=
    prod_congr rfl fun b hb => by
      rw [hii, hne b (by have := (mem_Ico.1 hb).1; omega)]
  rw [pairProd, pairProd, ← mul_prod_erase _ _ (mem_range.2 hi),
    ← mul_prod_erase _ _ (mem_range.2 hi), hrow_i]
  have hdisj : Disjoint (range i) (Ico (i + 1) N) := by
    rw [disjoint_left]
    intro k hk hk'
    rw [mem_range] at hk
    rw [mem_Ico] at hk'
    omega
  rw [erase_range_eq hi] at hprod ⊢
  simp only [prod_union hdisj] at hprod ⊢
  linear_combination (∏ b ∈ Ico (i + 1) N, bracket u (l i - 1 - l b)) *
    (∏ b ∈ Ico (i + 1) N, bracket u (l i - l b)) * hprod

variable {u} (hu : ∀ m : ℤ, m ≠ 0 → u ^ m ≠ 1) (μ : YoungDiagram)
include hu

/-- The brackets of differences of the shifted rows do not vanish. -/
theorem pairProd_shiftedRow_ne_zero (N : ℕ) : pairProd u N (shiftedRow μ N) ≠ 0 :=
  prod_ne_zero_iff.2 fun a _ => prod_ne_zero_iff.2 fun b hb => bracket_ne_zero hu (by
    rw [mem_Ico] at hb
    have := μ.rowLen_anti a b (by omega)
    simp only [shiftedRow]
    omega)

omit hu in
/-- The product formula of the hook lengths, in the shifted rows. -/
theorem pairProd_mul_hookProd {N : ℕ} (hN : μ.colLen 0 ≤ N) :
    pairProd u N (shiftedRow μ N) * ∏ c ∈ μ.cells, bracket u (μ.hookLength c) =
      (∏ i ∈ range N, ∏ j ∈ Ico (i + 1) N, bracket u ((j : ℤ) - i)) *
        ∏ c ∈ μ.cells, bracket u ((N : ℤ) + ((c.2 : ℤ) - c.1)) := by
  rw [← prod_pairs_mul_hookLength μ hN]
  congr 1
  exact prod_congr rfl fun a _ => prod_congr rfl fun b _ => congrArg _ (by
    simp only [shiftedRow]
    ring)

/-- The term of a row: `u^c` times the ratio of hook products. -/
theorem hookProd_mul_eq {N : ℕ} (hN : μ.colLen 0 ≤ N) {c : ℕ × ℕ}
    (hc : c ∈ μ.removableCells) {ν : YoungDiagram} (hν : ν.cells = μ.cells.erase c) :
    (∏ d ∈ μ.cells, bracket u (μ.hookLength d)) *
        ∏ k ∈ (range N).erase c.1, bracket u (shiftedRow μ N c.1 - shiftedRow μ N k) =
      bracket u (shiftedRow μ N c.1) * (∏ d ∈ ν.cells, bracket u (ν.hookLength d)) *
        ∏ k ∈ (range N).erase c.1, bracket u (shiftedRow μ N c.1 - 1 - shiftedRow μ N k) := by
  obtain ⟨i, j⟩ := c
  obtain ⟨hm, h1, h2⟩ := YoungDiagram.mem_removableCells.1 hc
  rw [YoungDiagram.mem_iff_lt_rowLen] at h1 h2
  have hj := YoungDiagram.mem_iff_lt_rowLen.1 hm
  simp only at h1 h2 hj ⊢
  have hi : i < N := (YoungDiagram.mem_iff_lt_colLen.1
    (μ.up_left_mem le_rfl (Nat.zero_le j) hm)).trans_le hN
  have hmem : ∀ d : ℕ × ℕ, d ∈ ν ↔ d ≠ (i, j) ∧ d ∈ μ := fun d => by
    rw [← YoungDiagram.mem_cells, hν, mem_erase, YoungDiagram.mem_cells]
  have hrow : ∀ k, ν.rowLen k = if k = i then μ.rowLen i - 1 else μ.rowLen k := fun k => by
    refine eq_of_forall_lt_iff fun b => ?_
    rw [← YoungDiagram.mem_iff_lt_rowLen, hmem, YoungDiagram.mem_iff_lt_rowLen]
    split_ifs with h
    · subst h
      simp only [ne_eq, Prod.mk.injEq, true_and]
      omega
    · simp [h]
  have hupd : shiftedRow ν N =
      Function.update (shiftedRow μ N) i (shiftedRow μ N i - 1) := by
    funext k
    rcases eq_or_ne k i with rfl | h
    · rw [Function.update_self]
      simp only [shiftedRow, hrow, if_true]
      omega
    · rw [Function.update_of_ne h]
      simp only [shiftedRow, hrow, if_neg h]
  have hNν : ν.colLen 0 ≤ N := by
    refine le_trans ?_ hN
    by_contra hlt
    push Not at hlt
    have := ((hmem _).1 (YoungDiagram.mem_iff_lt_colLen.2 hlt)).2
    exact lt_irrefl _ (YoungDiagram.mem_iff_lt_colLen.1 this)
  have hμ := pairProd_mul_hookProd (u := u) μ hN
  have hν' := pairProd_mul_hookProd (u := u) ν hNν
  rw [← mul_prod_erase μ.cells (fun d : ℕ × ℕ => bracket u ((N : ℤ) + ((d.2 : ℤ) - d.1)))
    ((YoungDiagram.mem_cells _).2 hm), ← hν] at hμ
  rw [show ((N : ℤ) + ((j : ℤ) - i)) = shiftedRow μ N i by simp only [shiftedRow]; omega] at hμ
  rw [hupd] at hν'
  have hr := pairProd_update_mul u hi (shiftedRow μ N)
  refine mul_left_cancel₀ (pairProd_shiftedRow_ne_zero hu μ N) ?_
  linear_combination
    (∏ k ∈ (range N).erase i, bracket u (shiftedRow μ N i - shiftedRow μ N k)) * hμ -
    bracket u (shiftedRow μ N i) *
      (∏ k ∈ (range N).erase i, bracket u (shiftedRow μ N i - shiftedRow μ N k)) * hν' +
    bracket u (shiftedRow μ N i) * (∏ d ∈ ν.cells, bracket u (ν.hookLength d)) * hr

omit hu in
/-- A bracket through `u^(2m)`. -/
theorem bracket_eq_mul (m : ℤ) :
    bracket u m = ((u ^ (-m) : Fˣ) : F) * (((u ^ (2 * m) : Fˣ) : F) - 1) := by
  rw [bracket, mul_sub, mul_one, ← Units.val_mul, ← zpow_add, show -m + 2 * m = m by ring]

/-- The factor of a pair of rows is a factor of the operator of Macdonald. -/
theorem bracket_div_bracket {a b : ℤ} (hab : a ≠ b) :
    bracket u (a - 1 - b) / bracket u (a - b) =
      (u : F) * ((((u ^ (-2 : ℤ) : Fˣ) : F) * ((u ^ (2 * a) : Fˣ) : F) -
          ((u ^ (2 * b) : Fˣ) : F)) /
        (((u ^ (2 * a) : Fˣ) : F) - ((u ^ (2 * b) : Fˣ) : F))) := by
  have h2 : ((u ^ (2 * a) : Fˣ) : F) - ((u ^ (2 * b) : Fˣ) : F) ≠ 0 := sub_ne_zero.2 fun e => by
    refine hu (2 * a - 2 * b) (by omega) ?_
    rw [zpow_sub, Units.ext e, mul_inv_cancel]
  rw [div_eq_iff (bracket_ne_zero hu (sub_ne_zero.2 hab)), mul_div_assoc', div_mul_eq_mul_div,
    eq_div_iff h2]
  simp only [bracket, mul_sub, sub_mul, ← Units.val_mul, ← zpow_add, ← zpow_one_add]
  ring_nf

/-- The sum over the rows of the terms is the sum over the cells. -/
theorem sum_rowTerm {N : ℕ} (hN : μ.colLen 0 ≤ N) :
    ∑ i ∈ range N, ((u ^ ((μ.rowLen i : ℤ) - 1 - i) : Fˣ) : F) * bracket u (shiftedRow μ N i) *
        ∏ k ∈ (range N).erase i, bracket u (shiftedRow μ N i - 1 - shiftedRow μ N k) /
          bracket u (shiftedRow μ N i - shiftedRow μ N k) =
      bracket u 1 * contentPowerSum u μ := by
  set t : F := ((u ^ (-2 : ℤ) : Fˣ) : F) with ht
  set x : ℕ → F := fun i => ((u ^ (2 * shiftedRow μ N i) : Fˣ) : F) with hx
  have ht0 : t ≠ 0 := Units.ne_zero _
  have ht1 : t - 1 ≠ 0 := sub_ne_zero.2 fun e => hu (-2) (by norm_num) (Units.ext e)
  have hinj : ∀ a ∈ range N, ∀ b ∈ range N, shiftedRow μ N a = shiftedRow μ N b → a = b := by
    intro a _ b _ e
    rcases lt_trichotomy a b with h | h | h
    · have := μ.rowLen_anti a b h.le
      simp only [shiftedRow] at e
      omega
    · exact h
    · have := μ.rowLen_anti b a h.le
      simp only [shiftedRow] at e
      omega
  have hxinj : Set.InjOn x (range N : Finset ℕ) := by
    intro a ha b hb e
    refine hinj a ha b hb ?_
    by_contra h
    refine hu (2 * shiftedRow μ N a - 2 * shiftedRow μ N b) (by omega) ?_
    rw [zpow_sub, Units.ext e, mul_inv_cancel]
  have hterm : ∀ i ∈ range N,
      ((u ^ ((μ.rowLen i : ℤ) - 1 - i) : Fˣ) : F) * bracket u (shiftedRow μ N i) *
        ∏ k ∈ (range N).erase i, bracket u (shiftedRow μ N i - 1 - shiftedRow μ N k) /
          bracket u (shiftedRow μ N i - shiftedRow μ N k) =
      ((u ^ (-1 : ℤ) : Fˣ) : F) *
        (x i * ∏ k ∈ (range N).erase i, (t * x i - x k) / (x i - x k) -
          ∏ k ∈ (range N).erase i, (t * x i - x k) / (x i - x k)) := by
    intro i hi
    rw [prod_congr rfl fun k hk => bracket_div_bracket hu (a := shiftedRow μ N i)
        (b := shiftedRow μ N k) fun e => (ne_of_mem_erase hk)
          (hinj k (mem_of_mem_erase hk) i hi e.symm),
      prod_mul_distrib, prod_const, card_erase_of_mem hi, card_range, bracket_eq_mul,
      ← Units.val_pow_eq_pow_val]
    have hexp : u ^ ((μ.rowLen i : ℤ) - 1 - i) * u ^ (-shiftedRow μ N i) * u ^ (N - 1) =
        u ^ (-1 : ℤ) := by
      rw [← zpow_natCast, ← zpow_add, ← zpow_add]
      congr 1
      rw [mem_range] at hi
      simp only [shiftedRow]
      omega
    have hexp' := congrArg Units.val hexp
    simp only [Units.val_mul] at hexp'
    simp only [hx, ht]
    linear_combination ((((u ^ (2 * shiftedRow μ N i) : Fˣ) : F) - 1) *
      ∏ k ∈ (range N).erase i,
        (((u ^ (-2 : ℤ) : Fˣ) : F) * ((u ^ (2 * shiftedRow μ N i) : Fˣ) : F) -
            ((u ^ (2 * shiftedRow μ N k) : Fˣ) : F)) /
          (((u ^ (2 * shiftedRow μ N i) : Fˣ) : F) -
            ((u ^ (2 * shiftedRow μ N k) : Fˣ) : F))) * hexp'
  have hA := sub_one_mul_sum_mul_prod_div (t := t) hxinj ht0
  have hB := sub_one_mul_sum_prod_div (t := t) hxinj (fun i _ => Units.ne_zero _) ht0
  rw [card_range] at hA hB
  -- the cells, row by row
  have hcells : ∀ i ∈ range N, bracket u 1 * (t - 1) *
      ∑ j ∈ range (μ.rowLen i), ((u ^ (2 * ((j : ℤ) - i)) : Fˣ) : F) =
        ((u ^ (-1 : ℤ) : Fˣ) : F) * ((t ^ N - t ^ N / t) * x i - (t - 1) * t ^ i) := by
    intro i hi
    rw [mem_range] at hi
    have hq : ∀ j : ℕ, ((u ^ (2 * ((j : ℤ) - i)) : Fˣ) : F) =
        t ^ i * (((u ^ (2 : ℤ) : Fˣ) : F)) ^ j := fun j => by
      rw [ht, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
        ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add]
      congr 2
      ring
    have hx' : t ^ N * x i = t * (t ^ i * (((u ^ (2 : ℤ) : Fˣ) : F)) ^ μ.rowLen i) := by
      rw [← hq, ht, hx, ← Units.val_pow_eq_pow_val]
      simp only [← Units.val_mul, ← zpow_natCast, ← zpow_mul, ← zpow_add]
      congr 2
      simp only [shiftedRow]
      ring
    have hgeo := geom_sum_mul (((u ^ (2 : ℤ) : Fˣ) : F)) (μ.rowLen i)
    rw [sum_congr rfl fun j _ => hq j, ← mul_sum, bracket_eq_mul,
      show (2 : ℤ) * 1 = 2 by norm_num]
    rw [sub_mul (t ^ N), div_mul_eq_mul_div, hx', mul_div_cancel_left₀ _ ht0]
    linear_combination ((u ^ (-1 : ℤ) : Fˣ) : F) * (t - 1) * t ^ i * hgeo
  rw [contentPowerSum, μ.sum_cells_eq_sum_rows hN, sum_congr rfl hterm, ← mul_sum]
  refine mul_left_cancel₀ ht1 ?_
  calc (t - 1) * (((u ^ (-1 : ℤ) : Fˣ) : F) *
        ∑ i ∈ range N, (x i * ∏ k ∈ (range N).erase i, (t * x i - x k) / (x i - x k) -
          ∏ k ∈ (range N).erase i, (t * x i - x k) / (x i - x k)))
      = ((u ^ (-1 : ℤ) : Fˣ) : F) *
          ((t ^ N - t ^ N / t) * ∑ i ∈ range N, x i - (t - 1) * ∑ i ∈ range N, t ^ i) := by
        rw [sum_sub_distrib]
        linear_combination ((u ^ (-1 : ℤ) : Fˣ) : F) *
          (hA - hB + mul_geom_sum t N)
    _ = ∑ i ∈ range N, ((u ^ (-1 : ℤ) : Fˣ) : F) *
          ((t ^ N - t ^ N / t) * x i - (t - 1) * t ^ i) := by
        rw [← mul_sum, sum_sub_distrib, mul_sum (s := range N), mul_sum (s := range N)]
    _ = _ := by
        rw [← sum_congr rfl hcells, ← mul_sum]
        ring

omit hu in
/-- The content of the cell outside a lower cover, as a difference of sums. -/
theorem contentPowerSum_sub {c : ℕ × ℕ} (hc : c ∈ μ.cells) {ν : YoungDiagram}
    (hν : ν.cells = μ.cells.erase c) :
    contentPowerSum u μ - contentPowerSum u ν = ((u ^ (2 * ((c.2 : ℤ) - c.1)) : Fˣ) : F) := by
  rw [contentPowerSum, contentPowerSum, hν, ← add_sum_erase _ _ hc, add_sub_cancel_right]

/-- **The recursion**: `(u - u⁻¹) (∑ u^(2c)) f μ` is the sum over the lower covers `ν` of
`(L u^(2c) - L⁻¹) f ν`. -/
theorem contentPowerSum_mul_hookContent (L : Fˣ) :
    bracket u 1 * contentPowerSum u μ * hookContent u L μ =
      ∑ ν ∈ μ.lowerCovers,
        ((L : F) * (contentPowerSum u μ - contentPowerSum u ν) - ((L⁻¹ : Fˣ) : F)) *
        hookContent u L ν := by
  classical
  set N := μ.colLen 0 with hN
  have hrem : ∀ c ∈ μ.removableCells, c = (c.1, μ.rowLen c.1 - 1) ∧ c.1 < N ∧
      μ.rowLen (c.1 + 1) < μ.rowLen c.1 := by
    rintro ⟨i, j⟩ hc
    obtain ⟨hm, h1, h2⟩ := YoungDiagram.mem_removableCells.1 hc
    rw [YoungDiagram.mem_iff_lt_rowLen] at h1 h2
    have hj := YoungDiagram.mem_iff_lt_rowLen.1 hm
    refine ⟨Prod.ext rfl ?_, YoungDiagram.mem_iff_lt_colLen.1
      (μ.up_left_mem le_rfl (Nat.zero_le j) hm), ?_⟩ <;> simp only at * <;> omega
  -- the term of a lower cover
  have key : ∀ c ∈ μ.removableCells, ∀ ν : YoungDiagram, ν.cells = μ.cells.erase c →
      ((L : F) * (contentPowerSum u μ - contentPowerSum u ν) - ((L⁻¹ : Fˣ) : F)) *
          hookContent u L ν =
        ((u ^ ((μ.rowLen c.1 : ℤ) - 1 - c.1) : Fˣ) : F) * bracket u (shiftedRow μ N c.1) *
          (∏ k ∈ (range N).erase c.1, bracket u (shiftedRow μ N c.1 - 1 - shiftedRow μ N k) /
            bracket u (shiftedRow μ N c.1 - shiftedRow μ N k)) * hookContent u L μ := by
    intro c hc ν hν
    obtain ⟨hce, -, hlt⟩ := hrem c hc
    have hm : c ∈ μ.cells := (YoungDiagram.mem_cells _).2 (YoungDiagram.mem_removableCells.1 hc).1
    have hH := hookProd_mul_eq hu μ hN.ge hc hν
    have hne : ∀ κ : YoungDiagram, (∏ d ∈ κ.cells, bracket u (κ.hookLength d)) ≠ 0 := fun κ =>
      prod_ne_zero_iff.2 fun d hd => bracket_ne_zero hu (by
        obtain ⟨a, b⟩ := d
        have h1 := YoungDiagram.mem_iff_lt_rowLen.1 ((YoungDiagram.mem_cells _).1 hd)
        have h2 := YoungDiagram.mem_iff_lt_colLen.1 ((YoungDiagram.mem_cells _).1 hd)
        show ((κ.rowLen a + κ.colLen b - a - b - 1 : ℕ) : ℤ) ≠ 0
        omega)
    have hD : ∏ k ∈ (range N).erase c.1,
        bracket u (shiftedRow μ N c.1 - shiftedRow μ N k) ≠ 0 :=
      prod_ne_zero_iff.2 fun k hk => bracket_ne_zero hu (by
        have := ne_of_mem_erase hk
        rcases le_total c.1 k with h | h <;>
          · have := μ.rowLen_anti _ _ h
            simp only [shiftedRow]
            omega)
    have hcont : (μ.rowLen c.1 : ℤ) - 1 - c.1 = (c.2 : ℤ) - c.1 := by
      have := congrArg Prod.snd hce
      simp only at this
      omega
    have hA : (∏ d ∈ μ.cells, bracket (L * u ^ ((d.2 : ℤ) - d.1)) 1) =
        bracket (L * u ^ ((c.2 : ℤ) - c.1)) 1 *
          ∏ d ∈ ν.cells, bracket (L * u ^ ((d.2 : ℤ) - d.1)) 1 := by
      rw [hν, mul_prod_erase _ (fun d : ℕ × ℕ => bracket (L * u ^ ((d.2 : ℤ) - d.1)) 1) hm]
    have hw : (L : F) * ((u ^ (2 * ((c.2 : ℤ) - c.1)) : Fˣ) : F) - ((L⁻¹ : Fˣ) : F) =
        ((u ^ ((c.2 : ℤ) - c.1) : Fˣ) : F) * bracket (L * u ^ ((c.2 : ℤ) - c.1)) 1 := by
      rw [bracket, zpow_one, zpow_neg_one, two_mul, zpow_add]
      simp only [Units.val_mul, mul_inv, Units.val_inv_eq_inv_val]
      field_simp
    rw [contentPowerSum_sub μ hm hν, hw, hookContent, hookContent, prod_div_distrib,
      prod_div_distrib, prod_div_distrib, hA, hcont]
    field_simp [hne μ, hne ν, hD]
    linear_combination bracket (L * u ^ ((c.2 : ℤ) - c.1)) 1 *
      (∏ d ∈ ν.cells, bracket (L * u ^ ((d.2 : ℤ) - d.1)) 1) * hH
  rw [← sum_rowTerm hu μ hN.ge, sum_mul]
  have hbij : ∑ c ∈ μ.removableCells, ((u ^ ((μ.rowLen c.1 : ℤ) - 1 - c.1) : Fˣ) : F) *
      bracket u (shiftedRow μ N c.1) *
        (∏ k ∈ (range N).erase c.1, bracket u (shiftedRow μ N c.1 - 1 - shiftedRow μ N k) /
          bracket u (shiftedRow μ N c.1 - shiftedRow μ N k)) * hookContent u L μ =
      ∑ ν ∈ μ.lowerCovers,
        ((L : F) * (contentPowerSum u μ - contentPowerSum u ν) - ((L⁻¹ : Fˣ) : F)) *
        hookContent u L ν := by
    refine sum_bij (fun c hc => μ.eraseCell c (YoungDiagram.mem_removableCells.1 hc).2.1
      (YoungDiagram.mem_removableCells.1 hc).2.2) ?_ ?_ ?_ fun c hc => (key c hc _ rfl).symm
    · intro c hc
      rw [YoungDiagram.mem_lowerCovers]
      exact ⟨YoungDiagram.cells_subset_iff.mp (erase_subset _ _),
        (card_erase_add_one ((YoungDiagram.mem_cells _).2
          (YoungDiagram.mem_removableCells.1 hc).1)).symm⟩
    · intro c hc d hd e
      have h : μ.cells.erase c = μ.cells.erase d := congrArg YoungDiagram.cells e
      exact (erase_inj _ ((YoungDiagram.mem_cells _).2
        (YoungDiagram.mem_removableCells.1 hc).1)).1 h
    · intro ν hν
      obtain ⟨hle, hcard⟩ := YoungDiagram.mem_lowerCovers.1 hν
      obtain ⟨c, hcν, hins, -, -⟩ := YoungDiagram.exists_cell_of_le_of_card hle hcard
      have hout : ∀ d : ℕ × ℕ, c ≤ d → d ∈ μ → d = c := fun d hcd hd => by
        have h' := (YoungDiagram.mem_cells _).2 hd
        rw [hins, mem_insert] at h'
        exact h'.resolve_right fun h' =>
          hcν ((YoungDiagram.mem_cells _).1 (ν.isLowerSet hcd h'))
      refine ⟨c, YoungDiagram.mem_removableCells.2
        ⟨(YoungDiagram.mem_cells _).1 (hins ▸ mem_insert_self c ν.cells), fun h => ?_,
          fun h => ?_⟩, YoungDiagram.ext ?_⟩
      · simpa using congrArg Prod.fst (hout (c.1 + 1, c.2) ⟨Nat.le_succ _, le_rfl⟩ h)
      · simpa using congrArg Prod.snd (hout (c.1, c.2 + 1) ⟨le_rfl, Nat.le_succ _⟩ h)
      · show μ.cells.erase c = ν.cells
        rw [hins, erase_insert fun h => hcν ((YoungDiagram.mem_cells _).1 h)]
  rw [← hbij]
  -- the rows without a removable cell give nothing
  symm
  refine sum_bij_ne_zero (fun c _ _ => c.1) (fun c hc _ => mem_range.2 (hrem c hc).2.1)
    (fun c hc _ d hd _ e => by rw [(hrem c hc).1, (hrem d hd).1, e]) ?_ fun c _ _ => rfl
  intro i hi hne
  have hlt : μ.rowLen (i + 1) < μ.rowLen i := by
    by_contra hle
    refine hne (mul_eq_zero_of_left ?_ _)
    have := μ.rowLen_anti i (i + 1) (Nat.le_succ _)
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt (mem_range.1 hi)) with h | h
    · have h0 : μ.rowLen (i + 1) = 0 := by
        by_contra h0
        have := YoungDiagram.mem_iff_lt_colLen.1
          (YoungDiagram.mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero h0))
        omega
      rw [show shiftedRow μ N i = 0 by simp only [shiftedRow]; omega]
      simp [bracket]
    · refine mul_eq_zero_of_right _ (prod_eq_zero
        (mem_erase.2 ⟨Nat.succ_ne_self i, mem_range.2 h⟩) ?_)
      rw [show shiftedRow μ N i - 1 - shiftedRow μ N (i + 1) = 0 by
        simp only [shiftedRow]; omega]
      simp [bracket]
  refine ⟨(i, μ.rowLen i - 1), ?_, hne, rfl⟩
  rw [YoungDiagram.mem_removableCells]
  simp only [YoungDiagram.mem_iff_lt_rowLen]
  omega

omit hu in
/-- For transcendental `u` the sum over the cells of a non-empty diagram does not vanish. -/
theorem contentPowerSum_ne_zero (hT : Transcendental ℤ (u : F)) (hμ : μ ≠ ⊥) :
    contentPowerSum u μ ≠ 0 := by
  classical
  set n := μ.card
  set P : Polynomial ℤ := ∑ c ∈ μ.cells, Polynomial.X ^ (2 * (c.2 + n - c.1)) with hP
  have hP0 : P ≠ 0 := fun h => by
    have h1 := congrArg (Polynomial.eval 1) h
    rw [hP] at h1
    simp [Polynomial.eval_finsetSum] at h1
    exact hμ (YoungDiagram.eq_bot_of_card_eq_zero (by simpa [YoungDiagram.card] using h1))
  intro h
  refine hT ⟨P, hP0, ?_⟩
  have he : Polynomial.aeval (u : F) P = ((u ^ (2 * (n : ℤ)) : Fˣ) : F) * contentPowerSum u μ := by
    rw [hP, map_sum, contentPowerSum, mul_sum]
    refine sum_congr rfl fun c hc => ?_
    have := YoungDiagram.fst_lt_card_of_mem ((YoungDiagram.mem_cells _).1 hc)
    rw [map_pow, Polynomial.aeval_X, ← Units.val_mul, ← Units.val_pow_eq_pow_val,
      ← zpow_natCast, ← zpow_add]
    congr 2
    omega
  rw [he, h, mul_zero]

omit hu in
/-- A transcendental unit has no finite order. -/
theorem zpow_ne_one_of_transcendental (hT : Transcendental ℤ (u : F)) {m : ℤ} (hm : m ≠ 0) :
    u ^ m ≠ 1 := by
  intro h
  have h' : u ^ (m.natAbs : ℤ) = 1 := by
    rcases Int.natAbs_eq m with e | e <;> rw [e] at h
    · exact h
    · rw [zpow_neg, inv_eq_one] at h
      exact h
  refine hT ⟨Polynomial.X ^ m.natAbs - Polynomial.C 1,
    (Polynomial.monic_X_pow_sub_C (1 : ℤ) (Int.natAbs_ne_zero.2 hm)).ne_zero, ?_⟩
  rw [zpow_natCast] at h'
  rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_one,
    ← Units.val_pow_eq_pow_val, h', Units.val_one, sub_self]

omit hu in
/-- **Uniqueness**: for transcendental `u` a solution of the recursion with value one at the empty
diagram is the product of hooks and contents. -/
theorem eq_hookContent_of_recursion (hT : Transcendental ℤ (u : F)) (L : Fˣ)
    {g : YoungDiagram → F} (h0 : g ⊥ = 1)
    (h : ∀ μ : YoungDiagram, μ ≠ ⊥ → bracket u 1 * contentPowerSum u μ * g μ =
      ∑ ν ∈ μ.lowerCovers,
        ((L : F) * (contentPowerSum u μ - contentPowerSum u ν) - ((L⁻¹ : Fˣ) : F)) *
        g ν) :
    g = hookContent u L := by
  have hu : ∀ m : ℤ, m ≠ 0 → u ^ m ≠ 1 := fun m => zpow_ne_one_of_transcendental hT
  funext μ
  induction hn : μ.card using Nat.strong_induction_on generalizing μ with
  | _ n ih =>
    by_cases hμ : μ = ⊥
    · subst hμ
      rw [h0, hookContent, YoungDiagram.cells_bot, prod_empty]
    refine mul_left_cancel₀ (mul_ne_zero (bracket_ne_zero hu one_ne_zero)
      (contentPowerSum_ne_zero μ hT hμ)) ?_
    rw [h μ hμ, contentPowerSum_mul_hookContent hu μ L]
    refine sum_congr rfl fun ν hν => ?_
    rw [ih ν.card (by have := (YoungDiagram.mem_lowerCovers.1 hν).2; omega) ν rfl]

end LowDimensionalTopology
