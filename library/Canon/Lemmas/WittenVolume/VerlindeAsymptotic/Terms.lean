/-
The summands of the Verlinde number near the vertices of the alcove.
-/
import Canon.Lemmas.WittenVolume.VerlindeAsymptotic.Alcove
import Canon.Lemmas.WittenVolume.VerlindeAsymptotic.Box
import Canon.Lemmas.WittenVolume.VerlindeAsymptotic.Sine
import Mathlib.Algebra.Order.Chebyshev

/-!
# The summands near the vertices

The summand of a shifted weight `σ + ρ` is the product over the positive roots of
`(2 sin (π x / K)) ^ (-2p)`, with `x` the values of the roots at it and `K = k + h^∨`.

## Main results

* `WittenVolume.exists_scale`: one constant for all elementary bounds.
* `WittenVolume.limitTerm_le`: the summand of the limit series is summable.
* `WittenVolume.sineTerm_le_of_not_special`: the summands at the other vertices lose a factor
  `K ^ (2p)`.
* `WittenVolume.abs_prod_inv_two_mul_sin_sub_le`: the comparison with the limit near a vertex.
-/

open QuantumGroup Finset Real

namespace WittenVolume

/-- A product of inverse powers of numbers at least `1`, of which those at `δ i` are at least
`n i + 1`, is at most the product of the inverse squares. -/
theorem prod_inv_pow_le_invSqProd {α I : Type*} [Fintype I] {S : Finset α} {y : α → ℝ} {s : ℕ}
    (hs : 2 ≤ s) {δ : I → α} (hδ : Function.Injective δ) (hmem : ∀ i, δ i ∈ S)
    (hy : ∀ a ∈ S, 1 ≤ y a) (n : I → ℕ) (hn : ∀ i, (n i : ℝ) + 1 ≤ y (δ i)) :
    ∏ a ∈ S, ((y a) ^ s)⁻¹ ≤ invSqProd n := by
  classical
  have hle : ∀ a ∈ S, ((y a) ^ s)⁻¹ ≤ 1 := fun a ha => inv_le_one_of_one_le₀ (one_le_pow₀ (hy a ha))
  rw [← prod_sdiff (s₁ := univ.image δ) (s₂ := S) fun a ha => by
    obtain ⟨i, -, rfl⟩ := mem_image.1 ha
    exact hmem i, prod_image hδ.injOn]
  refine (mul_le_of_le_one_left ?_ ?_).trans (prod_le_prod (fun i _ => ?_) fun i _ => ?_)
  · exact prod_nonneg fun i _ => inv_nonneg.2 (pow_nonneg (zero_le_one.trans (hy _ (hmem i))) s)
  · exact prod_le_one (fun a ha => inv_nonneg.2 (pow_nonneg
      (zero_le_one.trans (hy a (mem_sdiff.1 ha).1)) s)) fun a ha => hle a (mem_sdiff.1 ha).1
  · exact inv_nonneg.2 (pow_nonneg (zero_le_one.trans (hy _ (hmem i))) s)
  · refine inv_anti₀ (by positivity) ((pow_le_pow_left₀ (by positivity) (hn i) 2).trans ?_)
    exact pow_le_pow_right₀ (hy _ (hmem i)) hs

/-- The sine of `π x / K` is at least `2 t / K` when `x` and `K - x` are at least `t`. -/
theorem two_mul_div_le_sin {K x t : ℝ} (hK : 0 < K) (ht : 0 ≤ t) (h1 : t ≤ x)
    (h2 : t ≤ K - x) : 2 * t / K ≤ sin (π * x / K) := by
  have key : ∀ z, t ≤ z → 2 * z ≤ K → 2 * t / K ≤ sin (π * z / K) := by
    intro z hz hzK
    refine le_trans ?_ (mul_le_sin (by positivity [ht.trans hz]) ?_)
    · rw [show 2 / π * (π * z / K) = 2 * z / K by field_simp]
      gcongr
    · rw [div_le_div_iff₀ hK two_pos]
      nlinarith [pi_pos]
  rcases le_total (2 * x) K with h | h
  · exact key x h1 h
  · have := key (K - x) h2 (by linarith)
    rwa [show π * (K - x) / K = π - π * x / K by field_simp, sin_pi_sub] at this

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- The summand of a weight `σ` of level `k` in the Verlinde number, without its common
factor. -/
noncomputable def sineTerm (k p : ℕ) (σ : I → ℤ) : ℝ :=
  ∏ᶠ β ∈ C.positiveRoots, ((2 * sin (π * rootValue (shiftedPoint C (natCoord σ)) β /
    ((k : ℝ) + C.dualCoxeterNumber))) ^ (2 * p))⁻¹

/-- The summand of the limit series at the shifted weight with coordinates `n + 1`. -/
noncomputable def limitTerm (p : ℕ) (n : I → ℕ) : ℝ :=
  ∏ᶠ β ∈ C.positiveRoots, ((rootValue (shiftedPoint C n) β) ^ (2 * p))⁻¹

variable {C} [DecidableEq I] (hC : C.IsFiniteType) (hI : C.IsIndecomposable)

include hC in
/-- The simple roots are positive roots. -/
theorem single_mem_positiveRoots (i : I) :
    Pi.single i 1 ∈ hC.finite_positiveRoots.toFinset :=
  hC.finite_positiveRoots.mem_toFinset.2
    ⟨C.single_mem_roots i, Pi.single_nonneg.2 (zero_le_one (α := ℤ))⟩

omit [DecidableEq I] in
include hC hI in
/-- A constant `B` with which every value at a positive root is at least `1 / B` and which
dominates the ratios of lengths and the coefficients of the highest root. -/
theorem exists_scale : ∃ B : ℝ, 1 ≤ B ∧ (Fintype.card I + 1 : ℝ) ≤ B ∧
    (∀ i, (Fintype.card I + 1 : ℝ) ≤ B * rootScale C i) ∧
    (∀ i, (Fintype.card I + 1 : ℝ) * C.highestRoot i ≤ B) ∧
    ∀ (n : I → ℕ), ∀ β ∈ C.positiveRoots, 1 ≤ B * rootValue (shiftedPoint C n) β := by
  set r1 : ℝ := Fintype.card I + 1 with hr1
  have hr : 1 ≤ r1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  set B := r1 * (1 + ∑ i, (rootScale C i)⁻¹ + ∑ i, (C.highestRoot i : ℝ)) with hB
  have hs : ∀ i, 0 ≤ (rootScale C i)⁻¹ := fun i => inv_nonneg.2 (rootScale_pos hC hI i).le
  have hh : ∀ i, 0 ≤ (C.highestRoot i : ℝ) := fun i => mod_cast C.highestRoot_nonneg i
  have h1 : 0 ≤ ∑ i, (rootScale C i)⁻¹ := sum_nonneg fun i _ => hs i
  have h2 : 0 ≤ ∑ i, (C.highestRoot i : ℝ) := sum_nonneg fun i _ => hh i
  have hrB : r1 ≤ B := le_mul_of_one_le_right (by linarith) (by linarith)
  have hscale : ∀ i, r1 ≤ B * rootScale C i := by
    intro i
    rw [← div_le_iff₀ (rootScale_pos hC hI i), div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    linarith [single_le_sum (fun i _ => hs i) (mem_univ i)]
  refine ⟨B, hr.trans hrB, hrB, hscale, fun i => mul_le_mul_of_nonneg_left
    (by linarith [single_le_sum (fun i _ => hh i) (mem_univ i)]) (by linarith), fun n β hβ => ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (CartanDatum.ne_zero_of_mem_roots hβ.1)
  have hi1 : (1 : ℝ) ≤ β i := by
    have : 0 < β i := lt_of_le_of_ne (hβ.2 i) (Ne.symm hi)
    exact_mod_cast this
  have hpos : ∀ l, 0 ≤ shiftedPoint C n l := fun l =>
    mul_nonneg (rootScale_pos hC hI l).le (by positivity)
  calc (1 : ℝ) ≤ B * rootScale C i := hr.trans (hscale i)
    _ ≤ B * shiftedPoint C n i := mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_right (rootScale_pos hC hI i).le
          (le_add_of_nonneg_left (Nat.cast_nonneg _))) (by linarith)
    _ ≤ B * ((β i : ℝ) * shiftedPoint C n i) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (hpos i) hi1) (by linarith)
    _ ≤ B * rootValue (shiftedPoint C n) β := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        exact single_le_sum (f := fun l => (β l : ℝ) * shiftedPoint C n l)
          (fun l _ => mul_nonneg (mod_cast hβ.2 l) (hpos l)) (mem_univ i)

include hC hI in
/-- **The limit series is dominated by the products of the inverse squares.** -/
theorem limitTerm_le {p : ℕ} (hp : 1 ≤ p) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ n, 0 ≤ limitTerm C p n ∧ limitTerm C p n ≤ c * invSqProd n := by
  obtain ⟨B, hB, -, hscale, -, hval⟩ := exists_scale hC hI
  refine ⟨(B ^ (2 * p)) ^ hC.finite_positiveRoots.toFinset.card, by positivity, fun n => ?_⟩
  rw [limitTerm, finprod_mem_eq_finite_toFinset_prod _ hC.finite_positiveRoots]
  refine ⟨prod_nonneg fun β _ => inv_nonneg.2 ((even_two_mul p).pow_nonneg _), ?_⟩
  have h : ∀ x : ℝ, (x ^ (2 * p))⁻¹ = B ^ (2 * p) * ((B * x) ^ (2 * p))⁻¹ := fun x => by
    rw [mul_pow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  rw [prod_congr rfl fun β _ => h _, prod_mul_distrib, prod_const]
  refine mul_le_mul_of_nonneg_left (prod_inv_pow_le_invSqProd (by omega)
    (δ := fun i => Pi.single i 1) (fun a b hab => ?_)
    (single_mem_positiveRoots hC)
    (fun β hβ => hval n β (hC.finite_positiveRoots.mem_toFinset.1 hβ)) n fun i => ?_)
    (by positivity)
  · by_contra hne
    simpa [Pi.single_eq_of_ne hne] using congrFun hab a
  · rw [rootValue_single, shiftedPoint, ← mul_assoc]
    refine le_mul_of_one_le_left (by positivity) (le_trans ?_ (hscale i))
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)

include hC hI in
/-- The limit series converges. -/
theorem summable_limitTerm {p : ℕ} (hp : 1 ≤ p) : Summable (limitTerm C p) := by
  obtain ⟨c, -, h⟩ := limitTerm_le hC hI hp
  exact Summable.of_nonneg_of_le (fun n => (h n).1) (fun n => (h n).2)
    (summable_invSqProd.mul_left c)

include hC hI in
/-- **The other vertices.**  Where the chosen vertex has `θ j ≥ 2`, the summand loses a factor
`K ^ (2p)` against the largest summands. -/
theorem sineTerm_le_of_not_special {p : ℕ} (hp : 1 ≤ p) {j : I} (hj : C.highestRoot j ≠ 1) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (k : ℕ), ∀ σ ∈ Verlinde.levelWeights C k,
      chosenVertex C k σ = some j →
      |sineTerm C k p σ| ≤ c * (((k : ℝ) + C.dualCoxeterNumber) ^ (2 * p)) ^
        (hC.finite_positiveRoots.toFinset.card - 1) * invSqProd (freeCoord C k (some j) σ) := by
  obtain ⟨B, hB, hrB, hscale, hhigh, hval⟩ := exists_scale hC hI
  have hθj : 2 ≤ C.highestRoot j := by
    have := one_le_highestRoot hC hI j
    omega
  refine ⟨B ^ (2 * p) * (B ^ (2 * p)) ^ (hC.finite_positiveRoots.toFinset.card - 1),
    by positivity, fun k σ hσ hch => ?_⟩
  set K := (k : ℝ) + C.dualCoxeterNumber
  set n := natCoord σ
  set S := hC.finite_positiveRoots.toFinset
  set r1 : ℝ := Fintype.card I + 1
  have hr1 : 1 ≤ r1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hsum := sum_vertexWeight hσ
  rw [Fintype.sum_option] at hsum
  simp only [vertexWeight] at hsum
  have hK : 0 < K := by
    rw [show K = ((slack C k σ : ℝ) + 1) + ∑ i, (C.comark i : ℝ) * ((n i : ℝ) + 1) from hsum.symm]
    positivity
  have hwj : K ≤ r1 * ((C.comark j : ℝ) * ((n j : ℝ) + 1)) := by
    simpa [hch, vertexWeight] using le_mul_vertexWeight_chosen hσ
  have hlo : ∀ β ∈ C.positiveRoots, 1 ≤ K - rootValue (shiftedPoint C n) β := fun β hβ => by
    linarith [rootValue_le_highest hC hI n hβ, (slack C k σ).cast_nonneg (α := ℝ)]
  set y : (I → ℤ) → ℝ := fun β => 2 * B * K * sin (π * rootValue (shiftedPoint C n) β / K)
  have hbound : ∀ β ∈ C.positiveRoots, ∀ t : ℝ, 0 ≤ t →
      t ≤ B * rootValue (shiftedPoint C n) β → t ≤ B * (K - rootValue (shiftedPoint C n) β) →
      4 * t ≤ y β := by
    intro β hβ t ht h1 h2
    have hB0 : 0 < B := by linarith
    have h := two_mul_div_le_sin hK (div_nonneg ht hB0.le)
      ((div_le_iff₀' hB0).2 h1) ((div_le_iff₀' hB0).2 h2)
    calc 4 * t = 2 * B * K * (2 * (t / B) / K) := by field_simp; ring
      _ ≤ y β := mul_le_mul_of_nonneg_left h (by positivity)
  have hone : ∀ β ∈ C.positiveRoots, 1 ≤ y β := fun β hβ => by
    linarith [hbound β hβ 1 zero_le_one (hval n β hβ)
      (one_le_mul_of_one_le_of_one_le hB (hlo β hβ))]
  let δ : I → I → ℤ := fun i => if i = j then C.highestRoot else Pi.single i 1
  have hθmem : C.highestRoot ∈ C.positiveRoots :=
    ⟨(hC.isGreatest_highestRoot hI).1, C.highestRoot_nonneg⟩
  have hδmem : ∀ i, δ i ∈ S.erase (Pi.single j 1) := by
    intro i
    simp only [δ, mem_erase]
    by_cases h : i = j
    · rw [if_pos h]
      refine ⟨fun hh => ?_, hC.finite_positiveRoots.mem_toFinset.2 hθmem⟩
      rw [hh, Pi.single_eq_same] at hθj
      omega
    · rw [if_neg h]
      refine ⟨fun hh => ?_, single_mem_positiveRoots hC i⟩
      simpa [Pi.single_eq_of_ne h] using congrFun hh i
  have hδinj : Function.Injective δ := by
    intro a b hab
    simp only [δ] at hab
    by_cases ha : a = j <;> by_cases hb : b = j
    · rw [ha, hb]
    · rw [if_pos ha, if_neg hb] at hab
      have := congrFun hab j
      rw [Pi.single_eq_of_ne (Ne.symm hb)] at this
      omega
    · rw [if_neg ha, if_pos hb] at hab
      have := congrFun hab j
      rw [Pi.single_eq_of_ne (Ne.symm ha)] at this
      omega
    · rw [if_neg ha, if_neg hb] at hab
      by_contra hne
      simpa [Pi.single_eq_of_ne hne] using congrFun hab a
  have hδn : ∀ i, (freeCoord C k (some j) σ i : ℝ) + 1 ≤ y (δ i) := by
    intro i
    have hfree := freeCoord_add_one_le hC hI hσ (some j) i
    have hn0 : (0 : ℝ) ≤ freeCoord C k (some j) σ i := Nat.cast_nonneg _
    suffices 4 * ((freeCoord C k (some j) σ i : ℝ) + 1) ≤ y (δ i) by linarith
    by_cases h : i = j
    · subst h
      simp only [δ, if_pos rfl]
      simp only [freeCoord, Function.update_self] at hfree hn0 ⊢
      have hθ : rootValue (shiftedPoint C n) C.highestRoot = K - ((slack C k σ : ℝ) + 1) := by
        rw [rootValue_highestRoot hC hI]
        linarith
      refine hbound _ hθmem _ (by positivity) ?_ ?_
      · calc (slack C k σ : ℝ) + 1 ≤ K := hfree
          _ ≤ r1 * ((C.comark i : ℝ) * ((n i : ℝ) + 1)) := hwj
          _ ≤ B * rootValue (shiftedPoint C n) C.highestRoot := by
              rw [rootValue_highestRoot hC hI]
              exact mul_le_mul hrB (single_le_sum (f := fun l =>
                (C.comark l : ℝ) * ((n l : ℝ) + 1)) (fun l _ => by positivity) (mem_univ i))
                (by positivity) (by linarith)
      · rw [hθ, sub_sub_cancel]
        exact le_mul_of_one_le_left (by positivity) hB
    · simp only [δ, if_neg h]
      simp only [freeCoord, Function.update_of_ne h] at hfree hn0 ⊢
      have hmem := hC.finite_positiveRoots.mem_toFinset.1 (single_mem_positiveRoots hC i)
      refine hbound _ hmem _ (by positivity) ?_ ?_
      · rw [rootValue_single, shiftedPoint, ← mul_assoc]
        exact le_mul_of_one_le_left (by positivity) (hr1.trans (hscale i))
      · have hzero := rootValue_le_of_eq_zero hC hI n hmem (Pi.single_eq_of_ne (Ne.symm h) 1)
        calc (n i : ℝ) + 1 ≤ K := hfree
          _ ≤ r1 * ((C.comark j : ℝ) * ((n j : ℝ) + 1)) := hwj
          _ ≤ B * (K - rootValue (shiftedPoint C n) (Pi.single i 1)) :=
              mul_le_mul hrB (by linarith [(slack C k σ).cast_nonneg (α := ℝ)]) (by positivity)
                (by linarith)
  have hjbound : 1 ≤ 2 * B * sin (π * rootValue (shiftedPoint C n) (Pi.single j 1) / K) := by
    set x := rootValue (shiftedPoint C n) (Pi.single j 1)
    have hθ0 : (0 : ℝ) < C.highestRoot j := Int.cast_pos.2 (by omega)
    have hx : (C.highestRoot j : ℝ) * x = (C.comark j : ℝ) * ((n j : ℝ) + 1) := by
      simp only [x, rootValue_single, shiftedPoint, comark_eq_mul_rootScale hC hI]
      ring
    have hsingle : (C.comark j : ℝ) * ((n j : ℝ) + 1) ≤ K := by
      have := single_le_sum (f := fun l => (C.comark l : ℝ) * ((n l : ℝ) + 1))
        (fun l _ => by positivity) (mem_univ j)
      linarith [(slack C k σ).cast_nonneg (α := ℝ)]
    have h1 : K / B ≤ x := by
      rw [div_le_iff₀ (by linarith)]
      calc K ≤ r1 * ((C.highestRoot j : ℝ) * x) := hx ▸ hwj
        _ = x * (r1 * C.highestRoot j) := by ring
        _ ≤ x * B := mul_le_mul_of_nonneg_left (hhigh j)
            (by nlinarith [hx, (by positivity : 0 ≤ (C.comark j : ℝ) * ((n j : ℝ) + 1))])
    have hθ2 : (2 : ℝ) ≤ C.highestRoot j := mod_cast hθj
    have h2 : K / B ≤ K - x := by
      refine h1.trans ?_
      nlinarith [hx, hsingle, (div_nonneg hK.le (zero_le_one.trans hB)).trans h1]
    calc (1 : ℝ) ≤ 2 * B * (2 * (K / B) / K) := by
          rw [show 2 * B * (2 * (K / B) / K) = 4 by field_simp; ring]
          norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (two_mul_div_le_sin hK (div_nonneg hK.le (zero_le_one.trans hB)) h1 h2) (by positivity)
  have hy : ∀ β, ((2 * sin (π * rootValue (shiftedPoint C n) β / K)) ^ (2 * p))⁻¹ =
      (B * K) ^ (2 * p) * ((y β) ^ (2 * p))⁻¹ := fun β => by
    rw [show y β = B * K * (2 * sin (π * rootValue (shiftedPoint C n) β / K)) by
      simp only [y]; ring, mul_pow (B * K), mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (by positivity), one_mul]
  rw [sineTerm, finprod_mem_eq_finite_toFinset_prod _ hC.finite_positiveRoots,
    ← mul_prod_erase _ _ (single_mem_positiveRoots hC j),
    abs_of_nonneg (mul_nonneg (inv_nonneg.2 ((even_two_mul p).pow_nonneg _))
      (prod_nonneg fun β _ => inv_nonneg.2 ((even_two_mul p).pow_nonneg _))),
    prod_congr rfl fun β _ => hy β, prod_mul_distrib, prod_const,
    card_erase_of_mem (single_mem_positiveRoots hC j)]
  calc ((2 * sin (π * rootValue (shiftedPoint C n) (Pi.single j 1) / K)) ^ (2 * p))⁻¹ *
        (((B * K) ^ (2 * p)) ^ (S.card - 1) * ∏ β ∈ S.erase (Pi.single j 1), (y β ^ (2 * p))⁻¹)
      ≤ B ^ (2 * p) *
        (((B * K) ^ (2 * p)) ^ (S.card - 1) * invSqProd (freeCoord C k (some j) σ)) := by
        refine mul_le_mul ?_ (mul_le_mul_of_nonneg_left (prod_inv_pow_le_invSqProd (by omega)
          hδinj hδmem (fun β hβ => hone β (hC.finite_positiveRoots.mem_toFinset.1
            (mem_of_mem_erase hβ))) _ hδn) (by positivity))
          (mul_nonneg (by positivity) (prod_nonneg fun β _ =>
            inv_nonneg.2 ((even_two_mul p).pow_nonneg _))) (by positivity)
        set z := 2 * sin (π * rootValue (shiftedPoint C n) (Pi.single j 1) / K)
        have hz : 1 ≤ B * z := by exact hjbound.trans_eq (by simp only [z]; ring)
        have hz0 : 0 < z := pos_of_mul_pos_right (by linarith : 0 < B * z) (by linarith)
        rw [inv_le_iff_one_le_mul₀ (by positivity), ← mul_pow]
        exact one_le_pow₀ hz
    _ = _ := by rw [mul_pow B K, mul_pow]; ring

/-- **Near a vertex.**  For a family of positive numbers `y` below `(1 - ε) K` the product of
the inverse powers of `2 sin (π y / K)` is that of `2 π y / K` up to a multiple of the sum of the
squares of `y / K`. -/
theorem abs_prod_inv_two_mul_sin_sub_le {ε : ℝ} (hε : 0 < ε) (p N : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ {α : Type} (S : Finset α) (y : α → ℝ) (K : ℝ), S.card = N → 0 < K →
      (∀ a ∈ S, 0 < y a ∧ y a ≤ (1 - ε) * K) →
      |∏ a ∈ S, ((2 * sin (π * y a / K)) ^ (2 * p))⁻¹ -
          ((K / (2 * π)) ^ (2 * p)) ^ N * ∏ a ∈ S, ((y a) ^ (2 * p))⁻¹| ≤
        c * ((K / (2 * π)) ^ (2 * p)) ^ N * ((∑ a ∈ S, (y a / K) ^ 2) *
          ∏ a ∈ S, ((y a) ^ (2 * p))⁻¹) := by
  obtain ⟨c, hc, h⟩ :=
    exists_prod_div_sin_sub_one_le (δ := π * ε) (mul_pos pi_pos hε) (2 * p) N
  refine ⟨c * π ^ 2, by positivity, fun {α} S y K hcard hK hy => ?_⟩
  have hz : ∀ a ∈ S, 0 < π * y a / K ∧ π * y a / K ≤ π - π * ε := fun a ha => by
    refine ⟨by positivity [(hy a ha).1], ?_⟩
    rw [div_le_iff₀ hK]
    nlinarith [pi_pos, (hy a ha).2]
  have hterm : ∀ a ∈ S, ((2 * sin (π * y a / K)) ^ (2 * p))⁻¹ =
      (K / (2 * π)) ^ (2 * p) * ((y a) ^ (2 * p))⁻¹ *
        (π * y a / K / sin (π * y a / K)) ^ (2 * p) := fun a ha => by
    have := (hy a ha).1
    rw [← inv_pow, ← inv_pow, ← mul_pow, ← mul_pow]
    congr 1
    field_simp
  have hG : 0 ≤ ∏ a ∈ S, ((y a) ^ (2 * p))⁻¹ :=
    prod_nonneg fun a _ => inv_nonneg.2 ((even_two_mul p).pow_nonneg _)
  rw [prod_congr rfl hterm, prod_mul_distrib, prod_mul_distrib, prod_const, hcard,
    ← mul_sub_one, abs_mul, abs_of_nonneg (mul_nonneg (by positivity) hG)]
  refine (mul_le_mul_of_nonneg_left (h S (fun a => π * y a / K) hcard.le hz)
    (mul_nonneg (by positivity) hG)).trans_eq ?_
  simp only [mul_div_assoc, mul_pow, ← mul_sum]
  ring

end WittenVolume
