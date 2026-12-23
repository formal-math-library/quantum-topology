/-
The flow of a family of constant series and its product with another flow.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.PolynomialFlow

/-!
# Constant series in a flow

Constant series `z i` of positive order have the flow `ζ` of `dζ/dt = ∑ t ^ i z i ζ`, starting at
one.  The flow of `τ i + z i` is the product of `ζ` with that of `τ`: its coefficients are the
convolutions, and its sum is the product of the sums.

## Main definitions

* `QuantisationTheory.BVBFV.scalarTerm`: the coefficients of `ζ`.

## Main results

* `QuantisationTheory.BVBFV.exists_scalarSum`: the value of `ζ` at time one.
* `QuantisationTheory.BVBFV.succ_smul_convolution`: the recursion of the convolutions.
* `QuantisationTheory.BVBFV.isOrderSum_convolution`: the sum of the convolutions.

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

namespace QuantisationTheory.BVBFV

open Finset

/-- A product has no coefficient below the sum of the bounds. -/
theorem coeff_mul_eq_zero_of_lt {x y : LaurentSeries ℂ} {p c e : ℤ}
    (hx : ∀ b, 2 * b < p → x.coeff b = 0) (hy : ∀ b, 2 * b < c → y.coeff b = 0)
    (he : 2 * e < p + c) : (x * y).coeff e = 0 := by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ab hab => ?_
  obtain ⟨-, -, hsum⟩ := Finset.mem_antidiagonal.1 hab
  rcases lt_or_ge (2 * ab.1) p with h | h
  · rw [hx _ h, zero_mul]
  · rw [hy _ (by omega), mul_zero]

variable (z : ℕ → LaurentSeries ℂ)

/-- The coefficient of `t ^ k` of the solution of `dζ/dt = ∑ t ^ i z i ζ` starting at one. -/
def scalarTerm (k : ℕ) : LaurentSeries ℂ :=
  flowTerm (fun i (F : Unit → LaurentSeries ℂ) => z i • F) 1 k ()

/-- It starts at one. -/
theorem scalarTerm_zero : scalarTerm z 0 = 1 := by
  rw [scalarTerm, flowTerm_zero]
  rfl

/-- The recursion. -/
theorem succ_mul_scalarTerm (k : ℕ) :
    HahnSeries.C (k + 1 : ℂ) * scalarTerm z (k + 1) =
      ∑ i ∈ range (k + 1), z i * scalarTerm z (k - i) := by
  have h := congrFun (succ_smul_flowTerm (τ := fun i (F : Unit → LaurentSeries ℂ) => z i • F)
    (F := 1) k) ()
  simpa [scalarTerm, Finset.sum_apply] using h

variable {z} (hlow : ∀ i b, 2 * b < 1 → (z i).coeff b = 0)
  (hev : ∀ d : ℕ, ∃ m, ∀ i ≥ m, ∀ b, 2 * b < 1 + (d : ℤ) → (z i).coeff b = 0)

include hlow hev

/-- Multiplication by the series is an order-raising family. -/
theorem isOrderFamily_scalar :
    IsOrderFamily (fun _ : Unit => (0 : ℤ)) ⊤ 1
      fun i (F : Unit → LaurentSeries ℂ) => z i • F where
  mem _ _ _ := Submodule.mem_top
  map_add i F _ G _ := smul_add (z i) F G
  map_smul i w F _ := smul_comm (z i) w F
  shift i F _ c hc := fun _ e he => by
    simp only [add_zero] at he
    exact coeff_mul_eq_zero_of_lt (hlow i) (fun b hb => hc () b (by simpa using hb)) (by omega)
  eventually d := (hev d).imp fun _ hm i hi F _ c hc => fun _ e he => by
    simp only [add_zero] at he
    exact coeff_mul_eq_zero_of_lt (hm i hi) (fun b hb => hc () b (by simpa using hb)) (by omega)

omit hlow hev in
/-- One has no negative order. -/
theorem hasOrderAtLeast_one :
    HasOrderAtLeast (fun _ : Unit => (0 : ℤ)) 0 (1 : Unit → LaurentSeries ℂ) := fun _ e he => by
  simp only [add_zero] at he
  rw [Pi.one_apply, HahnSeries.coeff_one, if_neg (by omega)]

/-- The coefficients have no negative order, and none of order zero after the first. -/
theorem coeff_scalarTerm_eq_zero (k : ℕ) {b : ℤ} (hb : 2 * b < (if k = 0 then 0 else 1)) :
    (scalarTerm z k).coeff b = 0 := by
  have hz := isOrderFamily_scalar hlow hev
  have h0 : ∀ (j : ℕ) (a : ℤ), 2 * a < 0 → (scalarTerm z j).coeff a = 0 := fun j a ha =>
    hasOrderAtLeast_flowTerm hz (F := 1) Submodule.mem_top hasOrderAtLeast_one j () a
      (by simpa using ha)
  obtain rfl | ⟨k, rfl⟩ : k = 0 ∨ ∃ k', k = k' + 1 := by
    rcases k with _ | k
    exacts [Or.inl rfl, Or.inr ⟨k, rfl⟩]
  · exact h0 0 b (by simpa using hb)
  · rw [if_neg k.succ_ne_zero] at hb
    have h := congrArg (fun x : LaurentSeries ℂ => x.coeff b) (succ_mul_scalarTerm z k)
    simp only [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, HahnSeries.coeff_sum,
      smul_eq_mul] at h
    rw [Finset.sum_eq_zero fun i _ => coeff_mul_eq_zero_of_lt (hlow i)
      (fun a ha => h0 (k - i) a ha) (by omega)] at h
    exact (mul_eq_zero.1 h).resolve_left (Nat.cast_add_one_ne_zero k)

/-- Late coefficients have high order. -/
theorem exists_coeff_scalarTerm_eq_zero (d : ℕ) :
    ∃ m, ∀ k ≥ m, ∀ b : ℤ, 2 * b < d → (scalarTerm z k).coeff b = 0 :=
  (exists_hasOrderAtLeast_flowTerm (isOrderFamily_scalar hlow hev) (F := 1) Submodule.mem_top
    hasOrderAtLeast_one d).imp fun _ hm k hk b hb => hm k hk () b (by simpa using hb)

/-- **The value at time one**: no negative order, one in order zero, one if the series vanish. -/
theorem exists_scalarSum :
    ∃ z₀ : LaurentSeries ℂ, (∀ b < 0, z₀.coeff b = 0) ∧ z₀.coeff 0 = 1 ∧
      ((∀ i, z i = 0) → z₀ = 1) ∧
      IsOrderSum (fun k (_ : Unit) => scalarTerm z k) fun _ => z₀ := by
  have hz := isOrderFamily_scalar hlow hev
  obtain ⟨S, hS⟩ := exists_isOrderSum (K := fun k (_ : Unit) => scalarTerm z k)
    (wt := fun _ : Unit => (0 : ℤ)) (c := 0)
    (fun k _ b hb => hasOrderAtLeast_flowTerm hz (F := 1) Submodule.mem_top hasOrderAtLeast_one k
      () b hb)
    fun d => (exists_coeff_scalarTerm_eq_zero hlow hev d).imp fun _ hm k hk _ b hb =>
      hm k hk b (by simpa using hb)
  refine ⟨S (), fun b hb => ?_, ?_, fun h0 => ?_, fun _ e => hS () e⟩
  · rw [(hS () b).2]
    exact finsum_eq_zero_of_forall_eq_zero fun k =>
      coeff_scalarTerm_eq_zero hlow hev k (by split_ifs <;> omega)
  · rw [(hS () 0).2, finsum_eq_single _ 0 fun k hk => coeff_scalarTerm_eq_zero hlow hev k
      (by rw [if_neg hk]; omega), scalarTerm_zero, HahnSeries.coeff_one, if_pos rfl]
  · ext b
    rw [(hS () b).2, finsum_eq_single _ 0 fun k hk => ?_]
    · simp only [scalarTerm_zero]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    have h := congrArg (fun x : LaurentSeries ℂ => x.coeff b) (succ_mul_scalarTerm z k)
    simp only [h0, zero_mul, Finset.sum_const_zero, HahnSeries.C_mul_eq_smul,
      HahnSeries.coeff_smul, HahnSeries.coeff_zero, smul_eq_mul] at h
    exact (mul_eq_zero.1 h).resolve_left (Nat.cast_add_one_ne_zero k)

omit hlow hev

variable {α : Type*} {wt : α → ℤ} {R : Submodule (LaurentSeries ℂ) (α → LaurentSeries ℂ)}
  {τ : ℕ → (α → LaurentSeries ℂ) → α → LaurentSeries ℂ} {F : α → LaurentSeries ℂ}

/-- The convolutions stay in the set. -/
theorem convolution_mem (hτ : IsOrderFamily wt R 1 τ) (hF : F ∈ R) (p : ℕ) :
    ∑ k ∈ range (p + 1), scalarTerm z k • flowTerm τ F (p - k) ∈ R :=
  R.sum_mem fun _ _ => R.smul_mem _ (flowTerm_mem hτ hF _)

/-- **The recursion of the convolutions** is that of the flow of `τ i + z i`. -/
theorem succ_smul_convolution (hτ : IsOrderFamily wt R 1 τ) (hF : F ∈ R) (p : ℕ) :
    (HahnSeries.C (p + 1 : ℂ) : LaurentSeries ℂ) •
        ∑ k ∈ range (p + 1 + 1), scalarTerm z k • flowTerm τ F (p + 1 - k) =
      ∑ i ∈ range (p + 1),
        (τ i (∑ k ∈ range (p - i + 1), scalarTerm z k • flowTerm τ F (p - i - k)) +
          z i • ∑ k ∈ range (p - i + 1), scalarTerm z k • flowTerm τ F (p - i - k)) := by
  set u := flowTerm τ F with hu
  set a := scalarTerm z with ha
  have hswap : ∀ f : ℕ → ℕ → α → LaurentSeries ℂ,
      ∑ i ∈ range (p + 1), ∑ k ∈ range (p - i + 1), f i k =
        ∑ m ∈ range (p + 1), ∑ i ∈ range (m + 1), f i (m - i) := fun f => by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij' (fun x _ => ⟨x.1 + x.2, x.1⟩) (fun y _ => ⟨y.2, y.1 - y.2⟩)
      ?_ ?_ ?_ ?_ ?_ <;> rintro ⟨i, k⟩ hik <;> simp only [mem_sigma, mem_range] at hik ⊢
    · omega
    · omega
    · rw [Nat.add_sub_cancel_left]
    · rw [Nat.add_sub_cancel' (by omega)]
    · rw [Nat.add_sub_cancel_left]
  have hflip : ∀ f : ℕ → ℕ → α → LaurentSeries ℂ,
      ∑ i ∈ range (p + 1), ∑ k ∈ range (p - i + 1), f i k =
        ∑ k ∈ range (p + 1), ∑ i ∈ range (p - k + 1), f i k := fun f =>
    Finset.sum_comm' fun i k => by simp only [mem_range]; omega
  rw [Finset.smul_sum]
  have hsplit : ∀ k ∈ range (p + 1 + 1),
      (HahnSeries.C (p + 1 : ℂ) : LaurentSeries ℂ) • (a k • u (p + 1 - k)) =
        (HahnSeries.C (k : ℂ) * a k) • u (p + 1 - k) +
          a k • ((HahnSeries.C ((p + 1 - k : ℕ) : ℂ) : LaurentSeries ℂ) • u (p + 1 - k)) :=
    fun k hk => by
    funext l
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [show (p + 1 : ℂ) = (k : ℂ) + ((p + 1 - k : ℕ) : ℂ) by
      rw [← Nat.cast_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (mem_range.1 hk)), Nat.cast_add,
        Nat.cast_one], map_add]
    ring
  rw [sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_range_succ' (n := p + 1),
    Finset.sum_range_succ (n := p + 1) (f := fun k =>
      a k • ((HahnSeries.C ((p + 1 - k : ℕ) : ℂ) : LaurentSeries ℂ) • u (p + 1 - k))),
    Finset.sum_add_distrib]
  simp only [Nat.cast_zero, map_zero, zero_mul, zero_smul, add_zero, Nat.sub_self, smul_zero,
    Nat.reduceSubDiff, Nat.cast_add, Nat.cast_one]
  rw [add_comm]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [sum_congr rfl fun i _ => hτ.map_sum i _ fun k _ =>
      R.smul_mem _ (flowTerm_mem hτ hF _),
      hflip fun i k => τ i (a k • u (p - i - k))]
    refine sum_congr rfl fun k hk => ?_
    have hk' := mem_range.1 hk
    rw [show p + 1 - k = p - k + 1 by omega, Nat.cast_add, Nat.cast_one, succ_smul_flowTerm,
      Finset.smul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.1 hi
    rw [hτ.map_smul i _ _ (flowTerm_mem hτ hF _), show p - i - k = p - k - i by omega]
  · simp only [Finset.smul_sum, smul_smul]
    rw [hswap fun i k => (z i * a k) • u (p - i - k)]
    refine sum_congr rfl fun m hm => ?_
    have hm' := mem_range.1 hm
    rw [ha, succ_mul_scalarTerm]
    refine (Finset.sum_smul (s := range (m + 1)) (f := fun i => z i * scalarTerm z (m - i))
      (x := u (p - m))).trans ?_
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.1 hi
    rw [show p - i - (m - i) = p - m by omega]

include hlow hev in
/-- **The sum of the convolutions is the product of the sums.** -/
theorem isOrderSum_convolution (hτ : IsOrderFamily wt R 1 τ) (hF : F ∈ R) {c : ℤ}
    (hc : HasOrderAtLeast wt c F) {z₀ : LaurentSeries ℂ}
    (hz₀ : IsOrderSum (fun k (_ : Unit) => scalarTerm z k) fun _ => z₀)
    {S : α → LaurentSeries ℂ} (hS : IsOrderSum (flowTerm τ F) S) :
    IsOrderSum (fun p => ∑ k ∈ range (p + 1), scalarTerm z k • flowTerm τ F (p - k)) (z₀ • S) := by
  intro l e
  set u := flowTerm τ F with hu
  set a := scalarTerm z with ha
  set d := (2 * e + wt l - c + 1).toNat with hd
  obtain ⟨N, hN⟩ := exists_coeff_scalarTerm_eq_zero hlow hev d
  obtain ⟨N', hN'⟩ := exists_hasOrderAtLeast_flowTerm hτ hF hc d
  have ha0 : ∀ k b, 2 * b < (0 : ℤ) → (a k).coeff b = 0 := fun k b hb =>
    coeff_scalarTerm_eq_zero hlow hev k (by split_ifs <;> omega)
  have hu0 : ∀ q b, 2 * b < c - wt l → (u q l).coeff b = 0 := fun q b hb =>
    hasOrderAtLeast_flowTerm hτ hF hc q l b (by omega)
  have hb0 : ∀ k q, (N ≤ k ∨ N' ≤ q) → (a k * u q l).coeff e = 0 := by
    rintro k q (hk | hq)
    · exact coeff_mul_eq_zero_of_lt (hN k hk) (hu0 q) (by omega)
    · exact coeff_mul_eq_zero_of_lt (ha0 k) (c := c + d - wt l)
        (fun b hb => hN' q hq l b (by omega)) (by omega)
  have hterm : ∀ p, ((∑ k ∈ range (p + 1), a k • u (p - k)) l).coeff e =
      ∑ k ∈ range (p + 1), (a k * u (p - k) l).coeff e := fun p => by
    simp [Finset.sum_apply, HahnSeries.coeff_sum]
  have hsupp : (Function.support fun p =>
      ((∑ k ∈ range (p + 1), a k • u (p - k)) l).coeff e) ⊆ ↑(range (N + N')) := fun p hp =>
    mem_coe.2 (mem_range.2 (not_le.1 fun h => hp (by
      show ((∑ k ∈ range (p + 1), a k • u (p - k)) l).coeff e = 0
      rw [hterm]
      exact sum_eq_zero fun k hk => hb0 k (p - k) (by
        have := mem_range.1 hk
        omega))))
  refine ⟨(range (N + N')).finite_toSet.subset hsupp, ?_⟩
  rw [finsum_eq_finsetSum_of_support_subset _ hsupp, sum_congr rfl fun p _ => hterm p]
  have hanti := sum_range_antidiagonal (fun _ => (1 : ℂ)) (fun k q => (a k * u q l).coeff e)
    (N := N) (K := N') fun k q _ h => hb0 k q h
  simp only [one_mul] at hanti
  rw [hanti, Pi.smul_apply, smul_eq_mul]
  have hfin : (∑ k ∈ range N, ∑ q ∈ range N', (a k * u q l).coeff e) =
      ((∑ k ∈ range N, a k) * ∑ q ∈ range N', u q l).coeff e := by
    simp only [Finset.sum_mul, Finset.mul_sum, HahnSeries.coeff_sum]
    exact Finset.sum_comm
  rw [hfin, ← sub_eq_zero, ← HahnSeries.coeff_sub,
    show z₀ * S l - (∑ k ∈ range N, a k) * ∑ q ∈ range N', u q l =
      (z₀ - ∑ k ∈ range N, a k) * S l +
        (∑ k ∈ range N, a k) * (S l - ∑ q ∈ range N', u q l) by ring,
    HahnSeries.coeff_add, coeff_mul_eq_zero_of_lt (p := d) (c := c - wt l) (fun b hb => ?_)
      (fun b hb => hS.hasOrderAtLeast (hasOrderAtLeast_flowTerm hτ hF hc) l b (by omega))
      (by omega),
    coeff_mul_eq_zero_of_lt (p := 0) (c := c + d - wt l) (fun b hb => ?_) (fun b hb => ?_)
      (by omega), add_zero]
  · rw [HahnSeries.coeff_sum]
    exact sum_eq_zero fun k _ => ha0 k b hb
  · have h := hS.hasOrderAtLeast_sub_sum hN' l b (by omega)
    rwa [Pi.sub_apply, Finset.sum_apply] at h
  · have h := hz₀.hasOrderAtLeast_sub_sum (wt := fun _ : Unit => (0 : ℤ)) (c := (d : ℤ))
      (fun k hk _ b hb => hN k hk b (by simpa using hb)) () b (by simpa using hb)
    rwa [Pi.sub_apply, Finset.sum_apply] at h

end QuantisationTheory.BVBFV
