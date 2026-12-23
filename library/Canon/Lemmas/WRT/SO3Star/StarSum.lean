/-
Sums over the odd residues of the colours of the SO(3) theory on plumbing trees.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# The sum over colours of a star at a prime level

Let `r` be an odd prime and `ψ` a non-trivial character of `ZMod r`.  The colours of the SO(3)
theory are the odd residues `2 i + 1`, `i < (r - 1) / 2`, one of each pair `± x`, with dimension
`s x / s 1`, Hopf values `s (x y) / s 1` and twists `ψ ((x² - 1) / 2)`, `s x = ψ x - ψ (-x)`.

The sum over colours of a star of chains has a single term when one of the chains is `[a, b]` with
`a b = 1`: the centre then has the colour `± a`.

## Main definitions

* `WRT.SO3Star.chainSum`, `WRT.SO3Star.starSum`: the sums.

## Main results

* `WRT.SO3Star.norm_gaussSum`: a quadratic Gauss sum has absolute value `√r`.
* `WRT.SO3Star.norm_starSum`: the absolute value of the sum of a star with chains `[a, b]`,
  `a b = 1`, and single components.
-/

noncomputable section

open Finset

namespace WRT.SO3Star

variable {r : ℕ} (ψ : AddChar (ZMod r) ℂ)

/-- The residue `2 i + 1` of a colour. -/
def colour (r : ℕ) (i : Fin ((r - 1) / 2)) : ZMod r := (2 * (i : ℕ) + 1 : ℕ)

/-- The difference `ψ x - ψ (-x)`. -/
def charSine (x : ZMod r) : ℂ := ψ x - ψ (-x)

/-- The twist of the residue `x` to the power `c`. -/
def twist (c : ℤ) (x : ZMod r) : ℂ := ψ ((c : ZMod r) * 2⁻¹ * (x ^ 2 - 1))

/-- The sum over the colours of a chain with framings `cs` hanging from the colour `x`. -/
def chainSum : List ℤ → ZMod r → ℂ
  | [], x => charSine ψ x / charSine ψ 1
  | c :: cs, x => ∑ i, twist ψ c (colour r i) *
      (charSine ψ (x * colour r i) / charSine ψ 1) * chainSum cs (colour r i)

/-- The sum over the colours of a star with the chains `cs` and the centre framed `0`. -/
def starSum (cs : List (List ℤ)) : ℂ :=
  ∑ i, (charSine ψ (colour r i) / charSine ψ 1) ^ 2 *
    (cs.map fun c => chainSum ψ c (colour r i) / (charSine ψ (colour r i) / charSine ψ 1)).prod

section Map

variable (σ : ℂ →+* ℂ)

theorem map_charSine (x : ZMod r) :
    σ (charSine ψ x) = charSine (σ.toMonoidHom.compAddChar ψ) x := by
  simp [charSine]

theorem map_chainSum (cs : List ℤ) (x : ZMod r) :
    σ (chainSum ψ cs x) = chainSum (σ.toMonoidHom.compAddChar ψ) cs x := by
  induction cs generalizing x with
  | nil => simp [chainSum, map_charSine]
  | cons c cs ih => simp [chainSum, map_sum, map_charSine, ih, twist]

/-- The sum over colours commutes with ring maps. -/
theorem map_starSum (cs : List (List ℤ)) :
    σ (starSum ψ cs) = starSum (σ.toMonoidHom.compAddChar ψ) cs := by
  simp [starSum, map_sum, map_list_prod, List.map_map, map_charSine, map_chainSum,
    Function.comp_def]

end Map

theorem charSine_neg (x : ZMod r) : charSine ψ (-x) = -charSine ψ x := by
  simp [charSine]

variable [Fact r.Prime]

/-- The norm of a value of the character is one. -/
theorem norm_apply (x : ZMod r) : ‖ψ x‖ = 1 := by
  refine Complex.norm_eq_one_of_pow_eq_one (n := r) ?_ (NeZero.ne r)
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
    AddChar.map_zero_eq_one]

/-- The conjugate of a value is the value at the opposite residue. -/
theorem conj_apply (x : ZMod r) : starRingEnd ℂ (ψ x) = ψ (-x) := by
  rw [AddChar.map_neg_eq_inv, Complex.inv_def, Complex.normSq_eq_norm_sq, norm_apply]
  simp

/-- The quadratic Gauss sum of `ψ (α x²)`. -/
def gaussSum (α : ZMod r) : ℂ := ∑ x, ψ (α * x ^ 2)

variable {ψ} (hψ : ψ.IsPrimitive) (h2 : (2 : ZMod r) ≠ 0)

include hψ

/-- The sum of `ψ (a x)` is `r` at `a = 0` and `0` elsewhere. -/
theorem sum_apply_mul (a : ZMod r) :
    ∑ x, ψ (a * x) = if a = 0 then (r : ℂ) else 0 := by
  have h := AddChar.sum_mulShift a hψ
  rw [ZMod.card, Nat.cast_ite, Nat.cast_zero] at h
  rw [← h]
  simp [mul_comm]

include h2

/-- A quadratic Gauss sum has absolute value `√r`. -/
theorem norm_gaussSum {α : ZMod r} (hα : α ≠ 0) : ‖gaussSum ψ α‖ = Real.sqrt r := by
  have key : gaussSum ψ α * starRingEnd ℂ (gaussSum ψ α) = r := by
    rw [gaussSum, map_sum, sum_mul_sum, sum_comm]
    calc ∑ y, ∑ x, ψ (α * x ^ 2) * starRingEnd ℂ (ψ (α * y ^ 2))
        = ∑ y, ∑ t, ψ (α * t ^ 2) * ψ (2 * α * t * y) := by
          refine sum_congr rfl fun y _ => ?_
          rw [← Equiv.sum_comp (Equiv.addRight y)]
          refine sum_congr rfl fun t _ => ?_
          rw [conj_apply, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, Equiv.coe_addRight]
          ring_nf
      _ = ∑ t, ψ (α * t ^ 2) * if t = 0 then (r : ℂ) else 0 := by
          rw [sum_comm]
          refine sum_congr rfl fun t _ => ?_
          rw [← mul_sum, sum_apply_mul hψ]
          simp [h2, hα]
      _ = r := by simp
  have h : ‖gaussSum ψ α‖ ^ 2 = r := by
    rw [← Complex.normSq_eq_norm_sq]
    exact_mod_cast (Complex.mul_conj _).symm.trans key
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

omit hψ in
/-- Completing the square. -/
theorem sum_apply_quadratic {α : ZMod r} (hα : α ≠ 0) (β : ZMod r) :
    ∑ x, ψ (α * x ^ 2 + β * x) = ψ (-(β ^ 2) / (4 * α)) * gaussSum ψ α := by
  rw [gaussSum, mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight (β / (2 * α))) _ _ fun x => ?_
  rw [← AddChar.map_add_eq_mul, Equiv.coe_addRight]
  congr 1
  have h4 : (4 : ZMod r) ≠ 0 := by
    rw [show (4 : ZMod r) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  field_simp
  ring

omit hψ in
/-- An even function vanishing at `0` sums over the residues to twice its sum over colours. -/
theorem sum_eq_two_mul {f : ZMod r → ℂ} (h0 : f 0 = 0) (hf : ∀ x, f (-x) = f x) :
    ∑ x, f x = 2 * ∑ i, f (colour r i) := by
  have hr : Odd r := (Fact.out : r.Prime).odd_of_ne_two fun h => by subst h; exact h2 rfl
  obtain ⟨m, rfl⟩ := hr
  have hm : (2 * m + 1 - 1) / 2 = m := by omega
  have hcast : ∀ j : ℕ, f ((2 * m + 1 - j : ℕ) : ZMod (2 * m + 1)) =
      f (j : ZMod (2 * m + 1)) ∨ 2 * m + 1 < j := fun j => by
    rcases le_or_gt j (2 * m + 1) with h | h
    · left
      rw [Nat.cast_sub h, ZMod.natCast_self, zero_sub, hf]
    · exact Or.inr h
  have e1 : ∑ x, f x = ∑ j ∈ range (2 * m + 1), f (j : ZMod (2 * m + 1)) := by
    refine (sum_nbij' (fun j : ℕ => (j : ZMod (2 * m + 1))) ZMod.val (fun _ _ => mem_univ _)
      (fun x _ => mem_range.2 (ZMod.val_lt x)) (fun j hj => ZMod.val_cast_of_lt (mem_range.1 hj))
      (fun x _ => ZMod.natCast_zmod_val x) fun _ _ => rfl).symm
  have e2 : ∀ n, ∑ j ∈ range (2 * n), f ((j + 1 : ℕ) : ZMod (2 * m + 1)) =
      ∑ i ∈ range n, (f ((2 * i + 1 : ℕ) : ZMod (2 * m + 1)) +
        f ((2 * i + 2 : ℕ) : ZMod (2 * m + 1))) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ]
      simp [add_assoc]
  have e3 : ∑ i ∈ range m, f ((2 * i + 2 : ℕ) : ZMod (2 * m + 1)) =
      ∑ i ∈ range m, f ((2 * i + 1 : ℕ) : ZMod (2 * m + 1)) := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.1 hi
    rcases hcast (2 * i + 1) with h | h
    · rw [← h]
      congr 2
      omega
    · omega
  rw [e1, sum_range_succ', Nat.cast_zero, h0, add_zero, e2, sum_add_distrib, e3, ← two_mul]
  simp only [colour]
  rw [Fin.sum_univ_eq_sum_range (fun i => f ((2 * i + 1 : ℕ) : ZMod (2 * m + 1))), hm]

omit hψ in
/-- A pair `± a` meets the colours once. -/
theorem existsUnique_colour {a : ZMod r} (ha : a ≠ 0) :
    ∃! i, colour r i = a ∨ colour r i = -a := by
  have h := sum_eq_two_mul (r := r) h2 (f := fun x => if x = a ∨ x = -a then (1 : ℂ) else 0)
    (by simp [eq_comm, ha]) fun x => by simp [neg_eq_iff_eq_neg, or_comm]
  have hne : a ≠ -a := fun h => ha <| by
    have : (2 : ZMod r) * a = 0 := by linear_combination h
    exact (mul_eq_zero.1 this).resolve_left h2
  simp only [sum_boole] at h
  rw [show (univ : Finset (ZMod r)).filter (fun x => x = a ∨ x = -a) = {a, -a} by
    ext; simp, card_pair hne] at h
  have h1 : (univ.filter fun i => colour r i = a ∨ colour r i = -a).card = 1 := by
    norm_cast at h
    omega
  obtain ⟨i, hi⟩ := card_eq_one.1 h1
  simp only [Finset.ext_iff, mem_filter, mem_univ, true_and, mem_singleton] at hi
  exact ⟨i, (hi i).2 rfl, fun j hj => (hi j).1 hj⟩

omit hψ in
/-- **A single component hanging from the colour `x`.** -/
theorem chainSum_singleton {c : ℤ} (hc : (c : ZMod r) ≠ 0) (x : ZMod r) :
    chainSum ψ [c] x = -(ψ (-((c : ZMod r) * 2⁻¹)) * gaussSum ψ ((c : ZMod r) * 2⁻¹)) *
      ψ (-(x ^ 2 + 1) / (2 * (c : ZMod r))) *
        (charSine ψ (x * (c : ZMod r)⁻¹) / charSine ψ 1 ^ 2) := by
  set α : ZMod r := (c : ZMod r) * 2⁻¹ with hαdef
  have hα : α ≠ 0 := mul_ne_zero hc (inv_ne_zero h2)
  have hc' : (c : ZMod r) = 2 * α := by rw [hαdef]; field_simp
  let f : ZMod r → ℂ := fun y => ψ (α * y ^ 2) * (charSine ψ (x * y) * charSine ψ y)
  have hf := sum_eq_two_mul (r := r) h2 (f := f) (by simp [f, charSine]) fun y => by
    simp [f, charSine_neg]
  have hexp : ∀ y, f y = ψ (α * y ^ 2 + (x + 1) * y) + ψ (α * y ^ 2 + -(x + 1) * y) -
      ψ (α * y ^ 2 + (x - 1) * y) - ψ (α * y ^ 2 + -(x - 1) * y) := fun y => by
    simp only [f, charSine, mul_sub, sub_mul, ← AddChar.map_add_eq_mul]
    ring_nf
  have hl : ∑ y, f y = 2 * gaussSum ψ α *
      (ψ (-(x + 1) ^ 2 / (4 * α)) - ψ (-(x - 1) ^ 2 / (4 * α))) := by
    simp only [hexp, sum_sub_distrib, sum_add_distrib, sum_apply_quadratic h2 hα, neg_sq]
    ring
  rw [hl] at hf
  have hF : ∑ i, twist ψ c (colour r i) * (charSine ψ (x * colour r i) / charSine ψ 1) *
      (charSine ψ (colour r i) / charSine ψ 1) =
        ψ (-α) / charSine ψ 1 ^ 2 * ∑ i, f (colour r i) := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [twist, ← hαdef, mul_sub, mul_one, sub_eq_add_neg, AddChar.map_add_eq_mul]
    ring
  simp only [chainSum, hF]
  have h4 : (4 : ZMod r) ≠ 0 := by
    rw [show (4 : ZMod r) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  have e1 : ψ (-(x + 1) ^ 2 / (4 * α)) - ψ (-(x - 1) ^ 2 / (4 * α)) =
      -(ψ (-(x ^ 2 + 1) / (2 * (c : ZMod r))) * charSine ψ (x * (c : ZMod r)⁻¹)) := by
    rw [charSine, mul_sub, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, neg_sub, hc']
    congr 2 <;> · field_simp; ring
  linear_combination (-(ψ (-α)) / (2 * charSine ψ 1 ^ 2)) * hf +
    (ψ (-α) * gaussSum ψ α / charSine ψ 1 ^ 2) * e1

/-- The absolute value at a single component. -/
theorem norm_chainSum_singleton {c : ℤ} (hc : (c : ZMod r) ≠ 0) (x : ZMod r) :
    ‖chainSum ψ [c] x‖ =
      Real.sqrt r * (‖charSine ψ (x * (c : ZMod r)⁻¹)‖ / ‖charSine ψ 1‖ ^ 2) := by
  rw [chainSum_singleton h2 hc]
  simp [norm_gaussSum hψ h2, hc, h2]

/-- **A chain `[a, b]` with `a b = 1`** sees the colours `± a` alone. -/
theorem norm_chainSum_pair {a b : ℤ} (hab : (a : ZMod r) * b = 1) (x : ZMod r) :
    ‖chainSum ψ [a, b] x‖ = if x = a ∨ x = -(a : ZMod r) then
      Real.sqrt r * r / ‖charSine ψ 1‖ ^ 3 else 0 := by
  have hb : (b : ZMod r) ≠ 0 := right_ne_zero_of_mul_eq_one hab
  have ha : (a : ZMod r) ≠ 0 := left_ne_zero_of_mul_eq_one hab
  have hinv : ((b : ZMod r))⁻¹ = a := inv_eq_of_mul_eq_one_left hab
  let g : ZMod r → ℂ := fun y => charSine ψ (x * y) * charSine ψ (y * a)
  set K : ℂ := -(ψ (-((b : ZMod r) * 2⁻¹)) * gaussSum ψ ((b : ZMod r) * 2⁻¹)) *
    ψ (-((a : ZMod r) * 2⁻¹)) * ψ (-1 / (2 * (b : ZMod r))) with hK
  have hsum : chainSum ψ [a, b] x = K / charSine ψ 1 ^ 3 * ∑ i, g (colour r i) := by
    rw [chainSum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have hphase : twist ψ a (colour r i) * ψ (-(colour r i ^ 2 + 1) / (2 * (b : ZMod r))) =
        ψ (-((a : ZMod r) * 2⁻¹)) * ψ (-1 / (2 * (b : ZMod r))) := by
      rw [twist, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1
      rw [← hinv]
      field_simp
      ring
    rw [chainSum_singleton h2 hb, hinv]
    calc _ = -(ψ (-((b : ZMod r) * 2⁻¹)) * gaussSum ψ ((b : ZMod r) * 2⁻¹)) *
          (twist ψ a (colour r i) * ψ (-(colour r i ^ 2 + 1) / (2 * (b : ZMod r)))) *
          (charSine ψ (x * colour r i) * charSine ψ (colour r i * a)) / charSine ψ 1 ^ 3 := by
          ring
      _ = _ := by rw [hphase]; ring
  have hg := sum_eq_two_mul (r := r) h2 (f := g) (by simp [g, charSine]) fun y => by
    simp [g, charSine_neg]
  have hexp : ∀ y, g y = ψ ((x + a) * y) + ψ (-(x + a) * y) -
      ψ ((x - a) * y) - ψ (-(x - a) * y) := fun y => by
    simp only [g, charSine, mul_sub, sub_mul, ← AddChar.map_add_eq_mul]
    ring_nf
  have hl : ∑ y, g y =
      2 * ((if x = -(a : ZMod r) then (r : ℂ) else 0) - if x = a then (r : ℂ) else 0) := by
    simp only [hexp, sum_sub_distrib, sum_add_distrib, sum_apply_mul hψ, neg_eq_zero,
      sub_eq_zero, add_eq_zero_iff_eq_neg]
    ring
  rw [hl] at hg
  have hne : (a : ZMod r) ≠ -a := fun h => ha <| by
    have : (2 : ZMod r) * a = 0 := by linear_combination h
    exact (mul_eq_zero.1 this).resolve_left h2
  have hKn : ‖K‖ = Real.sqrt r := by simp [hK, norm_gaussSum hψ h2, hb, h2]
  have hG : ‖∑ i, g (colour r i)‖ = if x = a ∨ x = -(a : ZMod r) then (r : ℝ) else 0 := by
    rw [← mul_left_cancel₀ two_ne_zero hg]
    by_cases h1 : x = a
    · simp [h1, hne]
    · by_cases h3 : x = -(a : ZMod r)
      · simp [h3, hne.symm]
      · simp [h1, h3]
  rw [hsum, norm_mul, norm_div, norm_pow, hKn, hG]
  split_ifs <;> ring

/-- **The sum of a star with `i ≥ 1` chains `[a, b]`, `a b = 1`, and `n` components framed `j`.** -/
theorem norm_starSum {a b j : ℤ} (hab : (a : ZMod r) * b = 1) (hj : (j : ZMod r) ≠ 0) (i n : ℕ) :
    ‖starSum ψ (List.replicate (i + 1) [a, b] ++ List.replicate n [j])‖ =
      (‖charSine ψ a‖ / ‖charSine ψ 1‖) ^ 2 *
        (Real.sqrt r * r / ‖charSine ψ 1‖ ^ 3 / (‖charSine ψ a‖ / ‖charSine ψ 1‖)) ^ (i + 1) *
        (Real.sqrt r * (‖charSine ψ ((a : ZMod r) * (j : ZMod r)⁻¹)‖ / ‖charSine ψ 1‖ ^ 2) /
          (‖charSine ψ a‖ / ‖charSine ψ 1‖)) ^ n := by
  obtain ⟨i₀, hi₀, huniq⟩ := existsUnique_colour h2 (left_ne_zero_of_mul_eq_one hab)
  have hs : ∀ y : ZMod r, y = a ∨ y = -(a : ZMod r) → ∀ z,
      ‖charSine ψ (y * z)‖ = ‖charSine ψ ((a : ZMod r) * z)‖ := by
    rintro y (rfl | rfl) z
    · rfl
    · rw [neg_mul, charSine_neg, norm_neg]
  have hs' := hs _ hi₀ 1
  rw [mul_one, mul_one] at hs'
  have h0 : ∀ k, k ≠ i₀ → chainSum ψ [a, b] (colour r k) = 0 := fun k hk => by
    rw [← norm_eq_zero, norm_chainSum_pair hψ h2 hab, if_neg fun h => hk (huniq k h)]
  rw [starSum, sum_eq_single i₀ (fun k _ hk => by simp [h0 k hk]) (by simp), norm_mul, norm_pow]
  simp only [List.map_append, List.map_replicate, List.prod_append, List.prod_replicate, norm_mul,
    norm_pow, norm_div, norm_chainSum_pair hψ h2 hab, norm_chainSum_singleton hψ h2 hj,
    if_pos hi₀, hs', hs _ hi₀]
  ring

end WRT.SO3Star
