import Canon.Lemmas.Hecke.Bead.Coeff
import Canon.Lemmas.Hecke.Bead.Path
import Canon.Lemmas.QuantumSl2.BalancedInversion
import Mathlib.Analysis.Complex.Order
import Mathlib.LinearAlgebra.Lagrange

/-!
# Weights of bead configurations and balanced quantum integers

The weight of a configuration of beads on the residues modulo `l` is the product of the distances
between the points `exp (2 π i a / l)` of its beads. Lagrange interpolation evaluates two sums over
the moves of a configuration with `k` beads: the weights after all moves add up to `[k]` times the
weight, where `[k]` is the quantum integer `balancedInt` at `v = exp (π i / l)`, and with the
diagonal coefficients of a crossing they add up to `v ^ (k + 1)` times the weight.

## Main results

* `SharedLemmas.HeckeBead.sum_prod_div`: quantum integers over a field as an interpolation sum.
* `SharedLemmas.HeckeBead.sum_weight_move`, `SharedLemmas.HeckeBead.sum_weight_move_diag`: the two sums
  over the moves.
-/

open Finset Polynomial HeckeAlgebraB HeckeAlgebraB.Bead
open scoped ComplexOrder

namespace SharedLemmas.HeckeBead

section Interpolation

variable {F ι : Type*} [Field F] {v : Fˣ} {s : Finset ι} {x : ι → F}

/-- The product of the factors `v z - v⁻¹ x_j` is a polynomial in `z` whose degree is the number of
the factors. -/
theorem exists_eval_eq_prod (v : Fˣ) (s : Finset ι) (x : ι → F) :
    ∃ P : F[X], P.natDegree = s.card ∧ P.coeff s.card = v ^ s.card ∧
      ∀ z, P.eval z = ∏ j ∈ s, (v * z - ↑v⁻¹ * x j) := by
  have h := (Lagrange.nodal_monic (s := s) (v := fun j => (↑v⁻¹ : F) ^ 2 * x j)).coeff_natDegree
  rw [Lagrange.natDegree_nodal] at h
  refine ⟨C (v ^ s.card : F) * Lagrange.nodal s fun j => (↑v⁻¹ : F) ^ 2 * x j, ?_, ?_, fun z => ?_⟩
  · rw [natDegree_C_mul (pow_ne_zero _ v.ne_zero), Lagrange.natDegree_nodal]
  · rw [coeff_C_mul, h, mul_one]
  · rw [eval_mul, eval_C, Lagrange.eval_nodal, ← prod_const, ← prod_mul_distrib]
    exact prod_congr rfl fun j _ => by rw [mul_sub, sq, mul_assoc, Units.mul_inv_cancel_left]

variable [DecidableEq ι]

/-- An interpolation sum at distinct nodes, with a factor that singles out the node `b`. -/
theorem sum_prod_div_mul_div (hx : Set.InjOn x s) {b : ι} (hb : b ∈ s)
    (hxb : ∀ c ∈ s, v * x c - ↑v⁻¹ * x b ≠ 0) :
    ∑ c ∈ s, (∏ j ∈ s.erase c, (v * x c - ↑v⁻¹ * x j) / (x c - x j)) *
      ((v - ↑v⁻¹) * x c / (v * x c - ↑v⁻¹ * x b)) = v ^ (s.card - 1) := by
  obtain ⟨P, hdeg, hcoeff, hP⟩ := exists_eval_eq_prod v (s.erase b) x
  rw [← card_erase_of_mem hb, ← hcoeff, card_erase_of_mem hb, Lagrange.coeff_eq_sum hx
    (degree_le_natDegree.trans_lt (hdeg ▸ Nat.cast_lt.2 (card_erase_lt_of_mem hb)))]
  refine sum_congr rfl fun c hc => ?_
  rw [hP, prod_div_distrib, div_mul_div_comm, mul_comm _ (v * x c - _),
    ← mul_div_mul_left (∏ j ∈ s.erase b, _) _ (hxb c hc),
    mul_prod_erase s (fun j => v * x c - ↑v⁻¹ * x j) hb,
    ← mul_prod_erase s (fun j => v * x c - ↑v⁻¹ * x j) hc, ← sub_mul, mul_comm]

/-- **Quantum integers as interpolation sums**: for distinct non-zero numbers `x_c` the products of
the quotients `(v x_c - v⁻¹ x_j) / (x_c - x_j)` over `j ≠ c` add up to the quantum integer of
their number. -/
theorem sum_prod_div (hv : (v : F) ≠ ↑v⁻¹) (hx : Set.InjOn x s) (h0 : ∀ c ∈ s, x c ≠ 0) :
    ∑ c ∈ s, ∏ j ∈ s.erase c, (v * x c - ↑v⁻¹ * x j) / (x c - x j) = balancedInt v s.card := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [balancedInt]
  obtain ⟨P, hdegP, hcoeffP, hP⟩ := exists_eval_eq_prod v s x
  obtain ⟨N, hN⟩ : X ∣ P - C ((↑v⁻¹ : F) ^ s.card) * Lagrange.nodal s x := by
    rw [X_dvd_iff, coeff_zero_eq_eval_zero, eval_sub, hP, eval_mul, eval_C, Lagrange.eval_nodal,
      ← prod_const, ← prod_mul_distrib, sub_eq_zero]
    exact prod_congr rfl fun _ _ => by ring
  have hcoeff : N.coeff (s.card - 1) = v ^ s.card - ↑v⁻¹ ^ s.card := by
    have h := (Lagrange.nodal_monic (s := s) (v := x)).coeff_natDegree
    rw [Lagrange.natDegree_nodal] at h
    rw [← coeff_X_mul, ← hN, Nat.sub_add_cancel hs.card_pos, coeff_sub, hcoeffP, coeff_C_mul, h,
      mul_one]
  have hdeg : N.degree < s.card := (degree_lt_iff_coeff_zero _ _).2 fun m hm => by
    rw [← coeff_X_mul, ← hN]
    exact coeff_eq_zero_of_natDegree_lt ((natDegree_sub_le_of_le hdegP.le
      ((natDegree_C_mul_le _ _).trans Lagrange.natDegree_nodal.le)).trans_lt (by omega))
  apply mul_right_cancel₀ (sub_ne_zero.2 hv)
  rw [balancedInt_natCast_mul_sub, ← hcoeff, Lagrange.coeff_eq_sum hx hdeg, sum_mul]
  refine sum_congr rfl fun c hc => ?_
  have h := congrArg (eval (x c)) hN
  rw [eval_sub, eval_mul, Lagrange.eval_nodal_at_node hc, mul_zero, sub_zero, eval_mul, eval_X, hP,
    ← mul_prod_erase s _ hc, ← sub_mul, mul_comm _ (x c), mul_assoc] at h
  rw [← mul_left_cancel₀ (h0 c hc) h, prod_div_distrib, div_mul_eq_mul_div, mul_comm]

end Interpolation

variable {l k : ℕ}

/-- The square root `exp (π i / l)` of the parameter, as a unit. -/
noncomputable def halfUnit (l : ℕ) : ℂˣ := Units.mk0 (half l) half_ne_zero

/-- The differences `v ^ m - v ^ (-m)` for `v = exp (π i / l)` are sines. -/
theorem halfUnit_pow_sub (l m : ℕ) :
    (halfUnit l : ℂ) ^ m - ↑(halfUnit l)⁻¹ ^ m =
      2 * Complex.I * (Real.sin (Real.pi * m / l) : ℂ) := by
  have h : half l ^ m = Complex.exp ((Real.pi * m / l : ℝ) * Complex.I) := by
    rw [half, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  rw [Units.val_inv_eq_inv_val, halfUnit, Units.val_mk0, inv_pow, h, ← Complex.exp_neg, ← neg_mul,
    Complex.ofReal_sin, mul_right_comm, Complex.two_sin, mul_assoc, Complex.I_mul_I]
  ring

/-- The multiples of `π / l` up to `π` have nonnegative sines. -/
theorem sin_nonneg {m : ℕ} (hml : m ≤ l) : 0 ≤ Real.sin (Real.pi * m / l) := by
  refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
  rw [mul_div_assoc]
  exact mul_le_of_le_one_right Real.pi_pos.le
    (div_le_one_of_le₀ (by exact_mod_cast hml) l.cast_nonneg)

/-- The multiples of `π / l` strictly between `0` and `π` have positive sines. -/
theorem sin_pos {m : ℕ} (hm : 0 < m) (hml : m < l) : 0 < Real.sin (Real.pi * m / l) := by
  have hl : (0 : ℝ) < l := by exact_mod_cast hm.trans hml
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  rw [div_lt_iff₀ hl]
  exact mul_lt_mul_of_pos_left (by exact_mod_cast hml) Real.pi_pos

/-- The number `exp (π i / l)` is not its own inverse. -/
theorem halfUnit_ne_inv (hl : 2 ≤ l) : (halfUnit l : ℂ) ≠ ↑(halfUnit l)⁻¹ := by
  have h := halfUnit_pow_sub l 1
  rw [pow_one, pow_one] at h
  rw [← sub_ne_zero, h]
  exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.2 (sin_pos one_pos hl).ne')

/-- The quantum integers `[k]` at `exp (π i / l)` with `0 < k < l` are positive. -/
theorem balancedInt_pos (hk : 1 ≤ k) (hkl : k < l) : 0 < balancedInt (halfUnit l) k := by
  have h1 := halfUnit_pow_sub l 1
  have hs := sin_pos one_pos (hk.trans_lt hkl)
  have h := balancedInt_natCast_mul_sub (halfUnit l) k
  rw [pow_one, pow_one] at h1
  rw [halfUnit_pow_sub, h1, mul_left_comm] at h
  have hr := mul_left_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero) h
  rw [eq_div_of_mul_eq (Complex.ofReal_ne_zero.2 hs.ne') hr, ← Complex.ofReal_div]
  exact_mod_cast div_pos (sin_pos hk hkl) hs

variable [NeZero l]

/-- A phase is the square of a power of `exp (π i / l)`. -/
theorem phase_eq_pow_mul_pow (a : ZMod l) :
    phase a = (halfUnit l : ℂ) ^ a.val * halfUnit l ^ a.val := by
  rw [phase, ZMod.toCircle_apply, ← mul_pow, halfUnit, Units.val_mk0, half_mul_half, root_eq_exp,
    ← Complex.exp_nat_mul]
  congr 1
  ring

/-- The factor by which a move changes the distance of the bead at `c` to the bead at `j`. -/
theorem div_eq_norm_div_norm (c j : ZMod l) :
    (halfUnit l * phase c - ↑(halfUnit l)⁻¹ * phase j) / (phase c - phase j) =
      ((‖phase (c + 1) - phase j‖ / ‖phase c - phase j‖ : ℝ) : ℂ) := by
  set v := halfUnit l with hv
  set d := (c - j).val with hd
  have hdl : d < l := ZMod.val_lt _
  have hvd : (v : ℂ) ^ d * ↑v⁻¹ ^ d = 1 := by rw [← mul_pow, Units.mul_inv, one_pow]
  have hc : phase c = phase j * (v ^ d * v ^ d) := by
    rw [hd, ← phase_eq_pow_mul_pow, ← phase_add, add_sub_cancel]
  have e1 : v * phase c - ↑v⁻¹ * phase j =
      phase j * v ^ d * (v ^ (d + 1) - ↑v⁻¹ ^ (d + 1)) := by
    rw [hc]
    linear_combination (phase j * ↑v⁻¹) * hvd
  have e2 : phase c - phase j = phase j * v ^ d * (v ^ d - ↑v⁻¹ ^ d) := by
    rw [hc]
    linear_combination phase j * hvd
  have h0 : 0 ≤ (v * phase c - ↑v⁻¹ * phase j) / (phase c - phase j) := by
    rw [e1, e2, mul_div_mul_left _ _ (mul_ne_zero (phase_ne_zero j) (pow_ne_zero _ v.ne_zero)),
      halfUnit_pow_sub, halfUnit_pow_sub, mul_div_mul_left _ _
        (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
    exact_mod_cast div_nonneg (sin_nonneg hdl) (sin_nonneg hdl.le)
  have hn : v * phase c - ↑v⁻¹ * phase j = ↑v⁻¹ * (phase (c + 1) - phase j) := by
    have : root l = v * v := half_mul_half.symm
    rw [phase_add_one, this, mul_sub, mul_assoc, Units.inv_mul_cancel_left]
  have hv1 : ‖(↑v⁻¹ : ℂ)‖ = 1 := by
    rw [Units.val_inv_eq_inv_val, norm_inv, hv, halfUnit, Units.val_mk0, half, Complex.norm_exp]
    simp
  rw [Complex.eq_coe_norm_of_nonneg h0, norm_div, hn, norm_mul, hv1, one_mul]

/-- The weight of a configuration: the product of the distances between the phases of its beads,
each pair counted once. -/
noncomputable def weight (B : Finset (ZMod l)) : ℝ :=
  √(∏ x ∈ B, ∏ y ∈ B.erase x, ‖phase x - phase y‖)

/-- The weight is positive. -/
theorem weight_pos (B : Finset (ZMod l)) : 0 < weight B :=
  Real.sqrt_pos.2 <| prod_pos fun _ _ => prod_pos fun _ hy =>
    norm_pos_iff.2 (phase_sub_ne_zero (ne_of_mem_erase hy).symm)

/-- The weight after adding a bead. -/
theorem weight_insert {S : Finset (ZMod l)} {a : ZMod l} (ha : a ∉ S) :
    weight (insert a S) = weight S * ∏ y ∈ S, ‖phase a - phase y‖ := by
  have h : ∀ x ∈ S, ∏ y ∈ (insert a S).erase x, ‖phase x - phase y‖ =
      ‖phase a - phase x‖ * ∏ y ∈ S.erase x, ‖phase x - phase y‖ := fun x hx => by
    rw [erase_insert_of_ne fun e : a = x => ha (e ▸ hx),
      prod_insert fun h => ha (mem_of_mem_erase h), norm_sub_rev]
  have h0 : 0 ≤ ∏ y ∈ S, ‖phase a - phase y‖ := prod_nonneg fun _ _ => norm_nonneg _
  rw [weight, prod_insert ha, erase_insert ha, prod_congr rfl h, prod_mul_distrib, ← mul_assoc,
    Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self h0, weight, mul_comm]

variable {B : Finset (ZMod l)}

/-- The weight after a move. -/
theorem weight_move {c : ZMod l} (h : Movable B c) :
    (weight (move B c) : ℂ) = weight B * ∏ j ∈ B.erase c,
      (halfUnit l * phase c - ↑(halfUnit l)⁻¹ * phase j) / (phase c - phase j) := by
  have hS : c + 1 ∉ B.erase c := fun hm => h.2 (mem_of_mem_erase hm)
  have h0 : ∏ j ∈ B.erase c, ‖phase c - phase j‖ ≠ 0 := prod_ne_zero_iff.2 fun j hj =>
    norm_ne_zero_iff.2 (phase_sub_ne_zero (ne_of_mem_erase hj).symm)
  have hB := weight_insert (notMem_erase c B)
  rw [insert_erase h.1] at hB
  simp only [div_eq_norm_div_norm]
  rw [← Complex.ofReal_prod, ← Complex.ofReal_mul, hB, move, weight_insert hS, prod_div_distrib,
    mul_assoc, mul_div_cancel₀ _ h0]

/-- A sum over the moves is a sum over all beads: those that cannot move contribute nothing. -/
theorem sum_weight_move_mul (hl : 2 ≤ l) (B : Finset (ZMod l)) (F : ZMod l → ℂ) :
    ∑ c : {c // Movable B c}, (weight (move B c) : ℂ) * F c = weight B * ∑ c ∈ B,
      (∏ j ∈ B.erase c,
        (halfUnit l * phase c - ↑(halfUnit l)⁻¹ * phase j) / (phase c - phase j)) * F c := by
  have : Fact (1 < l) := ⟨hl⟩
  rw [← sum_subtype (B.filter (Movable B)) (fun c => by simp [Movable])
    (fun c => (weight (move B c) : ℂ) * F c), mul_sum, sum_filter]
  refine sum_congr rfl fun c hc => ?_
  split
  · next h => rw [weight_move h, mul_assoc]
  · next h =>
    have hc1 : c + 1 ∈ B.erase c := mem_erase.2 ⟨by simp, not_not.1 fun h' => h ⟨hc, h'⟩⟩
    rw [prod_eq_zero hc1, zero_mul, mul_zero]
    rw [div_eq_norm_div_norm, sub_self, norm_zero, zero_div, Complex.ofReal_zero]

/-- **The weights after all moves** add up to the weight times the quantum integer of the number of
beads. -/
theorem sum_weight_move (hl : 2 ≤ l) (B : Finset (ZMod l)) :
    ∑ c : {c // Movable B c}, (weight (move B c) : ℂ) =
      balancedInt (halfUnit l) B.card * weight B := by
  have h := sum_weight_move_mul hl B fun _ => 1
  simp only [mul_one] at h
  rw [h, sum_prod_div (halfUnit_ne_inv hl) phase_injective.injOn fun c _ => phase_ne_zero c,
    mul_comm]

/-- The weights after all moves, each multiplied by the diagonal coefficient of the crossing with
the move that put a bead on `a + 1`. -/
theorem sum_weight_move_diag (hl : 2 ≤ l) {a : ZMod l} (ha : a + 1 ∈ B) (ha' : a ∉ B) :
    ∑ c : {c // Movable B c}, (weight (move B c) : ℂ) * Bead.diag a c =
      halfUnit l ^ (B.card + 1) * weight B := by
  have hr : root l = halfUnit l * halfUnit l := half_mul_half.symm
  have hv := (halfUnit l).ne_zero
  have hsub : ∀ c : ZMod l, halfUnit l * phase c - ↑(halfUnit l)⁻¹ * phase (a + 1) =
      halfUnit l * (phase c - phase a) := fun c => by
    rw [phase_add_one, hr, mul_assoc, Units.inv_mul_cancel_left, mul_sub]
  have hne : ∀ c ∈ B, phase c - phase a ≠ 0 := fun c hc =>
    phase_sub_ne_zero fun e => ha' (e ▸ hc)
  have h := sum_prod_div_mul_div (v := halfUnit l) phase_injective.injOn ha fun c hc => by
    rw [hsub]
    exact mul_ne_zero hv (hne c hc)
  have hk : B.card + 1 = B.card - 1 + 2 := by have := card_pos.2 ⟨_, ha⟩; omega
  rw [sum_weight_move_mul hl, mul_comm, hk, pow_add, ← h, sum_mul _ _ ((halfUnit l : ℂ) ^ 2)]
  refine congrArg (· * (weight B : ℂ)) (sum_congr rfl fun c hc => ?_)
  rw [hsub, mul_assoc, Bead.diag, hr, Units.val_inv_eq_inv_val]
  have := hne c hc
  congr 1
  field_simp

end SharedLemmas.HeckeBead
