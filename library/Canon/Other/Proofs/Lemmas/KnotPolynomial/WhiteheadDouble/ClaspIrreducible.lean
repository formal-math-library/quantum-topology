import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.IrreducibleBraiding
import Canon.Other.Proofs.Lemmas.KnotPolynomial.WhiteheadDouble.ClaspCommute

/-!
# The clasp on the irreducible modules

On an irreducible module of dimension `N` the turns pair a basis vector with the opposite one. A
clasp is a scalar on each summand of the tensor square, and that scalar is read at one component
of the highest weight vector, where one of the two crossings is diagonal.

## Main definitions

* `Canon.WhiteheadDouble.claspCoeff`: the scalar on the summand of highest weight `2 * c`, without
  its framing factor.

## Main results

* `Canon.WhiteheadDouble.claspTrace_irreducible_sub`
-/

noncomputable section

open Matrix Finset

namespace Canon.WhiteheadDouble

open QHolonomicity QHolonomicity.WeightModule

variable {K : Type*} [Field K] (A : Kˣ)

/-- The scalar of a clasp on the summand of highest weight `2 * c` of the tensor square of the
irreducible module of dimension `N`, without its framing factor. -/
def claspCoeff (N c : ℕ) : K :=
  ((A ^ ((c : ℤ) * (c + 1) - 2 * N * c - 2 * ((N : ℤ) - 1)) : Kˣ) : K) *
    ((A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) ^ c *
    ∑ i ∈ range (N - c), ((A ^ (-4 * (N : ℤ) * i) : Kˣ) : K) *
      (qFactorial (quantumUnit A) (c + i) * qFactorial (quantumUnit A) (N - 1 - i) /
        (qFactorial (quantumUnit A) c * qFactorial (quantumUnit A) i *
          qFactorial (quantumUnit A) (N - 1 - c - i)))

variable {N : ℕ}

/-- The value of a turn above on the basis vector `j` and the opposite one. -/
def turnWeight (j : Fin N) : Kˣ :=
  (-1) ^ (j : ℕ) * A ^ (-2 * ((j : ℕ) : ℤ) * ((N : ℤ) - (j : ℕ)))

/-- A turn above on an irreducible module. -/
def irreducibleAbove (N : ℕ) : Matrix (Fin N) (Fin N) K :=
  of fun p q => if q = p.rev then (turnWeight A p : K) else 0

/-- A turn below on an irreducible module. -/
def irreducibleBelow (N : ℕ) : Matrix (Fin N) (Fin N) K :=
  of fun p q => if q = p.rev then (((turnWeight A q)⁻¹ : Kˣ) : K) else 0

/-- An operator between the two turns, entry by entry. -/
theorem turn_irreducible_apply (X : Matrix (Fin N) (Fin N) K) (p r : Fin N) :
    (irreducibleAbove A N * Xᵀ * irreducibleBelow A N) p r =
      turnWeight A p * X r.rev p.rev * (((turnWeight A r)⁻¹ : Kˣ) : K) := by
  rw [Matrix.mul_apply, sum_eq_single r.rev (fun z _ hz => ?_) (by simp), Matrix.mul_apply,
    sum_eq_single p.rev (fun z _ hz => ?_) (by simp)]
  · simp [irreducibleAbove, irreducibleBelow]
  · simp [irreducibleAbove, hz]
  · have : r ≠ z.rev := fun h => hz (by rw [h, Fin.rev_rev])
    simp [irreducibleBelow, this]

/-- Opposite values of a turn differ by the pivot. -/
theorem turnWeight_eq_rev (p : Fin N) :
    turnWeight A p = turnWeight A p.rev * (-A ^ 2) ^ (irreducible A N).wt p := by
  have hp := p.isLt
  simp only [turnWeight, irreducible, Fin.val_rev, ← zpow_natCast (-1 : Kˣ)]
  rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one,
    show -A ^ 2 = (-1 : Kˣ) * A ^ 2 from (neg_one_mul _).symm, mul_zpow,
    ← zpow_natCast A 2, ← zpow_mul, mul_mul_mul_comm, ← zpow_add, ← zpow_add]
  have hsign : (-1 : Kˣ) ^ ((p : ℕ) : ℤ) = (-1) ^
      ((N : ℤ) - ((p : ℕ) + 1) + ((N : ℤ) - 1 - 2 * (p : ℕ))) := by
    rw [show (N : ℤ) - ((p : ℕ) + 1) + ((N : ℤ) - 1 - 2 * (p : ℕ)) =
      (p : ℕ) + 2 * ((N : ℤ) - 1 - 2 * (p : ℕ)) by ring, zpow_add, zpow_mul]
    simp
  rw [hsign]
  congr 2
  push_cast
  ring

/-- Neighbouring values of a turn. -/
theorem turnWeight_succ (p r : Fin N) (h : (r : ℕ) = p + 1) :
    turnWeight A p = -(A ^ (2 * (irreducible A N).wt p)) * turnWeight A r := by
  simp only [turnWeight, irreducible, h, pow_succ, Nat.cast_succ]
  rw [show -2 * ((p : ℕ) : ℤ) * ((N : ℤ) - (p : ℕ)) = 2 * ((N : ℤ) - 1 - 2 * (p : ℕ)) +
    -2 * ((p : ℕ) + 1) * ((N : ℤ) - ((p : ℕ) + 1)) by ring, zpow_add]
  refine Units.ext ?_
  push_cast
  ring

/-- The turns on an irreducible module form a turn pair. -/
theorem isTurnPair_irreducible :
    IsTurnPair A (irreducible A N) (irreducibleAbove A N) (irreducibleBelow A N) where
  wt_above p q h := by
    obtain rfl : q = p.rev := by_contra fun hq => h (by simp [irreducibleAbove, hq])
    simp only [irreducible, Fin.val_rev]
    omega
  wt_below p q h := by
    obtain rfl : q = p.rev := by_contra fun hq => h (by simp [irreducibleBelow, hq])
    simp only [irreducible, Fin.val_rev]
    omega
  mul_eq_one := by
    ext p r
    rw [Matrix.mul_apply, sum_eq_single p.rev (fun z _ hz => by simp [irreducibleAbove, hz])
      (by simp)]
    by_cases h : p = r
    · subst h
      simp [irreducibleAbove, irreducibleBelow]
    · simp [irreducibleBelow, Matrix.one_apply_ne h, Ne.symm h]
  below_swap p q := by
    by_cases h : q = p.rev
    · subst h
      simp only [irreducibleBelow, of_apply, Fin.rev_rev, if_true]
      rw [← Units.val_mul, turnWeight_eq_rev A p, mul_inv, inv_mul_cancel_right]
    · have : p ≠ q.rev := fun h' => h (by rw [h', Fin.rev_rev])
      simp [irreducibleBelow, h, this]
  raise_turn := by
    ext p r
    rw [turn_irreducible_apply, Matrix.neg_apply, weightPow, diagonal_mul]
    by_cases h : (p : ℕ) + 1 = r
    · rw [turnWeight_succ A p r h.symm]
      have h' : ((r.rev : Fin N) : ℕ) + 1 = p.rev := by simp only [Fin.val_rev]; omega
      simp only [irreducible, of_apply, if_pos h, if_pos h']
      rw [show ((p.rev : Fin N) : ℕ) = N - r by simp only [Fin.val_rev]; omega,
        show N - (N - (r : ℕ)) = r by omega]
      simp only [Units.val_mul, Units.val_neg, Units.val_inv_eq_inv_val]
      field_simp
    · have h' : ¬((r.rev : Fin N) : ℕ) + 1 = p.rev := by simp only [Fin.val_rev]; omega
      simp only [irreducible, of_apply, if_neg h, if_neg h']
      simp
  lower_turn := by
    ext p r
    rw [turn_irreducible_apply, Matrix.neg_apply, weightPow, mul_diagonal]
    by_cases h : (p : ℕ) = r + 1
    · have h' : ((r.rev : Fin N) : ℕ) = p.rev + 1 := by simp only [Fin.val_rev]; omega
      rw [turnWeight_succ A r p h,
        show -2 * (irreducible A N).wt r = -(2 * (irreducible A N).wt r) from neg_mul _ _, zpow_neg]
      simp only [irreducible, of_apply, if_pos h, if_pos h']
      simp only [Units.val_mul, Units.val_neg, Units.val_inv_eq_inv_val, _root_.mul_inv_rev]
      field_simp
    · have h' : ¬((r.rev : Fin N) : ℕ) = p.rev + 1 := by simp only [Fin.val_rev]; omega
      simp only [irreducible, of_apply, if_neg h, if_neg h']
      simp

/-- High powers of the raising operator of an irreducible module vanish. -/
theorem irreducible_raise_pow_eq_zero {A : Kˣ} (hA : ∀ k : ℤ, A ^ k = 1 → k = 0) {k : ℕ}
    (hk : N ≤ k) : (irreducible A N).raise ^ k = 0 := by
  ext i j
  rw [irreducible_raise_pow hA, if_neg (by omega)]
  rfl

variable {A}

/-- The component `(i, d - i)` of the highest weight vector of weight `2 * (N - 1 - d)`. -/
def highestComponent (A : Kˣ) (d : ℕ) (x : Fin N × Fin N) : K :=
  if (x.1 : ℕ) + x.2 = d then (turnWeight A x.1 : K) *
    (qFactorial (quantumUnit A) d * qFactorial (quantumUnit A) (N - 1 - d + x.1) *
        qFactorial (quantumUnit A) (N - 1 - x.1)) /
      (qFactorial (quantumUnit A) x.2 * qFactorial (quantumUnit A) (N - 1 - d) *
        qFactorial (quantumUnit A) x.1 * qFactorial (quantumUnit A) (N - 1))
  else 0

variable (hA : ∀ k : ℤ, A ^ k = 1 → k = 0)

/-- The raising operator of the tensor square, on a vector, component by component. -/
theorem tensor_raise_mulVec_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (M : WeightModule K ι)
    (h : ι × ι → K) (x : ι × ι) :
    ((M.tensor A M).raise *ᵥ h) x = ∑ y, M.raise x.1 y * h (y, x.2) +
      ((A ^ (-2 * M.wt x.1) : Kˣ) : K) * ∑ y, M.raise x.2 y * h (x.1, y) := by
  simp [tensor, weightPow, mulVec, dotProduct, Fintype.sum_prod_type, add_mul, diagonal_apply,
    one_apply, sum_add_distrib, mul_sum, mul_assoc]

/-- A vector killed by the raising operator is given along a weight by the recursion. -/
theorem highest_recursion {c : ℕ} {h : Fin N × Fin N → K}
    (hh : h ∈ ((irreducible A N).tensor A (irreducible A N)).highest (2 * (c : ℤ)))
    (x₁ x₂ : Fin N) (hx₁ : (x₁ : ℕ) + 1 < N) (hx₂ : (x₂ : ℕ) + 1 < N) :
    qNat (A ^ 2) (x₁ + 1) * qNat (A ^ 2) (N - (x₁ + 1)) * h (⟨x₁ + 1, hx₁⟩, x₂) +
      ((A ^ (-2 * (irreducible A N).wt x₁) : Kˣ) : K) *
        (qNat (A ^ 2) (x₂ + 1) * qNat (A ^ 2) (N - (x₂ + 1)) * h (x₁, ⟨x₂ + 1, hx₂⟩)) = 0 := by
  have h0 := congrFun ((mem_highest _).1 hh).2 (x₁, x₂)
  rw [tensor_raise_mulVec_apply] at h0
  rw [sum_eq_single ⟨x₁ + 1, hx₁⟩, sum_eq_single ⟨x₂ + 1, hx₂⟩] at h0
  · simpa [irreducible, mul_assoc] using h0
  all_goals first
    | (intro y _ hy; have hy' := Fin.val_ne_of_ne hy; simp only [irreducible, of_apply];
       rw [if_neg (fun e => hy' (by simp only; omega)), zero_mul])
    | simp

include hA

/-- Quantum integers of positive numbers do not vanish. -/
theorem qNat_quantumUnit_succ_ne_zero (n : ℕ) : qNat (A ^ 2) (n + 1) ≠ (0 : K) := by
  have h := qFactorial_quantumUnit_ne_zero hA (n + 1)
  rw [qFactorial_succ] at h
  exact right_ne_zero_of_mul h

/-- The explicit vector is a highest weight vector. -/
theorem highestComponent_mem_highest {c : ℕ} (hc : c < N) :
    highestComponent A (N - 1 - c) ∈
      ((irreducible A N).tensor A (irreducible A N)).highest (2 * (c : ℤ)) := by
  refine (mem_highest _).2 ⟨fun x hx => if_neg fun h => hx ?_, funext fun x => ?_⟩
  · simp only [tensor, irreducible]
    omega
  obtain ⟨x₁, x₂⟩ := x
  rw [tensor_raise_mulVec_apply, Pi.zero_apply]
  by_cases hs : (x₁ : ℕ) + x₂ + 1 = N - 1 - c
  swap
  · rw [sum_eq_zero, sum_eq_zero, mul_zero, add_zero] <;> intro y _ <;>
      simp only [irreducible, of_apply, highestComponent] <;> split_ifs <;>
      first | omega | simp
  rw [sum_eq_single ⟨x₁ + 1, by omega⟩, sum_eq_single ⟨x₂ + 1, by omega⟩]
  · have hb : N - 1 - (N - 1 - c) = c := by omega
    have hn2 : N - (↑x₂ + 1) = c + x₁ + 1 := by omega
    have hw := turnWeight_succ A x₁ ⟨x₁ + 1, by omega⟩ rfl
    have e1 : c + ((x₁ : ℕ) + 1) = c + x₁ + 1 := by ring
    have e2 : N - 1 - (x₁ : ℕ) = (N - 1 - (x₁ + 1)) + 1 := by omega
    have e3 : N - ((x₁ : ℕ) + 1) = (N - 1 - (x₁ + 1)) + 1 := by omega
    simp only [highestComponent, irreducible, of_apply, hb, hn2, e1, if_pos,
      show ((x₁ : ℕ) + 1 + x₂ = N - 1 - c) by omega,
      show ((x₁ : ℕ) + (x₂ + 1) = N - 1 - c) by omega] at hw ⊢
    rw [hw, e3, e2]
    simp only [qFactorial_succ]
    simp only [Units.val_mul, Units.val_neg, neg_mul, zpow_neg, Units.val_inv_eq_inv_val,
      quantumUnit]
    have := qNat_quantumUnit_succ_ne_zero hA x₁
    have := qNat_quantumUnit_succ_ne_zero hA x₂
    have := qFactorial_quantumUnit_ne_zero hA x₁
    have := qFactorial_quantumUnit_ne_zero hA x₂
    have := qFactorial_quantumUnit_ne_zero hA c
    have := qFactorial_quantumUnit_ne_zero hA (N - 1)
    field_simp
    ring
  all_goals first
    | (intro y _ hy; have hy' := Fin.val_ne_of_ne hy; simp only [irreducible, of_apply];
       rw [if_neg (fun e => hy' (by simp only; omega)), zero_mul])
    | simp

/-- The leading component of the explicit vector is one. -/
theorem highestComponent_lead {d : ℕ} (hd : d < N) :
    highestComponent A d ((⟨0, by omega⟩, ⟨d, hd⟩) : Fin N × Fin N) = 1 := by
  have := qFactorial_quantumUnit_ne_zero hA d
  have := qFactorial_quantumUnit_ne_zero hA (N - 1 - d)
  have := qFactorial_quantumUnit_ne_zero hA (N - 1)
  simp only [highestComponent, turnWeight, zero_add, if_true, pow_zero, Nat.cast_zero, mul_zero,
    zero_mul, zpow_zero, mul_one, Units.val_one, one_mul, add_zero, tsub_zero]
  rw [show qFactorial (quantumUnit A) 0 = (1 : K) by simp [qFactorial]]
  field_simp

/-- A highest weight vector of weight `2 * c` is determined by its first component. -/
theorem eq_smul_highestComponent {c : ℕ} (hc : c < N) {h : Fin N × Fin N → K}
    (hh : h ∈ ((irreducible A N).tensor A (irreducible A N)).highest (2 * (c : ℤ))) :
    h = h (⟨0, by omega⟩, ⟨N - 1 - c, by omega⟩) • highestComponent A (N - 1 - c) := by
  set g := h - h (⟨0, by omega⟩, ⟨N - 1 - c, by omega⟩) • highestComponent A (N - 1 - c)
  suffices g = 0 from sub_eq_zero.1 this
  have hg : g ∈ ((irreducible A N).tensor A (irreducible A N)).highest (2 * (c : ℤ)) :=
    Submodule.sub_mem _ hh (Submodule.smul_mem _ _ (highestComponent_mem_highest hA hc))
  have hwt : ∀ x : Fin N × Fin N, (x.1 : ℕ) + x.2 ≠ N - 1 - c → g x = 0 := fun x hx =>
    ((mem_highest _).1 hg).1 x (by simp only [tensor, irreducible]; omega)
  suffices ∀ j (hj : j ≤ N - 1 - c),
      g (⟨j, by omega⟩, ⟨N - 1 - c - j, by omega⟩) = 0 by
    funext x
    by_cases hx : (x.1 : ℕ) + x.2 = N - 1 - c
    · rw [show x = (⟨x.1, x.1.2⟩, ⟨N - 1 - c - x.1, by omega⟩) from
        Prod.ext rfl (Fin.ext (by simp only; omega))]
      exact this x.1 (by omega)
    · exact hwt x hx
  intro j
  induction j with
  | zero =>
    intro _
    simp [g, highestComponent_lead hA (show N - 1 - c < N by omega)]
  | succ j ih =>
    intro hj
    have e := highest_recursion hg ⟨j, by omega⟩ ⟨N - 1 - c - (j + 1), by omega⟩
      (by simp only; omega) (by simp only; omega)
    have e' : (⟨N - 1 - c - (j + 1) + 1, by omega⟩ : Fin N) = ⟨N - 1 - c - j, by omega⟩ :=
      Fin.ext (by simp only; omega)
    rw [e', ih (by omega), mul_zero, mul_zero, add_zero] at e
    refine (mul_eq_zero.1 e).resolve_left (mul_ne_zero (qNat_quantumUnit_succ_ne_zero hA _) ?_)
    rw [show N - (j + 1) = (N - (j + 2)) + 1 by omega]
    exact qNat_quantumUnit_succ_ne_zero hA _

/-- The row of a clasp at the leading component of a weight. -/
theorem claspMatrix_lead {c : ℕ} (hc : c < N) (j : Fin N) (e : Fin N)
    (he : (j : ℕ) + e = N - 1 - c) :
    claspMatrix A true (irreducible A N) (irreducibleAbove A N) (irreducibleBelow A N)
        (⟨0, by omega⟩, ⟨N - 1 - c, by omega⟩) (j, e) =
      (((turnWeight A j.rev)⁻¹ * A ^ (((N : ℤ) - 1) * ((N : ℤ) - 1 - 2 * (j : ℕ))) *
        A ^ (-((N : ℤ) - 1) * ((N : ℤ) - 1 - 2 * (e : ℕ))) : Kˣ) : K) *
      (braidingCoeff A c * (qFactorial (quantumUnit A) (N - 1) * qFactorial (quantumUnit A) c /
        qFactorial (quantumUnit A) (N - 1 - c))) := by
  have hf0 : qFactorial (quantumUnit A) 0 = (1 : K) := by simp [qFactorial]
  have hX : ∀ x₁ x₂ y₁ y₂ : Fin N, crossingMatrix A true (irreducible A N) (x₁, x₂) (y₁, y₂) =
      rMatrix A (irreducible A N) (irreducible A N) y₂ y₁ x₁ x₂ := fun _ _ _ _ => by
    simp [crossingMatrix, braiding]
  simp only [claspMatrix, of_apply, hX]
  rw [sum_eq_single (⟨0, by omega⟩ : Fin N), sum_eq_single (⟨N - 1, by omega⟩ : Fin N),
    sum_eq_single j, sum_eq_single j.rev]
  · simp only [rMatrix, irreducible_raise_pow hA, irreducible_lower_pow]
    rw [show (((irreducible A N).wt j - (irreducible A N).wt j) / 2).toNat = 0 by simp,
      show (((irreducible A N).wt ⟨N - 1 - c, by omega⟩ -
        (irreducible A N).wt ⟨N - 1, by omega⟩) / 2).toNat = c by
          simp only [irreducible]; omega]
    have hr : (⟨N - 1, by omega⟩ : Fin N) = Fin.rev ⟨0, by omega⟩ :=
      Fin.ext (by simp [Fin.val_rev])
    have hlast : (irreducible A N).wt ⟨N - 1, by omega⟩ = -((N : ℤ) - 1) := by
      simp only [irreducible]; omega
    simp only [irreducibleAbove, irreducibleBelow, of_apply, if_pos hr, if_true,
      braidingCoeff_zero, add_zero, Fin.val_rev, hlast, Units.val_mul]
    rw [if_pos (show N - 1 - c + c = N - 1 by omega),
      if_pos (show N - ((j : ℕ) + 1) = e + c by omega),
      show N - 1 - (N - 1 - c) = c by omega, show N - 1 - (N - 1) = 0 by omega, hf0]
    have := qFactorial_quantumUnit_ne_zero hA j
    have := qFactorial_quantumUnit_ne_zero hA (N - 1 - j)
    rw [show turnWeight A (⟨0, by omega⟩ : Fin N) = 1 by simp [turnWeight],
      show (irreducible A N).wt j * (irreducible A N).wt ⟨0, by omega⟩ =
        ((N : ℤ) - 1) * ((N : ℤ) - 1 - 2 * (j : ℕ)) by simp [irreducible]; ring,
      mul_inv_cancel₀ (qFactorial_quantumUnit_ne_zero hA _),
      mul_inv_cancel₀ (qFactorial_quantumUnit_ne_zero hA _), Units.val_one, inv_one]
    simp only [irreducible]
    ring
  · intro q' _ hq'
    simp [irreducibleBelow, hq']
  · simp
  · intro p' _ hp'
    refine sum_eq_zero fun q' _ => ?_
    simp only [rMatrix, irreducible_raise_pow hA, irreducible_lower_pow]
    split_ifs with h1 h2
    · exact absurd (Fin.ext (by omega)) hp'
    all_goals simp
  · simp
  · intro q _ hq
    have h0 : q ≠ (⟨0, by omega⟩ : Fin N).rev := fun h =>
      hq (h.trans (Fin.ext (by simp [Fin.val_rev])))
    simp [irreducibleAbove, h0]
  · simp
  · intro p _ hp
    have hp0 : (p : ℕ) ≠ 0 := fun h => hp (Fin.ext h)
    refine sum_eq_zero fun q _ => sum_eq_zero fun p' _ => sum_eq_zero fun q' _ => ?_
    simp only [rMatrix, irreducible_lower_pow]
    split_ifs <;> first | omega | simp
  · simp

/-- The weight traces of a clasp on an irreducible module differ in the scalar of a summand. -/
theorem claspTrace_irreducible_sub {L c : ℕ} (hNL : N ≤ L) (hc : c < N) :
    claspTrace A L (irreducible A N) (2 * (c : ℤ)) -
        claspTrace A L (irreducible A N) (2 * (c : ℤ) + 2) =
      (-1) ^ (N - 1) * ((A ^ (2 * ((N : ℤ) ^ 2 - 1)) : Kˣ) : K) * claspCoeff A N c := by
  have hA' := forall_pow_ne_one hA
  have hL := irreducible_raise_pow_eq_zero (N := N) hA hNL
  have hp := isTurnPair_irreducible (N := N) A
  have hM := hasCommutatorRelation_irreducible A N
  rw [← weightTrace_claspMatrix hp hL, ← weightTrace_claspMatrix hp hL,
    weightTrace_sub_eq_trace_highest hA' (hasCommutatorRelation_tensor hM hM)
      (preservesWeight_claspMatrix hp) (commute_claspMatrix_lower hA' hM hp)
      (commute_claspMatrix_raise hA' hM hp) (by omega)]
  let lead : Fin N × Fin N := (⟨0, by omega⟩, ⟨N - 1 - c, by omega⟩)
  let e : ((irreducible A N).tensor A (irreducible A N)).highest (2 * (c : ℤ)) ≃ₗ[K] K :=
    { toFun := fun h => h.1 lead
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun t => t • ⟨_, highestComponent_mem_highest hA hc⟩
      left_inv := fun h => Subtype.ext (eq_smul_highestComponent hA hc h.2).symm
      right_inv := fun t => by
        simp [lead, highestComponent_lead hA (show N - 1 - c < N by omega)] }
  rw [← LinearMap.trace_conj' _ e]
  have hscalar : ∀ f : K →ₗ[K] K, LinearMap.trace K K f = f 1 := fun f => by
    rw [LinearMap.trace_eq_matrix_trace K (Module.Basis.singleton Unit K)]
    simp [Matrix.trace]
  rw [hscalar, LinearEquiv.conj_apply_apply]
  show (claspMatrix A true _ _ _ *ᵥ ((1 : K) • highestComponent A (N - 1 - c))) lead = _
  rw [one_smul, mulVec, dotProduct, claspCoeff]
  simp only [mul_sum]
  rw [Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range (n := N - c)]
  symm
  refine Fintype.sum_of_injective (Fin.castLE (show N - c ≤ N by omega))
    (Fin.castLE_injective _) _ _ (fun j hj => sum_eq_zero fun e _ => ?_) fun i => ?_
  · rw [highestComponent, if_neg, mul_zero]
    intro h
    exact hj ⟨⟨j, by simp only at h; omega⟩, rfl⟩
  rw [sum_eq_single (⟨N - 1 - c - i, by omega⟩ : Fin N) (fun e _ he => ?_) (by simp)]
  swap
  · rw [highestComponent, if_neg, mul_zero]
    intro h
    exact he (Fin.ext (by simp only [Fin.val_castLE] at h ⊢; omega))
  rw [claspMatrix_lead hA hc _ _ (by simp only [Fin.val_castLE]; omega), highestComponent,
    if_pos (by simp only [Fin.val_castLE]; omega), braidingCoeff_eq hA]
  have hi := i.isLt
  have hb : N - 1 - (N - 1 - c) = c := by omega
  have hw := turnWeight_eq_rev A (Fin.castLE (show N - c ≤ N by omega) i)
  have hn : ((N - 1 - c - i : ℕ) : ℤ) = (N : ℤ) - 1 - c - (i : ℕ) := by omega
  have hsign : ∀ w : ℤ, w = ((N - 1 : ℕ) : ℤ) - 2 * (i : ℕ) →
      (((-A ^ 2) ^ w : Kˣ) : K) = (-1) ^ (N - 1) * ((A ^ (2 * w) : Kˣ) : K) := by
    rintro w rfl
    rw [show -A ^ 2 = (-1 : Kˣ) * A ^ 2 from (neg_one_mul _).symm, mul_zpow, Units.val_mul,
      ← zpow_natCast A 2, ← zpow_mul, zpow_sub, zpow_mul, zpow_natCast]
    simp
  have hwt : (irreducible A N).wt (Fin.castLE (show N - c ≤ N by omega) i) =
      ((N - 1 : ℕ) : ℤ) - 2 * (i : ℕ) := by
    simp only [irreducible, Fin.val_castLE]
    omega
  rw [hw]
  simp only [Units.val_mul]
  rw [hsign _ hwt, hwt, Nat.cast_sub (by omega : 1 ≤ N)]
  simp only [Fin.val_castLE, hb, hn, raisingScalar, if_true, quantumUnit,
    Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, inv_pow, Units.val_zpow_eq_zpow_val,
    Nat.cast_one]
  have h0 : ∀ n, qFactorial (A ^ 2) n ≠ (0 : K) := qFactorial_quantumUnit_ne_zero hA
  have := h0 (N - 1)
  have := h0 (N - 1 - c)
  have := h0 c
  have := h0 (i : ℕ)
  have := h0 (N - 1 - c - i)
  have key : (A : K) ^ (2 * ((N : ℤ) ^ 2 - 1)) *
      (A : K) ^ ((c : ℤ) * (c + 1) - 2 * N * c - 2 * ((N : ℤ) - 1)) *
      (A : K) ^ (-4 * (N : ℤ) * (i : ℕ)) =
    (A : K) ^ (((N : ℤ) - 1) * ((N : ℤ) - 1 - 2 * (i : ℕ))) *
      (A : K) ^ (-((N : ℤ) - 1) * ((N : ℤ) - 1 - 2 * ((N : ℤ) - 1 - c - (i : ℕ)))) *
      (A : K) ^ ((c : ℤ) * (c - 1)) * (A : K) ^ (2 * ((N : ℤ) - 1 - 2 * (i : ℕ))) := by
    simp only [← zpow_add₀ A.ne_zero]
    congr 1
    ring
  generalize (A : K) ^ (2 * ((N : ℤ) ^ 2 - 1)) = a₁ at key ⊢
  generalize (A : K) ^ ((c : ℤ) * (c + 1) - 2 * N * c - 2 * ((N : ℤ) - 1)) = a₂ at key ⊢
  generalize (A : K) ^ (-4 * (N : ℤ) * (i : ℕ)) = a₃ at key ⊢
  generalize (A : K) ^ (((N : ℤ) - 1) * ((N : ℤ) - 1 - 2 * (i : ℕ))) = b₁ at key ⊢
  generalize (A : K) ^ (-((N : ℤ) - 1) * ((N : ℤ) - 1 - 2 * ((N : ℤ) - 1 - c - (i : ℕ)))) = b₂
    at key ⊢
  generalize (A : K) ^ ((c : ℤ) * (c - 1)) = b₃ at key ⊢
  generalize (A : K) ^ (2 * ((N : ℤ) - 1 - 2 * (i : ℕ))) = b₄ at key ⊢
  generalize ((A : K) ^ 2 - ((A : K) ^ 2)⁻¹) ^ c = s
  field_simp
  linear_combination s * qFactorial (A ^ 2) (c + i) * qFactorial (A ^ 2) (N - 1 - i) * key

end Canon.WhiteheadDouble

end
