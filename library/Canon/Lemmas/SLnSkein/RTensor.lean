/-
The local weights of stated webs in quantum sl(n): crossings, caps and vertices.
-/
import Canon.Lemmas.SLnSkein.AntisymmetrizerKernel
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The local weights of stated webs in quantum `sl(n)`

Fix a unit `v` of the ground ring, the root `q ^ (1 / (2 n))` of `q = v ^ (2 n)`. This file gives
the values of the counit of the bigon on the elementary stated webs of quantum `sl(n)`: crossings
of parallel and of opposite strands, the wall constants and the vertex at a wall, and proves the
relations among them that make the state sum of a web in a disc invariant.

The entry `rPos v a b c d` belongs to the letters `a`, `b` at the upper and lower end on the left
and `c`, `d` at the upper and lower end on the right. Letters are `0, …, n - 1` and `Fin.rev a` is
the conjugate letter.

## Main results

* `SLnSkein.rPos_skein`, `SLnSkein.rPos_mul_rNeg`, `SLnSkein.posOp_braid`: the skein relation and
  the second and third Reidemeister moves for parallel strands.
* `SLnSkein.mixPos_mul_mixNeg`: the second Reidemeister move for opposite strands.
* `SLnSkein.sum_rPos_mul_loopWeight`, `SLnSkein.sum_rNeg_mul_loopWeight`,
  `SLnSkein.mul_sum_loopWeight`: the curls and the circle.
* `SLnSkein.vertexOut_mul_vertexIn`: the relation of a sink joined to a source.
-/

open HeckeAlgebraB.TensorRep (bas op posL posR)
open QuantumGroup (inversions)
open QuantumGroup.FRT (signCoeff signVec)

noncomputable section

namespace SLnSkein

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The quantum parameter `q = v ^ (2 n)`. -/
def qParam (n : ℕ) (v : Rˣ) : Rˣ := v ^ (2 * n)

/-- The scalar on the exchanged word of a positive crossing. -/
def posSwap (v : Rˣ) (a b : Fin n) : R :=
  ↑(v⁻¹ ^ 2) * (if a = b then (qParam n v : R) else 1)

/-- The scalar on the unchanged word of a positive crossing. -/
def posStay (v : Rˣ) (a b : Fin n) : R :=
  ↑(v⁻¹ ^ 2) * (if b < a then (qParam n v : R) - ↑(qParam n v)⁻¹ else 0)

/-- The scalar on the exchanged word of a negative crossing. -/
def negSwap (v : Rˣ) (a b : Fin n) : R :=
  ↑(v ^ 2) * (if a = b then ↑(qParam n v)⁻¹ else 1)

/-- The scalar on the unchanged word of a negative crossing. -/
def negStay (v : Rˣ) (a b : Fin n) : R :=
  ↑(v ^ 2) * (if a < b then ↑(qParam n v)⁻¹ - (qParam n v : R) else 0)

/-- The weight of a positive crossing of two parallel strands. -/
def rPos (v : Rˣ) (a b c d : Fin n) : R :=
  (if c = b ∧ d = a then posSwap v a b else 0) + (if c = a ∧ d = b then posStay v a b else 0)

/-- The weight of a negative crossing of two parallel strands. -/
def rNeg (v : Rˣ) (a b c d : Fin n) : R :=
  (if c = b ∧ d = a then negSwap v a b else 0) + (if c = a ∧ d = b then negStay v a b else 0)

/-- A sum against a positive crossing has two terms. -/
theorem sum_rPos_mul (v : Rˣ) (a b : Fin n) (F : Fin n → Fin n → R) :
    ∑ c, ∑ d, rPos v a b c d * F c d = posSwap v a b * F b a + posStay v a b * F a b := by
  simp [rPos, add_mul, Finset.sum_add_distrib, ite_and, ite_mul]

/-- The weight of a positive crossing is symmetric in the two sides. -/
theorem rPos_comm (v : Rˣ) (a b c d : Fin n) : rPos v a b c d = rPos v c d a b := by
  unfold rPos
  congr 1
  · refine if_ctx_congr (by tauto) (fun h => ?_) fun _ => rfl
    obtain ⟨rfl, rfl⟩ := h
    simp [posSwap, eq_comm]
  · refine if_ctx_congr (by tauto) (fun h => ?_) fun _ => rfl
    obtain ⟨rfl, rfl⟩ := h
    rfl

/-- The weight of a negative crossing is symmetric in the two sides. -/
theorem rNeg_comm (v : Rˣ) (a b c d : Fin n) : rNeg v a b c d = rNeg v c d a b := by
  unfold rNeg
  congr 1
  · refine if_ctx_congr (by tauto) (fun h => ?_) fun _ => rfl
    obtain ⟨rfl, rfl⟩ := h
    simp [negSwap, eq_comm]
  · refine if_ctx_congr (by tauto) (fun h => ?_) fun _ => rfl
    obtain ⟨rfl, rfl⟩ := h
    rfl

/-- **The skein relation**: `q ^ (1/n) X₊ - q ^ (-1/n) X₋ = (q - q⁻¹) X₀`. -/
theorem rPos_skein (v : Rˣ) (a b c d : Fin n) :
    ↑(v ^ 2) * rPos v a b c d - ↑(v⁻¹ ^ 2) * rNeg v a b c d =
      ((qParam n v : R) - ↑(qParam n v)⁻¹) * (if c = a ∧ d = b then 1 else 0) := by
  unfold rPos rNeg posSwap posStay negSwap negStay
  have h : ((v ^ 2 : Rˣ) : R) * ↑(v⁻¹ ^ 2) = 1 := by rw [← Units.val_mul]; simp
  rcases lt_trichotomy a b with hab | hab | hab
  rotate_left
  · subst hab
    simp only [lt_irrefl, if_true, if_false]
    split_ifs <;> first | ring1 | linear_combination ((qParam n v : R) - ↑(qParam n v)⁻¹) * h
  all_goals
    simp only [hab, hab.ne, hab.ne', hab.not_gt, if_true, if_false]
    split_ifs <;>
      first
        | ring1
        | linear_combination ((qParam n v : R) - ↑(qParam n v)⁻¹) * h

/-- **The second Reidemeister move** for parallel strands. -/
theorem rPos_mul_rNeg (v : Rˣ) (a b e f : Fin n) :
    ∑ c, ∑ d, rPos v a b c d * rNeg v c d e f = if e = a ∧ f = b then 1 else 0 := by
  rw [sum_rPos_mul]
  unfold rNeg posSwap posStay negSwap negStay
  have h : ((v⁻¹ ^ 2 : Rˣ) : R) * ↑(v ^ 2) = 1 := by rw [← Units.val_mul]; simp
  have hq : (qParam n v : R) * ↑(qParam n v)⁻¹ = 1 := Units.mul_inv _
  rcases lt_trichotomy a b with hab | hab | hab
  · simp only [if_neg hab.ne, if_neg hab.ne', if_neg hab.not_gt, if_pos hab]
    split_ifs <;> first | ring1 | linear_combination h
  · subst hab
    simp only [lt_irrefl, if_false, if_true]
    split_ifs
    · linear_combination (qParam n v : R) * ↑(qParam n v)⁻¹ * h + hq
    · ring
  · simp only [if_neg hab.ne, if_neg hab.ne', if_neg hab.not_gt, if_pos hab]
    split_ifs <;> first | ring1 | linear_combination h

/-- The second Reidemeister move for parallel strands, in the other order. -/
theorem rNeg_mul_rPos (v : Rˣ) (a b e f : Fin n) :
    ∑ c, ∑ d, rNeg v a b c d * rPos v c d e f = if e = a ∧ f = b then 1 else 0 := by
  simp only [rNeg_comm v a b, rPos_comm v _ _ e f, mul_comm (rNeg v _ _ a b)]
  rw [rPos_mul_rNeg]
  exact if_congr ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩ rfl rfl

/-- The operator of a positive crossing of the strands at two positions. -/
def posOp (v : Rˣ) {m : ℕ} (x y : Fin m) : Module.End R ((Fin m → Fin n) →₀ R) :=
  (↑(v⁻¹ ^ 2) * (↑(qParam n v)⁻¹ : R)) •
    op ((qParam n v : R) ^ 2) (qParam n v : R) (fun _ : Fin n => (qParam n v : R) ^ 2) x y

/-- The operator of a positive crossing has the entries `rPos`. -/
theorem posOp_apply (v : Rˣ) {m : ℕ} (x y : Fin m) (F : (Fin m → Fin n) →₀ R)
    (f : Fin m → Fin n) :
    posOp v x y F f =
      posSwap v (f x) (f y) * F (f ∘ Equiv.swap x y) + posStay v (f x) (f y) * F f := by
  have hq : (qParam n v : R) * ↑(qParam n v)⁻¹ = 1 := Units.mul_inv _
  rw [posOp, LinearMap.smul_apply, Finsupp.smul_apply, HeckeAlgebraB.TensorRep.op_apply,
    smul_eq_mul, posSwap, posStay]
  unfold HeckeAlgebraB.TensorRep.alpha HeckeAlgebraB.TensorRep.beta
  rcases lt_trichotomy (f x) (f y) with h | h | h
  · simp only [if_neg h.ne, if_neg h.not_gt, if_pos h]
    linear_combination (↑(v⁻¹ ^ 2) * F (f ∘ Equiv.swap x y)) * hq
  · have hf : f ∘ Equiv.swap x y = f := by
      funext p
      simp only [Function.comp_apply, Equiv.swap_apply_def]
      split_ifs <;> simp_all
    simp only [h, lt_irrefl, if_true, if_false, hf]
    linear_combination (↑(v⁻¹ ^ 2) * (qParam n v : R) * F f) * hq
  · simp only [if_neg h.ne', if_pos h, if_neg h.not_gt]
    linear_combination (↑(v⁻¹ ^ 2) * ((qParam n v : R) * F f + F (f ∘ Equiv.swap x y))) * hq

/-- Endomorphisms scaled by one scalar satisfy the braid relation when the endomorphisms do. -/
private theorem smul_braid {M : Type*} [AddCommGroup M] [Module R M] (a : R)
    {A B : Module.End R M} (h : A ∘ₗ B ∘ₗ A = B ∘ₗ A ∘ₗ B) :
    (a • A) * (a • B) * (a • A) = (a • B) * (a • A) * (a • B) := by
  simp only [smul_mul_assoc, mul_smul_comm, Module.End.mul_eq_comp, LinearMap.comp_assoc, h]

/-- **The third Reidemeister move** for parallel strands. -/
theorem posOp_braid (v : Rˣ) {m : ℕ} {x y z : Fin m} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    posOp v x y * posOp v y z * posOp v x y =
      (posOp v y z * posOp v x y * posOp v y z : Module.End R ((Fin m → Fin n) →₀ R)) :=
  smul_braid _ (HeckeAlgebraB.TensorRep.op_braid _ _ _ (sq (qParam n v : R)).symm
    (fun _ => Or.inl rfl) hxy hxz hyz)

/-- The wall constant `c_i = q ^ ((n - 1) / (2 n)) (-q) ^ (n - i)`, the letters read from `0`. -/
def wallConst (v : Rˣ) (i : Fin n) : Rˣ := v ^ (n - 1) * (-qParam n v) ^ (n - 1 - i.val)

/-- The weight of a turn of a strand: `c_i / c_ī = (-q) ^ (n - 1 - 2 i)`. -/
def loopWeight (v : Rˣ) (i : Fin n) : Rˣ :=
  (-qParam n v) ^ ((n : ℤ) - 1 - 2 * (i.val : ℤ))

/-- The quotient of two wall constants. -/
theorem wallConst_div (v : Rˣ) (i j : Fin n) :
    wallConst v i * (wallConst v j)⁻¹ = (-qParam n v) ^ ((j.val : ℤ) - i.val) := by
  have hi := i.isLt
  have hj := j.isLt
  have e : (j.val : ℤ) - i.val = ((n - 1 - i.val : ℕ) : ℤ) - ((n - 1 - j.val : ℕ) : ℤ) := by omega
  rw [e, wallConst, wallConst, mul_inv, zpow_sub, zpow_natCast, zpow_natCast,
    mul_mul_mul_comm, mul_inv_cancel, one_mul]

/-- A turn has the weight of two wall constants. -/
theorem wallConst_div_rev (v : Rˣ) (i : Fin n) :
    wallConst v i * (wallConst v i.rev)⁻¹ = loopWeight v i := by
  have hi := i.isLt
  have e : ((i.rev.val : ℤ) - i.val) = (n : ℤ) - 1 - 2 * (i.val : ℤ) := by
    rw [Fin.val_rev]; omega
  rw [wallConst_div, loopWeight, e]

/-- The weights of the turns as powers of `q`. -/
theorem loopWeight_coe (v : Rˣ) (i : Fin n) :
    (loopWeight v i : R) = (-1) ^ (n - 1) * (qParam n v : R) ^ (n - 1) *
      ((↑(qParam n v)⁻¹ : R) ^ 2) ^ i.val := by
  have hi := i.isLt
  have e : (n : ℤ) - 1 - 2 * (i.val : ℤ) = ((n - 1 : ℕ) : ℤ) - ((2 * i.val : ℕ) : ℤ) := by
    push_cast
    omega
  rw [loopWeight, e, zpow_sub, zpow_natCast, zpow_natCast, Units.val_mul, ← inv_pow,
    Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_neg, neg_pow, pow_mul]
  congr 1
  simp [sq, inv_neg]

/-- The constant of a curl, `t = (-1) ^ (n - 1) q ^ ((n ² - 1) / n)`. -/
def curlConst (n : ℕ) (v : Rˣ) : Rˣ := (-1) ^ (n - 1) * v ^ (2 * ((n : ℤ) ^ 2 - 1))

/-- The constant of a curl as `v⁻² q ^ n`, with its sign. -/
theorem curlConst_coe (v : Rˣ) :
    (curlConst n v : R) = (-1) ^ (n - 1) * (↑(v⁻¹ ^ 2) * (qParam n v : R) ^ n) := by
  have e : 2 * ((n : ℤ) ^ 2 - 1) = ((2 * n * n : ℕ) : ℤ) - ((2 : ℕ) : ℤ) := by push_cast; ring
  rw [curlConst, e, zpow_sub, zpow_natCast, zpow_natCast, qParam, inv_pow]
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, ← pow_mul]
  ring

/-- **The positive curl.** -/
theorem sum_rPos_mul_loopWeight (v : Rˣ) (a c : Fin n) :
    ∑ b, rPos v a b c b * (loopWeight v b : R) =
      if a = c then (curlConst n v : R) else 0 := by
  classical
  by_cases hac : a = c
  · subst hac
    have hterm : ∀ b : Fin n, rPos v a b a b * (loopWeight v b : R) =
        ↑(v⁻¹ ^ 2) * ((if b = a then (qParam n v : R) * (loopWeight v b : R) else 0) +
          (if b < a then ((qParam n v : R) - ↑(qParam n v)⁻¹) * (loopWeight v b : R) else 0)) := by
      intro b
      unfold rPos posSwap posStay
      by_cases h : b = a
      · subst h; simp [mul_assoc]
      · simp [h, Ne.symm h]; ring_nf
    rw [if_pos rfl, Finset.sum_congr rfl fun b _ => hterm b, ← Finset.mul_sum,
      Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ a]
    simp only [Finset.mem_univ, if_true, loopWeight_coe]
    have hsum : ∀ j ≤ n, ((qParam n v : R) - ↑(qParam n v)⁻¹) *
        ∑ i ∈ Finset.range j, ((↑(qParam n v)⁻¹ : R) ^ 2) ^ i =
        (qParam n v : R) * (1 - ((↑(qParam n v)⁻¹ : R) ^ 2) ^ j) := by
      intro j _
      have h := geom_sum_mul ((↑(qParam n v)⁻¹ : R) ^ 2) j
      have hq : (qParam n v : R) * ↑(qParam n v)⁻¹ = 1 := Units.mul_inv _
      linear_combination -(qParam n v : R) * h +
        (↑(qParam n v)⁻¹ : R) *
          (∑ i ∈ Finset.range j, ((↑(qParam n v)⁻¹ : R) ^ 2) ^ i) * hq
    have hlow : (∑ b : Fin n, if b < a then ((qParam n v : R) - ↑(qParam n v)⁻¹) *
          ((-1) ^ (n - 1) * (qParam n v : R) ^ (n - 1) * ((↑(qParam n v)⁻¹ : R) ^ 2) ^ b.val)
          else 0) =
        (-1) ^ (n - 1) * (qParam n v : R) ^ (n - 1) * (((qParam n v : R) - ↑(qParam n v)⁻¹) *
          ∑ i ∈ Finset.range a.val, ((↑(qParam n v)⁻¹ : R) ^ 2) ^ i) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_bij (fun b _ => b.val) (fun b hb => by
        simpa using hb) (fun b _ b' _ h => Fin.ext h) (fun i hi => ?_) fun b _ => by ring
      simp only [Finset.mem_range] at hi
      exact ⟨⟨i, hi.trans a.isLt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.lt_def.2 hi⟩, rfl⟩
    rw [hlow, hsum a.val a.isLt.le, curlConst_coe]
    have hp : ∀ z : R, z ^ n = z ^ (n - 1) * z := fun z => by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_of_lt a.isLt)]
    rw [hp]
    ring
  · rw [if_neg hac]
    refine Finset.sum_eq_zero fun b _ => ?_
    unfold rPos
    rw [if_neg (fun h => hac (by rw [← h.2, h.1])), if_neg (fun h => hac h.1.symm)]
    ring

/-- **The circle**: `(q - q⁻¹)` times its weight is `(-1) ^ (n - 1) (q ^ n - q ^ (-n))`. -/
theorem mul_sum_loopWeight (v : Rˣ) :
    ((qParam n v : R) - ↑(qParam n v)⁻¹) * ∑ i : Fin n, (loopWeight v i : R) =
      (-1) ^ (n - 1) * ((qParam n v : R) ^ n - (↑(qParam n v)⁻¹ : R) ^ n) := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0; simp
  simp only [loopWeight_coe, ← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range fun i => ((↑(qParam n v)⁻¹ : R) ^ 2) ^ i]
  have h := geom_sum_mul ((↑(qParam n v)⁻¹ : R) ^ 2) n
  have hq : (qParam n v : R) * ↑(qParam n v)⁻¹ = 1 := Units.mul_inv _
  have hp : (qParam n v : R) ^ n = (qParam n v : R) ^ (n - 1) * qParam n v := by
    rw [← pow_succ, Nat.sub_add_cancel hpos]
  have hi : (qParam n v : R) ^ n * ((↑(qParam n v)⁻¹ : R) ^ 2) ^ n =
      (↑(qParam n v)⁻¹ : R) ^ n := by
    rw [← pow_mul, two_mul, pow_add, ← mul_assoc, ← mul_pow, hq, one_pow, one_mul]
  linear_combination -((-1 : R) ^ (n - 1)) * (qParam n v : R) ^ (n - 1) * (qParam n v : R) * h +
    ((-1 : R) ^ (n - 1)) * (qParam n v : R) ^ (n - 1) * (↑(qParam n v)⁻¹ : R) *
      (∑ i ∈ Finset.range n, ((↑(qParam n v)⁻¹ : R) ^ 2) ^ i) * hq -
    ((-1 : R) ^ (n - 1)) * (1 - ((↑(qParam n v)⁻¹ : R) ^ 2) ^ n) * hp -
    ((-1 : R) ^ (n - 1)) * hi

/-- **The negative curl.** -/
theorem sum_rNeg_mul_loopWeight (v : Rˣ) (a c : Fin n) :
    ∑ b, rNeg v a b c b * (loopWeight v b : R) =
      if a = c then (↑(curlConst n v)⁻¹ : R) else 0 := by
  classical
  have hskein : ∀ b, rNeg v a b c b = ↑(v ^ 4) * rPos v a b c b -
      ↑(v ^ 2) * ((qParam n v : R) - ↑(qParam n v)⁻¹) * (if c = a then 1 else 0) := by
    intro b
    have h := rPos_skein v a b c b
    simp only [and_true] at h
    have hv : ((v⁻¹ ^ 2 : Rˣ) : R) * ↑(v ^ 2) = 1 := by rw [← Units.val_mul]; simp
    have hv4 : ((v ^ 4 : Rˣ) : R) = ↑(v ^ 2) * ↑(v ^ 2) := by rw [← Units.val_mul, ← pow_add]
    linear_combination (-↑(v ^ 2) : R) * h - rNeg v a b c b * hv - rPos v a b c b * hv4
  rw [Finset.sum_congr rfl fun b _ =>
      show rNeg v a b c b * (loopWeight v b : R) = ↑(v ^ 4) *
          (rPos v a b c b * (loopWeight v b : R)) -
        (↑(v ^ 2) * ((qParam n v : R) - ↑(qParam n v)⁻¹) * (if c = a then 1 else 0)) *
          (loopWeight v b : R) by rw [hskein]; ring,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_rPos_mul_loopWeight]
  by_cases hac : a = c
  · subst hac
    simp only [if_true, mul_one]
    rw [mul_assoc, mul_sum_loopWeight, curlConst_coe, curlConst]
    have e : 2 * ((n : ℤ) ^ 2 - 1) = ((2 * n * n : ℕ) : ℤ) - ((2 : ℕ) : ℤ) := by push_cast; ring
    have hv : ((v⁻¹ ^ 2 : Rˣ) : R) * ↑(v ^ 2) = 1 := by rw [← Units.val_mul]; simp
    have hv4 : ((v ^ 4 : Rˣ) : R) = ↑(v ^ 2) * ↑(v ^ 2) := by rw [← Units.val_mul, ← pow_add]
    rw [mul_inv, e, zpow_sub, zpow_natCast, zpow_natCast, mul_inv, inv_inv, Units.val_mul,
      Units.val_mul, ← inv_pow, inv_neg, inv_one, ← inv_pow, hv4]
    simp only [qParam, inv_pow, ← pow_mul, Units.val_pow_eq_pow_val, Units.val_neg,
      Units.val_one] at hv ⊢
    have hqn : (↑(v ^ (2 * n))⁻¹ : R) ^ n = ↑(v ^ (2 * n * n))⁻¹ := by
      rw [pow_mul v (2 * n) n, ← inv_pow (v ^ (2 * n)) n, Units.val_pow_eq_pow_val]
    rw [hqn]
    linear_combination ((v : R) ^ 2 * (-1) ^ (n - 1) * (v : R) ^ (2 * n * n)) * hv
  · simp [if_neg hac, Ne.symm hac]

/-- The weight of a positive crossing of two strands of opposite directions. -/
def mixPos (v : Rˣ) (a b c d : Fin n) : R :=
  ↑(wallConst v c * (wallConst v b)⁻¹) * rPos v d b.rev c.rev a

/-- The weight of a negative crossing of two strands of opposite directions. -/
def mixNeg (v : Rˣ) (a b c d : Fin n) : R :=
  ↑(wallConst v c * (wallConst v b)⁻¹) * rNeg v d b.rev c.rev a

/-- The weight of a positive crossing of opposite strands in the form of the source. -/
theorem mixPos_apply (v : Rˣ) (i' j' j i : Fin n) :
    mixPos v i' j' j i = ↑(v⁻¹ ^ 2) *
      ((if i' = i ∧ j' = j then (if i = j.rev then (qParam n v : R) else 1) else 0) +
        ↑((-qParam n v) ^ ((j'.val : ℤ) - j.val)) *
          (if j < j' ∧ i = j.rev ∧ i' = j'.rev then (qParam n v : R) - ↑(qParam n v)⁻¹
            else 0)) := by
  rw [mixPos, wallConst_div]
  unfold rPos posSwap posStay
  simp only [Fin.rev_inj]
  by_cases h1 : i' = i ∧ j' = j
  · obtain ⟨rfl, rfl⟩ := h1
    simp [eq_comm]
    intro e e'
    exact absurd e' (by rw [e]; exact lt_irrefl _)
  · rw [if_neg h1, if_neg (fun h => h1 ⟨h.2, h.1.symm⟩)]
    by_cases h2 : j.rev = i ∧ i' = j'.rev
    · obtain ⟨rfl, rfl⟩ := h2
      simp [Fin.rev_lt_rev]
      split_ifs <;> ring
    · rw [if_neg h2, if_neg (fun h => h2 ⟨h.2.1.symm, h.2.2⟩)]
      ring

/-- The weight of a negative crossing of opposite strands in the form of the source. -/
theorem mixNeg_apply (v : Rˣ) (i' j' j i : Fin n) :
    mixNeg v i' j' j i = ↑(v ^ 2) *
      ((if i' = i ∧ j' = j then (if i = j.rev then (↑(qParam n v)⁻¹ : R) else 1) else 0) -
        ↑((-qParam n v) ^ ((j'.val : ℤ) - j.val)) *
          (if i < i' ∧ i = j.rev ∧ i' = j'.rev then (qParam n v : R) - ↑(qParam n v)⁻¹
            else 0)) := by
  rw [mixNeg, wallConst_div]
  unfold rNeg negSwap negStay
  simp only [Fin.rev_inj]
  by_cases h1 : i' = i ∧ j' = j
  · obtain ⟨rfl, rfl⟩ := h1
    simp [eq_comm]
    intro e e'
    exact absurd e' (by rw [e]; exact lt_irrefl _)
  · rw [if_neg h1, if_neg (fun h => h1 ⟨h.2, h.1.symm⟩)]
    by_cases h2 : j.rev = i ∧ i' = j'.rev
    · obtain ⟨rfl, rfl⟩ := h2
      simp
      split_ifs <;> ring
    · rw [if_neg h2, if_neg (fun h => h2 ⟨h.2.1.symm, h.2.2⟩)]
      ring

/-- The sum of the weights of the turns strictly between two letters, times `q - q⁻¹`. -/
theorem mul_sum_between (v : Rˣ) (h : Fin n) {k : ℕ} (b : Fin n) (hk : b.val = h.val + 1 + k) :
    ((qParam n v : R) - ↑(qParam n v)⁻¹) *
        ∑ c ∈ Finset.univ.filter (fun c : Fin n => h < c ∧ c < b),
          ↑((-qParam n v) ^ ((b.val : ℤ) - c.val)) *
            (↑((-qParam n v) ^ ((h.val : ℤ) - c.val)) : R) =
      (-(↑(qParam n v)⁻¹ : R)) ^ k - (-(qParam n v : R)) ^ k := by
  classical
  have hsum : (∑ c ∈ Finset.univ.filter (fun c : Fin n => h < c ∧ c < b),
      ↑((-qParam n v) ^ ((b.val : ℤ) - c.val)) * (↑((-qParam n v) ^ ((h.val : ℤ) - c.val)) : R)) =
      ∑ i ∈ Finset.range k, (-(↑(qParam n v)⁻¹ : R)) ^ i * (-(qParam n v : R)) ^ (k - 1 - i) := by
    symm
    refine Finset.sum_bij (fun i hi => (⟨h.val + 1 + i, by
      have := Finset.mem_range.1 hi; have := b.isLt; omega⟩ : Fin n)) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_range] at hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
      omega
    · intro i _ j _ e
      simpa using e
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hc
      exact ⟨c.val - (h.val + 1), Finset.mem_range.2 (by omega), Fin.ext (by simp; omega)⟩
    · intro i hi
      simp only [Finset.mem_range] at hi
      have e : ((b.val : ℤ) - (h.val + 1 + i : ℕ)) + ((h.val : ℤ) - (h.val + 1 + i : ℕ)) =
          ((k - 1 - i : ℕ) : ℤ) - (i : ℕ) := by omega
      rw [← Units.val_mul, ← zpow_add, e, zpow_sub, zpow_natCast, zpow_natCast, ← inv_pow,
        inv_neg, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_neg,
        Units.val_neg, mul_comm]
  rw [hsum]
  linear_combination geom_sum₂_mul (-(↑(qParam n v)⁻¹ : R)) (-(qParam n v : R)) k

/-- **The second Reidemeister move** for opposite strands. -/
theorem mixPos_mul_mixNeg (v : Rˣ) (a b g h : Fin n) :
    ∑ c, ∑ d, mixPos v a b c d * mixNeg v c d g h = if g = a ∧ h = b then 1 else 0 := by
  classical
  have hv : ((v⁻¹ ^ 2 : Rˣ) : R) * ↑(v ^ 2) = 1 := by rw [← Units.val_mul]; simp
  have hq : (qParam n v : R) * ↑(qParam n v)⁻¹ = 1 := Units.mul_inv _
  have hstep : ∑ c, ∑ d, mixPos v a b c d * mixNeg v c d g h =
      ↑(v⁻¹ ^ 2) * (if a = b.rev then (qParam n v : R) else 1) * mixNeg v b a g h +
        ∑ c, (if c < b ∧ a = b.rev then ↑(v⁻¹ ^ 2) *
          (↑((-qParam n v) ^ ((b.val : ℤ) - c.val)) * ((qParam n v : R) - ↑(qParam n v)⁻¹)) *
            mixNeg v c c.rev g h else 0) := by
    simp only [mixPos_apply, mul_add, add_mul, Finset.sum_add_distrib]
    congr 1
    · simp [ite_and]
    · refine Finset.sum_congr rfl fun c _ => ?_
      simp [ite_and]
  rw [hstep]
  by_cases hab : a = b.rev
  · subst hab
    simp only [mixNeg_apply, if_true, and_true, Fin.rev_rev]
    by_cases hgh : h = g.rev
    · subst hgh
      simp only [and_true, if_true]
      have hval : ∀ c : Fin n, ((c.rev.val : ℤ) - g.val) = (g.rev.val : ℤ) - c.val := by
        intro c
        have := c.isLt
        have := g.isLt
        simp only [Fin.val_rev]
        omega
      simp only [hval]
      rcases lt_trichotomy b g.rev with hlt | heq | hgt
      · rw [if_neg (fun e => hlt.ne e.1), if_neg hlt.not_gt,
          Finset.sum_eq_zero (fun c _ => by
            split_ifs <;> first | (exfalso; order) | simp), if_neg (fun e => hlt.ne' e.2)]
        simp
      · rw [Finset.sum_eq_zero (fun c _ => by
          split_ifs with h1 h2 h3 <;> first | (exfalso; order) | simp)]
        have hg : g = b.rev := by rw [heq, Fin.rev_rev]
        subst hg
        simp only [Fin.rev_rev, and_self, if_true, lt_irrefl, if_false, mul_zero, sub_zero,
          add_zero]
        linear_combination ((qParam n v : R) * ↑(qParam n v)⁻¹) * hv + hq
      · obtain ⟨k, hk⟩ : ∃ k, b.val = g.rev.val + 1 + k :=
          ⟨b.val - g.rev.val - 1, by rw [Fin.lt_def] at hgt; omega⟩
        have hbetween := mul_sum_between v g.rev b hk (k := k)
        have hpiece : ∀ c : Fin n,
            (if c < b then ↑(v⁻¹ ^ 2) *
              (↑((-qParam n v) ^ ((b.val : ℤ) - c.val)) * ((qParam n v : R) - ↑(qParam n v)⁻¹)) *
              (↑(v ^ 2) * ((if c = g.rev ∧ c.rev = g then (↑(qParam n v)⁻¹ : R) else 0) -
                ↑((-qParam n v) ^ ((g.rev.val : ℤ) - c.val)) *
                  (if g.rev < c then (qParam n v : R) - ↑(qParam n v)⁻¹ else 0))) else 0) =
            ((qParam n v : R) - ↑(qParam n v)⁻¹) *
              ((if c = g.rev then ↑((-qParam n v) ^ ((b.val : ℤ) - c.val)) *
                (↑(qParam n v)⁻¹ : R) else 0) -
              ((qParam n v : R) - ↑(qParam n v)⁻¹) * (if g.rev < c ∧ c < b then
                ↑((-qParam n v) ^ ((b.val : ℤ) - c.val)) *
                  (↑((-qParam n v) ^ ((g.rev.val : ℤ) - c.val)) : R) else 0)) := by
          intro c
          by_cases hcb : c < b
          · rw [if_pos hcb]
            by_cases hc : c = g.rev
            · subst hc
              simp only [Fin.rev_rev, lt_irrefl, and_self, if_true, if_false, false_and]
              linear_combination (↑((-qParam n v) ^ ((b.val : ℤ) - g.rev.val)) *
                ((qParam n v : R) - ↑(qParam n v)⁻¹) * ↑(qParam n v)⁻¹) * hv
            · simp only [hc, false_and, if_false, hcb, and_true]
              split_ifs
              · linear_combination (-↑((-qParam n v) ^ ((b.val : ℤ) - c.val)) *
                  ((qParam n v : R) - ↑(qParam n v)⁻¹) ^ 2 *
                  ↑((-qParam n v) ^ ((g.rev.val : ℤ) - c.val))) * hv
              · ring
          · have hc : c ≠ g.rev := fun e => hcb (e ▸ hgt)
            simp [hcb, hc]
        rw [Finset.sum_congr rfl fun c _ => hpiece c, ← Finset.mul_sum, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.sum_filter, ← Finset.sum_filter, hbetween,
          if_neg (fun e => hgt.ne' e.1), if_pos hgt, if_neg (fun e => hgt.ne e.2)]
        simp only [Finset.filter_eq', Finset.mem_univ, if_true, Finset.sum_singleton]
        have e1 : (b.val : ℤ) - g.rev.val = ((k + 1 : ℕ) : ℤ) := by omega
        have e2 : (g.rev.val : ℤ) - b.val = -((k + 1 : ℕ) : ℤ) := by omega
        rw [e1, e2, zpow_neg, zpow_natCast, ← inv_pow, inv_neg]
        rw [show ∀ u : Rˣ, ((u ^ (k + 1) : Rˣ) : R) = (u : R) ^ k * (u : R) from fun u => by
            rw [Units.val_pow_eq_pow_val, pow_succ],
          show ∀ u : Rˣ, ((u ^ (k + 1) : Rˣ) : R) = (u : R) ^ k * (u : R) from fun u => by
            rw [Units.val_pow_eq_pow_val, pow_succ]]
        simp only [Units.val_neg]
        linear_combination ((qParam n v : R) * (-(↑(qParam n v)⁻¹ : R)) ^ k *
            ↑(qParam n v)⁻¹ * ((qParam n v : R) - ↑(qParam n v)⁻¹)) * hv +
          (((qParam n v : R) - ↑(qParam n v)⁻¹) *
            ((-(↑(qParam n v)⁻¹ : R)) ^ k - (-(qParam n v : R)) ^ k)) * hq
    · simp only [hgh, and_false, if_false, mul_zero, sub_zero]
      rw [Finset.sum_eq_zero fun c _ => by
        rw [if_neg fun e : c = h ∧ c.rev = g => hgh (by rw [← e.2, Fin.rev_rev, e.1])]
        simp, add_zero]
      by_cases hd : g = b.rev ∧ h = b
      · exact absurd (by rw [hd.1, hd.2, Fin.rev_rev]) hgh
      · rw [if_neg hd, if_neg fun e => hd ⟨e.2.symm, e.1.symm⟩]
        simp
  · rw [Finset.sum_eq_zero fun c _ => if_neg fun e => hab e.2, if_neg hab, mixNeg_apply,
      if_neg fun e : h < b ∧ h = g.rev ∧ b = a.rev => hab (by rw [e.2.2, Fin.rev_rev])]
    by_cases hd : g = a ∧ h = b
    · obtain ⟨rfl, rfl⟩ := hd
      rw [if_pos ⟨rfl, rfl⟩, if_neg (fun e => hab (by rw [e, Fin.rev_rev])), if_pos ⟨rfl, rfl⟩]
      linear_combination hv
    · rw [if_neg hd, if_neg fun e => hd ⟨e.2.symm, e.1.symm⟩]
      simp

/-- The constant `a = q ^ ((1 - n) (2 n + 1) / 4)` of a vertex at a wall. -/
def vertexConst (n : ℕ) (v : Rˣ) : Rˣ :=
  v ^ ((((n : ℤ) * (1 - (n : ℤ))) / 2) * (2 * (n : ℤ) + 1))

/-- The weight of a vertex at a right wall: letters from the upper end to the lower one. -/
def vertexOut (v : Rˣ) (w : Fin n → Fin n) : R :=
  ↑(vertexConst n v) * (-(qParam n v : R)) ^ (n * (n - 1) / 2) * signCoeff (qParam n v) w

/-- The weight of a vertex at a left wall: that of a right wall times all the wall constants. -/
def vertexIn (v : Rˣ) (w : Fin n → Fin n) : R :=
  (∏ i : Fin n, (wallConst v i : R)) * vertexOut v w

/-- The sum of the numbers `0, …, n - 1`, counted downwards. -/
theorem sum_rev_val : ∑ i : Fin n, (n - 1 - i.val) = n * (n - 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range fun i => n - 1 - i, Finset.sum_range_reflect (fun i => i) n,
    Finset.sum_range_id]

/-- The product of all the wall constants. -/
theorem prod_wallConst (v : Rˣ) :
    ∏ i : Fin n, wallConst v i =
      v ^ (n * (n - 1)) * (-qParam n v) ^ (n * (n - 1) / 2) := by
  simp only [wallConst, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Finset.prod_pow_eq_pow_sum, sum_rev_val, ← pow_mul, mul_comm (n - 1)]

/-- The constants of a sink and a source at the two walls multiply to `(-q) ^ (n (n - 1) / 2)`. -/
theorem vertexConst_mul_prod_wallConst (v : Rˣ) :
    (vertexConst n v) ^ 2 * (∏ i : Fin n, wallConst v i) *
        (-qParam n v) ^ (2 * (n * (n - 1) / 2)) =
      (-qParam n v) ^ (n * (n - 1) / 2) := by
  obtain ⟨k, hk⟩ : 2 ∣ n * (n - 1) := Nat.two_dvd_mul_sub_one n
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0; simp [vertexConst]
  have hk' : ((n : ℤ) * (1 - (n : ℤ))) / 2 = -(k : ℤ) := by
    have h1 : (n : ℤ) * (1 - (n : ℤ)) = -(k : ℤ) * 2 := by
      have h2 : ((n * (n - 1) : ℕ) : ℤ) = ((2 * k : ℕ) : ℤ) := by rw [hk]
      push_cast [Nat.cast_sub hpos] at h2
      linear_combination -h2
    rw [h1, Int.mul_ediv_cancel _ two_ne_zero]
  rw [prod_wallConst, vertexConst, hk', hk, Nat.mul_div_cancel_left _ two_pos]
  have hN : (-qParam n v) ^ (2 * k) = v ^ (2 * n * (2 * k)) := by
    rw [(even_two_mul k).neg_pow, qParam, ← pow_mul]
  rw [hN, ← zpow_natCast (v ^ _) 2, ← zpow_mul, ← zpow_natCast v (2 * k),
    ← zpow_natCast v (2 * n * (2 * k))]
  set P := (-qParam n v) ^ k with hP
  calc _ = v ^ (-(k : ℤ) * (2 * (n : ℤ) + 1) * ((2 : ℕ) : ℤ)) * v ^ ((2 * k : ℕ) : ℤ) *
        v ^ ((2 * n * (2 * k) : ℕ) : ℤ) * P := by
        simp only [mul_assoc, mul_comm P]
    _ = v ^ (0 : ℤ) * P := by
        rw [← zpow_add, ← zpow_add]
        congr 2
        push_cast
        ring
    _ = P := by rw [zpow_zero, one_mul]

/-- **The relation of a sink joined to a source**: the product of the weights of a vertex at the
two walls is `(-q) ^ (n (n - 1) / 2)` times the signed sum of the positive braids of the
permutations, a crossing weighing `rPos`. -/
theorem vertexOut_mul_vertexIn (v : Rˣ) {L : Equiv.Perm (Fin n) → List (Fin (n - 1))}
    (hperm : ∀ σ, adjPerm (L σ) = σ)
    (hlen : ∀ σ : Equiv.Perm (Fin n), (L σ).length = inversions σ) (w w' : Fin n → Fin n) :
    vertexOut v w * vertexIn v w' = (-(qParam n v : R)) ^ (n * (n - 1) / 2) *
      ∑ σ : Equiv.Perm (Fin n), (-(↑(v ^ 2) * (↑(qParam n v)⁻¹ : R))) ^ inversions σ *
        ((↑(v⁻¹ ^ 2) * (↑(qParam n v)⁻¹ : R)) ^ (L σ).length *
          adjWord (qParam n v : R) (L σ) (bas w') w) := by
  have hv : ((v ^ 2 : Rˣ) : R) * ↑(v⁻¹ ^ 2) = 1 := by rw [← Units.val_mul]; simp
  have h := sum_smul_adjWord_apply (qParam n v) hperm hlen w w'
  simp only [antisymmetrizer, LinearMap.sum_apply, LinearMap.smul_apply, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, smul_eq_mul] at h
  have hsum : (∑ σ : Equiv.Perm (Fin n), (-(↑(v ^ 2) * (↑(qParam n v)⁻¹ : R))) ^ inversions σ *
      ((↑(v⁻¹ ^ 2) * (↑(qParam n v)⁻¹ : R)) ^ (L σ).length *
        adjWord (qParam n v : R) (L σ) (bas w') w)) =
      signCoeff (qParam n v) w * signCoeff (qParam n v) w' := by
    rw [← h]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← hlen, ← mul_assoc, ← mul_pow]
    congr 2
    linear_combination (-(↑(qParam n v)⁻¹ : R) * ↑(qParam n v)⁻¹) * hv
  have hc := congrArg (fun u : Rˣ => (u : R)) (vertexConst_mul_prod_wallConst (n := n) v)
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.coe_prod] at hc
  rw [hsum, vertexIn, vertexOut, vertexOut]
  linear_combination (signCoeff (qParam n v) w * signCoeff (qParam n v) w') * hc

end SLnSkein
