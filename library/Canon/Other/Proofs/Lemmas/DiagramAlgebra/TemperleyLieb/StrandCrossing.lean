import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.StrandShift

/-!
# Crossings in an algebra with a shift

At loop value `-A² - A⁻²` a crossing is the combination `A + A⁻¹ cup cap` of the two ways of
smoothing it. A strand that crosses a bundle carries its idempotent along, multiplies the bundle
grown by the strand by `A ^ a` and an arc with the first strand of the bundle by `-A ^ (-a - 2)`.

## Main definitions

* `Canon.StrandShift.crossing`, `Canon.StrandShift.strandOver`, `Canon.StrandShift.strandBack`,
  `Canon.StrandShift.blockOver`, `Canon.StrandShift.blockBack`.

## Main results

* `Canon.StrandShift.strandOver_mul_sh_projection`
* `Canon.StrandShift.strandOver_mul_sh_projection_succ`,
  `Canon.StrandShift.projection_mul_strandOver_mul_sh_cup`
-/

noncomputable section

namespace Canon.StrandShift

variable {K : Type*} [Field K] {δ : K} {R : Type*} [Ring R] [Algebra K R] (S : StrandShift δ R)
  (A : Kˣ)

/-- The bracket resolution of a crossing of the strands `k` and `k + 1`. -/
def crossing (k : ℕ) : R :=
  (A : K) • 1 + ((A⁻¹ : Kˣ) : K) • S.sh k (S.cup * S.cap)

/-- The strand at `k` moves right across `n` strands. -/
def strandOver (k : ℕ) : ℕ → R
  | 0 => 1
  | n + 1 => crossing S A (k + n) * strandOver k n

/-- The strand behind `n` strands at `k` moves left across them. -/
def strandBack (k : ℕ) : ℕ → R
  | 0 => 1
  | n + 1 => strandBack k n * crossing S A (k + n)

/-- A block of `m` strands at `k` moves right across `n` strands. -/
def blockOver (k : ℕ) : ℕ → ℕ → R
  | 0, _ => 1
  | m + 1, n => blockOver k m n * strandOver S A (k + m) n

/-- A block of `m` strands behind `n` strands at `k` moves left across them. -/
def blockBack : ℕ → ℕ → ℕ → R
  | _, 0, _ => 1
  | k, m + 1, n => blockBack (k + 1) m n * strandBack S A k n

@[simp] theorem strandOver_zero (k : ℕ) : S.strandOver A k 0 = 1 := rfl

theorem strandOver_succ (k n : ℕ) :
    S.strandOver A k (n + 1) = S.crossing A (k + n) * S.strandOver A k n := rfl

@[simp] theorem strandBack_zero (k : ℕ) : S.strandBack A k 0 = 1 := rfl

theorem strandBack_succ (k n : ℕ) :
    S.strandBack A k (n + 1) = S.strandBack A k n * S.crossing A (k + n) := rfl

theorem crossing_eq_sh (k : ℕ) : S.crossing A k = S.sh k (S.crossing A 0) := by
  simp [crossing, map_add, map_smul]

theorem sh_crossing {i k m : ℕ} (h : i + k = m) : S.sh i (S.crossing A k) = S.crossing A m := by
  rw [crossing_eq_sh, crossing_eq_sh _ _ m, S.sh_sh h]

theorem sh_strandOver {i k m : ℕ} (h : i + k = m) (n : ℕ) :
    S.sh i (S.strandOver A k n) = S.strandOver A m n := by
  induction n with
  | zero => exact map_one _
  | succ n ih =>
    rw [strandOver_succ, strandOver_succ, map_mul, ih,
      S.sh_crossing A (show i + (k + n) = m + n by omega)]

theorem isHom_crossing {k n : ℕ} (h : k + 2 ≤ n) : S.IsHom n n (S.crossing A k) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = k + 2 + j := ⟨n - (k + 2), by omega⟩
  have he : S.IsHom (k + 2) (k + 2) (S.sh k (S.cup * S.cap)) :=
    ((isHom_cup S).mul (isHom_cap S)).sh k
  exact ((IsHom.one.smul _).add (he.smul _)).stable j

theorem isHom_strandOver {k n m : ℕ} (h : k + n < m) : S.IsHom m m (S.strandOver A k n) := by
  induction n with
  | zero => exact .one
  | succ n ih => exact (S.isHom_crossing A (by omega)).mul (ih (by omega))

/-- Two moves over adjacent pieces make one. -/
theorem strandOver_add (k m n : ℕ) :
    S.strandOver A k (m + n) = S.strandOver A (k + m) n * S.strandOver A k m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, strandOver_succ, ih, strandOver_succ, mul_assoc, add_assoc]

/-- A strand absorbed by an element killed by the cap leaves the factor `A`. -/
theorem crossing_mul_of_cap {k : ℕ} {x : R} (h : S.sh k S.cap * x = 0) :
    S.crossing A k * x = (A : K) • x := by
  rw [crossing, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, map_mul, mul_assoc, h]
  simp

section Loop

variable {A} (hδ : δ = -qInt (A ^ 2) 2)
include hδ

theorem sq_add_loop_add_sq : (A : K) ^ 2 + δ + ((A⁻¹ : Kˣ) : K) ^ 2 = 0 := by
  rw [hδ, show qInt (A ^ 2) 2 = ((A ^ 2 : Kˣ) : K) + (((A ^ 2)⁻¹ : Kˣ) : K) by
    simp [qInt, qNat, Finset.sum_range_succ]]
  simp [inv_pow]

/-- A kink on an arc is the factor `-A ^ (-3)`. -/
theorem crossing_mul_sh_cup (k : ℕ) :
    S.crossing A k * S.sh k S.cup = (-((A⁻¹ : Kˣ) : K) ^ 3) • S.sh k S.cup := by
  rw [crossing, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, map_mul, mul_assoc,
    sh_cap_mul_sh_cup, mul_smul_comm, mul_one, smul_smul, ← add_smul]
  congr 1
  have h := sq_add_loop_add_sq hδ
  have hA : (A : K) * ((A⁻¹ : Kˣ) : K) = 1 := A.mul_inv
  linear_combination ((A⁻¹ : Kˣ) : K) * h - (A : K) * hA

/-- Crossings with opposite smoothings cancel. -/
theorem crossing_mul_crossing_inv (k : ℕ) : S.crossing A⁻¹ k * S.crossing A k = 1 := by
  have hee : S.sh k (S.cup * S.cap) * S.sh k (S.cup * S.cap) = δ • S.sh k (S.cup * S.cap) := by
    rw [map_mul, mul_assoc, ← mul_assoc (S.sh k S.cap), sh_cap_mul_sh_cup, smul_mul_assoc,
      one_mul, mul_smul_comm]
  rw [crossing, crossing, inv_inv, add_mul, mul_add, mul_add]
  simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hee, smul_smul]
  have h := sq_add_loop_add_sq hδ
  have hA : (A : K) * ((A⁻¹ : Kˣ) : K) = 1 := A.mul_inv
  rw [add_assoc, ← add_smul, ← add_smul, mul_comm ((A⁻¹ : Kˣ) : K), hA, one_smul]
  convert add_zero (1 : R)
  convert zero_smul K (S.sh k (S.cup * S.cap))
  linear_combination h + δ * hA

/-- A strand moves over a cup. -/
theorem crossing_mul_crossing_mul_sh_cup (k : ℕ) :
    S.crossing A (k + 1) * S.crossing A k * S.sh (k + 1) S.cup = S.sh k S.cup := by
  rw [crossing, crossing, map_mul, map_mul, mul_assoc, add_mul _ _ (S.sh (k + 1) S.cup)]
  simp only [smul_mul_assoc, one_mul, mul_assoc, sh_cap_mul_sh_cup_succ, mul_one, mul_add,
    mul_smul_comm, add_mul, sh_cap_mul_sh_cup, sh_succ_cap_mul_sh_cup, smul_add, smul_smul]
  have h := sq_add_loop_add_sq hδ
  have hA : (A : K) * ((A⁻¹ : Kˣ) : K) = 1 := A.mul_inv
  rw [mul_comm ((A⁻¹ : Kˣ) : K) (A : K), hA, one_smul,
    show ∀ a b c d : R, a + b + (c + d) = a + b + d + c from fun a b c d => by abel, ← add_smul,
    ← add_smul]
  convert zero_add (S.sh k S.cup)
  convert zero_smul K (S.sh (k + 1) S.cup)
  linear_combination h + δ * hA

omit hδ in
theorem op_crossing (k : ℕ) : S.op.crossing A k = .op (S.crossing A k) := by
  rw [crossing, crossing, show S.op.cup * S.op.cap = MulOpposite.op (S.cup * S.cap) from rfl,
    op_sh]
  rfl

/-- A strand moves over a cap. -/
theorem sh_cap_mul_crossing_mul_crossing (k : ℕ) :
    S.sh k S.cap * (S.crossing A (k + 1) * S.crossing A k) = S.sh (k + 1) S.cap := by
  rw [crossing, crossing, map_mul, map_mul, ← mul_assoc, mul_add (S.sh k S.cap)]
  simp only [mul_smul_comm, mul_one, ← mul_assoc, sh_cap_mul_sh_cup_succ, one_mul, mul_add,
    smul_mul_assoc, add_mul, sh_cap_mul_sh_cup, sh_succ_cap_mul_sh_cup, smul_add, smul_smul]
  have h := sq_add_loop_add_sq hδ
  have hA : (A : K) * ((A⁻¹ : Kˣ) : K) = 1 := A.mul_inv
  rw [mul_comm ((A⁻¹ : Kˣ) : K) (A : K), hA, one_smul,
    show ∀ a b c d : R, a + b + (c + d) = a + c + d + b from fun a b c d => by abel, ← add_smul,
    ← add_smul]
  convert zero_add (S.sh (k + 1) S.cap)
  convert zero_smul K (S.sh k S.cap)
  linear_combination h

/-- A strand carries an arc pair along. -/
theorem strandOver_mul_sh_cupCap {k i n : ℕ} (h : i + 2 ≤ n) :
    S.strandOver A k n * S.sh (k + 1 + i) (S.cup * S.cap) =
      S.sh (k + i) (S.cup * S.cap) * S.strandOver A k n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge (i + 2) (n + 1) with hi | hi
    · have hc : S.crossing A (k + n) * S.sh (k + i) (S.cup * S.cap) =
          S.sh (k + i) (S.cup * S.cap) * S.crossing A (k + n) := by
        have he : S.IsHom (k + i + 2) (k + i + 2) (S.sh (k + i) (S.cup * S.cap)) :=
          ((isHom_cup S).mul (isHom_cap S)).sh (k + i)
        rw [S.crossing_eq_sh A (k + n),
          he.comm _ (j := k + n - (k + i + 2)) (i := k + n) (k := k + n) (by omega) (by omega)]
      rw [strandOver_succ, mul_assoc, ih (by omega), ← mul_assoc, hc, mul_assoc]
    · obtain rfl : n = i + 1 := by omega
      rw [strandOver_succ, strandOver_succ, mul_assoc (S.crossing A (k + (i + 1))),
        mul_assoc (S.crossing A (k + i)), show k + 1 + i = k + i + 1 by omega,
        (S.isHom_strandOver A (k := k) (n := i) (m := k + i + 1) (by omega)).comm _ (j := 0)
          rfl rfl,
        show k + (i + 1) = k + i + 1 from rfl]
      simp only [map_mul, ← mul_assoc]
      rw [S.crossing_mul_crossing_mul_sh_cup hδ, mul_assoc (S.sh (k + i) S.cup),
        mul_assoc (S.sh (k + i) S.cup), mul_assoc (S.sh (k + i) S.cup),
        mul_assoc (S.sh (k + i) S.cup), mul_assoc (S.sh (k + i) S.cap),
        S.sh_cap_mul_crossing_mul_crossing hδ]

/-- A strand carries an idempotent along. -/
theorem strandOver_mul_sh_projection (q : Kˣ) {k m n : ℕ} (h : m ≤ n) :
    S.strandOver A k n * S.sh (k + 1) (S.projection q m) =
      S.sh k (S.projection q m) * S.strandOver A k n := by
  induction m with
  | zero => simp
  | succ m ih =>
    have ih := ih (by omega)
    have he := fun i (hi : i + 2 ≤ n) => S.strandOver_mul_sh_cupCap hδ (k := k) hi
    rw [projection]
    generalize S.cup * S.cap = E at he ⊢
    rw [map_add, map_add, map_smul, map_smul, map_mul, map_mul, map_mul, map_mul, S.sh_sh rfl,
      S.sh_sh rfl, mul_add, add_mul, ih, mul_smul_comm, smul_mul_assoc]
    rcases m with - | m
    · simp [qInt, qNat]
    · refine congrArg₂ (· + ·) rfl (congrArg _ ?_)
      simp only [Nat.add_sub_cancel, ← mul_assoc]
      rw [ih, mul_assoc _ (S.strandOver A k n), he m (by omega), ← mul_assoc,
        mul_assoc _ (S.strandOver A k n), ih, ← mul_assoc]

end Loop

theorem sh_strandBack {i k m : ℕ} (h : i + k = m) (n : ℕ) :
    S.sh i (S.strandBack A k n) = S.strandBack A m n := by
  induction n with
  | zero => exact map_one _
  | succ n ih =>
    rw [strandBack_succ, strandBack_succ, map_mul, ih,
      S.sh_crossing A (show i + (k + n) = m + n by omega)]

theorem op_strandOver (k n : ℕ) : S.op.strandOver A k n = .op (S.strandBack A k n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [strandOver_succ, strandBack_succ, op_crossing, ih, MulOpposite.op_mul]

theorem isHom_strandBack {k n m : ℕ} (h : k + n < m) : S.IsHom m m (S.strandBack A k n) := by
  induction n with
  | zero => exact .one
  | succ n ih => exact (ih (by omega)).mul (S.isHom_crossing A (by omega))

/-- A strand that returns with the opposite smoothings undoes the move. -/
theorem strandBack_inv_mul_strandOver (hδ : δ = -qInt (A ^ 2) 2) (k n : ℕ) :
    S.strandBack A⁻¹ k n * S.strandOver A k n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [strandBack_succ, strandOver_succ, mul_assoc, ← mul_assoc (S.crossing A⁻¹ _),
      S.crossing_mul_crossing_inv hδ, one_mul, ih]

/-- A strand on its way back carries an idempotent along. -/
theorem strandBack_mul_sh_projection (hδ : δ = -qInt (A ^ 2) 2) (q : Kˣ) {k m n : ℕ}
    (h : m ≤ n) :
    S.strandBack A k n * S.sh k (S.projection q m) =
      S.sh (k + 1) (S.projection q m) * S.strandBack A k n := by
  have h' := S.op.strandOver_mul_sh_projection (A := A) hδ q (k := k) h
  rw [op_strandOver, op_projection, op_sh, op_sh] at h'
  exact (congrArg MulOpposite.unop h').symm

variable {q : Kˣ} (hδ : δ = -qInt q 2) {r : ℕ} (hq : ∀ d : ℕ, 0 < d → d < r → qInt q d ≠ 0)
include hδ hq

/-- A strand crossing a bundle whose idempotent contains it leaves `A ^ a`. -/
theorem strandOver_mul_sh_projection_succ {k a n : ℕ} (han : a ≤ n) (h : n + 1 < r) :
    S.strandOver A k a * S.sh k (S.projection q (n + 1)) =
      (A : K) ^ a • S.sh k (S.projection q (n + 1)) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [strandOver_succ, mul_assoc, ih (by omega), mul_smul_comm,
      S.crossing_mul_of_cap A (S.sh_cap_mul_sh_projection hδ hq h (by omega) (by omega)),
      smul_smul, pow_succ]

omit hδ hq in
theorem qInt_inv_sq_two : qInt ((A⁻¹) ^ 2) 2 = qInt (A ^ 2) 2 := by
  simp [qInt, qNat, Finset.sum_range_succ, add_comm]

variable (hA : q = A ^ 2)
include hA

/-- A strand crossing a bundle on an arc with its first strand leaves `-A ^ (-a - 2)` and an arc
with the last strand. -/
theorem projection_mul_strandOver_mul_sh_cup {k a : ℕ} (h : a + 1 < r) :
    S.sh k (S.projection q (a + 1)) * S.strandOver A k (a + 1) * S.sh k S.cup =
      (-((A⁻¹ : Kˣ) : K) ^ (a + 3)) • (S.sh k (S.projection q (a + 1)) * S.sh (k + a) S.cup) := by
  subst hA
  induction a with
  | zero =>
    simp [strandOver_succ, S.crossing_mul_sh_cup hδ]
  | succ a ih =>
    have hP : S.sh k (S.projection (A ^ 2) (a + 2)) * S.sh k (S.projection (A ^ 2) (a + 1)) =
        S.sh k (S.projection (A ^ 2) (a + 2)) := by
      rw [← map_mul, S.projection_mul_projection hδ hq h (by omega)]
    have hc : S.sh k (S.projection (A ^ 2) (a + 1)) * S.crossing A (k + (a + 1)) =
        S.crossing A (k + (a + 1)) * S.sh k (S.projection (A ^ 2) (a + 1)) := by
      rw [← S.sh_crossing A (show k + (a + 1) = k + (a + 1) from rfl), ← map_mul, ← map_mul,
        S.crossing_eq_sh A (a + 1), S.projection_comm _ _ le_rfl]
    conv_lhs => rw [← hP]
    rw [strandOver_succ, mul_assoc _ (S.sh k (S.projection _ (a + 1))),
        ← mul_assoc _ (S.crossing A _),
      hc, mul_assoc _ (S.sh k (S.projection _ (a + 1))), mul_assoc, mul_assoc (S.crossing A _),
      ih (by omega), mul_smul_comm, mul_smul_comm]
    rw [← mul_assoc (S.crossing A _), ← hc, ← mul_assoc, ← mul_assoc, hP]
    rw [crossing, mul_add, add_mul, mul_smul_comm, mul_smul_comm, mul_one, smul_mul_assoc,
      smul_mul_assoc, S.sh_projection_mul_sh_cup hδ hq h (by omega) (by omega), smul_zero,
      zero_add, map_mul, mul_assoc, mul_assoc, show k + (a + 1) = k + a + 1 from rfl,
      sh_succ_cap_mul_sh_cup, mul_one, smul_smul]
    congr 1
    ring

end Canon.StrandShift

end
