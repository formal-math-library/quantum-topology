import Canon.Other.Proofs.Lemmas.QuantumGroup.QIntAdd
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Temperley–Lieb calculus in an algebra with a shift

An algebra with an endomorphism `shift`, read as a strand put on the left, and two elements `cup`
and `cap` subject to the zigzag, loop and naturality relations carries the Temperley–Lieb
morphisms between all numbers of strands without renumbering: a morphism from `n` to `m` strands
is an element that turns `sh n g` into `sh m g`. A product is a composite, right factor first,
and `f * sh n g` is the juxtaposition of `f` and `g`.

## Main definitions

* `Canon.StrandShift`: the relations.
* `Canon.StrandShift.projection`: Wenzl's recursion for the Jones–Wenzl idempotents.
* `Canon.StrandShift.arcCup`, `Canon.StrandShift.arcCap`: nested cups and caps.

## Main results

* `Canon.StrandShift.sh_projection_mul_sh`: absorption of smaller idempotents.
* `Canon.StrandShift.projection_succ`: the recursion from the other side.
* `Canon.StrandShift.arcCap_mul_projection`: idempotents slide along nested caps.
-/

noncomputable section

namespace Canon

/-- An algebra with a shift endomorphism, a cup and a cap satisfying the relations of strands
with loop value `δ`. -/
structure StrandShift {K : Type*} [CommRing K] (δ : K) (A : Type*) [Ring A] [Algebra K A] where
  /-- A strand put on the left. -/
  shift : A →ₐ[K] A
  /-- The cup on the first two strands. -/
  cup : A
  /-- The cap on the first two strands. -/
  cap : A
  cap_mul_cup : cap * cup = δ • 1
  cap_mul_shift_cup : cap * shift cup = 1
  shift_cap_mul_cup : shift cap * cup = 1
  shift_shift_mul_cup : ∀ g, shift (shift g) * cup = cup * g
  cap_mul_shift_shift : ∀ g, cap * shift (shift g) = g * cap

namespace StrandShift

section Basic

variable {K : Type*} [CommRing K] {δ : K} {A : Type*} [Ring A] [Algebra K A]
  (S : StrandShift δ A)

/-- `n` strands put on the left. -/
def sh : ℕ → A →ₐ[K] A
  | 0 => AlgHom.id K A
  | n + 1 => (sh n).comp S.shift

@[simp] theorem sh_zero (f : A) : S.sh 0 f = f := rfl

theorem sh_succ (n : ℕ) (f : A) : S.sh (n + 1) f = S.sh n (S.shift f) := rfl

theorem sh_add (i j : ℕ) (f : A) : S.sh (i + j) f = S.sh i (S.sh j f) := by
  induction j generalizing f with
  | zero => rfl
  | succ j ih => exact ih (S.shift f)

theorem sh_sh {i j k : ℕ} (h : i + j = k) (f : A) : S.sh i (S.sh j f) = S.sh k f :=
  (h ▸ S.sh_add i j f).symm

theorem sh_succ' (n : ℕ) (f : A) : S.sh (n + 1) f = S.shift (S.sh n f) :=
  (S.sh_sh (add_comm 1 n) f).symm

/-- The element turns a shift by `n` into a shift by `m`. -/
def IsHom (n m : ℕ) (f : A) : Prop := ∀ g, f * S.sh n g = S.sh m g * f

variable {S} {n m k i j : ℕ} {f g : A}

theorem IsHom.one : S.IsHom n n 1 := fun g => by rw [one_mul, mul_one]

theorem IsHom.mul (hg : S.IsHom m k g) (hf : S.IsHom n m f) : S.IsHom n k (g * f) := fun x => by
  rw [mul_assoc, hf, ← mul_assoc, hg, mul_assoc]

theorem IsHom.add (hf : S.IsHom n m f) (hg : S.IsHom n m g) : S.IsHom n m (f + g) := fun x => by
  rw [add_mul, hf, hg, mul_add]

theorem IsHom.smul (c : K) (hf : S.IsHom n m f) : S.IsHom n m (c • f) := fun x => by
  rw [smul_mul_assoc, hf, mul_smul_comm]

theorem IsHom.comm (hf : S.IsHom n m f) (g : A) (hi : n + j = i) (hk : m + j = k) :
    f * S.sh i g = S.sh k g * f := by
  rw [← S.sh_sh hi, ← S.sh_sh hk, hf]

theorem IsHom.stable (hf : S.IsHom n m f) (j : ℕ) : S.IsHom (n + j) (m + j) f :=
  fun g => hf.comm g rfl rfl

theorem IsHom.sh (hf : S.IsHom n m f) (i : ℕ) : S.IsHom (i + n) (i + m) (S.sh i f) := fun g => by
  rw [← S.sh_sh rfl, ← S.sh_sh rfl, ← map_mul, hf, map_mul]

variable (S)

theorem isHom_cup : S.IsHom 0 2 S.cup := fun g => (S.shift_shift_mul_cup g).symm

theorem isHom_cap : S.IsHom 2 0 S.cap := fun g => S.cap_mul_shift_shift g

theorem sh_mul_sh_cup {i j k : ℕ} (g : A) (h : i + j + 2 = k) :
    S.sh k g * S.sh i S.cup = S.sh i S.cup * S.sh (i + j) g :=
  (((isHom_cup S).sh i).comm g (j := j) (by omega) (by omega)).symm

theorem sh_cap_mul_sh {i j k : ℕ} (g : A) (h : i + j + 2 = k) :
    S.sh i S.cap * S.sh k g = S.sh (i + j) g * S.sh i S.cap :=
  ((isHom_cap S).sh i).comm g (j := j) (by omega) (by omega)

theorem sh_cap_mul_sh_cup_succ (i : ℕ) : S.sh i S.cap * S.sh (i + 1) S.cup = 1 := by
  rw [sh_succ, ← map_mul, S.cap_mul_shift_cup, map_one]

theorem sh_succ_cap_mul_sh_cup (i : ℕ) : S.sh (i + 1) S.cap * S.sh i S.cup = 1 := by
  rw [sh_succ, ← map_mul, S.shift_cap_mul_cup, map_one]

theorem sh_cap_mul_sh_cup (i : ℕ) : S.sh i S.cap * S.sh i S.cup = δ • 1 := by
  rw [← map_mul, S.cap_mul_cup, map_smul, map_one]

/-- Reading from top to bottom exchanges cups and caps. -/
def op : StrandShift δ Aᵐᵒᵖ where
  shift := AlgHom.op S.shift
  cup := .op S.cap
  cap := .op S.cup
  cap_mul_cup := MulOpposite.unop_injective (by simpa using S.cap_mul_cup)
  cap_mul_shift_cup := MulOpposite.unop_injective (by simpa using S.shift_cap_mul_cup)
  shift_cap_mul_cup := MulOpposite.unop_injective (by simpa using S.cap_mul_shift_cup)
  shift_shift_mul_cup g := MulOpposite.unop_injective (by simpa using S.cap_mul_shift_shift g.unop)
  cap_mul_shift_shift g := MulOpposite.unop_injective (by simpa using S.shift_shift_mul_cup g.unop)

theorem op_sh (i : ℕ) (f : A) : S.op.sh i (.op f) = .op (S.sh i f) := by
  induction i generalizing f with
  | zero => rfl
  | succ i ih => exact ih (S.shift f)

/-- Nested cups. -/
def arcCup : ℕ → A
  | 0 => 1
  | x + 1 => S.sh x S.cup * arcCup x

/-- Nested caps. -/
def arcCap : ℕ → A
  | 0 => 1
  | x + 1 => arcCap x * S.sh x S.cap

@[simp] theorem arcCup_zero : S.arcCup 0 = 1 := rfl

@[simp] theorem arcCap_zero : S.arcCap 0 = 1 := rfl

theorem arcCup_succ (x : ℕ) : S.arcCup (x + 1) = S.sh x S.cup * S.arcCup x := rfl

theorem arcCap_succ (x : ℕ) : S.arcCap (x + 1) = S.arcCap x * S.sh x S.cap := rfl

theorem arcCap_succ' (x : ℕ) : S.arcCap (x + 1) = S.cap * S.shift (S.arcCap x) := by
  induction x with
  | zero => simp [arcCap]
  | succ x ih =>
    rw [arcCap_succ S (x + 1)]
    conv_lhs => rw [ih]
    rw [arcCap_succ, map_mul, ← sh_succ', mul_assoc]

theorem op_arcCup (x : ℕ) : S.op.arcCup x = .op (S.arcCap x) := by
  induction x with
  | zero => rfl
  | succ x ih =>
    rw [arcCup_succ, arcCap_succ, ih, MulOpposite.op_mul]
    exact congrArg (· * _) (S.op_sh x S.cap)

theorem op_arcCap (x : ℕ) : S.op.arcCap x = .op (S.arcCup x) := by
  induction x with
  | zero => rfl
  | succ x ih =>
    rw [arcCap_succ, arcCup_succ, ih, MulOpposite.op_mul]
    exact congrArg (_ * ·) (S.op_sh x S.cup)

theorem isHom_arcCup (x : ℕ) : S.IsHom 0 (2 * x) (S.arcCup x) := by
  induction x with
  | zero => exact .one
  | succ x ih =>
    have h := ((isHom_cup S).sh x).stable x
    rw [show x + 0 + x = 2 * x by omega, show x + 2 + x = 2 * (x + 1) by omega] at h
    exact h.mul ih

theorem isHom_arcCap (x : ℕ) : S.IsHom (2 * x) 0 (S.arcCap x) := by
  induction x with
  | zero => exact .one
  | succ x ih =>
    have h := ((isHom_cap S).sh x).stable x
    rw [show x + 0 + x = 2 * x by omega, show x + 2 + x = 2 * (x + 1) by omega] at h
    exact ih.mul h

/-- A cup closing the last two of nested caps moves the remaining ones one strand right. -/
theorem arcCap_succ_mul_sh_cup (c : ℕ) :
    S.arcCap (c + 1) * S.sh (2 * c + 1) S.cup = S.shift (S.arcCap c) := by
  rw [arcCap_succ', sh_succ', mul_assoc, ← map_mul,
    (isHom_arcCap S c).comm S.cup (i := 2 * c) (j := 0) (k := 0) rfl rfl, sh_zero, map_mul,
    ← mul_assoc,
    S.cap_mul_shift_cup, one_mul]

/-- Nested caps straighten the inner ones of fewer nested cups. -/
theorem sh_arcCap_add_mul_arcCup (x z : ℕ) :
    S.sh x (S.arcCap (z + x)) * S.arcCup x = S.arcCap z := by
  induction x generalizing z with
  | zero => simp
  | succ x ih =>
    rw [show z + (x + 1) = z + x + 1 by omega, arcCap_succ', map_mul, ← sh_succ, arcCup_succ,
      mul_assoc, ← mul_assoc (S.sh (x + 1 + 1) _), S.sh_mul_sh_cup _ (i := x) (j := 0) rfl,
      add_zero, mul_assoc, ih, ← mul_assoc, sh_succ_cap_mul_sh_cup, one_mul]

/-- A cup in the right half of nested caps is a cap in the left half of fewer. -/
theorem arcCap_mul_sh_cup_right {i j c : ℕ} (h : i + j + 2 = c) :
    S.arcCap c * S.sh (c + i) S.cup = S.arcCap (i + j) * S.sh j S.cap := by
  subst h
  induction j with
  | zero =>
    rw [add_zero, sh_zero, show i + 2 + i = 2 * i + 1 + 1 by omega, arcCap_succ', mul_assoc,
      sh_succ', ← map_mul, arcCap_succ_mul_sh_cup, S.cap_mul_shift_shift]
  | succ j ih =>
    rw [← add_assoc, show i + j + 1 + 2 + i = i + j + 2 + i + 1 by omega,
      show i + j + 1 + 2 = i + j + 2 + 1 by omega, arcCap_succ', sh_succ', mul_assoc, ← map_mul,
      ih, map_mul, ← sh_succ', ← mul_assoc, ← arcCap_succ']

/-- A cup in the left half of nested caps is a cap in the right half of fewer. -/
theorem arcCap_mul_sh_cup_left {i j c : ℕ} (h : i + j + 2 = c) :
    S.arcCap c * S.sh j S.cup = S.arcCap (i + j) * S.sh (i + j + i) S.cap := by
  subst h
  induction i with
  | zero =>
    rw [zero_add, add_zero, arcCap_succ, arcCap_succ, mul_assoc, mul_assoc, sh_succ, ← map_mul,
      ← map_mul, S.shift_cap_mul_cup, mul_one]
  | succ i ih =>
    rw [show i + 1 + j + 2 = i + j + 2 + 1 by omega, show i + 1 + j = i + j + 1 by omega,
      arcCap_succ, mul_assoc, S.sh_mul_sh_cup (i := j) (j := i) (k := i + j + 2) S.cap (by omega),
      ← mul_assoc, ih,
      arcCap_succ, mul_assoc, mul_assoc,
      show i + j + 1 + (i + 1) = i + j + i + 2 by omega,
      S.sh_cap_mul_sh S.cap (i := i + j) (j := i) rfl, add_comm j i]

end Basic

section Projection

variable {K : Type*} [Field K] (q : Kˣ) {δ : K} {A : Type*} [Ring A] [Algebra K A]
  (S : StrandShift δ A)

/-- Wenzl's recursion `P (n + 1) = P n + ([n] / [n + 1]) P n eₙ P n` for the Jones–Wenzl
idempotents at loop value `-[2]`. -/
def projection : ℕ → A
  | 0 => 1
  | n + 1 => projection n + (qInt q n / qInt q (n + 1 : ℕ)) •
      (projection n * S.sh (n - 1) (S.cup * S.cap) * projection n)

@[simp] theorem projection_zero : S.projection q 0 = 1 := rfl

theorem projection_succ' (n : ℕ) :
    S.projection q (n + 1) = S.projection q n + (qInt q n / qInt q (n + 1 : ℕ)) •
      (S.projection q n * S.sh (n - 1) S.cup * (S.sh (n - 1) S.cap * S.projection q n)) := by
  rw [projection, map_mul]
  simp only [mul_assoc]

@[simp] theorem projection_one : S.projection q 1 = 1 := by
  simp [projection, qInt, qNat]

theorem op_projection (n : ℕ) : S.op.projection q n = .op (S.projection q n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : S.op.cup * S.op.cap = MulOpposite.op (S.cup * S.cap) := rfl
    rw [projection, projection, ih, h, op_sh, MulOpposite.op_add, MulOpposite.op_smul,
      MulOpposite.op_mul, MulOpposite.op_mul, mul_assoc]

theorem isHom_projection (n : ℕ) : S.IsHom n n (S.projection q n) := by
  induction n with
  | zero => exact .one
  | succ n ih =>
    rcases n with - | n
    · simpa using IsHom.one (S := S) (n := 1)
    · have he : S.IsHom (n + 2) (n + 2) (S.sh n (S.cup * S.cap)) :=
        ((isHom_cup S).mul (isHom_cap S)).sh n
      exact (ih.stable 1).add ((((ih.stable 1).mul he).mul (ih.stable 1)).smul _)

theorem projection_comm {n i : ℕ} (g : A) (h : n ≤ i) :
    S.projection q n * S.sh i g = S.sh i g * S.projection q n :=
  (isHom_projection q S n).comm g (j := i - n) (by omega) (by omega)

variable {q} (hδ : δ = -qInt q 2) {r : ℕ} (hq : ∀ d : ℕ, 0 < d → d < r → qInt q d ≠ 0)
include hδ hq

theorem loop_add_div {n : ℕ} (h : n + 1 < r) :
    δ + qInt q n / qInt q (n + 1 : ℕ) = -(qInt q (n + 2 : ℕ) / qInt q (n + 1 : ℕ)) := by
  have hne := hq (n + 1) n.succ_pos h
  have h2 := qInt_mul_add_qInt_add q 1 (n + 1 : ℕ)
  rw [show qInt q 1 = 1 by simp [qInt, qNat], show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℕ) by simp,
    show ((n + 1 : ℕ) : ℤ) + 1 = (n + 2 : ℕ) by push_cast; ring, one_mul,
    show (1 : ℤ) + 1 = 2 by norm_num] at h2
  rw [hδ, eq_neg_iff_add_eq_zero]
  field_simp
  linear_combination h2

theorem sh_cap_mul_projection_succ_mul_sh_cup_of_idempotent {n : ℕ} (h : n + 1 < r)
    (hP : S.projection q n * S.projection q n = S.projection q n) :
    S.sh n S.cap * S.projection q (n + 1) * S.sh n S.cup =
      -(qInt q (n + 2 : ℕ) / qInt q (n + 1 : ℕ)) • S.projection q n := by
  rw [← loop_add_div hδ hq h, projection_succ', mul_add, add_mul, add_smul]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [← S.projection_comm q S.cap le_rfl, mul_assoc, sh_cap_mul_sh_cup, mul_smul_comm, mul_one]
  · rw [mul_smul_comm, smul_mul_assoc]
    rcases n with - | n
    · simp [qInt, qNat]
    refine congrArg _ ?_
    simp only [Nat.add_sub_cancel, mul_assoc]
    rw [S.projection_comm q S.cup le_rfl, ← mul_assoc (S.sh n S.cap),
      sh_cap_mul_sh_cup_succ, one_mul, ← mul_assoc (S.sh (n + 1) S.cap),
      ← S.projection_comm q S.cap le_rfl, mul_assoc, ← mul_assoc (S.sh (n + 1) S.cap),
      sh_succ_cap_mul_sh_cup, one_mul, hP]

/-- The idempotents are idempotent and killed by caps above and cups below. -/
theorem projection_spec (n : ℕ) (h : n < r) :
    S.projection q n * S.projection q n = S.projection q n ∧
      ∀ i, i + 2 ≤ n → S.sh i S.cap * S.projection q n = 0 ∧
        S.projection q n * S.sh i S.cup = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with - | n
    · exact ⟨one_mul 1, fun i hi => by omega⟩
    obtain ⟨hP, hkill⟩ := ih n n.lt_succ_self (by omega)
    have kill : ∀ i, i + 2 ≤ n + 1 → S.sh i S.cap * S.projection q (n + 1) = 0 ∧
        S.projection q (n + 1) * S.sh i S.cup = 0 := by
      intro i hi
      rw [projection_succ']
      rcases Nat.lt_or_ge (i + 1) n with hin | hin
      · obtain ⟨h₁, h₂⟩ := hkill i (by omega)
        constructor
        · rw [mul_add, mul_smul_comm, h₁, mul_assoc (S.projection q n),
            ← mul_assoc (S.sh i S.cap), h₁]
          simp
        · rw [add_mul, smul_mul_assoc, h₂]
          simp [mul_assoc, h₂]
      · obtain rfl : n = i + 1 := by omega
        obtain ⟨hP', -⟩ := ih i (by omega) (by omega)
        have hm := S.sh_cap_mul_projection_succ_mul_sh_cup_of_idempotent hδ hq
          (n := i) (by omega) hP'
        have ha : S.projection q i * S.projection q (i + 1) = S.projection q (i + 1) := by
          rw [projection_succ', mul_add, mul_smul_comm, hP']
          simp only [← mul_assoc, hP']
        have hb : S.projection q (i + 1) * S.projection q i = S.projection q (i + 1) := by
          rw [projection_succ', add_mul, smul_mul_assoc, hP']
          simp only [mul_assoc, hP']
        have hk : qInt q (i + 1 : ℕ) / qInt q (i + 1 + 1 : ℕ) *
            -(qInt q (i + 2 : ℕ) / qInt q (i + 1 : ℕ)) = -1 := by
          have := hq (i + 1) (by omega) (by omega)
          have := hq (i + 1 + 1) (by omega) (by omega)
          field_simp
        simp only [Nat.add_sub_cancel]
        constructor
        · rw [mul_add, mul_smul_comm, ← mul_assoc (S.sh i S.cap), ← mul_assoc (S.sh i S.cap), hm,
            smul_mul_assoc, smul_smul, hk, ← mul_assoc, S.projection_comm q S.cap le_rfl,
            mul_assoc, ha]
          simp
        · rw [add_mul, smul_mul_assoc, mul_assoc, mul_assoc (S.sh i S.cap), mul_assoc,
            ← mul_assoc (S.sh i S.cap), hm, mul_smul_comm, mul_smul_comm, smul_smul, hk,
            ← S.projection_comm q S.cup le_rfl, ← mul_assoc, hb]
          simp
    refine ⟨?_, kill⟩
    have hn : S.projection q (n + 1) * S.projection q n = S.projection q (n + 1) := by
      rw [projection_succ', add_mul, smul_mul_assoc, hP]
      simp only [mul_assoc, hP]
    conv_lhs => arg 2; rw [projection_succ']
    rw [mul_add, hn, mul_smul_comm]
    simp only [← mul_assoc, hn]
    rcases n with - | n
    · simp [qInt, qNat]
    · simp only [Nat.add_sub_cancel]
      rw [(kill n le_rfl).2]
      simp

theorem projection_mul_self {n : ℕ} (h : n < r) :
    S.projection q n * S.projection q n = S.projection q n :=
  (S.projection_spec hδ hq n h).1

theorem sh_cap_mul_projection_succ_mul_sh_cup {n : ℕ} (h : n + 1 < r) :
    S.sh n S.cap * S.projection q (n + 1) * S.sh n S.cup =
      -(qInt q (n + 2 : ℕ) / qInt q (n + 1 : ℕ)) • S.projection q n :=
  S.sh_cap_mul_projection_succ_mul_sh_cup_of_idempotent hδ hq h
    (S.projection_mul_self hδ hq (by omega))

theorem sh_projection_mul_sh_cup {i k n : ℕ} (hn : n < r) (h₁ : i ≤ k) (h₂ : k + 2 ≤ i + n) :
    S.sh i (S.projection q n) * S.sh k S.cup = 0 := by
  rw [← S.sh_sh (show i + (k - i) = k by omega), ← map_mul,
    ((S.projection_spec hδ hq n hn).2 _ (by omega)).2, map_zero]

theorem projection_mul_sh_cup {k n : ℕ} (hn : n < r) (h : k + 2 ≤ n) :
    S.projection q n * S.sh k S.cup = 0 :=
  ((S.projection_spec hδ hq n hn).2 _ h).2

theorem sh_cap_mul_sh_projection {i k n : ℕ} (hn : n < r) (h₁ : i ≤ k) (h₂ : k + 2 ≤ i + n) :
    S.sh k S.cap * S.sh i (S.projection q n) = 0 := by
  rw [← S.sh_sh (show i + (k - i) = k by omega), ← map_mul,
    ((S.projection_spec hδ hq n hn).2 _ (by omega)).1, map_zero]

theorem sh_cap_mul_projection {k n : ℕ} (hn : n < r) (h : k + 2 ≤ n) :
    S.sh k S.cap * S.projection q n = 0 :=
  ((S.projection_spec hδ hq n hn).2 _ h).1

omit hδ hq in
/-- An element that kills the cups on a block absorbs the idempotent of that block. -/
theorem mul_sh_projection_of_forall {j : ℕ} {x : A} :
    ∀ {m : ℕ}, (∀ i, i + 2 ≤ m → x * S.sh (j + i) S.cup = 0) →
      x * S.sh j (S.projection q m) = x
  | 0, _ => by simp
  | m + 1, h => by
    have ih : x * S.sh j (S.projection q m) = x :=
      mul_sh_projection_of_forall fun i hi => h i (by omega)
    rw [projection_succ', map_add, map_smul, map_mul, map_mul, mul_add, mul_smul_comm,
      ← mul_assoc, ← mul_assoc, ih]
    rcases m with - | m
    · simp [qInt, qNat]
    · simp only [Nat.add_sub_cancel]
      rw [S.sh_sh rfl, h m le_rfl]
      simp

omit hδ hq in
/-- An element killed by the caps on a block absorbs the idempotent of that block. -/
theorem sh_projection_mul_of_forall {j m : ℕ} {x : A}
    (h : ∀ i, i + 2 ≤ m → S.sh (j + i) S.cap * x = 0) :
    S.sh j (S.projection q m) * x = x := by
  have h' := S.op.mul_sh_projection_of_forall (q := q) (j := j) (m := m) (x := .op x) fun i hi =>
    MulOpposite.unop_injective (by simpa [op_sh, show S.op.cup = .op S.cap from rfl] using h i hi)
  rw [op_projection, op_sh] at h'
  exact congrArg MulOpposite.unop h'

/-- An idempotent absorbs a smaller one from the right. -/
theorem sh_projection_mul_sh {i j m n : ℕ} (hn : n < r) (h₁ : i ≤ j) (h₂ : j + m ≤ i + n) :
    S.sh i (S.projection q n) * S.sh j (S.projection q m) = S.sh i (S.projection q n) :=
  S.mul_sh_projection_of_forall fun k hk =>
    S.sh_projection_mul_sh_cup hδ hq hn (by omega) (by omega)

/-- An idempotent absorbs a smaller one from the left. -/
theorem sh_mul_sh_projection {i j m n : ℕ} (hn : n < r) (h₁ : i ≤ j) (h₂ : j + m ≤ i + n) :
    S.sh j (S.projection q m) * S.sh i (S.projection q n) = S.sh i (S.projection q n) :=
  S.sh_projection_mul_of_forall fun k hk =>
    S.sh_cap_mul_sh_projection hδ hq hn (by omega) (by omega)

theorem projection_mul_sh {j m n : ℕ} (hn : n < r) (h : j + m ≤ n) :
    S.projection q n * S.sh j (S.projection q m) = S.projection q n :=
  S.sh_projection_mul_sh hδ hq hn (i := 0) (Nat.zero_le _) (by omega)

theorem sh_mul_projection {j m n : ℕ} (hn : n < r) (h : j + m ≤ n) :
    S.sh j (S.projection q m) * S.projection q n = S.projection q n :=
  S.sh_mul_sh_projection hδ hq hn (i := 0) (Nat.zero_le _) (by omega)

theorem projection_mul_projection {m n : ℕ} (hn : n < r) (h : m ≤ n) :
    S.projection q n * S.projection q m = S.projection q n :=
  S.projection_mul_sh hδ hq hn (j := 0) (by omega)

theorem projection_mul_projection' {m n : ℕ} (hn : n < r) (h : m ≤ n) :
    S.projection q m * S.projection q n = S.projection q n :=
  S.sh_mul_projection hδ hq hn (j := 0) (by omega)

/-- Wenzl's recursion from the other side. -/
theorem projection_succ : ∀ {n : ℕ}, n + 1 < r →
    S.projection q (n + 1) = S.shift (S.projection q n) + (qInt q n / qInt q (n + 1 : ℕ)) •
      (S.shift (S.projection q n) * S.cup * (S.cap * S.shift (S.projection q n))) := by
  intro n
  induction n with
  | zero => intro _; simp [projection, qInt, qNat]
  | succ n ih =>
    intro h
    set R := S.shift (S.projection q (n + 1))
    set k := qInt q (n + 1 : ℕ) / qInt q (n + 1 + 1 : ℕ)
    set Q := R + k • (R * S.cup * (S.cap * R))
    have hR : S.projection q (n + 1 + 1) * R = S.projection q (n + 1 + 1) :=
      S.projection_mul_sh hδ hq h (j := 1) (by omega)
    have hleft : S.projection q (n + 1 + 1) * Q = S.projection q (n + 1 + 1) := by
      rw [mul_add, mul_smul_comm]
      simp only [← mul_assoc, hR]
      rw [show S.cup = S.sh 0 S.cup from rfl, S.projection_mul_sh_cup hδ hq h (by omega)]
      simp
    have hcap : ∀ i, i + 2 ≤ n + 1 + 1 → S.sh (0 + i) S.cap * Q = 0 := by
      rintro (- | i) hi
      · have hnat : ∀ g : A, S.cap * S.shift (S.shift g) = g * S.cap := S.cap_mul_shift_shift
        have hm : S.cap * R * S.cup =
            -(qInt q (n + 2 : ℕ) / qInt q (n + 1 : ℕ)) • S.projection q n := by
          simp only [R, ← loop_add_div hδ hq (n := n) (by omega)]
          rw [ih (by omega), map_add, map_smul, map_mul, map_mul, map_mul, mul_add, add_mul,
            add_smul, mul_smul_comm, smul_mul_assoc]
          refine congrArg₂ (· + ·) ?_ (congrArg _ ?_)
          · rw [hnat, mul_assoc, S.cap_mul_cup, mul_smul_comm, mul_one]
          · simp only [mul_assoc]
            rw [← mul_assoc S.cap (S.shift (S.shift _)), hnat, S.shift_shift_mul_cup,
              mul_assoc, ← mul_assoc S.cap, S.cap_mul_shift_cup, one_mul,
              ← mul_assoc (S.shift S.cap), S.shift_cap_mul_cup, one_mul,
              S.projection_mul_self hδ hq (by omega)]
        have ha : S.shift (S.shift (S.projection q n)) * R = R := by
          rw [← map_mul]
          exact congrArg S.shift (S.sh_mul_projection hδ hq (by omega) (j := 1) (by omega))
        have hk : k * -(qInt q (n + 2 : ℕ) / qInt q (n + 1 : ℕ)) = -1 := by
          have := hq (n + 1) (by omega) (by omega)
          have := hq (n + 1 + 1) (by omega) h
          simp only [k]
          field_simp
        rw [mul_add, mul_smul_comm, add_zero, sh_zero]
        simp only [← mul_assoc]
        rw [hm, smul_mul_assoc, smul_mul_assoc, smul_smul, hk, ← hnat, mul_assoc, ha]
        simp
      · have hz : S.sh (0 + (i + 1)) S.cap * R = 0 :=
          S.sh_cap_mul_sh_projection hδ hq (by omega) (i := 1) (by omega) (by omega)
        rw [mul_add, mul_smul_comm]
        simp only [← mul_assoc]
        rw [hz]
        simp
    exact hleft.symm.trans (S.sh_projection_mul_of_forall hcap)

/-- An idempotent slides along nested caps. -/
theorem arcCap_mul_projection {c : ℕ} (h : c < r) :
    S.arcCap c * S.projection q c = S.arcCap c * S.sh c (S.projection q c) := by
  have h₁ : S.arcCap c * S.projection q c * S.sh c (S.projection q c) =
      S.arcCap c * S.projection q c := by
    refine S.mul_sh_projection_of_forall fun i hi => ?_
    rw [mul_assoc, S.projection_comm q S.cup (by omega), ← mul_assoc,
      S.arcCap_mul_sh_cup_right (j := c - 2 - i) (by omega), mul_assoc,
      S.sh_cap_mul_projection hδ hq h (by omega), mul_zero]
  have h₂ : S.arcCap c * S.sh c (S.projection q c) * S.sh 0 (S.projection q c) =
      S.arcCap c * S.sh c (S.projection q c) := by
    refine S.mul_sh_projection_of_forall fun i hi => ?_
    rw [zero_add, mul_assoc, S.sh_mul_sh_cup _ (i := i) (j := c - 2 - i) (by omega), ← mul_assoc,
      S.arcCap_mul_sh_cup_left (i := c - 2 - i) (by omega), mul_assoc,
      S.sh_cap_mul_sh_projection hδ hq h (by omega) (by omega), mul_zero]
  rw [← h₁, ← h₂, sh_zero, mul_assoc, mul_assoc, S.projection_comm q _ le_rfl]

/-- An idempotent slides along nested cups. -/
theorem projection_mul_arcCup {c : ℕ} (h : c < r) :
    S.projection q c * S.arcCup c = S.sh c (S.projection q c) * S.arcCup c := by
  have h' := S.op.arcCap_mul_projection hδ hq h
  rw [op_arcCap, op_projection, op_sh] at h'
  exact congrArg MulOpposite.unop h'

omit hδ hq in
/-- Closing all strands of an idempotent gives `(-1) ^ n [n + 1]`. -/
theorem arcCap_mul_projection_mul_arcCup (hδ : δ = -qInt q 2)
    (hq : ∀ d : ℕ, 0 < d → d < r → qInt q d ≠ 0) : ∀ {n : ℕ}, n < r →
    S.arcCap n * S.projection q n * S.arcCup n = ((-1) ^ n * qInt q (n + 1 : ℕ)) • 1
  | 0, _ => by simp [qInt, qNat]
  | n + 1, h => by
    have ih := arcCap_mul_projection_mul_arcCup hδ hq (n := n) (by omega)
    rw [arcCap_succ, arcCup_succ]
    simp only [mul_assoc]
    rw [← mul_assoc (S.projection q (n + 1)), ← mul_assoc (S.sh n S.cap),
      ← mul_assoc (S.sh n S.cap), S.sh_cap_mul_projection_succ_mul_sh_cup hδ hq h,
      smul_mul_assoc, mul_smul_comm, ← mul_assoc, ih, smul_smul]
    have := hq (n + 1) n.succ_pos h
    congr 1
    field_simp
    ring

end Projection

end StrandShift

end Canon
