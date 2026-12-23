import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.StrandCrossing
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.TetrahedralNet

/-!
# Recoupling one strand

In an algebra with a shift, a strand between two bundles that meet below is expanded in the two
ways of joining it to the bundle on its right, and back; a strand behind two bundles in the two
ways of joining it to the bundle on its left, and back. The coefficients are ratios of quantum
integers.

## Main results

* `Canon.StrandShift.fork_eq_right_join`, `Canon.StrandShift.fork_mul_fork_eq_right_join`
* `Canon.StrandShift.fork_eq_left_split`, `Canon.StrandShift.sh_fork_mul_fork_eq_left_split`
* `Canon.StrandShift.fork_mul_projection_eq_behind`, `Canon.StrandShift.fork_mul_fork_eq_behind`
-/

noncomputable section

namespace Canon.StrandShift

variable {K : Type*} [Field K] {q : Kˣ} {δ : K} {R : Type*} [Ring R] [Algebra K R]
  (S : StrandShift δ R) (hδ : δ = -qInt q 2) {r : ℕ} (hq : ∀ d : ℕ, 0 < d → d < r → qInt q d ≠ 0)
include hδ hq

/-- A strand added on the left splits off the idempotent. -/
theorem shift_projection_eq {n : ℕ} (h : n + 1 < r) :
    S.shift (S.projection q n) = S.projection q (n + 1) - (qInt q n / qInt q (n + 1 : ℕ)) •
      (S.shift (S.projection q n) * S.cup * (S.cap * S.shift (S.projection q n))) :=
  eq_sub_of_add_eq (S.projection_succ hδ hq h).symm

omit hδ hq in
/-- A strand added on the right splits off the idempotent. -/
theorem projection_eq_sub (n : ℕ) :
    S.projection q n = S.projection q (n + 1) - (qInt q n / qInt q (n + 1 : ℕ)) •
      (S.projection q n * S.sh (n - 1) S.cup * (S.sh (n - 1) S.cap * S.projection q n)) :=
  eq_sub_of_add_eq (S.projection_succ' q n).symm

omit hδ hq in
/-- The fork that joins a strand on the left to an arc. -/
theorem sh_fork_zero_one_mul {p a : ℕ} {x : R}
    (hx : S.sh p (S.projection q a) * x = x) :
    S.sh p (S.fork q 0 1 a) * x =
      S.sh (p + 1) (S.projection q (a + 1)) * S.sh p S.cup * x := by
  rw [S.fork_eq q (zero_add 1) (add_comm 1 a) (zero_add a), projection_one, one_mul,
    show S.arcCup 1 = S.cup by simp [arcCup_succ], sh_zero, map_mul, map_mul, S.sh_sh rfl,
    mul_assoc, hx]

omit hδ hq in
/-- The fork that joins a strand on the right to an arc. -/
theorem sh_fork_one_zero_mul {p a : ℕ} {x : R}
    (hx : S.sh p (S.projection q a) * x = x) :
    S.sh p (S.fork q a 1 0) * x =
      S.sh p (S.projection q (a + 1)) * S.sh (p + a) S.cup * x := by
  rw [S.fork_eq q rfl (add_zero 1) (add_zero a), projection_one, map_one, mul_one,
    show S.arcCup 1 = S.cup by simp [arcCup_succ], map_mul, map_mul, S.sh_sh rfl, mul_assoc, hx]

/-- A strand in front of a bundle joins it: the fork that rises on the left. -/
theorem fork_eq_right_join {x y z p a : ℕ} (hp : x + y = p + 1) (ha : y + z = a + 1)
    (h₁ : p + 2 < r) (h₂ : a + 2 < r) (h₃ : x + z < r) :
    S.fork q x y z = (qInt q (x : ℕ) / qInt q (p + 1 : ℕ)) • S.fork q (x - 1) y (z + 1) +
      (qInt q (y : ℕ) * qInt q (x + y + z + 1 : ℕ) /
        (qInt q (p + 1 : ℕ) * qInt q (a + 1 + 1 : ℕ))) •
          (S.sh p (S.fork q 0 1 a) * S.fork q x (y - 1) z) := by
  have hL : S.projection q p * S.fork q x y z = S.fork q x y z := by
    rw [← S.projection_mul_fork hδ hq hp (by omega), ← mul_assoc,
      S.projection_mul_projection' hδ hq (by omega) (by omega)]
  have hR : S.sh p (S.shift (S.projection q (a + 1))) * S.fork q x y z = S.fork q x y z := by
    rw [← sh_succ]
    exact S.sh_projection_mul_fork hδ hq hp ha (by omega)
  have hlow : S.sh p (S.projection q (a + 1 + 1)) * S.fork q x y z =
      (qInt q (x : ℕ) / qInt q (p + 1 : ℕ)) • S.fork q (x - 1) y (z + 1) := by
    conv_lhs => rw [← hL, ← mul_assoc, ← S.projection_comm q _ le_rfl]
    exact S.projection_mul_fork_lower hδ hq hp ha (by omega) (by omega) h₃
  have hclose : S.sh p S.cap * S.fork q x y z =
      -(qInt q (y : ℕ) * qInt q (x + y + z + 1 : ℕ) /
          (qInt q (p + 1 : ℕ) * qInt q (a + 1 : ℕ))) • S.fork q x (y - 1) z := by
    rw [← S.projection_mul_fork_close hδ hq hp ha (by omega) (by omega) h₃]
    have hR' : S.sh (p + 2) (S.projection q a) * S.fork q x y z = S.fork q x y z := by
      conv_lhs => rw [← hR, ← sh_succ, ← mul_assoc]
      rw [S.sh_mul_sh_projection hδ hq (by omega) (by omega) (by omega), sh_succ, hR]
    conv_lhs => rw [← hL, ← hR', ← mul_assoc, ← mul_assoc]
    rw [← S.projection_comm q S.cap le_rfl, mul_assoc (S.projection q p),
      S.sh_cap_mul_sh _ (j := 0) rfl, add_zero, ← mul_assoc]
  conv_lhs => rw [← hR, S.shift_projection_eq hδ hq (by omega), map_sub, map_smul, sub_mul,
    smul_mul_assoc, hlow, map_mul, map_mul, map_mul, ← sh_succ, mul_assoc, mul_assoc (S.sh p _),
    sh_succ S p (S.projection q (a + 1)), hR, hclose, mul_smul_comm, smul_smul]
  rcases y with - | y
  · simp [qInt, qNat]
  · rw [Nat.add_sub_cancel, S.sh_fork_zero_one_mul
      (S.sh_projection_mul_fork hδ hq (show x + y = p by omega) (show y + z = a by omega)
        (by omega)), ← sh_succ, sub_eq_add_neg, ← neg_smul]
    congr 2
    have := hq (a + 1) (by omega) (by omega)
    field_simp

/-- A strand in front of a bundle joins it: the fork that falls on the left. -/
theorem fork_mul_fork_eq_right_join {x y z p a : ℕ} (hp : x + y = p) (ha : y + z = a)
    (h₁ : p + 2 < r) (h₂ : a + 2 < r) (h₃ : x + z < r) :
    S.fork q p 1 0 * S.fork q x y z = S.fork q x (y + 1) z -
      (qInt q (z : ℕ) / qInt q (a + 1 : ℕ)) •
        (S.sh (p + 1) (S.fork q 0 1 (a - 1)) * S.fork q (x + 1) y (z - 1)) := by
  have hR : S.sh p (S.projection q a) * S.fork q x y z = S.fork q x y z :=
    S.sh_projection_mul_fork hδ hq hp ha (by omega)
  have hL : S.projection q p * S.fork q x y z = S.fork q x y z :=
    S.projection_mul_fork hδ hq hp (by omega)
  set P := S.projection q (p + 1) with hP
  set Q := S.sh (p + 2) (S.projection q a) with hQ
  have h0 : S.fork q p 1 0 * S.fork q x y z = P * (Q * (S.sh p S.cup * S.fork q x y z)) := by
    rw [S.fork_eq q rfl (add_zero 1) (add_zero p), projection_one, map_one, mul_one,
      show S.arcCup 1 = S.cup by simp [arcCup_succ], mul_assoc, mul_assoc, hL, ← mul_assoc Q,
      hQ, S.sh_mul_sh_cup _ (j := 0) rfl, add_zero, mul_assoc, hR]
  have h1 : P * (S.sh (p + 1) (S.projection q (a + 1)) * (S.sh p S.cup * S.fork q x y z)) =
      S.fork q x (y + 1) z := by
    rw [← mul_assoc, S.projection_comm q _ le_rfl, ← mul_assoc]
    subst hp ha
    exact (S.fork_succ hδ hq x y z (by omega) (by omega)).symm
  have h2 : S.sh (p + 1) S.cap * (Q * (S.sh p S.cup * S.fork q x y z)) = S.fork q x y z := by
    rw [← mul_assoc Q, hQ, S.sh_mul_sh_cup _ (j := 0) rfl, add_zero, mul_assoc, hR, ← mul_assoc,
      sh_succ_cap_mul_sh_cup, one_mul]
  conv_lhs => rw [h0, hQ, sh_succ S (p + 1), S.shift_projection_eq hδ hq (by omega), map_sub,
    map_smul, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, h1, map_mul, map_mul, map_mul,
    ← sh_succ, ← hQ, mul_assoc, mul_assoc (S.sh (p + 1) S.cap), h2]
  rcases a with - | a
  · obtain rfl : z = 0 := by omega
    simp [qInt, qNat]
  · congr 1
    have hraise : P * (S.sh (p + 1) (S.projection q a) * S.fork q x y z) =
        (qInt q (z : ℕ) / qInt q (a + 1 : ℕ)) • S.fork q (x + 1) y (z - 1) := by
      rw [← mul_assoc]
      exact S.projection_mul_fork_raise hδ hq hp ha (by omega) (by omega) h₃
    have hc : P * (Q * S.sh (p + 1) S.cup * S.fork q x y z) =
        Q * S.sh (p + 1) S.cup * (P * (S.sh (p + 1) (S.projection q a) * S.fork q x y z)) := by
      have hQa : Q * S.sh (p + 1) S.cup * S.sh (p + 1) (S.projection q a) =
          Q * S.sh (p + 1) S.cup := by
        rw [hQ, mul_assoc, ← S.sh_mul_sh_cup _ (i := p + 1) (j := 0) (show p + 1 + 0 + 2 = p + 3
          from rfl), ← mul_assoc, S.sh_projection_mul_sh hδ hq (by omega) (by omega) (by omega)]
      conv_lhs => rw [← hQa]
      simp only [mul_assoc, hP, hQ]
      rw [← mul_assoc (S.projection q (p + 1)) (S.sh (p + 2) _),
        S.projection_comm q _ (show p + 1 ≤ p + 2 by omega), mul_assoc,
        ← mul_assoc (S.projection q (p + 1)) (S.sh (p + 1) S.cup), S.projection_comm q _ le_rfl,
        mul_assoc]
    rw [hc, hraise, mul_smul_comm, smul_smul, Nat.add_sub_cancel]
    rcases z with - | z
    · simp [qInt, qNat]
    · rw [hQ, Nat.add_sub_cancel, S.sh_fork_zero_one_mul (S.sh_projection_mul_fork hδ hq
        (show x + 1 + y = p + 1 by omega) (show y + z = a by omega) (by omega))]
      congr 1
      have := hq (a + 1) (by omega) (by omega)
      field_simp

/-- A strand joined to the bundle on its right splits off: the bundle grown by the strand. -/
theorem fork_eq_left_split {x y z p a : ℕ} (hp : x + y = p) (ha : y + z = a + 1)
    (h₁ : p + 2 < r) (h₂ : a + 2 < r) (h₃ : x + z < r) :
    S.fork q x y z = (qInt q (z : ℕ) / qInt q (a + 1 : ℕ)) • S.fork q (x + 1) y (z - 1) +
      (qInt q (y : ℕ) * qInt q (x + y + z + 1 : ℕ) /
        (qInt q (p + 1 : ℕ) * qInt q (a + 1 : ℕ))) •
          (S.fork q (p - 1) 1 0 * S.fork q x (y - 1) z) := by
  have hR : S.sh (p + 1) (S.projection q a) * S.fork q x y z = S.fork q x y z := by
    conv_lhs => rw [← S.sh_projection_mul_fork hδ hq hp ha (by omega), ← mul_assoc,
      S.sh_mul_sh_projection hδ hq (by omega) (by omega) (by omega)]
    exact S.sh_projection_mul_fork hδ hq hp ha (by omega)
  have hL : S.projection q p * S.fork q x y z = S.fork q x y z :=
    S.projection_mul_fork hδ hq hp (by omega)
  have hraise := S.projection_mul_fork_raise hδ hq hp ha (by omega) (by omega) h₃
  rw [mul_assoc, hR] at hraise
  rcases p with - | p
  · obtain ⟨rfl, rfl⟩ : x = 0 ∧ y = 0 := by omega
    have hP : S.projection q (0 + 1) = 1 := S.projection_one q
    rw [hP, one_mul] at hraise
    rw [← hraise]
    simp [qInt, qNat]
  · have hclose : S.sh p S.cap * S.fork q x y z =
        -(qInt q (y : ℕ) * qInt q (x + y + z + 1 : ℕ) /
          (qInt q (p + 1 : ℕ) * qInt q (a + 1 : ℕ))) • S.fork q x (y - 1) z := by
      rw [← S.projection_mul_fork_close hδ hq hp ha (by omega) (by omega) h₃]
      have hR' : S.sh (p + 2) (S.projection q a) * S.fork q x y z = S.fork q x y z := hR
      have hL' : S.projection q p * S.fork q x y z = S.fork q x y z := by
        conv_lhs => rw [← hL, ← mul_assoc, S.projection_mul_projection' hδ hq (by omega) (by omega)]
        exact hL
      conv_lhs => rw [← hL', ← hR', ← mul_assoc, ← mul_assoc]
      rw [← S.projection_comm q S.cap le_rfl, mul_assoc (S.projection q p),
        S.sh_cap_mul_sh _ (j := 0) rfl, add_zero, ← mul_assoc]
    conv_lhs => rw [← hL, S.projection_eq_sub (q := q) (p + 1), sub_mul, smul_mul_assoc, hraise,
      show p + 1 - 1 = p from rfl, mul_assoc, mul_assoc (S.sh p S.cap), hL, hclose, mul_smul_comm,
      smul_smul]
    rcases y with - | y
    · simp [qInt, qNat]
    · have hc : S.fork q p 1 0 * S.fork q x y z =
          S.projection q (p + 1) * S.sh p S.cup * S.fork q x y z := by
        rw [S.fork_eq q rfl (add_zero 1) (add_zero p), projection_one, map_one, mul_one,
          show S.arcCup 1 = S.cup by simp [arcCup_succ],
          mul_assoc _ (S.projection q p),
          S.projection_mul_fork hδ hq (show x + y = p by omega) (by omega)]
      rw [show p + 1 - 1 = p from rfl, Nat.add_sub_cancel, hc, sub_eq_add_neg, ← neg_smul]
      congr 2
      have := hq (p + 1) (by omega) (by omega)
      field_simp

/-- An arc from a strand to the bundle on its right splits off on the left. -/
theorem sh_fork_mul_fork_eq_left_split {x y z p a : ℕ} (hp : x + y = p) (ha : y + z = a)
    (h₁ : p + 2 < r) (h₂ : a + 2 < r) (h₃ : x + z < r) :
    S.sh p (S.fork q 0 1 a) * S.fork q x y z = S.fork q x (y + 1) z -
      (qInt q (x : ℕ) / qInt q (p + 1 : ℕ)) •
        (S.fork q (p - 1) 1 0 * S.fork q (x - 1) y (z + 1)) := by
  have hR : S.sh p (S.projection q a) * S.fork q x y z = S.fork q x y z :=
    S.sh_projection_mul_fork hδ hq hp ha (by omega)
  have hL : S.projection q p * S.fork q x y z = S.fork q x y z :=
    S.projection_mul_fork hδ hq hp (by omega)
  rw [S.sh_fork_zero_one_mul hR]
  have hL' : S.projection q p * (S.sh (p + 1) (S.projection q (a + 1)) * S.sh p S.cup *
      S.fork q x y z) = S.sh (p + 1) (S.projection q (a + 1)) * S.sh p S.cup * S.fork q x y z := by
    rw [← mul_assoc, ← mul_assoc, S.projection_comm q _ (show p ≤ p + 1 by omega),
      mul_assoc _ (S.projection q p), S.projection_comm q _ le_rfl, mul_assoc,
          mul_assoc _ _ (S.fork q x y z),
      hL, ← mul_assoc]
  have hfirst : S.projection q (p + 1) * (S.sh (p + 1) (S.projection q (a + 1)) * S.sh p S.cup *
      S.fork q x y z) = S.fork q x (y + 1) z := by
    rw [← mul_assoc, ← mul_assoc, S.projection_comm q _ le_rfl]
    subst hp ha
    exact (S.fork_succ hδ hq x y z (by omega) (by omega)).symm
  conv_lhs => rw [← hL', S.projection_eq_sub (q := q) p, sub_mul, smul_mul_assoc, hfirst]
  rcases p with - | p
  · obtain rfl : x = 0 := by omega
    simp [qInt, qNat]
  · rw [show p + 1 - 1 = p from rfl]
    have hz : S.sh p S.cap * S.projection q (p + 1) * (S.sh (p + 1 + 1) (S.projection q (a + 1)) *
        S.sh (p + 1) S.cup * S.fork q x y z) =
        S.sh p (S.projection q (a + 1)) * S.fork q x y z := by
      rw [mul_assoc, hL', ← mul_assoc, ← mul_assoc, S.sh_cap_mul_sh _ (j := 0) rfl, add_zero,
        mul_assoc (S.sh p _), sh_cap_mul_sh_cup_succ, mul_one]
    have hlow : S.sh p (S.projection q (a + 1)) * S.fork q x y z =
        (qInt q (x : ℕ) / qInt q (p + 1 : ℕ)) • S.fork q (x - 1) y (z + 1) := by
      conv_lhs => rw [← hL, ← mul_assoc]
      rw [← S.projection_mul_fork_lower hδ hq hp ha (by omega) (by omega) h₃,
        S.projection_comm q (S.projection q (a + 1)) le_rfl, mul_assoc, mul_assoc, hL,
        ← S.projection_mul_fork hδ hq hp (by omega : p + 1 < r), ← mul_assoc (S.projection q p),
        S.projection_mul_projection' hδ hq (by omega) (by omega)]
    rw [mul_assoc (S.projection q (p + 1) * _), hz, hlow, mul_smul_comm, smul_smul]
    rcases x with - | x
    · simp [qInt, qNat]
    · rw [S.fork_eq q rfl (add_zero 1) (add_zero p), projection_one, map_one, mul_one,
        show S.arcCup 1 = S.cup by simp [arcCup_succ], mul_assoc _ (S.projection q p),
        S.projection_mul_fork hδ hq (show x + 1 - 1 + y = p by omega) (by omega)]
      congr 2
      have := hq (p + 1) (by omega) (by omega)
      field_simp

/-- A cap from the right bundle to a strand behind it bends the last strand of the bundle down. -/
theorem sh_cap_mul_fork_mul_projection {x y z p b : ℕ} (hp : x + y = p) (hb : y + z = b + 1)
    (h₁ : p + 1 < r) (h₂ : b + 2 < r) (h₃ : x + z + 2 < r) :
    S.sh (p + b) S.cap * S.fork q x y z * S.projection q (x + z + 1) =
      (qInt q (y : ℕ) / qInt q (b + 1 : ℕ)) • S.fork q (x + 1) (y - 1) z := by
  subst hp
  induction z generalizing b with
  | zero =>
    obtain rfl : y = b + 1 := by omega
    rw [S.fork_eq q rfl rfl (add_zero x), show b + 1 + 0 = b + 1 from rfl,
      mul_assoc (S.projection q (x + (b + 1))), ← S.sh_sh (rfl : x + (b + 1) = _),
      ← map_mul, ← S.projection_mul_arcCup hδ hq (show b + 1 < r by omega), map_mul]
    have habs : S.projection q (x + (b + 1)) * S.sh x (S.projection q (b + 1)) =
        S.projection q (x + (b + 1)) := S.projection_mul_sh hδ hq (by omega) (by omega)
    have hcap : S.sh (x + (b + 1) + b) S.cap * S.projection q (x + (b + 1)) =
        S.projection q (x + (b + 1)) * S.sh (x + (b + 1) + b) S.cap :=
      (S.projection_comm q _ (by omega)).symm
    have harc : S.sh (x + (b + 1) + b) S.cap * S.sh x (S.arcCup (b + 1)) =
        S.sh (x + 1) (S.arcCup b) := by
      have h := congrArg MulOpposite.unop
        ((congrArg (S.op.sh x) (S.op.arcCap_succ_mul_sh_cup b)))
      rw [map_mul, op_arcCap, op_arcCap, show S.op.cup = .op S.cap from rfl] at h
      simp only [op_sh, show S.op.shift (MulOpposite.op (S.arcCup b)) =
        .op (S.shift (S.arcCup b)) from rfl, MulOpposite.unop_mul, MulOpposite.unop_op,
        ← sh_succ, S.sh_sh (show x + (2 * b + 1) = x + (b + 1) + b by omega)] at h
      exact h
    rw [← mul_assoc (S.projection q (x + (b + 1))), habs, ← mul_assoc, ← mul_assoc, hcap,
      mul_assoc (S.projection q (x + (b + 1))), harc, mul_assoc _ (S.projection q x),
      S.projection_mul_projection' hδ hq (by omega) (by omega), show x + 0 + 1 = x + 1 from rfl,
      Nat.add_sub_cancel, div_self (hq _ (by omega) (by omega)), one_smul,
      S.fork_eq q (show x + 1 + b = x + (b + 1) by omega) (add_zero b) (add_zero (x + 1))]
    have hslide : S.sh (x + (b + 1)) (S.projection q b) * S.sh (x + 1) (S.arcCup b) =
        S.sh (x + 1) (S.projection q b) * S.sh (x + 1) (S.arcCup b) := by
      rw [← S.sh_sh (show x + 1 + b = x + (b + 1) by omega), ← map_mul, ← map_mul,
        S.projection_mul_arcCup hδ hq (by omega)]
    rw [mul_assoc (S.projection q (x + (b + 1))) (S.sh (x + (b + 1)) _), hslide,
      ← mul_assoc (S.projection q (x + (b + 1))),
      S.projection_mul_sh hδ hq (by omega) (by omega)]
  | succ z ih =>
    obtain rfl : b = y + z := by omega
    set b := y + z with hb'
    have hkill : S.sh (x + z) S.cap * S.projection q (x + (z + 1) + 1) = 0 :=
      S.sh_cap_mul_projection hδ hq (by omega) (by omega)
    have hPz : S.projection q (x + z) * S.projection q (x + (z + 1)) =
        S.projection q (x + (z + 1)) := S.projection_mul_projection' hδ hq (by omega) (by omega)
    have hcomm : S.sh (x + y + b) S.cap * (S.projection q (x + y) * S.sh (x + y)
        (S.projection q b)) =
        S.projection q (x + y) * S.sh (x + y) (S.projection q b) * S.sh (x + y + b) S.cap := by
      rw [← mul_assoc, ← S.projection_comm q _ (by omega), mul_assoc, mul_assoc,
        ← S.sh_sh (rfl : x + y + b = _), ← map_mul, ← map_mul, S.projection_comm q S.cap le_rfl]
    have hz : S.sh (x + y + b) S.cap * S.sh x (S.arcCup y) =
        S.sh x (S.arcCup y) * S.sh (x + z) S.cap :=
      (((isHom_arcCup S y).sh x).comm S.cap (j := z) (by omega) (by omega)).symm
    have hfork : S.fork q x y (z + 1) = S.projection q (x + y) *
        S.sh (x + y) (S.projection q (b + 1)) * S.sh x (S.arcCup y) *
          S.projection q (x + (z + 1)) :=
      S.fork_eq q rfl hb rfl
    have h1 : S.sh (x + y + b) S.cap * (S.projection q (x + y) *
        S.sh (x + y) (S.projection q b) * S.sh x (S.arcCup y) * S.projection q (x + (z + 1))) *
          S.projection q (x + (z + 1) + 1) = 0 := by
      simp only [← mul_assoc]
      rw [mul_assoc (S.sh (x + y + b) S.cap), hcomm, mul_assoc _ (S.sh (x + y + b) S.cap), hz,
        mul_assoc _ (S.projection q (x + (z + 1))),
        S.projection_mul_projection' hδ hq (by omega) (by omega), mul_assoc, mul_assoc, mul_assoc,
        hkill]
      simp
    rw [hfork, projection, mul_assoc (S.projection q b), map_add, map_smul, map_mul, map_mul,
      map_mul]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    rw [h1, zero_add]
    rcases Nat.eq_zero_or_pos b with hb0 | hb0
    · obtain rfl : y = 0 := by omega
      simp [qInt, qNat, hb0]
    have hFz : S.projection q (x + y) * S.sh (x + y) (S.projection q b) * S.sh x (S.arcCup y) *
        S.projection q (x + (z + 1)) = S.fork q x y z * S.projection q (x + (z + 1)) := by
      rw [S.fork_eq q rfl hb'.symm rfl, mul_assoc _ (S.projection q (x + z)), hPz]
    set c := S.sh (x + y + b) S.cap with hc
    set u := S.sh (x + y + (b - 1)) S.cup with hu
    set d := S.sh (x + y + (b - 1)) S.cap with hd
    have hzig : c * u = 1 := by
      rw [hc, hu, show x + y + b = x + y + (b - 1) + 1 by omega, sh_succ_cap_mul_sh_cup]
    have hd' : S.projection q (x + y) * d = d * S.projection q (x + y) :=
      S.projection_comm q _ (by omega)
    have hsw : S.projection q (x + y) * S.sh (x + y) (S.projection q b) =
        S.sh (x + y) (S.projection q b) * S.projection q (x + y) := S.projection_comm q _ le_rfl
    have hassoc : c * (S.projection q (x + y) * (S.sh (x + y) (S.projection q b) *
        (S.sh (x + y) (S.sh (b - 1) S.cup * S.sh (b - 1) S.cap) *
          S.sh (x + y) (S.projection q b))) * S.sh x (S.arcCup y) * S.projection q (x + (z + 1))) *
            S.projection q (x + (z + 1) + 1) =
        S.sh (x + y) (S.projection q b) * (d * S.fork q x y z * S.projection q (x + z + 1)) *
          S.projection q (x + (z + 1) + 1) := by
      rw [map_mul, S.sh_sh (rfl : x + y + (b - 1) = _), S.sh_sh (rfl : x + y + (b - 1) =
          _), ← hu, ← hd,
        show x + z + 1 = x + (z + 1) by omega, mul_assoc d, ← hFz]
      simp only [← mul_assoc]
      rw [mul_assoc c, hcomm, mul_assoc _ c, hzig, mul_one, hsw,
        mul_assoc (S.sh (x + y) (S.projection q b)) (S.projection q (x + y)), hd']
      simp only [← mul_assoc]
    have hi := ih (b := b - 1) (by omega) (by omega) (by omega)
    rw [← hd] at hi
    rw [hassoc, hi, mul_smul_comm, smul_mul_assoc, smul_smul]
    rcases y with - | y
    · simp [qInt, qNat]
    have hlast : S.sh (x + (y + 1)) (S.projection q b) * S.fork q (x + 1) y z *
        S.projection q (x + (z + 1) + 1) = S.fork q (x + 1) y (z + 1) := by
      rw [S.fork_eq q (show x + 1 + y = x + (y + 1) by omega) (show y + z = b - 1 by omega) rfl,
        S.fork_eq q (show x + 1 + y = x + (y + 1) by omega) (show y + (z + 1) = b by omega) rfl]
      simp only [← mul_assoc]
      rw [← S.projection_comm q _ le_rfl, mul_assoc (S.projection q (x + (y + 1))) _
        (S.sh (x + (y + 1)) (S.projection q (b - 1))), ← map_mul,
        S.projection_mul_projection hδ hq (by omega) (by omega),
        mul_assoc _ (S.projection q (x + 1 + z)),
        show x + 1 + (z + 1) = x + (z + 1) + 1 by omega,
        S.projection_mul_projection' hδ hq (by omega) (by omega)]
    rw [Nat.add_sub_cancel, hlast, Nat.sub_add_cancel hb0]
    congr 1
    have := hq b hb0 (by omega)
    field_simp

/-- A strand behind two bundles joins the right one: no arc from it to the bottom. -/
theorem fork_mul_projection_eq_behind {x y z p a : ℕ} (hp : x + y = p) (ha : y + z = a + 1)
    (h₁ : p + 1 < r) (h₂ : a + 3 < r) (h₃ : x + z + 2 < r) :
    S.fork q x y z * S.projection q (x + z + 1) = S.fork q x y (z + 1) -
      (qInt q (y : ℕ) / qInt q (a + 1 + 1 : ℕ)) •
        (S.sh p (S.fork q a 1 0) * S.fork q (x + 1) (y - 1) z) := by
  have hR : S.sh p (S.projection q (a + 1)) * S.fork q x y z = S.fork q x y z :=
    S.sh_projection_mul_fork hδ hq hp ha (by omega)
  have h1 : S.sh p (S.projection q (a + 1 + 1)) * (S.fork q x y z * S.projection q (x + z + 1)) =
      S.fork q x y (z + 1) := by
    rw [S.fork_eq q hp ha rfl,
      S.fork_eq q hp (show y + (z + 1) = a + 1 + 1 by
          omega) (show x + (z + 1) = x + z + 1 by omega),
      mul_assoc _ (S.projection q (x + z)),
      S.projection_mul_projection' hδ hq (by omega) (by omega)]
    simp only [← mul_assoc]
    rw [← S.projection_comm q _ le_rfl, mul_assoc (S.projection q p) _ (S.sh p _), ← map_mul,
      S.projection_mul_projection hδ hq (by omega) (by omega)]
  have h2 : S.sh (p + a) S.cap * (S.fork q x y z * S.projection q (x + z + 1)) =
      (qInt q (y : ℕ) / qInt q (a + 1 : ℕ)) • S.fork q (x + 1) (y - 1) z := by
    rw [← mul_assoc]
    exact S.sh_cap_mul_fork_mul_projection hδ hq hp ha h₁ (by omega) h₃
  conv_lhs => rw [← hR, mul_assoc, S.projection_eq_sub (q := q) (a + 1), Nat.add_sub_cancel,
    map_sub, map_smul, sub_mul, smul_mul_assoc, h1, map_mul, map_mul, map_mul, S.sh_sh rfl,
    S.sh_sh rfl, mul_assoc, mul_assoc (S.sh (p + a) S.cap),
    ← mul_assoc (S.sh p (S.projection q (a + 1))) (S.fork q x y z), hR, h2, mul_smul_comm,
    smul_smul]
  rcases y with - | y
  · simp [qInt, qNat]
  · rw [Nat.add_sub_cancel, S.sh_fork_one_zero_mul
      (S.sh_projection_mul_fork hδ hq (show x + 1 + y = p by omega) (show y + z = a by omega)
        (by omega))]
    congr 2
    have := hq (a + 1) (by omega) (by omega)
    field_simp

/-- A strand behind two bundles joins the right one: an arc from it to the bottom. -/
theorem fork_mul_fork_eq_behind {x y z p a t : ℕ} (hp : x + y = p) (ha : y + z = a + 1)
    (ht : x + z = t + 1) (h₁ : p + 1 < r) (h₂ : a + 3 < r) (h₃ : t + 1 < r) :
    S.fork q x y z * S.fork q t 1 0 =
      (qInt q (x : ℕ) / qInt q (t + 1 : ℕ)) • S.fork q (x - 1) (y + 1) z +
        (qInt q (z : ℕ) * qInt q (x + y + z + 1 : ℕ) /
          (qInt q (t + 1 : ℕ) * qInt q (a + 1 + 1 : ℕ))) •
          (S.sh p (S.fork q a 1 0) * S.fork q x y (z - 1)) := by
  have hY : S.fork q x y z * S.fork q t 1 0 =
      S.fork q x y z * (S.sh t S.cup * S.projection q t) := by
    rw [S.fork_eq q (rfl : t + 1 = t + 1) (add_zero 1) (add_zero t), projection_one, map_one,
      mul_one, show S.arcCup 1 = S.cup by simp [arcCup_succ], mul_assoc (S.projection q (t + 1)),
      ← mul_assoc (S.fork q x y z), S.fork_eq q hp ha ht,
      mul_assoc _ (S.projection q (t + 1)) (S.projection q (t + 1)),
      S.projection_mul_self hδ hq h₃]
  have hR : S.sh p (S.projection q (a + 1)) * S.fork q x y z = S.fork q x y z :=
    S.sh_projection_mul_fork hδ hq hp ha (by omega)
  have h1 : S.sh p (S.projection q (a + 1 + 1)) *
      (S.fork q x y z * (S.sh t S.cup * S.projection q t)) =
        (qInt q (x : ℕ) / qInt q (t + 1 : ℕ)) • S.fork q (x - 1) (y + 1) z := by
    have h := congrArg MulOpposite.unop
      (S.op.merge_raise hδ hq hp ha ht h₁ (by omega) h₃)
    simpa [op_merge, op_projection, op_sh, show S.op.cap = .op S.cup from rfl, mul_assoc] using h
  have h2 : S.sh (p + a) S.cap * (S.fork q x y z * (S.sh t S.cup * S.projection q t)) =
      -(qInt q (z : ℕ) * qInt q (x + y + z + 1 : ℕ) /
          (qInt q (t + 1 : ℕ) * qInt q (a + 1 : ℕ))) • S.fork q x y (z - 1) := by
    have h := congrArg MulOpposite.unop
      (S.op.merge_lower hδ hq hp ha ht h₁ (by omega) h₃)
    have habs : S.sh (p + a + 2) (1 : R) = 1 := map_one _
    have hPa : S.sh p (S.projection q (a + 1)) = S.sh p (S.projection q a) *
        S.sh p (S.projection q (a + 1)) := by
      rw [← map_mul, S.projection_mul_projection' hδ hq (by omega) (by omega)]
    conv_lhs => rw [← hR, hPa, mul_assoc, mul_assoc, ← mul_assoc (S.sh (p + a) S.cap),
      show S.sh (p + a) S.cap * S.sh p (S.projection q a) =
        S.sh p (S.projection q a) * S.sh (p + a) S.cap by
        rw [← S.sh_sh (rfl : p + a = _), ← map_mul, ← map_mul, S.projection_comm q _ le_rfl],
      ← mul_assoc (S.sh p (S.projection q (a + 1))), hR]
    simpa [op_merge, op_projection, op_sh, show S.op.cap = .op S.cup from rfl,
      show S.op.cup = .op S.cap from rfl, mul_assoc] using h
  conv_lhs => rw [hY, ← hR, mul_assoc, S.projection_eq_sub (q := q) (a + 1), Nat.add_sub_cancel,
    map_sub, map_smul, sub_mul, smul_mul_assoc, h1, map_mul, map_mul, map_mul, S.sh_sh rfl,
    S.sh_sh rfl, mul_assoc, mul_assoc (S.sh (p + a) S.cap),
    ← mul_assoc (S.sh p (S.projection q (a + 1))) (S.fork q x y z), hR, h2, mul_smul_comm,
    smul_smul, sub_eq_add_neg, ← neg_smul]
  rcases z with - | z
  · simp [qInt, qNat]
  · rw [Nat.add_sub_cancel, S.sh_fork_one_zero_mul
      (S.sh_projection_mul_fork hδ hq hp (show y + z = a by omega) (by omega))]
    congr 2
    have := hq (a + 1) (by omega) (by omega)
    field_simp

variable {x y z p a t : ℕ} (hp : x + y + 1 = p) (ha : y + z = a) (ht : x + z + 1 = t)
  (h₁ : p + 1 < r) (h₂ : a + 3 < r) (h₃ : t + 1 < r)

omit hδ hq in
theorem qInt_mul_add_qInt_mul_eq (x y z : ℕ) :
    qInt q (z + 1 : ℕ) * qInt q (x + y + z + 3 : ℕ) + qInt q (x + 1 : ℕ) * qInt q (y + 1 : ℕ) =
      qInt q (x + z + 2 : ℕ) * qInt q (y + z + 2 : ℕ) := by
  have h := qInt_mul_sub_qInt_mul (q := q) x z (y + 1)
  rw [show z + (y + 1) + 1 = y + z + 2 by omega,
    show x + z + (y + 1) + 2 = x + y + z + 3 by omega] at h
  linear_combination -h

include hp ha ht h₁ h₂ h₃

/-- The bundle grown on its right by a strand, seen as a strand behind two bundles. -/
theorem fork_eq_behind :
    S.fork q x (y + 1) (z + 1) =
      (qInt q (z + 1 : ℕ) * qInt q (x + y + z + 3 : ℕ) /
        (qInt q (t + 1 : ℕ) * qInt q (a + 2 : ℕ))) •
          (S.fork q x (y + 1) z * S.projection q t) +
        (qInt q (y + 1 : ℕ) / qInt q (a + 2 : ℕ)) •
          (S.fork q (x + 1) y (z + 1) * S.fork q t 1 0) := by
  have e₁ := S.fork_mul_projection_eq_behind hδ hq (x := x) (y := y + 1) (z := z)
    (show x + (y + 1) = p by omega) (show y + 1 + z = a + 1 by omega) h₁ h₂ (by omega)
  have e₂ := S.fork_mul_fork_eq_behind hδ hq (x := x + 1) (y := y) (z := z + 1)
    (show x + 1 + y = p by omega) (show y + (z + 1) = a + 1 by omega)
    (show x + 1 + (z + 1) = t + 1 by omega) h₁ h₂ h₃
  rw [ht, Nat.add_sub_cancel, show a + 1 + 1 = a + 2 from rfl] at e₁
  simp only [Nat.add_sub_cancel, show x + 1 + y + (z + 1) + 1 = x + y + z + 3 by omega,
    show a + 1 + 1 = a + 2 from rfl] at e₂
  have hid := qInt_mul_add_qInt_mul_eq (q := q) x y z
  rw [show x + z + 2 = t + 1 by omega, show y + z + 2 = a + 2 by omega] at hid
  rw [e₁, e₂]
  simp only [smul_sub, smul_add, smul_smul]
  have h4 := hq (t + 1) (by omega) h₃
  have h5 := hq (a + 2) (by omega) (by omega)
  push_cast at hid h4 h5 ⊢
  match_scalars <;> field_simp
  · linear_combination -hid
  · ring

/-- An arc from a bundle to the strand on its right, seen as a strand behind two bundles. -/
theorem sh_fork_mul_fork_eq_behind :
    S.sh p (S.fork q a 1 0) * S.fork q (x + 1) y z =
      S.fork q (x + 1) y (z + 1) * S.fork q t 1 0 -
        (qInt q (x + 1 : ℕ) / qInt q (t + 1 : ℕ)) •
          (S.fork q x (y + 1) z * S.projection q t) := by
  have e₁ := S.fork_mul_projection_eq_behind hδ hq (x := x) (y := y + 1) (z := z)
    (show x + (y + 1) = p by omega) (show y + 1 + z = a + 1 by omega) h₁ h₂ (by omega)
  have e₂ := S.fork_mul_fork_eq_behind hδ hq (x := x + 1) (y := y) (z := z + 1)
    (show x + 1 + y = p by omega) (show y + (z + 1) = a + 1 by omega)
    (show x + 1 + (z + 1) = t + 1 by omega) h₁ h₂ h₃
  rw [ht, Nat.add_sub_cancel, show a + 1 + 1 = a + 2 from rfl] at e₁
  simp only [Nat.add_sub_cancel, show x + 1 + y + (z + 1) + 1 = x + y + z + 3 by omega,
    show a + 1 + 1 = a + 2 from rfl] at e₂
  have hid := qInt_mul_add_qInt_mul_eq (q := q) x y z
  rw [show x + z + 2 = t + 1 by omega, show y + z + 2 = a + 2 by omega] at hid
  rw [e₁, e₂]
  simp only [smul_sub, smul_smul]
  have h4 := hq (t + 1) (by omega) h₃
  have h5 := hq (a + 2) (by omega) (by omega)
  push_cast at hid h4 h5 ⊢
  match_scalars <;> field_simp
  · linear_combination -hid
  · ring

end Canon.StrandShift

end
