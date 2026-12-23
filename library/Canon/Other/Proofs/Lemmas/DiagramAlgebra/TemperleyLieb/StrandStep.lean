import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.StrandRecoupling

/-!
# A strand crossing a bundle of a path

In a path of forks a strand and the bundle next to it form a product of two forks. A crossing
turns it into a combination of the two products in which they are exchanged, according to whether
the strand raises or lowers the colour of the path.

## Main results

* `Canon.StrandShift.strandOver_mul_fork_rise`, `Canon.StrandShift.strandOver_mul_fork_fall`
* `Canon.StrandShift.strandBack_mul_fork_rise`, `Canon.StrandShift.strandBack_mul_fork_fall`
-/

noncomputable section

namespace Canon.StrandShift

variable {K : Type*} [Field K] {q : Kˣ} {δ : K} {R : Type*} [Ring R] [Algebra K R]
  (S : StrandShift δ R) {A : Kˣ} (hδ : δ = -qInt q 2) {r : ℕ}
  (hq : ∀ d : ℕ, 0 < d → d < r → qInt q d ≠ 0) (hA : q = A ^ 2)
include hδ hq

/-- A fork absorbs the idempotents of a strand next to it. -/
theorem fork_zero_one_mul {p x y z : ℕ} (hp : x + y = p + 1) (h : p + 1 < r) :
    S.fork q p 0 1 * S.fork q x y z = S.fork q x y z := by
  rw [S.fork_zero hδ hq h]
  exact S.projection_mul_fork hδ hq hp h

include hA

omit hA in
/-- A crossing strand meets the idempotent of the bundle it joins. -/
theorem strandOver_mul_of_sh_projection {p b : ℕ} {X : R} (h : b + 1 < r)
    (hX : S.sh p (S.projection q (b + 1)) * X = X) :
    S.sh p (S.strandOver A 0 b) * X = ((A ^ (b : ℤ) : Kˣ) : K) • X := by
  conv_lhs => rw [← hX, ← mul_assoc, S.sh_strandOver A (add_zero p),
    S.strandOver_mul_sh_projection_succ (A := A) hδ hq le_rfl h, smul_mul_assoc, hX]
  simp

/-- A crossing strand meets an arc to the first strand of the bundle. -/
theorem strandOver_mul_sh_fork {p a : ℕ} {X : R} (h : a + 2 < r)
    (hX : S.sh p (S.projection q a) * X = X) :
    S.sh p (S.strandOver A 0 (a + 1)) * (S.sh p (S.fork q 0 1 a) * X) =
      (-((A ^ (-(((a + 1 : ℕ) : ℤ) + 2)) : Kˣ) : K)) • (S.sh p (S.fork q a 1 0) * X) := by
  subst hA
  rw [S.sh_fork_zero_one_mul hX, S.sh_fork_one_zero_mul hX, S.sh_strandOver A (add_zero p),
    ← mul_assoc, ← mul_assoc,
    S.strandOver_mul_sh_projection hδ (A ^ 2) le_rfl,
    S.projection_mul_strandOver_mul_sh_cup (A := A) hδ hq rfl (by omega), smul_mul_assoc]
  congr 1

/-- A returning strand meets the idempotent of the bundle it joins. -/
theorem strandBack_mul_of_sh_projection {p b : ℕ} {X : R} (h : b + 1 < r)
    (hX : S.sh p (S.projection q (b + 1)) * X = X) :
    S.sh p (S.strandBack A⁻¹ 0 b) * X = ((A ^ (-(b : ℤ)) : Kˣ) : K) • X := by
  have h₁ := congrArg (fun Y => S.sh p (S.strandBack A⁻¹ 0 b) * Y)
    (S.strandOver_mul_of_sh_projection (A := A) hδ hq h hX)
  simp only [← mul_assoc, ← map_mul, S.strandBack_inv_mul_strandOver A (hA ▸ hδ), map_one,
    one_mul, mul_smul_comm] at h₁
  conv_rhs => rw [h₁]
  rw [smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_smul]

/-- A returning strand meets an arc to the last strand of the bundle. -/
theorem strandBack_mul_sh_fork {p a : ℕ} {X : R} (h : a + 2 < r)
    (hX : S.sh p (S.projection q a) * X = X) :
    S.sh p (S.strandBack A⁻¹ 0 (a + 1)) * (S.sh p (S.fork q a 1 0) * X) =
      (-((A ^ (((a + 1 : ℕ) : ℤ) + 2) : Kˣ) : K)) • (S.sh p (S.fork q 0 1 a) * X) := by
  have h₁ := congrArg (fun Y => S.sh p (S.strandBack A⁻¹ 0 (a + 1)) * Y)
    (S.strandOver_mul_sh_fork hδ hq hA h hX)
  simp only [← mul_assoc, ← map_mul, S.strandBack_inv_mul_strandOver A (hA ▸ hδ),
    one_mul, mul_smul_comm] at h₁
  rw [← mul_assoc, ← map_mul]
  conv_rhs => rw [h₁, smul_smul, neg_mul_neg, ← Units.val_mul, ← zpow_add,
    add_neg_cancel, zpow_zero, Units.val_one, one_smul]

/-- A strand that raises the colour of the path crosses the bundle after it. -/
theorem strandOver_mul_fork_rise {x y z p b : ℕ} (hp : x + y = p + 1) (hb : y + z = b)
    (h0 : 0 < b) (h : x + y + z + 5 < r) :
    S.sh p (S.strandOver A 0 b) * (S.fork q p 0 1 * S.fork q x y z) =
      (((A ^ (b : ℤ) : Kˣ) : K) *
          (qInt q x * qInt q (z + 1 : ℕ) * qInt q (x + y + z + 1 : ℕ) /
            (qInt q (p + 1 : ℕ) * qInt q (x + z + 1 : ℕ) * qInt q (b + 1 : ℕ))) +
        ((A ^ (-(b + 2 : ℤ)) : Kˣ) : K) *
          (qInt q x * qInt q y * qInt q (x + y + z + 1 : ℕ) /
            (qInt q (p + 1 : ℕ) * qInt q (x + z + 1 : ℕ) * qInt q (b + 1 : ℕ)))) •
        (S.fork q (x - 1) y z * S.fork q (x + z - 1) 0 1) +
      (((A ^ (b : ℤ) : Kˣ) : K) * (qInt q x * qInt q y / (qInt q (p + 1 : ℕ)
          * qInt q (b + 1 : ℕ))) -
        ((A ^ (-(b + 2 : ℤ)) : Kˣ) : K) *
          (qInt q y * qInt q (x + y + z + 1 : ℕ) / (qInt q (p + 1 : ℕ) * qInt q (b + 1 : ℕ)))) •
        (S.fork q x (y - 1) (z + 1) * S.fork q (x + z) 1 0) := by
  obtain ⟨a, rfl⟩ : ∃ a, b = a + 1 := ⟨b - 1, by omega⟩
  have hQ0 : qInt q (0 : ℕ) = 0 := by simp [qInt, qNat]
  have h4 := hq (p + 1) (by omega) (by omega)
  have h5 := hq (x + z + 1) (by omega) (by omega)
  have h6 := hq (a + 1 + 1) (by omega) (by omega)
  rw [S.fork_zero_one_mul hδ hq hp (by omega), S.fork_eq_right_join hδ hq hp hb (by omega)
    (by omega) (by omega), mul_add, mul_smul_comm, mul_smul_comm]
  have hu : qInt q x • (S.sh p (S.strandOver A 0 (a + 1)) * S.fork q (x - 1) y (z + 1)) =
      qInt q x • (((A ^ ((a + 1 : ℕ) : ℤ) : Kˣ) : K) • S.fork q (x - 1) y (z + 1)) := by
    rcases x with - | x
    · simp only [hQ0, zero_smul]
    · rw [Nat.add_sub_cancel, S.strandOver_mul_of_sh_projection (A := A) hδ hq (by omega)
        (S.sh_projection_mul_fork hδ hq (show x + y = p by omega)
          (show y + (z + 1) = a + 1 + 1 by omega) (by omega))]
  rcases y with - | y
  · obtain ⟨x, rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
    obtain rfl : p = x := by omega
    obtain rfl : z = a + 1 := by omega
    rw [div_eq_mul_inv, mul_comm (qInt q _), ← smul_smul, hu]
    simp only [Nat.add_sub_cancel, hQ0, zero_mul, mul_zero, zero_div, add_zero, sub_zero,
      mul_zero, zero_smul, smul_smul]
    rw [S.fork_zero hδ hq (by omega), S.fork_zero hδ hq (by omega), S.fork_zero hδ hq (by omega),
      show p + 1 + (a + 1) - 1 + 1 = p + (a + 1 + 1) by omega,
      S.projection_mul_projection' hδ hq (by omega) (by omega)]
    congr 1
    field_simp
  · have hX := S.sh_projection_mul_fork hδ hq (show x + y = p by omega)
      (show y + z = a by omega) (by omega)
    rw [div_eq_mul_inv, mul_comm (qInt q x), ← smul_smul, hu,
      show y + 1 - 1 = y from rfl, S.strandOver_mul_sh_fork hδ hq hA (by omega) hX]
    rcases x with - | x
    · have e := S.fork_mul_fork_eq_behind hδ hq (x := 0) (y := y) (z := z + 1) (t := z)
        (show 0 + y = p by omega) (show y + (z + 1) = a + 1 by omega) (by omega) (by omega)
        (by omega) (by omega)
      simp only [hQ0, zero_div, zero_mul, mul_zero, zero_smul, smul_zero, zero_add, zero_sub,
        Nat.add_sub_cancel] at e ⊢
      rw [e, smul_smul, smul_smul]
      congr 1
      rw [show y + 1 + z + 1 = a + 1 + 1 by omega, show y + (z + 1) + 1 = a + 1 + 1 by omega]
      have := hq (z + 1) (by omega) (by omega)
      field_simp
    · rw [Nat.add_sub_cancel, S.fork_eq_behind hδ hq (x := x) (y := y) (z := z)
          (show x + y + 1 = p by omega) (show y + z = a by omega)
          (show x + z + 1 = x + z + 1 from rfl)
          (by omega) (by omega) (by omega),
        S.sh_fork_mul_fork_eq_behind hδ hq (x := x) (y := y) (z := z)
          (show x + y + 1 = p by omega) (show y + z = a by omega)
          (show x + z + 1 = x + z + 1 from rfl)
          (by omega) (by omega) (by omega),
        show x + 1 + z - 1 = x + z by omega, show x + 1 + z = x + z + 1 by omega,
        S.fork_zero hδ hq (show x + z + 1 < r by omega)]
      simp only [smul_add, smul_sub, smul_smul, show x + y + z + 3 = x + 1 + (y + 1)
          + z + 1 by omega,
        show x + 1 + z + 1 = x + z + 1 + 1 by omega, show a + 2 = a + 1 + 1 from rfl] at h5 ⊢
      match_scalars <;> field_simp
      all_goals ring

/-- A strand that lowers the colour of the path crosses the bundle after it. -/
theorem strandOver_mul_fork_fall {x y z p b : ℕ} (hp : x + y = p) (hb : y + z = b)
    (h0 : 0 < b) (h : x + y + z + 5 < r) :
    S.sh (p + 1) (S.strandOver A 0 b) * (S.fork q p 1 0 * S.fork q x y z) =
      (((A ^ (b : ℤ) : Kˣ) : K) *
          (qInt q z * qInt q (x + y + z + 2 : ℕ) /
            (qInt q (x + z + 1 : ℕ) * qInt q (b + 1 : ℕ))) -
        ((A ^ (-(b + 2 : ℤ)) : Kˣ) : K) *
          (qInt q z * qInt q (x + 1 : ℕ) / (qInt q (x + z + 1 : ℕ) * qInt q (b + 1 : ℕ)))) •
        (S.fork q x (y + 1) (z - 1) * S.fork q (x + z - 1) 0 1) +
      (((A ^ (b : ℤ) : Kˣ) : K) * (qInt q (y + 1 : ℕ) / qInt q (b + 1 : ℕ)) +
        ((A ^ (-(b + 2 : ℤ)) : Kˣ) : K) * (qInt q z / qInt q (b + 1 : ℕ))) •
        (S.fork q (x + 1) y z * S.fork q (x + z) 1 0) := by
  obtain ⟨a, rfl⟩ : ∃ a, b = a + 1 := ⟨b - 1, by omega⟩
  have hQ0 : qInt q (0 : ℕ) = 0 := by simp [qInt, qNat]
  have h5 := hq (x + z + 1) (by omega) (by omega)
  have h6 := hq (a + 1 + 1) (by omega) (by omega)
  rw [S.fork_mul_fork_eq_right_join hδ hq hp hb (by omega) (by omega) (by omega), mul_sub,
    mul_smul_comm, S.strandOver_mul_of_sh_projection (A := A) hδ hq (by omega)
      (S.sh_projection_mul_fork hδ hq (show x + (y + 1) = p + 1 by omega)
        (show y + 1 + z = a + 1 + 1 by omega) (by omega))]
  rcases z with - | z
  · obtain rfl : y = a + 1 := by omega
    have e := S.fork_mul_fork_eq_behind hδ hq (x := x + 1) (y := a + 1) (z := 0) (t := x)
      (show x + 1 + (a + 1) = p + 1 by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    simp only [hQ0, zero_mul, mul_zero, zero_div, zero_smul, sub_zero, add_zero, zero_add,
      Nat.add_sub_cancel] at e h5 ⊢
    rw [e, smul_smul]
    congr 1
    field_simp
  · rw [Nat.add_sub_cancel, Nat.add_sub_cancel, S.strandOver_mul_sh_fork hδ hq hA (by omega)
        (S.sh_projection_mul_fork hδ hq (show x + 1 + y = p + 1 by omega) (show y + z = a by omega)
          (by omega)),
      S.fork_eq_behind hδ hq (x := x) (y := y) (z := z)
        (show x + y + 1 = p + 1 by omega) (show y + z = a by omega) (rfl : x + z + 1 = x + z + 1)
        (by omega) (by omega) (by omega),
      S.sh_fork_mul_fork_eq_behind hδ hq (x := x) (y := y) (z := z)
        (show x + y + 1 = p + 1 by omega) (show y + z = a by omega) (rfl : x + z + 1 = x + z + 1)
        (by omega) (by omega) (by omega),
      show x + (z + 1) - 1 = x + z by omega, S.fork_zero hδ hq (show x + z + 1 < r by omega)]
    simp only [smul_add, smul_sub, smul_smul, show x + y + z + 3 = x + y + (z + 1) + 2 by omega,
      show x + (z + 1) = x + z + 1 from rfl, show a + 2 = a + 1 + 1 from rfl] at h5 ⊢
    match_scalars <;> field_simp
    all_goals ring

/-- A returning strand crosses the bundle before it and raised the colour of the path. -/
theorem strandBack_mul_fork_rise {x y z p b : ℕ} (hp : x + y = p) (hb : y + z = b)
    (h0 : 0 < b) (h : x + y + z + 5 < r) :
    S.sh p (S.strandBack A⁻¹ 0 b) * (S.fork q x y z * S.fork q (x + z) 0 1) =
      (((A ^ (-(b : ℤ)) : Kˣ) : K) * (qInt q (z + 1 : ℕ) / qInt q (b + 1 : ℕ)) +
        ((A ^ (b + 2 : ℤ) : Kˣ) : K) * (qInt q y / qInt q (b + 1 : ℕ))) •
        (S.fork q p 0 1 * S.fork q (x + 1) y z) +
      (((A ^ (-(b : ℤ)) : Kˣ) : K) *
          (qInt q y * qInt q (x + y + z + 2 : ℕ) / (qInt q (p + 1 : ℕ) * qInt q (b + 1 : ℕ))) -
        ((A ^ (b + 2 : ℤ) : Kˣ) : K) *
          (qInt q y * qInt q (x + 1 : ℕ) / (qInt q (p + 1 : ℕ) * qInt q (b + 1 : ℕ)))) •
        (S.fork q (p - 1) 1 0 * S.fork q x (y - 1) (z + 1)) := by
  obtain ⟨a, rfl⟩ : ∃ a, b = a + 1 := ⟨b - 1, by omega⟩
  have hQ0 : qInt q (0 : ℕ) = 0 := by simp [qInt, qNat]
  have h4 := hq (p + 1) (by omega) (by omega)
  have h6 := hq (a + 1 + 1) (by omega) (by omega)
  rw [S.fork_zero_one_mul hδ hq (show x + 1 + y = p + 1 by omega) (by omega),
    S.fork_zero hδ hq (show x + z + 1 < r by omega),
    S.fork_mul_projection_eq_behind hδ hq hp hb (by omega) (by omega) (by omega), mul_sub,
    mul_smul_comm, S.strandBack_mul_of_sh_projection hδ hq hA (by omega)
      (S.sh_projection_mul_fork hδ hq hp (show y + (z + 1) = a + 1 + 1 by omega) (by omega)),
    S.fork_eq_left_split hδ hq hp (show y + (z + 1) = a + 1 + 1 by omega) (by omega) (by omega)
      (by omega), Nat.add_sub_cancel]
  rcases y with - | y
  · simp only [hQ0, zero_mul, mul_zero, zero_div, zero_smul, add_zero, sub_zero, smul_smul]
  · rw [Nat.add_sub_cancel, S.strandBack_mul_sh_fork hδ hq hA (by omega)
        (S.sh_projection_mul_fork hδ hq (show x + 1 + y = p by omega) (show y + z = a by omega)
          (by omega)),
      S.sh_fork_mul_fork_eq_left_split hδ hq (show x + 1 + y = p by omega)
        (show y + z = a by omega) (by omega) (by omega) (by omega), Nat.add_sub_cancel]
    simp only [smul_add, smul_sub, smul_smul,
      show x + (y + 1) + (z + 1) + 1 = x + (y + 1) + z + 2 by omega]
    match_scalars <;> field_simp
    all_goals ring

/-- A returning strand crosses the bundle before it and lowered the colour of the path. -/
theorem strandBack_mul_fork_fall {x y z p b t : ℕ} (hp : x + y = p) (hb : y + z = b)
    (ht : x + z = t + 1) (h0 : 0 < b) (h : x + y + z + 5 < r) :
    S.sh p (S.strandBack A⁻¹ 0 b) * (S.fork q x y z * S.fork q t 1 0) =
      (((A ^ (-(b : ℤ)) : Kˣ) : K) * (qInt q x * qInt q z / (qInt q (t + 1 : ℕ)
          * qInt q (b + 1 : ℕ))) -
        ((A ^ (b + 2 : ℤ) : Kˣ) : K) *
          (qInt q z * qInt q (x + y + z + 1 : ℕ) / (qInt q (t + 1 : ℕ) * qInt q (b + 1 : ℕ)))) •
        (S.fork q p 0 1 * S.fork q x (y + 1) (z - 1)) +
      (((A ^ (-(b : ℤ)) : Kˣ) : K) * (qInt q x * qInt q (y + 1 : ℕ) * qInt q (x + y + z + 1 : ℕ) /
          (qInt q (t + 1 : ℕ) * qInt q (p + 1 : ℕ) * qInt q (b + 1 : ℕ))) +
        ((A ^ (b + 2 : ℤ) : Kˣ) : K) * (qInt q x * qInt q z * qInt q (x + y + z + 1 : ℕ) /
          (qInt q (t + 1 : ℕ) * qInt q (p + 1 : ℕ) * qInt q (b + 1 : ℕ)))) •
        (S.fork q (p - 1) 1 0 * S.fork q (x - 1) y z) := by
  obtain ⟨a, rfl⟩ : ∃ a, b = a + 1 := ⟨b - 1, by omega⟩
  have hQ0 : qInt q (0 : ℕ) = 0 := by simp [qInt, qNat]
  have h4 := hq (p + 1) (by omega) (by omega)
  have h5 := hq (t + 1) (by omega) (by omega)
  have h6 := hq (a + 1 + 1) (by omega) (by omega)
  rw [S.fork_zero_one_mul hδ hq (show x + (y + 1) = p + 1 by omega) (by omega),
    S.fork_mul_fork_eq_behind hδ hq hp hb ht (by omega) (by omega) (by omega), mul_add,
    mul_smul_comm, mul_smul_comm]
  have hu : qInt q x • (S.sh p (S.strandBack A⁻¹ 0 (a + 1)) * S.fork q (x - 1) (y + 1) z) =
      qInt q x • (((A ^ (-((a + 1 : ℕ) : ℤ)) : Kˣ) : K) •
        ((qInt q z / qInt q (a + 1 + 1 : ℕ)) • S.fork q x (y + 1) (z - 1) +
          (qInt q (y + 1 : ℕ) * qInt q (x + y + z + 1 : ℕ) /
            (qInt q (p + 1 : ℕ) * qInt q (a + 1 + 1 : ℕ))) •
              (S.fork q (p - 1) 1 0 * S.fork q (x - 1) y z))) := by
    rcases x with - | x
    · simp only [hQ0, zero_smul]
    · rw [Nat.add_sub_cancel, S.strandBack_mul_of_sh_projection hδ hq hA (by omega)
          (S.sh_projection_mul_fork hδ hq (show x + (y + 1) = p by omega)
            (show y + 1 + z = a + 1 + 1 by omega) (by omega)),
        S.fork_eq_left_split hδ hq (show x + (y + 1) = p by omega)
          (show y + 1 + z = a + 1 + 1 by omega) (by omega) (by omega) (by omega),
        Nat.add_sub_cancel, show x + (y + 1) + z + 1 = x + 1 + y + z + 1 by omega]
  rw [div_eq_mul_inv (qInt q x), mul_comm (qInt q x), ← smul_smul, hu]
  rcases z with - | z
  · simp only [hQ0, zero_mul, mul_zero, zero_div, zero_smul, add_zero, zero_add,
        smul_smul, sub_zero]
    match_scalars; field_simp
  · rw [Nat.add_sub_cancel, S.strandBack_mul_sh_fork hδ hq hA (by omega)
        (S.sh_projection_mul_fork hδ hq hp (show y + z = a by omega) (by omega)),
      S.sh_fork_mul_fork_eq_left_split hδ hq hp (show y + z = a by omega) (by omega) (by omega)
        (by omega)]
    simp only [smul_add, smul_sub, smul_smul]
    match_scalars <;> field_simp
    all_goals ring

end Canon.StrandShift

end
