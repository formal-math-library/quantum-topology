/-
The bracket of a curve with the curve winding twice, in braids round an axis.
-/
import Canon.Lemmas.SkeinStructure.TorusSkein.Relations
import Canon.QuantumGroup.QNumber
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Group

/-!
# One curve over and under a double curve

Let `f` be a function of the braids of three strands round an axis which is invariant under
conjugation and satisfies the skein relation at the two elementary crossings `T₁`, `T₂`.  With `X`
the braid in which the inner strand goes once round the axis, the value on the outer strand going
round over the closure of `T₁` less the value on the inner strand going round under it is a
combination of the value on the three strands turned cyclically and on `X T₁`.

## Main results

* `SkeinStructure.sub_eq_smul_add_smul_of_skein`: the formula.
* `SkeinStructure.SatisfiesBracket.doubled_of_skein`: hence `[P_(1,0), P_(0,2)] = {2} P_(1,2)`, in
  an algebra where the stacks of the curves are these values.
-/

namespace SkeinStructure

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] {G : Type*} [Group G]

/-- The quadratic relation of a skein function at a crossing. -/
theorem apply_mul_mul_self_of_skein (f : G → M) (hconj : ∀ g h, f (g * h) = f (h * g)) {z : R}
    {T : G} (hT : ∀ g, f (g * T) - f (g * T⁻¹) = z • f g) (g h : G) :
    f (g * (T * T) * h) = z • f (g * T * h) + f (g * h) := by
  rw [← sub_eq_iff_eq_add]
  rw [hconj (g * (T * T)) h, hconj (g * T) h, hconj g h, ← hT (h * (g * T))]
  simp [mul_assoc]

/-- The outer strand turned once round the axis over the double curve `T₁`, less the inner strand
turned under it. -/
theorem sub_eq_smul_add_smul_of_skein (f : G → M) (hconj : ∀ g h, f (g * h) = f (h * g)) {z : R}
    {X T₁ T₂ : G} (hbraid : T₁ * T₂ * T₁ = T₂ * T₁ * T₂) (hX : X * T₂ = T₂ * X)
    (h₁ : ∀ g, f (g * T₁) - f (g * T₁⁻¹) = z • f g)
    (h₂ : ∀ g, f (g * T₂) - f (g * T₂⁻¹) = z • f g) :
    f (T₂ * T₁ * X * T₁ * T₂ * T₁) - f (X * T₂) =
      (2 * z + z ^ 3) • f (X * T₁ * T₂) + z ^ 2 • f (X * T₁) := by
  have q₁ := apply_mul_mul_self_of_skein f hconj h₁
  have q₂ := apply_mul_mul_self_of_skein f hconj h₂
  have e : f (X * T₂ * T₁) = f (X * T₁ * T₂) := by rw [hX, mul_assoc, hconj]
  have e₀ : f (T₂ * T₁ * X * T₁ * T₂ * T₁) = f (X * (T₁ * T₁) * (T₂ * (T₁ * T₁))) := by
    rw [show T₂ * T₁ * X * T₁ * T₂ * T₁ = T₂ * T₁ * (X * T₁ * T₂ * T₁) by group, hconj]
    congr 1
    calc X * T₁ * T₂ * T₁ * (T₂ * T₁) = X * T₁ * (T₂ * T₁ * T₂) * T₁ := by group
      _ = X * T₁ * (T₁ * T₂ * T₁) * T₁ := by rw [hbraid]
      _ = _ := by group
  have e₁ : f (X * T₁ * T₂ * T₁) = z • f (X * T₁ * T₂) + f (X * T₁) := by
    rw [show X * T₁ * T₂ * T₁ = X * (T₁ * T₂ * T₁) by group, hbraid,
      show X * (T₂ * T₁ * T₂) = X * T₂ * T₁ * T₂ by group, hconj,
      show T₂ * (X * T₂ * T₁) = T₂ * X * (T₂ * T₁) by group, ← hX,
      show X * T₂ * (T₂ * T₁) = X * (T₂ * T₂) * T₁ by group, q₂ X T₁, e]
  have e₂ : f (X * T₁ * (T₂ * (T₁ * T₁))) = z • f (X * T₁ * T₂ * T₁) + f (X * T₁ * T₂) := by
    simpa [mul_assoc] using q₁ (X * T₁ * T₂) 1
  have e₃ : f (X * (T₂ * (T₁ * T₁))) = z • f (X * T₁ * T₂) + f (X * T₂) := by
    rw [← e]; simpa [mul_assoc] using q₁ (X * T₂) 1
  rw [e₀, q₁ X, e₂, e₃, e₁]
  module

section Bracket

open Matrix EllipticHall

variable {K : Type*} [Field K] {A : Type*} [Ring A] [Algebra K A] {s : Kˣ} {P : ℤ × ℤ → A}

/-- `[P_(1,0), P_(0,2)] = {2} P_(1,2)`, when the stacks of the curve `P_(1,1)` with the closure `c`
of `T₁` are the values of a skein function and `[2] P_(0,2)` is the sum of the two closures. -/
theorem SatisfiesBracket.doubled_of_skein (h2 : QuantumGroup.qInt s 2 ≠ (0 : K))
    (hmove : ∀ γ : SpecialLinearGroup (Fin 2) ℤ, ∃ f : A →ₐ[K] A, ∀ x, f (P x) = P (moveVec γ x))
    (hone : ∀ x y, EllipticHall.det x y = 1 → SatisfiesBracket s P x y)
    {G : Type*} [Group G] (f : G → A) (hconj : ∀ g h, f (g * h) = f (h * g)) {X T₁ T₂ : G}
    (hbraid : T₁ * T₂ * T₁ = T₂ * T₁ * T₂) (hX : X * T₂ = T₂ * X)
    (h₁ : ∀ g, f (g * T₁) - f (g * T₁⁻¹) = ((s : K) - ↑s⁻¹) • f g)
    (h₂ : ∀ g, f (g * T₂) - f (g * T₂⁻¹) = ((s : K) - ↑s⁻¹) • f g) {c : A}
    (hover : f (T₂ * T₁ * X * T₁ * T₂ * T₁) = P (1, 1) * c)
    (hunder : f (X * T₂) = c * P (1, 1)) (hturn : f (X * T₁ * T₂) = P (1, 3))
    (hstack : f (X * T₁) = P (0, 1) * P (1, 2))
    (hP : QuantumGroup.qInt s 2 • P (0, 2) =
      c + c - ((s : K) - ↑s⁻¹) • (P (0, 1) * P (0, 1))) :
    SatisfiesBracket s P (1, 0) (0, 2) := by
  set z : K := (s : K) - ↑s⁻¹ with hz
  have hq1 : qDiff s 1 = z := by simp [qDiff, hz]
  have a : P (1, 1) * P (0, 1) = P (0, 1) * P (1, 1) + z • P (1, 2) := by
    have := hone (1, 1) (0, 1) (by simp [EllipticHall.det])
    simp only [SatisfiesBracket, show EllipticHall.det ((1 : ℤ), (1 : ℤ)) (0, 1) = 1 by
      simp [EllipticHall.det], hq1, Prod.mk_add_mk] at this
    norm_num at this
    rw [← this]; abel
  have b : P (1, 2) * P (0, 1) = P (0, 1) * P (1, 2) + z • P (1, 3) := by
    have := hone (1, 2) (0, 1) (by simp [EllipticHall.det])
    simp only [SatisfiesBracket, show EllipticHall.det ((1 : ℤ), (2 : ℤ)) (0, 1) = 1 by
      simp [EllipticHall.det], hq1, Prod.mk_add_mk] at this
    norm_num at this
    rw [← this]; abel
  have d : P (1, 1) * c = c * P (1, 1) + ((2 * z + z ^ 3) • P (1, 3) +
      z ^ 2 • (P (0, 1) * P (1, 2))) := by
    have := sub_eq_smul_add_smul_of_skein f hconj hbraid hX h₁ h₂
    rw [hover, hunder, hturn, hstack] at this
    rw [← this]; abel
  have e : P (1, 1) * (P (0, 1) * P (0, 1)) = P (0, 1) * P (0, 1) * P (1, 1) +
      ((2 * z) • (P (0, 1) * P (1, 2)) + z ^ 2 • P (1, 3)) := by
    rw [← mul_assoc, a, add_mul, mul_assoc, a, mul_add, smul_mul_assoc, b, mul_smul_comm,
      ← mul_assoc]
    module
  have hint : (QuantumGroup.qInt s 2 : K) = s + ↑s⁻¹ := by
    simp [QuantumGroup.qInt, Finset.sum_range_succ, show Int.sign 2 = 1 from rfl]
  have hqsq : QuantumGroup.qInt s 2 * qDiff s 2 = 4 * z + z ^ 3 := by
    simp [hint, qDiff, hz]
    field_simp
    ring
  have key : SatisfiesBracket s P (1, 1) (0, 2) := by
    apply smul_right_injective A h2
    simp only [show EllipticHall.det ((1 : ℤ), (1 : ℤ)) (0, 2) = 2 by
      simp [EllipticHall.det], Prod.mk_add_mk]
    norm_num
    rw [smul_sub, ← mul_smul_comm, ← smul_mul_assoc, hP, smul_smul, hqsq, mul_sub, mul_add,
      sub_mul, add_mul, mul_smul_comm, smul_mul_assoc, d, e]
    module
  let γ : SpecialLinearGroup (Fin 2) ℤ := ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩
  refine SatisfiesBracket.move hmove γ ?_
  have e1 : moveVec γ (1, 0) = ((1 : ℤ), (1 : ℤ)) := by simp [moveVec, γ]
  have e2 : moveVec γ (0, 2) = ((0 : ℤ), (2 : ℤ)) := by simp [moveVec, γ]
  rwa [e1, e2]

end Bracket

end SkeinStructure
