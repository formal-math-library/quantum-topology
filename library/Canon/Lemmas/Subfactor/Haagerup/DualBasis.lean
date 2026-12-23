import Canon.Lemmas.Subfactor.Haagerup.Trace

/-!
# The model of the Haagerup subfactor: the dual basis in the matrices

For an Izumi system `S` the part of degree `1` is generated, as a right module over the part of
degree `0`, by the four elements `u = S.yGen l` (the `t g` and `s t₀⋆`), which satisfy
`∑ u u⋆ = 1` (`Haagerup.IzumiSystem.sum_yGen_mul_star`). Hence the five matrices `S.qb j`, that
is `1` and the `Γ(0, u)`, expand every matrix `Γ(a, y)` over the matrices `Γ(c, 0)`:
`∑ j, b j * Γ((b j⋆ Γ(a, y)) 0 0, 0) = Γ(a, y)` (`Haagerup.IzumiSystem.sum_qb_mul_Γ_apply`), and
`∑ j, b j * b j⋆ = (1 + d) • 1` (`Haagerup.IzumiSystem.sum_qb_mul_star`), with
`1 + d = (5 + √13) / 2` (`Haagerup.one_add_d`).
-/

open Cuntz

namespace Haagerup

/-- `1 + d = (5 + √13) / 2`. -/
theorem one_add_d : 1 + d = (5 + Real.sqrt 13) / 2 := by
  unfold d
  ring

namespace IzumiSystem

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] (S : IzumiSystem A)

/-- The generators of the part of degree `1` form a partition of unity: `∑ u u⋆ = 1`. -/
theorem sum_yGen_mul_star : ∑ l, S.yGen l * star (S.yGen l) = 1 := by
  rw [← S.cuntz.sum_mul_star, Fintype.sum_option, Fintype.sum_option]
  congr 1
  show S.s * star (S.t 0) * star (S.s * star (S.t 0)) = S.s * star S.s
  rw [star_mul, star_star, mul_assoc, ← mul_assoc (star (S.t 0)), S.cuntz.star_mul, if_pos rfl,
    one_mul]

/-- `Γ(0, 0) = 0`. -/
theorem Γ_zero_zero : S.Γ 0 0 = 0 := by
  have h := S.Γ_smul 0 0 0
  simpa using h

/-- `Γ` of finite sums. -/
theorem Γ_sum {ι : Type*} (s : Finset ι) (a y : ι → A) :
    S.Γ (∑ i ∈ s, a i) (∑ i ∈ s, y i) = ∑ i ∈ s, S.Γ (a i) (y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using S.Γ_zero_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi, Γ_add, ih]

/-- The adjoints of the matrices `Γ(0, u)` of the quasi-basis. -/
theorem star_qb_some (l : Letter) :
    star (S.qb (some l)) = S.Γ 0 ((Real.sqrt d : ℂ) • (S.ρ (star (S.yGen l)) * S.s)) := by
  show star (S.Γ 0 (S.yGen l)) = _
  rw [star_Γ, star_zero]

/-- The upper left entry of `Γ(0, u)⋆ Γ(a, y)` is `u⋆ y`. -/
theorem star_qb_some_mul_Γ_apply (l : Letter) (a y : A) :
    (star (S.qb (some l)) * S.Γ a y) 0 0 = star (S.yGen l) * y := by
  have hd : (Real.sqrt d : ℂ) * (Real.sqrt d : ℂ) * (d : ℂ)⁻¹ = 1 := by
    rw [sqrt_d_mul_self, mul_inv_cancel₀ d_ne_zero]
  rw [star_qb_some, Γ_mul]
  show 0 * a + (Real.sqrt d : ℂ) •
    (star S.s * S.ρ ((Real.sqrt d : ℂ) • (S.ρ (star (S.yGen l)) * S.s)) * y) = _
  rw [zero_mul, zero_add, map_smul, map_mul, mul_smul_comm, ← mul_assoc, S.star_s_mul_ρ_ρ,
    mul_assoc (star (S.yGen l)), S.star_s_mul_ρ_s, mul_smul_comm, mul_one, smul_mul_assoc,
    smul_mul_assoc, smul_smul, smul_smul, hd, one_smul]

/-- `Γ(0, u) Γ(c, 0) = Γ(0, u c)`. -/
theorem qb_some_mul_Γ (l : Letter) (c : A) : S.qb (some l) * S.Γ c 0 = S.Γ 0 (S.yGen l * c) := by
  show S.Γ 0 (S.yGen l) * S.Γ c 0 = _
  rw [Γ_mul]
  simp

/-- **The expansion over the quasi-basis**: with `ε(Γ(a, y)) = Γ(a, 0)`, every `x = Γ(a, y)` is
`∑ j, b j * ε(b j⋆ x)`. -/
theorem sum_qb_mul_Γ_apply (a y : A) :
    ∑ j, S.qb j * S.Γ ((star (S.qb j) * S.Γ a y) 0 0) 0 = S.Γ a y := by
  have h1 : ∀ l ∈ Finset.univ, S.qb (some l) * S.Γ ((star (S.qb (some l)) * S.Γ a y) 0 0) 0 =
      S.Γ 0 (S.yGen l * star (S.yGen l) * y) := fun l _ => by
    rw [star_qb_some_mul_Γ_apply, qb_some_mul_Γ, mul_assoc]
  have h2 : S.qb none * S.Γ ((star (S.qb none) * S.Γ a y) 0 0) 0 = S.Γ a 0 := by
    show (1 : Matrix (Fin 2) (Fin 2) A) *
      S.Γ ((star (1 : Matrix (Fin 2) (Fin 2) A) * S.Γ a y) 0 0) 0 = _
    rw [star_one, one_mul, one_mul]
    rfl
  have h3 := S.Γ_sum Finset.univ (fun _ : Letter => (0 : A))
    (fun l => S.yGen l * star (S.yGen l) * y)
  rw [Finset.sum_const_zero, ← Finset.sum_mul, S.sum_yGen_mul_star, one_mul] at h3
  rw [Fintype.sum_option, h2, Finset.sum_congr rfl h1, ← h3, ← Γ_add, add_zero, zero_add]

/-- `Γ(0, u) Γ(0, u)⋆ = Γ(d s⋆ ρ(u u⋆) s, √(d - 1) √d t₀⋆ ρ(u u⋆) s)`. -/
theorem Γ_mul_star_Γ (u : A) :
    S.Γ 0 u * star (S.Γ 0 u) =
      S.Γ ((d : ℂ) • (star S.s * S.ρ (u * star u) * S.s))
        ((Real.sqrt (d - 1) * Real.sqrt d : ℂ) • (star (S.t 0) * S.ρ (u * star u) * S.s)) := by
  rw [star_Γ, star_zero, Γ_mul]
  congr 1
  · rw [zero_mul, zero_add, mul_smul_comm, smul_smul, sqrt_d_mul_self, map_mul, mul_assoc,
      mul_assoc, mul_assoc]
  · rw [mul_zero, zero_add, map_zero, zero_mul, zero_add, mul_smul_comm, smul_smul, map_mul,
      mul_assoc, mul_assoc, mul_assoc]

/-- For the quasi-basis of the model, `∑ b b⋆ = (1 + d) • 1`. -/
theorem sum_qb_mul_star : ∑ j, S.qb j * star (S.qb j) = ((1 + d : ℝ) : ℂ) • 1 := by
  have h1 : ∑ l, S.Γ 0 (S.yGen l) * star (S.Γ 0 (S.yGen l)) =
      (d : ℂ) • (1 : Matrix (Fin 2) (Fin 2) A) := by
    simp only [Γ_mul_star_Γ]
    rw [← Γ_sum, ← Finset.smul_sum, ← Finset.smul_sum, ← Finset.sum_mul, ← Finset.sum_mul,
      ← Finset.mul_sum, ← Finset.mul_sum, ← map_sum, S.sum_yGen_mul_star, map_one, mul_one,
      mul_one, S.cuntz.star_mul, S.cuntz.star_mul, if_pos rfl, if_neg (by simp), smul_zero]
    have h2 := S.Γ_smul (d : ℂ) 1 0
    rw [smul_zero, Γ_one] at h2
    exact h2
  rw [Fintype.sum_option]
  show (1 : Matrix (Fin 2) (Fin 2) A) * star 1 +
    ∑ l, S.Γ 0 (S.yGen l) * star (S.Γ 0 (S.yGen l)) = _
  rw [h1, star_one, mul_one]
  push_cast
  rw [add_smul, one_smul]

end IzumiSystem

end Haagerup
