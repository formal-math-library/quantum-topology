import Canon.Lemmas.Subfactor.Haagerup.Model
import Canon.Lemmas.Cuntz.Grading
import Canon.Lemmas.Cuntz.LeftInverse

/-!
# The model of the Haagerup subfactor: the algebraic expectation preserves the trace

For Izumi's data `S : Haagerup.IzumiSystem A` the weight functional `ω` is invariant under the
left inverse `y ↦ s⋆ ρ(y) s` of `ρ` on the part of degree `0`
(`Haagerup.IzumiSystem.ω_star_s_mul_ρ_mul_s`), and therefore `ω (t₀⋆ ρ(y)) = 0` for `y` of degree `1`
(`Haagerup.IzumiSystem.ω_star_t_mul_ρ`): the identity is not contained in `ρ`. Hence
`Tr (Γ(a, y)) = ω a` (`Haagerup.IzumiSystem.Tr_Γ`): the algebraic expectation `Γ(a, y) ↦ Γ(a, 0)`
of the big algebra of the model onto the small one preserves the trace. The first two are
instances of the contraction argument of `Canon.Lemmas.Cuntz.LeftInverse`, which uses `3 < d`.

The part of degree `0` is a star-subalgebra, `Haagerup.IzumiSystem.core`.
-/

open Cuntz

open scoped ComplexOrder ComplexConjugate

namespace Haagerup.IzumiSystem

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] (S : IzumiSystem A)

/-- The core of the model: the part of degree `0`, a unital star-subalgebra. -/
noncomputable def core : StarSubalgebra ℂ A where
  carrier := S.gr 0
  mul_mem' := fun {a b} ha hb => by
    have h := S.cuntz.mul_mem_graded (w := letterWeight) ha hb
    rwa [add_zero] at h
  one_mem' := one_mem_graded
  add_mem' := fun ha hb => add_mem ha hb
  zero_mem' := zero_mem _
  algebraMap_mem' := fun c => by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ one_mem_graded
  star_mem' := fun {a} ha => by
    have h := star_mem_graded (v := S.v) (w := letterWeight) ha
    rwa [neg_zero] at h

/-- The letter `s` has degree `2`. -/
theorem s_mem_gr : S.s ∈ S.gr 2 :=
  apply_mem_graded (v := S.v) (w := letterWeight) none

/-- The letters `t g` have degree `1`. -/
theorem t_mem_gr (g : ZMod 3) : S.t g ∈ S.gr 1 :=
  apply_mem_graded (v := S.v) (w := letterWeight) (some g)

/-- Products add degrees. -/
theorem mul_mem_gr {k l : ℤ} {a b : A} (ha : a ∈ S.gr k) (hb : b ∈ S.gr l) :
    a * b ∈ S.gr (k + l) :=
  S.cuntz.mul_mem_graded ha hb

/-- The adjoint negates degrees. -/
theorem star_mem_gr {k : ℤ} {a : A} (ha : a ∈ S.gr k) : star a ∈ S.gr (-k) :=
  star_mem_graded ha

/-- The range projections of `s` and of the `t g` add up to one. -/
theorem s_mul_star_add_sum : S.s * star S.s + ∑ g, S.t g * star (S.t g) = 1 := by
  have h := S.cuntz.sum_mul_star
  rwa [Fintype.sum_option] at h

/-- The weight functional is unital. -/
theorem ω_one : S.ω 1 = 1 := by
  have h := S.ω_wordUnit ([], [])
  simpa [wordUnit, wordProd_nil] using h

/-- The weight functional sends adjoints to conjugates. -/
theorem ω_star (z : A) : S.ω (star z) = conj (S.ω z) := by
  have hz : z ∈ Submodule.span ℂ (Set.range (wordUnit S.v)) := by
    rw [S.span_wordUnit]; exact Submodule.mem_top
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨p, rfl⟩
    have hs : star (wordUnit S.v p) = wordUnit S.v (p.2, p.1) := by
      simp [wordUnit]
    rw [hs, S.ω_wordUnit, S.ω_wordUnit]
    dsimp only
    by_cases h : p.1 = p.2
    · rw [if_pos h, if_pos h.symm, ← h, map_pow, map_inv₀, Complex.conj_ofReal]
    · rw [if_neg h, if_neg (fun e => h e.symm), map_zero]
  · simp
  · intro x y _ _ hx hy
    rw [star_add, map_add, map_add, map_add, hx, hy]
  · intro c x _ hx
    rw [star_smul, map_smul, map_smul, hx, smul_eq_mul, smul_eq_mul, map_mul]
    rfl

/-- **The left inverse of `ρ` preserves the weight functional** on the part of degree `0`. -/
theorem ω_star_s_mul_ρ_mul_s {y : A} (hy : y ∈ S.gr 0) : S.ω (star S.s * S.ρ y * S.s) = S.ω y := by
  refine Cuntz.LeftInverse.apply_eq S.ω S.core S.s S.t S.ρ S.α d S.s_mul_star_add_sum
    (fun g => ?_) (fun y hy => S.ρ_mem_graded 0 y hy) (fun g y hy => S.α_mem_graded g 0 y hy)
    (fun g y hy => ?_) S.ω_one S.ω_star S.ω_nonneg (fun y _ => S.ω_ρ y) (fun g y _ => S.ω_α g y)
    (fun x => ?_) (fun g x => ?_) S.α_s (fun g x => (S.α_ρ g x).symm) (fun g x => ?_)
    S.ρ_t_mul_s S.ρ_ρ_mul_t ?_ ?_ hy
  · have h := S.cuntz.star_mul (some g) (some g)
    rwa [if_pos rfl] at h
  · have h := S.mul_mem_gr (S.mul_mem_gr (S.star_mem_gr (S.t_mem_gr g)) hy) (S.t_mem_gr g)
    have e : (-1 + 0 + 1 : ℤ) = 0 := by norm_num
    rwa [e] at h
  · have h := S.ω_mul_comm (-2) (star S.s) (S.star_mem_gr S.s_mem_gr) (x * S.s)
    rw [← mul_assoc] at h
    rw [h, mul_assoc x, zpow_neg, inv_zpow, inv_inv]
    norm_cast
  · have h := S.ω_mul_comm (-1) (star (S.t g)) (S.star_mem_gr (S.t_mem_gr g)) (x * S.t g)
    rw [← mul_assoc] at h
    rw [h, mul_assoc x, zpow_neg, inv_zpow, inv_inv, zpow_one]
  · rw [← S.α_add, add_neg_cancel, S.α_zero]
  · rw [ZMod.card]
    exact_mod_cast three_lt_d
  · rw [ZMod.card]
    exact_mod_cast d_sq

/-- **The identity is not contained in `ρ`**: `ω (t₀⋆ ρ(y)) = 0` for `y` of degree `1`. -/
theorem ω_star_t_mul_ρ {y : A} (hy : y ∈ S.gr 1) : S.ω (star (S.t 0) * S.ρ y) = 0 := by
  have hq : S.ρ (star y) * S.t 0 ∈ S.gr 0 := by
    have h := S.mul_mem_gr (S.ρ_mem_graded (-1) (star y) (S.star_mem_gr hy)) (S.t_mem_gr 0)
    have e : (-1 + 1 : ℤ) = 0 := by norm_num
    rwa [e] at h
  have h1 : S.ω (S.ρ (star y) * S.t 0) = 0 := by
    have h2 := S.ω_star_s_mul_ρ_mul_s hq
    have h3 : star S.s * S.ρ (S.ρ (star y)) = star y * star S.s := by
      have h4 := congrArg star (S.ρ_ρ_mul_s y)
      rwa [star_mul, star_mul, ← map_star, ← map_star] at h4
    have h5 : star S.s * S.t 0 = 0 := by
      have h6 := S.cuntz.star_mul none (some 0)
      rwa [if_neg (by simp)] at h6
    have h7 : star S.s * S.ρ (S.ρ (star y) * S.t 0) * S.s = 0 := by
      rw [map_mul, ← mul_assoc, h3, mul_assoc, mul_assoc, S.ρ_t_mul_s 0, neg_zero,
        ← mul_assoc (star S.s), h5, zero_mul, mul_zero]
    rw [← h2, h7, map_zero]
  have h8 : star (S.t 0) * S.ρ y = star (S.ρ (star y) * S.t 0) := by
    rw [star_mul, map_star, star_star]
  rw [h8, S.ω_star, h1, map_zero]

/-- **The algebraic expectation preserves the trace**: `Tr (Γ(a, y)) = ω a` for `y` of degree
`1` (and any `a`). -/
theorem Tr_Γ (a : A) {y : A} (hy : y ∈ S.gr 1) : S.Tr (S.Γ a y) = S.ω a := by
  have hd : (1 + d : ℂ) ≠ 0 := by
    have h : (0 : ℝ) < 1 + d := by linarith [d_pos]
    exact_mod_cast h.ne'
  have h00 : S.Γ a y 0 0 = a := rfl
  have h11 : S.Γ a y 1 1 = S.ρ a + (Real.sqrt (d - 1) : ℂ) • (star (S.t 0) * S.ρ y) := rfl
  rw [S.Tr_apply, h00, h11, map_add, map_smul, S.ω_star_t_mul_ρ hy, smul_zero, add_zero, S.ω_ρ]
  field_simp

end Haagerup.IzumiSystem
