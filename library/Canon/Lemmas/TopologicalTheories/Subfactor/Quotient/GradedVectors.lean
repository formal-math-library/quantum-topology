import Canon.Lemmas.TopologicalTheories.Subfactor.Quotient.TwoStep
import Canon.Lemmas.Subfactor.Intermediate.Sequence

/-!
# Vectors of the second level orthogonal to the words of an intermediate factor

Let `T 0 ⊆ Q ⊆ T 1` have constant `ρ = 2 τ`, as for an intermediate factor of index two over the
bottom, with projection `f₁`. For `x`, `y` of `T 1` orthogonal to `Q` the vector
`x (2 e₁ - f₁) y` is annihilated by `f₁`, `f₂` and `f₃` in front of `e₂ e₁ e₃ e₂`.

## Main results

* `FarTopology.Subfactor.f_one_mul_e_two_mul_f_one`
* `FarTopology.Subfactor.f_three_mul_twoStepProj`
* `FarTopology.Subfactor.f_mul_gradedVector`
-/

open Subfactor Subfactor.Tower Subfactor.Intermediate

universe u

namespace FarTopology.Subfactor

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}
  {Q : ℕ → StarSubalgebra ℂ B} {f : ℕ → B} {ρ : ℕ → ℂ}
  (h : IsAlgebraicJonesTower T e tr) (hs : IsSequence T e tr Q f ρ)
include h hs

/-- The next `e` between two copies of `f`. -/
theorem f_one_mul_e_two_mul_f_one : f 1 * e 2 * f 1 = ρ 0 • (f 1 * f 2) := by
  obtain ⟨n, a, b, hb, hab⟩ := (hs.intermediate 0).exists_basis
  obtain ⟨m, a', b', hb', -⟩ := (hs.intermediate 0).exists_isBasis_next h (hs.projection 0)
  obtain ⟨r, hr, hρr⟩ := (hs.projection 0).exists_rho_pos h hb hab
  have hρ0 : ρ 0 ≠ 0 := by rw [hρr]; exact_mod_cast hr.ne'
  have hf : f 1 ∈ T 2 := (hs.projection 0).mem
  have hf2 : IsProjection T e tr 1 (nextAlg T 0 (f 1)) (f 2) := hs.alg_succ 0 ▸ hs.projection 1
  have hspan : ∀ x ∈ T 2, f 1 * cexp T tr 1 (f 1 * x) =
      ρ 0 • (f 1 * expect tr (nextAlg T 0 (f 1)) x) := by
    intro x hx
    obtain ⟨k, p, q, hp, hq, rfl⟩ := h.exists_sum_mul_e_mul_eq 0 hx
    have hpq : ∀ i, p i * e 1 * q i ∈ T 2 := fun i =>
      mul_mem (mul_mem (h.mono 1 (hp i)) (h.e_mem 0)) (h.mono 1 (hq i))
    have hsum : expect tr (nextAlg T 0 (f 1)) (∑ i, p i * e 1 * q i) =
        ∑ i, expect tr (nextAlg T 0 (f 1)) (p i * e 1 * q i) :=
      hb'.expect_eq h (sum_mem fun i _ => hpq i) (sum_mem fun i _ => expect_mem tr _ _)
        fun z hz => by
          rw [Finset.sum_mul, Finset.sum_mul, map_sum, map_sum]
          exact Finset.sum_congr rfl fun i _ => hb'.tr_expect_mul h (hpq i) hz
    rw [hsum, Finset.mul_sum, Finset.mul_sum, cexp_sum h _ _ fun i _ => mul_mem hf (hpq i),
      Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hEp : expect tr (Q 0) (p i) ∈ T 1 := hb.le_right (expect_mem tr _ _)
    have h1 : f 1 * (p i * e 1 * q i) = expect tr (Q 0) (p i) * e 1 * q i := by
      rw [← mul_assoc, ← mul_assoc, (hs.projection 0).mul_mul_e _ (hp i)]
    have h2 : f 1 * (p i * f 1 * q i) = expect tr (Q 0) (p i) * f 1 * q i := by
      rw [← mul_assoc, ← mul_assoc, (hs.projection 0).mul_mul_eq h hb (hp i)]
    rw [h1, cexp_mul_e_mul h hEp (hq i),
      (hs.intermediate 0).expect_next h (hs.projection 0) (hp i) (hq i), mul_smul_comm,
      mul_smul_comm, h2, smul_smul, mul_div_cancel₀ _ hρ0, ← mul_assoc,
      (hs.projection 0).commute h hb (expect_mem tr _ _)]
  refine sub_eq_zero.1 (Intermediate.eq_zero_of_forall_mul_e h 1 fun x hx => ?_)
  have hE := cexp_mem T tr 1 (f 1 * x)
  rw [sub_mul, sub_mul, sub_eq_zero]
  calc f 1 * e 2 * f 1 * x * e 2 = f 1 * (e 2 * (f 1 * x) * e 2) := by simp only [mul_assoc]
    _ = f 1 * cexp T tr 1 (f 1 * x) * e 2 := by
      rw [e_mul_mul_e_eq_cexp h (mul_mem hf hx), ← mul_assoc]
    _ = ρ 0 • (f 1 * (expect tr (nextAlg T 0 (f 1)) x * e 2)) := by
      rw [hspan x hx, smul_mul_assoc, mul_assoc]
    _ = ρ 0 • (f 1 * f 2) * x * e 2 := by
      rw [← hf2.mul_mul_e x hx, smul_mul_assoc, smul_mul_assoc]
      simp only [mul_assoc]

/-- The third `f` acts on the word `e₂ e₁ e₃ e₂` as the first. -/
theorem f_three_mul_twoStepProj (hρ1 : ρ 2 = ρ 0) :
    f 3 * twoStepProj e = f 1 * twoStepProj e := by
  have hF := hs.isFamily h 3
  have h13 := e_one_comm_e_three h
  have hf1e : f 1 * e 1 = e 1 := hF.f_mul_e 0 (by omega)
  have hf3e : f 3 * e 3 = e 3 := hF.f_mul_e 2 (by omega)
  have h232 : f 3 * e 2 * f 3 = ρ 2 • (f 2 * f 3) := hF.f_e_f 1 (by omega)
  have h12 : f 1 * f 2 = f 2 * f 1 := (hF.f_comm 0 (by omega)).eq
  have hleft : f 3 * twoStepProj e = ρ 0 • (f 2 * e 3 * (e 1 * e 2)) := by
    calc f 3 * twoStepProj e = f 3 * e 2 * (f 3 * e 3) * (e 1 * e 2) := by
          rw [hf3e, twoStepProj, mul_assoc (e 2) (e 1), h13]; simp only [mul_assoc]
      _ = (f 3 * e 2 * f 3) * e 3 * (e 1 * e 2) := by simp only [mul_assoc]
      _ = _ := by rw [h232, hρ1, smul_mul_assoc, smul_mul_assoc, mul_assoc (f 2), hf3e]
  have hright : f 1 * twoStepProj e = ρ 0 • (f 2 * e 3 * (e 1 * e 2)) := by
    calc f 1 * twoStepProj e = (f 1 * e 2 * f 1) * e 1 * (e 3 * e 2) := by
          rw [mul_assoc _ (f 1) (e 1), hf1e, twoStepProj]; simp only [mul_assoc]
      _ = ρ 0 • (f 2 * (e 1 * e 3) * e 2) := by
          rw [f_one_mul_e_two_mul_f_one h hs, h12, smul_mul_assoc, smul_mul_assoc,
            mul_assoc (f 2), hf1e]
          simp only [mul_assoc]
      _ = _ := by rw [h13]; simp only [mul_assoc]
  rw [hleft, hright]

/-- **The graded vectors.** For `x`, `y` orthogonal to `Q` the vector `x (2 e₁ - f₁) y` is
annihilated by the three projections in front of the word. -/
theorem f_mul_gradedVector (hρ0 : ρ 0 = 2 * tr (e 1)) {x y : B} (hx : x ∈ T 1) (hy : y ∈ T 1)
    (hx0 : expect tr (Q 0) x = 0) (hy0 : expect tr (Q 0) y = 0) {j : ℕ} (hj : 1 ≤ j)
    (hj' : j < 4) : f j * (x * ((2 : ℂ) • e 1 - f 1) * y) * twoStepProj e = 0 := by
  obtain ⟨n, a, b, hb, hab⟩ := (hs.intermediate 0).exists_basis
  obtain ⟨n₁, a₁, b₁, hb₁, -⟩ := (hs.intermediate 1).exists_basis
  obtain ⟨n₂, a₂, b₂, hb₂, -⟩ := (hs.intermediate 2).exists_basis
  obtain ⟨r, hr, hρr⟩ := (hs.projection 0).exists_rho_pos h hb hab
  have hρne : ρ 0 ≠ 0 := by rw [hρr]; exact_mod_cast hr.ne'
  set d : B := (2 : ℂ) • e 1 - f 1 with hd
  have hd2 : d ∈ T 2 := sub_mem ((T 2).smul_mem (h.e_mem 0) _) (hs.projection 0).mem
  have hv : x * d * y ∈ T 2 := mul_mem (mul_mem (h.mono 1 hx) hd2) (h.mono 1 hy)
  have hfd : f 1 * d = d := by
    rw [hd, mul_sub, mul_smul_comm, (hs.projection 0).mul_e h hb,
      (hs.projection 0).mul_self h hb]
  have hdf : d * f 1 = d := by
    rw [hd, sub_mul, smul_mul_assoc, (hs.projection 0).e_mul h hb,
      (hs.projection 0).mul_self h hb]
  interval_cases j
  · have h1 : f 1 * (x * d * y) = 0 := by
      rw [← hfd]
      calc f 1 * (x * (f 1 * d) * y) = f 1 * x * f 1 * d * y := by simp only [mul_assoc]
        _ = 0 := by rw [(hs.projection 0).mul_mul_eq h hb hx, hx0]; simp
    rw [h1, zero_mul]
  · have hE : ∀ g, g = e 1 ∨ g = f 1 → x * g * y ∈ T 2 := by
      rintro g (rfl | rfl)
      exacts [mul_mem (mul_mem (h.mono 1 hx) (h.e_mem 0)) (h.mono 1 hy),
        mul_mem (mul_mem (h.mono 1 hx) (hs.projection 0).mem) (h.mono 1 hy)]
    have hQ1 : x * f 1 * y ∈ Q 1 := by
      rw [hs.alg_succ 0]
      exact mul_mem (mul_mem (le_nextAlg T 0 _ hx) (mem_nextAlg T 0 _)) (le_nextAlg T 0 _ hy)
    have h2 : f 2 * (x * d * y) * e 2 = 0 := by
      rw [hd, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_smul_comm,
        smul_mul_assoc, (hs.projection 1).mul_mul_e _ (hE _ (.inl rfl)),
        (hs.projection 1).mul_mul_e _ (hE _ (.inr rfl)), hb₁.expect_of_mem h hQ1, hs.alg_succ 0,
        (hs.intermediate 0).expect_next h (hs.projection 0) hx hy, smul_mul_assoc, smul_smul,
        hρ0, ← mul_div_assoc, div_self (mul_ne_zero two_ne_zero h.tau_ne_zero), one_smul, sub_self]
    rw [show twoStepProj e = e 2 * (e 1 * e 3 * e 2) by simp only [twoStepProj, mul_assoc],
      ← mul_assoc, h2, zero_mul]
  · have hQ2 : x * d * y ∈ Q 2 := by
      rw [hs.alg_succ 1]
      exact le_nextAlg T 1 _ hv
    have hρ1 : ρ 2 = ρ 0 := by
      rw [hs.rho_succ 1, hs.rho_succ 0, div_div_eq_mul_div, mul_comm,
        mul_div_assoc, div_self h.tau_ne_zero, mul_one]
    rw [(hs.projection 2).commute h hb₂ hQ2, mul_assoc, f_three_mul_twoStepProj h hs hρ1]
    calc x * d * y * (f 1 * twoStepProj e) = x * (d * f 1) * y * (f 1 * twoStepProj e) := by
          rw [hdf]
      _ = x * d * (f 1 * y * f 1) * twoStepProj e := by simp only [mul_assoc]
      _ = 0 := by rw [(hs.projection 0).mul_mul_eq h hb hy, hy0]; simp

end FarTopology.Subfactor
